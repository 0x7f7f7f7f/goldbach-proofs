import Mathlib
import Conjectures.Bsd.ClosureWeakBsdRootAssembly
import Conjectures.Bsd.ClosureStage3AxisFoundation

/- SPDX-License-Identifier: Apache-2.0
   A positive analytic order for at least one of two short models.
   The twist lemmas are adapted from elliotglazer/diophantine-z-q
   90ac89d52fd7dd841e43f78bbffb9e873637710c (ZInQBridge.RootNumber)
   and openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   (RankCircuits.Analytic.HW.Radial). We use the registered modularity
   statement. There is no assumption on algebraic rank or on a central value. -/
namespace ZInQ.Manuscript
def curve (ℓ : ℚ) : WeierstrassCurve ℚ := ⟨0, 2 * ℓ, 0, -3 * ℓ ^ 2, 0⟩
theorem curve_Δ (ℓ : ℚ) : (curve ℓ).Δ = 2304 * ℓ ^ 6 := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
end ZInQ.Manuscript

section

/-!
# The Jacobi symbol modulo `ℓ` as a Dirichlet character

For odd squarefree `ℓ`, `u ↦ J(u | ℓ)` is a primitive quadratic Dirichlet character modulo `ℓ`
(`jacobiChar`, `jacobiChar_isPrimitive`). Its Gauss sum is nonzero (`gaussSum_jacobiChar_ne_zero`), and the
twisted exponential sums `∑_u J(u | ℓ) e(n u / ℓ)` are `J(n | ℓ)` times the Gauss sum
(`sum_jacobiChar_mul_exp`). These are the facts about the character that the twist of a cusp form by it
needs. The file also records the values of the Jacobi symbol used for the curves `E_ℓ`, `ℓ ≡ 11 (mod 12)`,
and quadratic reciprocity in the form `(−ℓ / q) = J(q | ℓ)` (`legendreSym_neg_eq_jacobiSym`).
-/

namespace ZInQ.Bridge.RootNumber

open scoped NumberTheorySymbols

/-- `J(n | ℓ)` depends only on `n mod ℓ`. -/
theorem jacobiSym_val_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) :
    J(((n : ZMod ℓ).val : ℤ) | ℓ) = J(n | ℓ) := by
  rw [ZMod.val_intCast]
  exact (jacobiSym.mod_left n ℓ).symm

/-- `u ↦ J(u | ℓ)` with integer values, as a multiplicative character of `ZMod ℓ`. -/
def jacobiCharZ (ℓ : ℕ) [NeZero ℓ] : MulChar (ZMod ℓ) ℤ where
  toFun a := J((a.val : ℤ) | ℓ)
  map_one' := by
    show J(((1 : ZMod ℓ).val : ℤ) | ℓ) = 1
    have h := jacobiSym_val_intCast ℓ 1
    rw [Int.cast_one] at h
    rw [h, jacobiSym.one_left]
  map_mul' a b := by
    show J(((a * b).val : ℤ) | ℓ) = J((a.val : ℤ) | ℓ) * J((b.val : ℤ) | ℓ)
    have h := jacobiSym_val_intCast ℓ ((a.val : ℤ) * (b.val : ℤ))
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at h
    rw [h, jacobiSym.mul_left]
  map_nonunit' a ha := by
    show J((a.val : ℤ) | ℓ) = 0
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hc
    apply ha
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    rw [Int.gcd_natCast_natCast] at hc
    exact hc

theorem jacobiCharZ_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) : jacobiCharZ ℓ (n : ZMod ℓ) = J(n | ℓ) :=
  jacobiSym_val_intCast ℓ n

/-- **The Jacobi symbol `u ↦ J(u | ℓ)` as a Dirichlet character modulo `ℓ`**, with complex values. -/
noncomputable def jacobiChar (ℓ : ℕ) [NeZero ℓ] : DirichletCharacter ℂ ℓ :=
  (jacobiCharZ ℓ).ringHomComp (Int.castRingHom ℂ)

theorem jacobiChar_intCast (ℓ : ℕ) [NeZero ℓ] (n : ℤ) :
    jacobiChar ℓ (n : ZMod ℓ) = ((J(n | ℓ) : ℤ) : ℂ) := by
  rw [jacobiChar, MulChar.ringHomComp_apply, jacobiCharZ_intCast, eq_intCast]

theorem jacobiChar_natCast (ℓ : ℕ) [NeZero ℓ] (n : ℕ) :
    jacobiChar ℓ (n : ZMod ℓ) = ((J((n : ℤ) | ℓ) : ℤ) : ℂ) := by
  rw [← jacobiChar_intCast, Int.cast_natCast]

theorem jacobiChar_isQuadratic (ℓ : ℕ) [NeZero ℓ] : (jacobiChar ℓ).IsQuadratic :=
  MulChar.IsQuadratic.comp (fun _ => jacobiSym.trichotomy _ _) _

theorem jacobiChar_inv (ℓ : ℕ) [NeZero ℓ] : (jacobiChar ℓ)⁻¹ = jacobiChar ℓ :=
  (jacobiChar_isQuadratic ℓ).inv

/-- The values of the Jacobi character at units square to `1`. -/
theorem jacobiChar_mul_self (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) :
    jacobiChar ℓ (u : ZMod ℓ) * jacobiChar ℓ (u : ZMod ℓ) = 1 := by
  have h0 : jacobiChar ℓ (u : ZMod ℓ) ≠ 0 := by
    rw [← MulChar.coe_toUnitHom]
    exact Units.ne_zero _
  rcases jacobiChar_isQuadratic ℓ (u : ZMod ℓ) with h | h | h
  · exact absurd h h0
  · rw [h, one_mul]
  · rw [h]; norm_num

/-- **The Jacobi character modulo an odd squarefree `ℓ` is primitive.** For a proper divisor `d` of `ℓ`
take a prime `p ∣ ℓ` with `p ∤ d` and, by the Chinese remainder theorem, `u ≡ 1 (mod ℓ / p)` with `u` a
non-residue modulo `p`: then `u ≡ 1 (mod d)` and `J(u | ℓ) = −1`. -/
theorem jacobiChar_isPrimitive {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) :
    (jacobiChar ℓ).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  set χ := jacobiChar ℓ with hχdef
  set d := χ.conductor with hddef
  have hd : d ∣ ℓ := DirichletCharacter.conductor_dvd_level χ
  have hf : χ.FactorsThrough d := DirichletCharacter.factorsThrough_conductor χ
  by_contra hne
  have hℓ0 : ℓ ≠ 0 := NeZero.ne ℓ
  obtain ⟨k, hk⟩ := hd
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (by rw [hk, mul_one])
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hpℓ : p ∣ ℓ := hk ▸ Dvd.dvd.mul_left hpk d
  have hpd : ¬p ∣ d := by
    intro hpd
    have : p * p ∣ ℓ := hk ▸ Nat.mul_dvd_mul hpd hpk
    exact hp.not_isUnit (hsf p this)
  obtain ⟨m, hm⟩ := hpℓ
  have hpm : ¬p ∣ m := by
    intro hpm
    have : p * p ∣ ℓ := hm ▸ Nat.mul_dvd_mul_left p hpm
    exact hp.not_isUnit (hsf p this)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hℓ0 (by rw [hm, mul_zero])
  have hcop : Nat.Coprime m p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
  have hdm : d ∣ m := by
    have h1 : d ∣ p * m := hm ▸ (Dvd.intro k hk.symm)
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)) h1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ ℓ := ⟨m, hm⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hcl : legendreSym p (c.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
    exact hc
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop 1 c.val
  have hJp : J((u : ℤ) | p) = -1 := by
    rw [← hcl, jacobiSym.legendreSym.to_jacobiSym]
    apply jacobiSym.mod_left'
    have h : u % p = c.val % p := hu2
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
  have hJm : J((u : ℤ) | m) = 1 := by
    rw [← jacobiSym.one_left m]
    apply jacobiSym.mod_left'
    have h : u % m = 1 % m := hu1
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
  have hJ : J((u : ℤ) | ℓ) = -1 := by
    rw [hm, jacobiSym.mul_right' _ hp.ne_zero hm0, hJp, hJm, mul_one]
  have hucop : Nat.Coprime u ℓ := by
    have h0 : J((u : ℤ) | ℓ) ≠ 0 := by rw [hJ]; norm_num
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not, Int.gcd_natCast_natCast] at h0
    exact h0
  set U := ZMod.unitOfCoprime u hucop with hU
  have hUd : ZMod.unitsMap (Dvd.intro k hk.symm) U = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, hU, ZMod.coe_unitOfCoprime, MonoidHom.coe_ofClass, map_natCast,
      Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hdm hu1
  have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (Dvd.intro k hk.symm)).mp hf
  have h1 : χ.toUnitHom U = 1 := hker hUd
  have h2 : χ (U : ZMod ℓ) = 1 := by
    rw [← MulChar.coe_toUnitHom, h1, Units.val_one]
  rw [hU, ZMod.coe_unitOfCoprime, hχdef, jacobiChar_natCast, hJ] at h2
  norm_num at h2

/-- The Gauss sum of the Jacobi character of an odd squarefree `ℓ` (with the standard additive character)
is nonzero: the discrete Fourier transform of a primitive character is its Gauss sum times its inverse,
and the Fourier transform is injective. -/
theorem gaussSum_jacobiChar_ne_zero {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) :
    gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) ≠ 0 := by
  intro h0
  have hχ := jacobiChar_isPrimitive hsf hodd
  have hF : ZMod.dft (⇑(jacobiChar ℓ)) = 0 := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum k, h0, mul_zero]
    rfl
  have h : (⇑(jacobiChar ℓ) : ZMod ℓ → ℂ) = 0 := (LinearEquiv.map_eq_zero_iff _).mp hF
  have h1 := congrFun h 1
  rw [MulChar.map_one] at h1
  exact one_ne_zero h1

/-- **The twisted exponential sums of the Jacobi character**:
`∑_{u mod ℓ} J(u | ℓ) e(u / ℓ)^n = J(n | ℓ) · G`, `G` the Gauss sum, for odd squarefree `ℓ`. -/
theorem sum_jacobiChar_mul_exp {ℓ : ℕ} [NeZero ℓ] (hsf : Squarefree ℓ) (hodd : Odd ℓ) (n : ℕ) :
    ∑ u : ZMod ℓ, jacobiChar ℓ u *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u.val : ℚ) / (ℓ : ℚ) : ℚ) : ℂ)) ^ n =
      ((J((n : ℤ) | ℓ) : ℤ) : ℂ) * gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) := by
  have hχ := jacobiChar_isPrimitive hsf hodd
  have he : ∀ u : ZMod ℓ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((u.val : ℚ) / (ℓ : ℚ) : ℚ) : ℂ)) ^ n =
        ZMod.stdAddChar ((n : ZMod ℓ) * u) := by
    intro u
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    congr 1
    have hu : ZMod.stdAddChar (N := ℓ) u = ZMod.stdAddChar (((u.val : ℤ)) : ZMod ℓ) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hu, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hg : ∑ u : ZMod ℓ, jacobiChar ℓ u * ZMod.stdAddChar ((n : ZMod ℓ) * u) =
      gaussSum (jacobiChar ℓ) ((ZMod.stdAddChar (N := ℓ)).mulShift (n : ZMod ℓ)) := by
    simp only [gaussSum, AddChar.mulShift_apply]
  rw [hg, gaussSum_mulShift_of_isPrimitive _ hχ, jacobiChar_inv, jacobiChar_natCast]

/-- `J(3 | ℓ) = 1` for `ℓ ≡ 11 (mod 12)`. -/
theorem jacobiSym_three_of_mod_twelve {ℓ : ℕ} (h12 : ℓ % 12 = 11) : J(3 | ℓ) = 1 := by
  have h4 : ℓ % 4 = 3 := by omega
  have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := ℓ) (by norm_num) h4
  have h3 : J((ℓ : ℤ) | 3) = J(2 | 3) := by
    rw [jacobiSym.mod_left]
    congr 1
    omega
  have h23 : J(2 | 3) = -1 := by
    rw [jacobiSym.at_two (by decide)]
    rfl
  rw [h3, h23] at h
  simpa using h

/-- For `ℓ ≡ 11 (mod 12)`: `J(−2^a 3^b | ℓ) = −J(2 | ℓ)^a`. -/
theorem jacobiSym_neg_two_pow_mul_three_pow {ℓ : ℕ} (h12 : ℓ % 12 = 11) (a b : ℕ) :
    J(-((2 : ℤ) ^ a * 3 ^ b) | ℓ) = -J(2 | ℓ) ^ a := by
  have hodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four (by omega), jacobiSym.mul_left,
    jacobiSym.pow_left, jacobiSym.pow_left, jacobiSym_three_of_mod_twelve h12]
  ring

theorem jacobiSym_two_eq_one_or {ℓ : ℕ} (hodd : Odd ℓ) : J(2 | ℓ) = 1 ∨ J(2 | ℓ) = -1 := by
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have : ℓ % 2 = 1 := Nat.odd_iff.mp hodd
  split_ifs <;> simp_all

theorem jacobiSym_two_959 : J(2 | 959) = 1 := by
  rw [jacobiSym.at_two (by decide)]
  rfl

theorem jacobiSym_two_1139 : J(2 | 1139) = -1 := by
  rw [jacobiSym.at_two (by decide)]
  rfl

/-- **Quadratic reciprocity in the form used for the twist**: for an odd prime `q` and `ℓ ≡ 3 (mod 4)`,
`(−ℓ / q) = J(q | ℓ)`. -/
theorem legendreSym_neg_eq_jacobiSym {ℓ : ℕ} (h4 : ℓ % 4 = 3) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q (-(ℓ : ℤ)) = J((q : ℤ) | ℓ) := by
  have hqodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two hq
  have hℓodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqodd) with hq1 | hq3
  · rw [ZMod.χ₄_nat_one_mod_four hq1, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hq1 hℓodd]
  · rw [ZMod.χ₄_nat_three_mod_four hq3, jacobiSym.quadratic_reciprocity_three_mod_four h4 hq3]
    ring

end ZInQ.Bridge.RootNumber
end

section

/-!
# The sign of a functional equation is fixed by the Euler factors at almost all primes

Let `L₁`, `L₂` be entire functions given by Euler products `∏_q Pᵢ(q, s)⁻¹` on `Re s > 3/2`, with completions
`Λᵢ(s) = Nᵢ^{s/2} (2π)^{-s} Γ(s) Lᵢ(s)` on `Re s > 0` that satisfy `Λᵢ(2 − s) = wᵢ Λᵢ(s)`. If the Euler factors
are entire, do not vanish on `Re s ≥ 1` and agree at all but finitely many primes, and `Λ₁` is not identically
zero, then `w₁ = w₂` (`sign_eq_of_eulerFactors_eq`).

Proof. Let `S` be the finite set of primes where the factors differ and `Fᵢ(s) = ∏_{q ∈ S} Pᵢ(q, s)`. The Euler
products give `L₁ F₁ = L₂ F₂` on `Re s > 3/2`, hence on `ℂ` (identity theorem). With `u = N₂^{s/2} F₁` and
`v = N₁^{s/2} F₂`, `Λ₁ u = Λ₂ v` on `Re s > 0`. Using this at `s` and at `2 − s` together with the two functional
equations gives `Λ₁(s) · (w₁ u(2 − s) v(s) − w₂ u(s) v(2 − s)) = 0` on `0 < Re s < 2`. If the bracket were nonzero
at `1`, continuity would force `Λ₁` to vanish on a neighborhood of `1`, hence everywhere by the identity theorem.
Thus the bracket vanishes at `1`, where it equals
`(w₁ − w₂) u(1) v(1)` with `u(1) v(1) ≠ 0`.
-/

namespace ZInQ.Bridge.RootNumber

open Filter Topology

/-- Splitting the factors at a finite set `S` off an Euler product `∏_q (P q)⁻¹ = L`. -/
theorem hasProd_mul_prod_finset {P : Nat.Primes → ℂ} {L : ℂ} (S : Finset Nat.Primes)
    (hne : ∀ q, P q ≠ 0) (h : HasProd (fun q => (P q)⁻¹) L) :
    HasProd (fun q => if q ∈ S then 1 else (P q)⁻¹) (L * ∏ q ∈ S, P q) := by
  have h2 : HasProd (fun q => if q ∈ S then P q else 1) (∏ q ∈ S, P q) := by
    have h3 : HasProd (fun q => if q ∈ S then P q else 1)
        (∏ q ∈ S, if q ∈ S then P q else 1) :=
      hasProd_prod_of_ne_finset_one (fun q hq => by simp [hq])
    have e : (∏ q ∈ S, if q ∈ S then P q else 1) = ∏ q ∈ S, P q :=
      Finset.prod_congr rfl (fun q hq => by simp [hq])
    rwa [e] at h3
  convert h.mul h2 using 1
  funext q
  by_cases hq : q ∈ S
  · simp [hq, inv_mul_cancel₀ (hne q)]
  · simp [hq]

/-- **The sign of a functional equation is determined by the Euler factors at almost all primes.** Let
`Λᵢ(s) = Nᵢ^{s/2} (2π)^{-s} Γ(s) Lᵢ(s)` on `Re s > 0`, with `Lᵢ` entire and equal to the Euler product
`∏_q Pᵢ(q, s)⁻¹` on `Re s > 3/2`, and `Λᵢ(2 − s) = wᵢ Λᵢ(s)` (`i = 1, 2`). If the Euler factors `Pᵢ(q, ·)` are
entire, do not vanish on `Re s ≥ 1` and agree at all but finitely many primes `q`, and `Λ₁` is not identically
zero, then `w₁ = w₂`. -/
theorem sign_eq_of_eulerFactors_eq
    {L₁ L₂ Λ₁ Λ₂ : ℂ → ℂ} {P₁ P₂ : Nat.Primes → ℂ → ℂ} {N₁ N₂ : ℕ} {w₁ w₂ : ℂ}
    (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (hΛ₁ : Differentiable ℂ Λ₁) (_hΛ₂ : Differentiable ℂ Λ₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hc₁ : ∀ s : ℂ, 0 < s.re →
      Λ₁ s = (N₁ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L₁ s)
    (hc₂ : ∀ s : ℂ, 0 < s.re →
      Λ₂ s = (N₂ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L₂ s)
    (hw₁ : ∀ s : ℂ, Λ₁ (2 - s) = w₁ * Λ₁ s) (hw₂ : ∀ s : ℂ, Λ₂ (2 - s) = w₂ * Λ₂ s)
    (hE₁ : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes => (P₁ q s)⁻¹) (L₁ s))
    (hE₂ : ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes => (P₂ q s)⁻¹) (L₂ s))
    (hP₁ : ∀ q, Differentiable ℂ (P₁ q)) (hP₂ : ∀ q, Differentiable ℂ (P₂ q))
    (hne₁ : ∀ q (s : ℂ), 1 ≤ s.re → P₁ q s ≠ 0) (hne₂ : ∀ q (s : ℂ), 1 ≤ s.re → P₂ q s ≠ 0)
    (hagree : ∀ᶠ q in Filter.cofinite, P₁ q = P₂ q) (hnz : ∃ s, Λ₁ s ≠ 0) : w₁ = w₂ := by
  -- the finite set of primes where the Euler factors differ
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ q ∉ S, P₁ q = P₂ q := by
    have hfin := Filter.eventually_cofinite.mp hagree
    refine ⟨hfin.toFinset, fun q hq => ?_⟩
    by_contra h
    exact hq (hfin.mem_toFinset.mpr h)
  have hN₁' : (N₁ : ℂ) ≠ 0 := by exact_mod_cast hN₁.ne'
  have hN₂' : (N₂ : ℂ) ≠ 0 := by exact_mod_cast hN₂.ne'
  have hF₁ : Differentiable ℂ (fun s => ∏ q ∈ S, P₁ q s) :=
    Differentiable.fun_finsetProd fun q _ => hP₁ q
  have hF₂ : Differentiable ℂ (fun s => ∏ q ∈ S, P₂ q s) :=
    Differentiable.fun_finsetProd fun q _ => hP₂ q
  -- `L₁ F₁ = L₂ F₂` where the Euler products converge
  have hhalf : ∀ s : ℂ, 3 / 2 < s.re →
      L₁ s * ∏ q ∈ S, P₁ q s = L₂ s * ∏ q ∈ S, P₂ q s := by
    intro s hs
    have hs1 : 1 ≤ s.re := by linarith
    have h₁ := hasProd_mul_prod_finset S (fun q => hne₁ q s hs1) (hE₁ s hs)
    have h₂ := hasProd_mul_prod_finset S (fun q => hne₂ q s hs1) (hE₂ s hs)
    have heq : (fun q => if q ∈ S then 1 else (P₁ q s)⁻¹) =
        (fun q => if q ∈ S then 1 else (P₂ q s)⁻¹) := by
      funext q
      by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq, hS q hq]
    rw [heq] at h₁
    exact h₁.unique h₂
  -- and everywhere, by the identity theorem
  have hall : ∀ s : ℂ, L₁ s * ∏ q ∈ S, P₁ q s = L₂ s * ∏ q ∈ S, P₂ q s := by
    have hA : AnalyticOnNhd ℂ (fun s => L₁ s * ∏ q ∈ S, P₁ q s) Set.univ :=
      fun s _ => (hL₁.mul hF₁).analyticAt s
    have hB : AnalyticOnNhd ℂ (fun s => L₂ s * ∏ q ∈ S, P₂ q s) Set.univ :=
      fun s _ => (hL₂.mul hF₂).analyticAt s
    have hev : (fun s => L₁ s * ∏ q ∈ S, P₁ q s) =ᶠ[𝓝 (2 : ℂ)]
        (fun s => L₂ s * ∏ q ∈ S, P₂ q s) := by
      have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} :=
        isOpen_lt (continuous_const : Continuous fun _ : ℂ => (3 / 2 : ℝ)) Complex.continuous_re
      filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} by norm_num)]
        with s hs
      exact hhalf s hs
    exact fun s => congrFun (hA.eq_of_eventuallyEq hB hev) s
  -- `u = N₂^{s/2} F₁` and `v = N₁^{s/2} F₂`, so that `Λ₁ u = Λ₂ v`
  obtain ⟨u, hu_eq⟩ : ∃ u : ℂ → ℂ, u = fun s => (N₂ : ℂ) ^ (s / 2) * ∏ q ∈ S, P₁ q s :=
    ⟨_, rfl⟩
  obtain ⟨v, hv_eq⟩ : ∃ v : ℂ → ℂ, v = fun s => (N₁ : ℂ) ^ (s / 2) * ∏ q ∈ S, P₂ q s :=
    ⟨_, rfl⟩
  have hu : Differentiable ℂ u := by
    rw [hu_eq]
    exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN₂')).mul hF₁
  have hv : Differentiable ℂ v := by
    rw [hv_eq]
    exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hN₁')).mul hF₂
  have hΛuv : ∀ s : ℂ, 0 < s.re → Λ₁ s * u s = Λ₂ s * v s := by
    intro s hs
    rw [hc₁ s hs, hc₂ s hs]
    simp only [hu_eq, hv_eq]
    linear_combination ((N₁ : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      (N₂ : ℂ) ^ (s / 2)) * hall s
  -- the two functional equations
  have hkey : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      Λ₁ s * (w₁ * u (2 - s) * v s - w₂ * u s * v (2 - s)) = 0 := by
    intro s hs0 hs2
    have h2s : 0 < (2 - s).re := by
      have : (2 - s).re = 2 - s.re := by simp
      rw [this]
      linarith
    have e1 := hΛuv s hs0
    have e2 := hΛuv (2 - s) h2s
    rw [hw₁ s, hw₂ s] at e2
    linear_combination (v s) * e2 - (w₂ * v (2 - s)) * e1
  have hu1 : u 1 ≠ 0 := by
    rw [hu_eq]
    refine mul_ne_zero (fun h => hN₂' ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun q _ => hne₁ q 1 (by simp)
  have hv1 : v 1 ≠ 0 := by
    rw [hv_eq]
    refine mul_ne_zero (fun h => hN₁' ((Complex.cpow_eq_zero_iff _ _).mp h).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun q _ => hne₂ q 1 (by simp)
  -- if `w₁ ≠ w₂`, the bracket does not vanish near `1`, so `Λ₁` vanishes on that neighborhood ...
  by_contra hw
  have hB1 : w₁ * u (2 - 1) * v 1 - w₂ * u 1 * v (2 - 1) ≠ 0 := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num,
      show w₁ * u 1 * v 1 - w₂ * u 1 * v 1 = (w₁ - w₂) * (u 1 * v 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hw) (mul_ne_zero hu1 hv1)
  have hBc : Continuous (fun s => w₁ * u (2 - s) * v s - w₂ * u s * v (2 - s)) := by
    have h2 : Continuous (fun s : ℂ => 2 - s) := continuous_const.sub continuous_id
    exact ((continuous_const.mul (hu.continuous.comp h2)).mul hv.continuous).sub
      ((continuous_const.mul hu.continuous).mul (hv.continuous.comp h2))
  have hev : Λ₁ =ᶠ[𝓝 (1 : ℂ)] 0 := by
    have h1 := hBc.continuousAt.eventually_ne hB1
    have h2 : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds
        (by norm_num)
    have h3 : ∀ᶠ s in 𝓝 (1 : ℂ), s.re < 2 :=
      (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ => (2 : ℝ))).mem_nhds
        (by norm_num)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    exact (mul_eq_zero.mp (hkey s hs2 hs3)).resolve_right hs1
  -- ... and then `Λ₁ = 0` by the identity theorem
  have hzero : Λ₁ = 0 :=
    (show AnalyticOnNhd ℂ Λ₁ Set.univ from fun s _ => hΛ₁.analyticAt s).eq_of_eventuallyEq
      (show AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ from fun s _ => analyticAt_const) hev
  obtain ⟨s, hs⟩ := hnz
  exact hs (congrFun hzero s)

end ZInQ.Bridge.RootNumber
end

section

/- Local 4.36 port with registered modularity.
   Adapted from elliotglazer/diophantine-z-q at 90ac89d52fd7dd841e43f78bbffb9e873637710c
   (ZInQBridge.RootNumber) and openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   (RankCircuits.Analytic.HW.Radial, Apache-2.0).  -/

section
/-!
# The Euler factors of `E_ℓ` at the primes not dividing `6ℓ`, by counting points

`E_m : y² = x(x − m)(x + 3m)` has the integral model `model m`, of discriminant `2304 m⁶`. At a prime
`q ∤ 6m` the reduction is an elliptic curve over `𝔽_q`, Mathlib's local polynomial of `E_m` is
`1 − a_q X + q X²` with `a_q = q + 1 − #E_m(𝔽_q)` (openai/math, `HW.VC.reduction_card`), and

  `#E_m(𝔽_q) = q + 1 + ∑_x χ_q(x(x − m)(x + 3m))`,

`χ_q` the quadratic character of `𝔽_q`. The substitution `x = −m u` turns the cubic of `E_m` into
`(−m)³` times the cubic `u(u + 1)(u − 3)` of `E_{−1}`, so

  `a_q(E_m) = χ_q(−m) · a_q(E_{−1})`.

That is `lp_curve`: the Euler factor of `E_ℓ` at `q ∤ 6ℓ` is the one of `E_{−1}` twisted by the Legendre
symbol `(−ℓ / q)`. No Galois representation enters.
-/

namespace ZInQ.Bridge.RootNumber

open Polynomial WeierstrassCurve OAI.NumberTheory.RankCircuits ZInQ.Manuscript

local instance (p : Nat.Primes) : Fact p.val.Prime := HW.pFact p

/-- The integral model `y² = x³ + 2m x² − 3m² x` of `E_m : y² = x(x − m)(x + 3m)`. -/
def model (m : ℤ) : WeierstrassCurve ℤ := ⟨0, 2 * m, 0, -3 * m ^ 2, 0⟩

theorem model_map (m : ℤ) : (model m).map (Int.castRingHom ℚ) = curve (m : ℚ) := by
  ext <;> simp [model, curve]

theorem model_Δ (m : ℤ) : (model m).Δ = 2304 * m ^ 6 := by
  simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- An integer not divisible by `p` is a unit of `ℤ_p`. -/
theorem isUnit_intCast_padicInt (p : ℕ) [Fact p.Prime] {n : ℤ} (h : ¬(p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun hlt => h ((PadicInt.norm_int_lt_one_iff_dvd n).mp hlt))

/-- The local polynomial at a prime of good reduction of an integral model, with `2` and `3` units:
`1 − a_p X + p X²`, `a_p = p + 1 − #W(𝔽_p)`. The proof is adapted to a single prime from
`HW.eventually_lp` in openai/math, `lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Model.lean`,
commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache License 2.0. -/
theorem lp_eq_of_isUnit {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (c : VariableChange ℚ)
    (e : c • E = W.map (Int.castRingHom ℚ)) (p : Nat.Primes)
    (h : IsUnit ((W.Δ : ℤ) : ℤ_[p.val])) (h₂ : IsUnit (2 : ℤ_[p.val])) (h₃ : IsUnit (3 : ℤ_[p.val])) :
    HW.lp E p = 1 - C (EC.curveTrace W p) * X + C (p.val : ℤ) * X ^ 2 := by
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  obtain ⟨hg, he⟩ := HW.VC.reduction_card h₂ h₃ V (E.baseChange (Padic p.val))
    (c.map (algebraMap _ _)) (by
      rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
      unfold V
      rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)])
  rw [HW.lp, WeierstrassCurve.localPolynomial, ite_eq_left hg, he, HW.res_card,
    HW.VC.point_card_congr PadicInt.residueField]
  unfold V EC.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]

section finiteField

variable (p : ℕ) [Fact p.Prime]

/-- The number of solutions of `y² = a` in `𝔽_p`, `p` odd, is `χ_p(a) + 1`. -/
theorem card_sqrts (hp : p ≠ 2) (a : ZMod p) :
    (Nat.card {y : ZMod p // y ^ 2 = a} : ℤ) = quadraticChar (ZMod p) a + 1 := by
  rw [← quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) a, Set.toFinset_card,
    Nat.card_eq_fintype_card]
  rfl

/-- `#E_m(𝔽_p) = p + 1 + ∑_x χ_p(x(x − m)(x + 3m))` for an odd prime `p ∤ 2304 m⁶`. -/
theorem card_point_model (m : ℤ) (hp : p ≠ 2) (hΔ : ¬(p : ℤ) ∣ 2304 * m ^ 6) :
    (Nat.card ((model m).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - m) * (x + 3 * m)) := by
  set Wp := (model m).map (Int.castRingHom (ZMod p)) with hWp
  have hΔ' : Wp.Δ ≠ 0 := by
    rw [hWp, map_Δ, model_Δ]
    intro h0
    exact hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using h0))
  have hE : Wp.IsElliptic := by rw [isElliptic_iff]; exact hΔ'.isUnit
  have hns : ∀ x y : ZMod p, Wp.toAffine.Nonsingular x y ↔ y ^ 2 = x * (x - m) * (x + 3 * m) := by
    intro x y
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp only [hWp, model, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast, Int.cast_zero,
      Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, zero_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  have e1 : Wp.toAffine.Point ≃ Option (Σ x : ZMod p, {y : ZMod p // y ^ 2 = x * (x - m) * (x + 3 * m)}) :=
    (Affine.nonsingularPointEquiv Wp.toAffine).trans (Equiv.optionCongr
      ((Equiv.subtypeEquivRight fun xy : ZMod p × ZMod p => hns xy.1 xy.2).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun x y : ZMod p => y ^ 2 = x * (x - m) * (x + 3 * m))))
  rw [Nat.card_congr e1, Finite.card_option, Nat.card_sigma]
  push_cast
  simp_rw [card_sqrts p hp]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- The character sum of `E_m` is `χ_p(−m)` times the one of `E_{−1}`. -/
theorem sum_quadraticChar_cubic (m : ℤ) (hm : ((m : ℤ) : ZMod p) ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - m) * (x + 3 * m)) =
      quadraticChar (ZMod p) ((-m : ℤ) : ZMod p) *
        ∑ u : ZMod p, quadraticChar (ZMod p) (u * (u + 1) * (u - 3)) := by
  have hm' : (((-m : ℤ)) : ZMod p) ≠ 0 := by simpa using hm
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ (((-m : ℤ)) : ZMod p) hm')]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h3 : quadraticChar (ZMod p) (((-m : ℤ)) : ZMod p) ^ 3 =
      quadraticChar (ZMod p) (((-m : ℤ)) : ZMod p) := by
    rw [pow_succ, quadraticChar_sq_one hm', one_mul]
  rw [Equiv.mulLeft₀_apply,
    show ((-m : ℤ) : ZMod p) * u * (((-m : ℤ) : ZMod p) * u - m) * (((-m : ℤ) : ZMod p) * u + 3 * m) =
      ((-m : ℤ) : ZMod p) ^ 3 * (u * (u + 1) * (u - 3)) by push_cast; ring,
    map_mul, map_pow, h3]

end finiteField

/-- The trace of Frobenius of `E_m` at a prime `q ∤ 6m` is `χ_q(−m)` times the one of `E_{−1}`. -/
theorem curveTrace_model (m : ℤ) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3)
    (hm : ¬(q.val : ℤ) ∣ m) :
    EC.curveTrace (model m) q = legendreSym q.val (-m) * EC.curveTrace (model (-1)) q := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have hpow : ∀ k : ℤ, ¬(q.val : ℤ) ∣ k → ¬(q.val : ℤ) ∣ 2304 * k ^ 6 := by
    intro k hk hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · exact hk (hq.dvd_of_dvd_pow h)
  have hm0 : ((m : ℤ) : ZMod q.val) ≠ 0 := fun h0 =>
    hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have h1 : ¬(q.val : ℤ) ∣ (-1 : ℤ) := by
    rw [Int.dvd_neg]
    exact fun h => q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have hm1 : (((-1 : ℤ) : ℤ) : ZMod q.val) ≠ 0 := fun h0 =>
    h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have ca := card_point_model q.val m h2 (hpow m hm)
  have cb := card_point_model q.val (-1) h2 (hpow (-1) h1)
  have sa := sum_quadraticChar_cubic q.val m hm0
  have sb := sum_quadraticChar_cubic q.val (-1) hm1
  have e1 : ((-(-1 : ℤ) : ℤ) : ZMod q.val) = 1 := by norm_num
  rw [e1, map_one, one_mul] at sb
  simp only [EC.curveTrace, ca, cb, sa, sb, legendreSym]
  ring

/-- **The Euler factor of `E_{−1} : y² = x(x + 1)(x − 3)` at a prime `q ≥ 5`** is
`1 − a_q X + q X²`. -/
theorem lp_curve_neg_one (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) :
    HW.lp (curve (-1)) q =
      1 - C (EC.curveTrace (model (-1)) q) * X + C (q.val : ℤ) * X ^ 2 := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have e : (1 : VariableChange ℚ) • curve (-1) = (model (-1)).map (Int.castRingHom ℚ) := by
    rw [one_smul, model_map]; norm_num
  have hn : ∀ n : ℕ, n.Prime → q.val ≠ n → ¬(q.val : ℤ) ∣ (n : ℤ) := by
    intro n hn hne hd
    exact hne ((Nat.prime_dvd_prime_iff_eq q.2 hn).mp (by exact_mod_cast hd))
  refine lp_eq_of_isUnit 1 e q ?_ ?_ ?_
  · apply isUnit_intCast_padicInt
    rw [model_Δ]
    intro hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · have := hq.dvd_of_dvd_pow h
      rw [Int.dvd_neg] at this
      exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  · simpa using isUnit_intCast_padicInt q.val (hn 2 Nat.prime_two h2)
  · simpa using isUnit_intCast_padicInt q.val (hn 3 Nat.prime_three h3)

/-- **The Euler factor of `E_ℓ` at a prime `q ∤ 6ℓ` is the one of `E_{−1}` twisted by the Legendre symbol
`(−ℓ / q)`**: it is `1 − (−ℓ / q) a_q X + q X²`, with `a_q` the trace of Frobenius of `E_{−1}`. -/
theorem lp_curve (ℓ : ℕ) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) (hℓ : ¬q.val ∣ ℓ) :
    HW.lp (curve (ℓ : ℚ)) q =
      1 - C (legendreSym q.val (-(ℓ : ℤ)) * EC.curveTrace (model (-1)) q) * X +
        C (q.val : ℤ) * X ^ 2 := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have hℓ' : ¬(q.val : ℤ) ∣ (ℓ : ℤ) := by exact_mod_cast hℓ
  have e : (1 : VariableChange ℚ) • curve (ℓ : ℚ) = (model (ℓ : ℤ)).map (Int.castRingHom ℚ) := by
    rw [one_smul, model_map]; norm_num
  have hn : ∀ n : ℕ, n.Prime → q.val ≠ n → ¬(q.val : ℤ) ∣ (n : ℤ) := by
    intro n hn hne hd
    exact hne ((Nat.prime_dvd_prime_iff_eq q.2 hn).mp (by exact_mod_cast hd))
  rw [← curveTrace_model (ℓ : ℤ) q h2 h3 hℓ']
  refine lp_eq_of_isUnit 1 e q ?_ ?_ ?_
  · apply isUnit_intCast_padicInt
    rw [model_Δ]
    intro hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · exact hℓ' (hq.dvd_of_dvd_pow h)
  · simpa using isUnit_intCast_padicInt q.val (hn 2 Nat.prime_two h2)
  · simpa using isUnit_intCast_padicInt q.val (hn 3 Nat.prime_three h3)

end ZInQ.Bridge.RootNumber
end

section
/-!
# Euler data twisted by the Jacobi character

openai/math describes the Euler data of an elliptic curve by an `Atlas`: at each prime `q` a trace `a_q`, and
whether `q` is good; the Euler factor is `1 − a_q X + q X²` at good `q` and `1 − a_q X` otherwise
(`Atlas.poly`), and the coefficients `a_n` of the `L`-series come from these by the usual recursion
(`Atlas.coeff`). This file

* twists an atlas by the Jacobi character `n ↦ J(n | ℓ)`: `twistAtlas A ℓ` has trace `J(q | ℓ) a_q` and is
  good where `A` is good and `q ∤ ℓ`; its coefficients are `J(n | ℓ) a_n` (`twistAtlas_coeff`);
* shows that the Euler factors of any atlas do not vanish on `Re s ≥ 1` (`atlas_poly_eval_ne`);
* reads off, from an atlas `A` that matches the Euler factors of `E_{−1} : y² = x(x + 1)(x − 3)`, that every
  prime `q ≥ 5` is good for `A` with the trace of `E_{−1}` (`atlas_neg_one`), so that a level of `A` is
  `2^a 3^b` (`level_eq`), and that the twist of `A` by `J(· | ℓ)` has the Euler factors of `E_ℓ` at every
  prime `q ∤ 6ℓ` (`lp_curve_eq_twist`).
-/

namespace ZInQ.Bridge.RootNumber

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic Polynomial ZInQ.Manuscript
open scoped NumberTheorySymbols

local instance (p : Nat.Primes) : Fact p.val.Prime := HW.pFact p

/-- `J(q | ℓ) = 0` for a prime `q ∣ ℓ`. -/
theorem jacobiSym_prime_of_dvd {ℓ : ℕ} (hℓ : 0 < ℓ) (q : Nat.Primes) (hd : q.val ∣ ℓ) :
    J((q.val : ℤ) | ℓ) = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
  intro hc
  exact q.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)

/-- `J(q | ℓ)² = 1` for a prime `q ∤ ℓ`. -/
theorem jacobiSym_prime_sq {ℓ : ℕ} (q : Nat.Primes) (hd : ¬q.val ∣ ℓ) :
    J((q.val : ℤ) | ℓ) ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd q.2).mpr hd

/-- **The twist of Euler data by the Jacobi character `J(· | ℓ)`.** -/
def twistAtlas (A : Atlas) (ℓ : ℕ) (hℓ : 0 < ℓ) : Atlas where
  good q := A.good q ∧ ¬q.val ∣ ℓ
  trace q := J((q.val : ℤ) | ℓ) * A.trace q
  often := by
    filter_upwards [A.often, HW.eventually_large ℓ] with q hq hl
    exact ⟨hq, fun hd => absurd (Nat.le_of_dvd hℓ hd) (not_le.mpr hl)⟩
  hasse q := by
    have h := A.hasse q
    have hq : (0 : ℤ) ≤ ((q : ℕ) : ℤ) := by positivity
    rcases jacobiSym.trichotomy ((q : ℕ) : ℤ) ℓ with h0 | h0 | h0 <;> rw [h0] <;> nlinarith
  bad q hq := by
    by_cases hd : q.val ∣ ℓ
    · rw [jacobiSym_prime_of_dvd hℓ q hd, zero_mul, abs_zero]
      exact zero_le_one
    · have h1 := A.bad q (fun hg => hq ⟨hg, hd⟩)
      rw [abs_mul]
      rcases jacobiSym.trichotomy ((q : ℕ) : ℤ) ℓ with h0 | h0 | h0 <;> rw [h0] <;> simp [h1]

variable (A : Atlas) {ℓ : ℕ} (hℓ : 0 < ℓ)

theorem twistAtlas_trace (q : Nat.Primes) :
    (twistAtlas A ℓ hℓ).trace q = J((q.val : ℤ) | ℓ) * A.trace q := rfl

theorem twistAtlas_det (q : Nat.Primes) (hq : ¬q.val ∣ ℓ) :
    (twistAtlas A ℓ hℓ).det q = A.det q := by
  by_cases hg : A.good q
  · have h1 : (twistAtlas A ℓ hℓ).good q := ⟨hg, hq⟩
    simp only [Atlas.det, ite_eq_left h1, ite_eq_left hg]
  · have h1 : ¬(twistAtlas A ℓ hℓ).good q := fun h => hg h.1
    simp only [Atlas.det, ite_eq_right h1, ite_eq_right hg]

theorem twistAtlas_det_of_dvd (q : Nat.Primes) (hq : q.val ∣ ℓ) :
    (twistAtlas A ℓ hℓ).det q = 0 := by
  have h1 : ¬(twistAtlas A ℓ hℓ).good q := fun h => h.2 hq
  simp only [Atlas.det, ite_eq_right h1]

theorem twistAtlas_pp (q : Nat.Primes) :
    ∀ k : ℕ, (twistAtlas A ℓ hℓ).pp q k = J((q.val : ℤ) | ℓ) ^ k * A.pp q k
  | 0 => by simp [Atlas.pp]
  | 1 => by simp [Atlas.pp, twistAtlas]
  | k + 2 => by
    have e1 : (twistAtlas A ℓ hℓ).pp q (k + 2) =
        (twistAtlas A ℓ hℓ).trace q * (twistAtlas A ℓ hℓ).pp q (k + 1) -
          (twistAtlas A ℓ hℓ).det q * (twistAtlas A ℓ hℓ).pp q k := rfl
    have e2 : A.pp q (k + 2) = A.trace q * A.pp q (k + 1) - A.det q * A.pp q k := rfl
    rw [e1, e2, twistAtlas_pp q (k + 1), twistAtlas_pp q k, twistAtlas_trace]
    by_cases hd : q.val ∣ ℓ
    · rw [twistAtlas_det_of_dvd A hℓ q hd, jacobiSym_prime_of_dvd hℓ q hd]
      ring
    · rw [twistAtlas_det A hℓ q hd]
      linear_combination (A.det q * A.pp q k * J((q.val : ℤ) | ℓ) ^ k) * jacobiSym_prime_sq q hd

/-- **The coefficients of the twisted `L`-series** are `J(n | ℓ) a_n`. -/
theorem twistAtlas_coeff (n : ℕ) :
    (twistAtlas A ℓ hℓ).coeff n = J((n : ℤ) | ℓ) * A.coeff n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    let q : Nat.Primes := ⟨p, hp⟩
    have h1 : (twistAtlas A ℓ hℓ).coeff (p ^ k) = (twistAtlas A ℓ hℓ).pp q k :=
      (twistAtlas A ℓ hℓ).coeff_pp q k
    have h2 : A.coeff (p ^ k) = A.pp q k := A.coeff_pp q k
    have h3 : (twistAtlas A ℓ hℓ).pp q k = J((p : ℤ) | ℓ) ^ k * A.pp q k := twistAtlas_pp A hℓ q k
    rw [h1, h2, h3, Nat.cast_pow, jacobiSym.pow_left]
  | zero => simp
  | one => simp
  | coprime a b _ _ hab ha hb =>
    rw [(twistAtlas A ℓ hℓ).coeff_mul hab, A.coeff_mul hab, ha, hb, Nat.cast_mul,
      jacobiSym.mul_left]
    ring

/-- The Euler factor `1 − t z + p z²` does not vanish for `t² ≤ 4p`, `p > 1` and `|z| ≤ 1/p`: its two roots
have absolute value `1/√p`. -/
theorem quad_ne {p t : ℝ} {z : ℂ} (hp : 1 < p) (ht : t ^ 2 ≤ 4 * p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (t : ℂ) * z + (p : ℂ) * z ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  set x := z.re
  set y := z.im
  have hp0 : 0 < p := by linarith
  have hu : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  have hu1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hn : x ^ 2 + y ^ 2 ≤ p⁻¹ ^ 2 := by
    have h1 : ‖z‖ ^ 2 = x * x + y * y := by rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : ‖z‖ ^ 2 ≤ p⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith
  have hpn : p * (x ^ 2 + y ^ 2) < 1 := by
    have : p * (x ^ 2 + y ^ 2) ≤ p * p⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hn hp0.le
    nlinarith
  have hy : y * (2 * p * x - t) = 0 := by linarith
  rcases mul_eq_zero.mp hy with hy0 | hxt
  · rw [hy0] at hre hpn
    have hx2 : p * x ^ 2 < 1 := by nlinarith
    have htx : t * x = 1 + p * x ^ 2 := by linarith
    have hsq : (1 + p * x ^ 2) ^ 2 ≤ 4 * p * x ^ 2 := by
      calc (1 + p * x ^ 2) ^ 2 = (t * x) ^ 2 := by rw [htx]
        _ = t ^ 2 * x ^ 2 := by ring
        _ ≤ 4 * p * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [pow_pos (sub_pos.mpr hx2) 2]
  · have ht' : t = 2 * p * x := by linarith
    rw [ht'] at hre
    nlinarith

/-- `‖q^{−s}‖ ≤ 1/q` for `Re s ≥ 1`. -/
theorem norm_prime_cpow_le (q : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖((q.val : ℂ) ^ (-s))‖ ≤ (q.val : ℝ)⁻¹ := by
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.2.one_lt
  rw [Complex.norm_natCast_cpow_of_pos q.2.pos, Complex.neg_re, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)

/-- **The Euler factors of an atlas do not vanish on `Re s ≥ 1`.** -/
theorem atlas_poly_eval_ne (q : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    (A.poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) ≠ 0 := by
  have hz := norm_prime_cpow_le q hs
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.2.one_lt
  set z := (q.val : ℂ) ^ (-s)
  simp only [Atlas.poly, eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
    Int.coe_castRingHom]
  by_cases hg : A.good q
  · have hd : A.det q = q.val := by simp [Atlas.det, hg]
    rw [hd]
    have h := quad_ne (t := (A.trace q : ℝ)) hp (by exact_mod_cast A.hasse q) hz
    push_cast at h ⊢
    exact h
  · have hd : A.det q = 0 := by simp [Atlas.det, hg]
    rw [hd, Int.cast_zero, zero_mul, add_zero]
    intro h
    have h1 : (A.trace q : ℂ) * z = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one, Complex.norm_intCast] at h2
    have hb : |(A.trace q : ℝ)| ≤ 1 := by exact_mod_cast A.bad q hg
    have hz1 : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
    have : |(A.trace q : ℝ)| * ‖z‖ < 1 := by
      calc |(A.trace q : ℝ)| * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg z)
        _ < 1 := by rw [one_mul]; exact hz1
    linarith

/-- The Euler factors of a polynomial in `q^{−s}` are entire in `s`. -/
theorem differentiable_eval₂_cpow (P : ℤ[X]) (q : Nat.Primes) :
    Differentiable ℂ (fun s : ℂ => P.eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s))) := by
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  simp_rw [eval₂_eq_eval_map]
  have hd := (Polynomial.differentiable (P.map (Int.castRingHom ℂ))).comp
    (differentiable_id.neg.const_cpow (Or.inl hq))
  exact hd

/-! ### The atlas of `E_{−1}` -/

variable {A}

/-- If an atlas matches the Euler factors of `E_{−1}`, every prime `q ≥ 5` is good for it, with the trace of
Frobenius of `E_{−1}`. -/
theorem atlas_neg_one (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q) (q : Nat.Primes)
    (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) :
    A.good q ∧ A.trace q = EC.curveTrace (model (-1)) q := by
  have h := hA q
  rw [lp_curve_neg_one q h2 h3, Atlas.poly] at h
  have ht := congrArg (fun f : ℤ[X] => f.coeff 1) h
  have hd := congrArg (fun f : ℤ[X] => f.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow] at ht hd
  norm_num at ht hd
  refine ⟨?_, ht.symm⟩
  by_contra hg
  have : A.det q = 0 := by simp [Atlas.det, hg]
  rw [this] at hd
  exact q.2.ne_zero (by exact_mod_cast hd)

/-- A level of an atlas matching `E_{−1}` has no prime factor other than `2` and `3`. -/
theorem level_eq (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q) {N : ℕ}
    (hN : A.StrongAt N) : N = 2 ^ N.factorization 2 * 3 ^ N.factorization 3 := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hsupp : N.factorization.support ⊆ {2, 3} := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have hg := (atlas_neg_one hA ⟨p, hpp⟩ hne.1 hne.2).1
    have h0 := (hN.good ⟨p, hpp⟩).mp hg
    exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
  rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _),
    Finset.prod_pair (by norm_num)]

/-- **The twist of the atlas of `E_{−1}` by `J(· | ℓ)` has the Euler factor of `E_ℓ` at every prime
`q ∤ 6ℓ`**, for `ℓ ≡ 3 (mod 4)`. -/
theorem lp_curve_eq_twist (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q)
    (h4 : ℓ % 4 = 3) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) (hq : ¬q.val ∣ ℓ) :
    HW.lp (curve (ℓ : ℚ)) q = (twistAtlas A ℓ hℓ).poly q := by
  obtain ⟨hg, ht⟩ := atlas_neg_one hA q h2 h3
  rw [lp_curve ℓ q h2 h3 hq, Atlas.poly, twistAtlas_trace, twistAtlas_det A hℓ q hq, ← ht,
    legendreSym_neg_eq_jacobiSym h4 q.val h2]
  simp [Atlas.det, hg]

end ZInQ.Bridge.RootNumber
end

section
/-!
# The functional equation of a twist by the Jacobi character

Let `f` be a weight-two cusp form on `Γ₀(N)` with `f | W_N = −w f`, and let `ℓ` be odd, squarefree and prime to
`N`, so that `χ = J(· | ℓ)` is a primitive real character modulo `ℓ`. The twist

  `g(z) = ∑_{u mod ℓ} χ(u) f(z + u/ℓ)`

has the `q`-expansion `G(χ) ∑ χ(n) a_n qⁿ` (`score_twistSum`), where `G(χ) ≠ 0` is the Gauss sum; it is a cusp
form on `Γ₀(Nℓ²)` (`invAt_twistSum`); and `g | W_{Nℓ²} = −w χ(−N) g` (`fricke_twistSum`). The last two are matrix
identities in `GL₂(ℚ)`:

* for `γ = (a b; c d) ∈ Γ₀(Nℓ²)`: `U(u/ℓ) γ = δ U(u d²/ℓ)` with `δ ∈ Γ₀(N)`;
* for a unit `u` modulo `ℓ` and `v = −(uN)⁻¹`: `U(u/ℓ) W_{Nℓ²} = γ₁ · (ℓ I) W_N U(v/ℓ)` with `γ₁ ∈ Γ₀(N)`.

After division by the Gauss sum, the Mellin transform in openai/math (`Cadence`) gives an entire
`L`-function with the Euler factors
of `twistAtlas A ℓ` and a functional equation of sign `w · J(−N | ℓ)` (`exists_twist_completion`).
-/

namespace ZInQ.Bridge.RootNumber

open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups NumberTheorySymbols

noncomputable section

variable {ℓ : ℕ} [NeZero ℓ]

/-- The twist of `f` by the Jacobi character modulo `ℓ`, before normalization by the Gauss sum:
`∑_{u mod ℓ} J(u | ℓ) f(z + u/ℓ)`. -/
def twistSum (ℓ : ℕ) [NeZero ℓ] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ u : ZMod ℓ, jacobiChar ℓ u • (f ∣[(2:ℤ)] Umat ((u.val : ℚ) / ℓ))

/-- The `q`-expansion of the twist: `G(χ) χ(n) a_n`. -/
theorem score_twistSum (hsf : Squarefree ℓ) (hodd : Odd ℓ) {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : Score f a) :
    Score (twistSum ℓ f) (fun n => gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) *
      (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * a n)) := by
  unfold twistSum
  convert Score.sum (fun u : ZMod ℓ => (hf.shift ((u.val : ℚ) / ℓ)).smul (jacobiChar ℓ u))
    Finset.univ using 1
  funext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) * (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * a n) =
      a n * (((J((n : ℤ) | ℓ) : ℤ) : ℂ) * gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ))) by ring,
    ← sum_jacobiChar_mul_exp hsf hodd n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- `J(u⁻¹ | ℓ) = J(u | ℓ)` for a unit `u` modulo `ℓ`. -/
theorem jacobiChar_inv_unit (ℓ : ℕ) [NeZero ℓ] (u : (ZMod ℓ)ˣ) :
    jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = jacobiChar ℓ (u : ZMod ℓ) := by
  have h1 : jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * jacobiChar ℓ (u : ZMod ℓ) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 := jacobiChar_mul_self ℓ u
  linear_combination jacobiChar ℓ (u : ZMod ℓ) * h1 -
    jacobiChar ℓ ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * h2

/-- The twist is a sum over the units modulo `ℓ` only. -/
theorem twistSum_eq_sum_units (f : ℍ → ℂ) :
    twistSum ℓ f = ∑ u : (ZMod ℓ)ˣ,
      jacobiChar ℓ (u : ZMod ℓ) • (f ∣[(2:ℤ)] Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ)) := by
  rw [twistSum]
  symm
  refine Fintype.sum_of_injective (fun u : (ZMod ℓ)ˣ => (u : ZMod ℓ)) Units.val_injective _ _ ?_
    fun _ => rfl
  intro x hx
  have hx' : ¬IsUnit x := fun ⟨u, hu⟩ => hx ⟨u, hu⟩
  rw [MulChar.map_nonunit _ hx', zero_smul]

/-- **The twist is invariant under `Γ₀(Nℓ²)`.** -/
theorem invAt_twistSum {N : ℕ} {f : ℍ → ℂ} (hf : InvAt 2 (Gamma0 N) f) :
    InvAt 2 (Gamma0 (N * ℓ ^ 2)) (twistSum ℓ f) := by
  intro γ hγ
  obtain ⟨t, ht⟩ := gamma0_dvd hγ
  have hγℓ : γ ∈ Gamma0 ℓ := gamma0_le (Dvd.dvd.mul_left (dvd_pow_self ℓ two_ne_zero) N) hγ
  have had : (γ 0 0 : ZMod ℓ) * γ 1 1 = 1 := gamma0_ad hγℓ
  let dU : (ZMod ℓ)ˣ := ⟨(γ 1 1 : ZMod ℓ), (γ 0 0 : ZMod ℓ), by rw [mul_comm]; exact had, had⟩
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hc : ((γ 1 0 : ℤ) : ℚ) = (N : ℚ) * (ℓ : ℚ) ^ 2 * (t : ℚ) := by
    rw [ht]; push_cast; ring
  have key : ∀ u : ZMod ℓ, (f ∣[(2:ℤ)] Umat ((u.val : ℚ) / ℓ)) ∣[(2:ℤ)] qsl γ =
      f ∣[(2:ℤ)] Umat (((u * ((dU : ZMod ℓ) * dU)).val : ℚ) / ℓ) := by
    intro u
    have hcong : (((u.val : ℤ) * γ 1 1 - γ 0 0 * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ) : ℤ) :
        ZMod ℓ) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      show u * (γ 1 1 : ZMod ℓ) - (γ 0 0 : ZMod ℓ) * (u * ((γ 1 1 : ZMod ℓ) * (γ 1 1 : ZMod ℓ))) = 0
      linear_combination (-(u * (γ 1 1 : ZMod ℓ))) * had
    obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
    have he' : (u.val : ℚ) * (γ 1 1 : ℚ) -
        (γ 0 0 : ℚ) * ((u * ((dU : ZMod ℓ) * dU)).val : ℚ) = (ℓ : ℚ) * (e : ℚ) := by
      exact_mod_cast he
    obtain ⟨δ, hδ, hδv⟩ := factor_qsl (γ 0 0 + (u.val : ℤ) * N * ℓ * t)
      (γ 0 1 + e - (u.val : ℤ) * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ) * N * t)
      ((N : ℤ) * ((ℓ : ℤ) ^ 2 * t)) (γ 1 1 - (N : ℤ) * ℓ * t * ((u * ((dU : ZMod ℓ) * dU)).val : ℤ))
      (A := Umat ((u.val : ℚ) / ℓ) * qsl γ) (B := Umat (((u * ((dU : ZMod ℓ) * dU)).val : ℚ) / ℓ))
      (by rw [det_mul_qsl, det_U, det_U])
      (by
        rw [Units.val_mul, val_U, val_U, val_qsl, Matrix.mul_fin_two, Matrix.mul_fin_two]
        push_cast
        apply congr_two
        · rw [hc]; field_simp; ring
        · linear_combination (norm := skip) (1 / (ℓ : ℚ)) * he'
          field_simp
          ring
        · rw [hc]; ring
        · field_simp; ring)
    have hδ0 : δ ∈ Gamma0 N := Gamma0_mem.mpr (by rw [hδv]; simp)
    rw [← SlashAction.slash_mul, hδ, SlashAction.slash_mul, hf.qsl_slash δ hδ0]
  have hχD : ∀ u : ZMod ℓ, jacobiChar ℓ (u * ((dU : ZMod ℓ) * dU)) = jacobiChar ℓ u := by
    intro u
    rw [map_mul, map_mul, jacobiChar_mul_self, mul_one]
  rw [← slash_qsl, twistSum, SlashAction.sum_slash]
  refine Fintype.sum_equiv (Units.mulRight (dU * dU)) _ _ fun u => ?_
  rw [rat_smul_slash (by rw [qsl_det]; exact one_pos), key u]
  simp only [Units.mulRight_apply, Units.val_mul, hχD u]

/-- **The Fricke involution of `Γ₀(Nℓ²)` on the twist**: if `f | W_N = −w f`, then
`g | W_{Nℓ²} = −w χ(−N) g`. -/
theorem fricke_twistSum {N : ℕ} (hN : 0 < N) (hcop : Nat.Coprime N ℓ) {f : ℍ → ℂ}
    (hf : InvAt 2 (Gamma0 N) f) {w : ℂ} (he : fricke N f = -w • f) :
    fricke (N * ℓ ^ 2) (twistSum ℓ f) =
      -(w * jacobiChar ℓ (-(N : ZMod ℓ))) • twistSum ℓ f := by
  have hM : 0 < N * ℓ ^ 2 := Nat.mul_pos hN (pow_pos (NeZero.pos ℓ) 2)
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have he' : f ∣[(2:ℤ)] W N = -w • f := he
  let nN : (ZMod ℓ)ˣ := ZMod.unitOfCoprime N hcop
  have hnN : ((nN : (ZMod ℓ)ˣ) : ZMod ℓ) = N := ZMod.coe_unitOfCoprime N hcop
  let σ : (ZMod ℓ)ˣ → (ZMod ℓ)ˣ := fun u => u⁻¹ * (-nN)⁻¹
  have hσσ : Function.Involutive σ := by
    intro u
    show (u⁻¹ * (-nN)⁻¹)⁻¹ * (-nN)⁻¹ = u
    rw [mul_inv_rev]
    simp only [inv_inv]
    rw [mul_comm (-nN) u, mul_inv_cancel_right]
  have hrel : ∀ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) * (σ u : ZMod ℓ) * (N : ZMod ℓ) + 1 = 0 := by
    intro u
    have h0 : (-nN)⁻¹ * nN = -1 := by
      have h := inv_mul_cancel (-nN)
      rw [mul_neg] at h
      exact neg_eq_iff_eq_neg.mp h
    have h1 : u * σ u * nN = -1 := by
      show u * (u⁻¹ * (-nN)⁻¹) * nN = -1
      rw [mul_inv_cancel_left, h0]
    have h2 : ((u * σ u * nN : (ZMod ℓ)ˣ) : ZMod ℓ) = ((-1 : (ZMod ℓ)ˣ) : ZMod ℓ) := by rw [h1]
    rw [Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, hnN] at h2
    linear_combination h2
  have hχN : jacobiChar ℓ ((-nN : (ZMod ℓ)ˣ) : ZMod ℓ) = jacobiChar ℓ (-(N : ZMod ℓ)) := by
    rw [Units.val_neg, hnN]
  have hχσ : ∀ u : (ZMod ℓ)ˣ, jacobiChar ℓ (σ u : ZMod ℓ) =
      jacobiChar ℓ (-(N : ZMod ℓ)) * jacobiChar ℓ (u : ZMod ℓ) := by
    intro u
    show jacobiChar ℓ ((u⁻¹ * (-nN)⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = _
    rw [Units.val_mul, map_mul, jacobiChar_inv_unit, jacobiChar_inv_unit, hχN, mul_comm]
  have key : ∀ u : (ZMod ℓ)ˣ,
      (f ∣[(2:ℤ)] Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ)) ∣[(2:ℤ)] W (N * ℓ ^ 2) =
        -w • (f ∣[(2:ℤ)] Umat ((((σ u : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℚ) / ℓ)) := by
    intro u
    have hdiv : ((((u : ZMod ℓ).val : ℤ) * ((σ u : ZMod ℓ).val : ℤ) * N + 1 : ℤ) : ZMod ℓ) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hrel u
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiv
    have hk' : (k : ℚ) = (((u : ZMod ℓ).val : ℚ) * ((σ u : ZMod ℓ).val : ℚ) * N + 1) / ℓ := by
      rw [eq_div_iff hℓq]
      have := congrArg (Int.cast : ℤ → ℚ) hk
      push_cast at this
      linarith
    obtain ⟨γ₁, hγ₁, hγ₁v⟩ := factor_qsl k ((u : ZMod ℓ).val) ((N : ℤ) * (σ u : ZMod ℓ).val) ℓ
      (A := Umat ((((u : ZMod ℓ)).val : ℚ) / ℓ) * W (N * ℓ ^ 2))
      (B := Zmat (ℓ : ℚ) * W N * Umat ((((σ u : (ZMod ℓ)ˣ) : ZMod ℓ).val : ℚ) / ℓ))
      (by
        simp only [map_mul, Units.val_mul, det_U, det_W hM, det_W hN, Zmat,
          det_B (mul_self_pos.mpr hℓq)]
        push_cast
        ring)
      (by
        simp only [Units.val_mul]
        rw [val_U, val_W hM, val_Z hℓq, val_W hN, val_U]
        simp only [Matrix.mul_fin_two]
        push_cast
        rw [hk']
        apply congr_two <;> field_simp <;> ring)
    have hγ₁0 : γ₁ ∈ Gamma0 N := Gamma0_mem.mpr (by rw [hγ₁v]; simp)
    have hZ : f ∣[(2:ℤ)] Zmat (ℓ : ℚ) = f := by
      rw [slash_Z hℓq]
      simp
    rw [← SlashAction.slash_mul, hγ₁, SlashAction.slash_mul, hf.qsl_slash γ₁ hγ₁0,
      SlashAction.slash_mul, SlashAction.slash_mul, hZ, he', rat_smul_slash (pos_U _)]
  have hN2 : jacobiChar ℓ (-(N : ZMod ℓ)) * jacobiChar ℓ (-(N : ZMod ℓ)) = 1 := by
    rw [← hχN]
    exact jacobiChar_mul_self ℓ (-nN)
  rw [fricke, ← slash_rat, twistSum_eq_sum_units, SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv (hσσ.toPerm σ) _ _ fun u => ?_
  rw [Function.Involutive.coe_toPerm, rat_smul_slash (pos_W hM), key u, hχσ u]
  simp only [smul_smul]
  congr 1
  linear_combination (w * jacobiChar ℓ (u : ZMod ℓ)) * hN2

/-- **An `L`-function for the twist, with its functional equation and Euler product.** Let `f` be a cusp
form on `Γ₀(N)` with the coefficients of an atlas `A` and `f | W_N = −w f`, and let `ℓ` be positive, odd, squarefree
and prime to `N`. There are entire `L` and `Λ` with `Λ(s) = (Nℓ²)^{s/2} (2π)^{−s} Γ(s) L(s)` on `Re s > 0`,
`Λ(2 − s) = w J(−N | ℓ) Λ(s)`, and `L` the Euler product of `twistAtlas A ℓ` on `Re s > 3/2`. -/
theorem exists_twist_completion {A : Atlas} {N : ℕ} (hN : 0 < N) {f : CuspForm (Gamma0 N) 2}
    (hf : Score f A.tune) {w : ℂ} (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ) (hodd : Odd ℓ) (hcop : Nat.Coprime N ℓ) :
    ∃ L Λ : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((N * ℓ ^ 2 : ℕ) : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * L s) ∧
      (∀ s : ℂ, Λ (2 - s) = (w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ)) * Λ s) ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun q : Nat.Primes =>
        (((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))⁻¹) (L s)) := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hM : 0 < N * ℓ ^ 2 := Nat.mul_pos hN (pow_pos hℓ 2)
  have : NeZero (N * ℓ ^ 2) := ⟨hM.ne'⟩
  set Gs := gaussSum (jacobiChar ℓ) (ZMod.stdAddChar (N := ℓ)) with hGs
  have hG : Gs ≠ 0 := gaussSum_jacobiChar_ne_zero hsf hodd
  have hinv : InvAt 2 (Gamma0 (N * ℓ ^ 2)) (twistSum ℓ f) := invAt_twistSum (invAt f)
  have hglob : Global 2 (twistSum ℓ f) := by
    unfold twistSum
    exact Global.sum fun u _ => ((of_cusp (Gamma0_is_congruence N) f).slash _).smul _
  let F : CuspForm (Gamma0 (N * ℓ ^ 2)) 2 := Gs⁻¹ • hglob.bundle hinv
  have hF : (F : ℍ → ℂ) = Gs⁻¹ • twistSum ℓ f := rfl
  have hscore : Score F (twistAtlas A ℓ hℓ).tune := by
    rw [hF]
    convert (score_twistSum hsf hodd hf).smul Gs⁻¹ using 1
    funext n
    simp only [Atlas.tune, Pi.smul_apply, smul_eq_mul, twistAtlas_coeff, Int.cast_mul]
    rw [inv_mul_cancel_left₀ hG]
  have hχ : jacobiChar ℓ (-(N : ZMod ℓ)) = ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) := by
    rw [← jacobiChar_intCast, Int.cast_neg, Int.cast_natCast]
  have hfr : fricke (N * ℓ ^ 2) F = -(w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ)) • (F : ℍ → ℂ) := by
    rw [hF, fricke, ← slash_rat, rat_smul_slash (pos_W hM), slash_rat, ← fricke,
      fricke_twistSum hN hcop (invAt f) he, hχ, smul_comm Gs⁻¹]
  have hc : w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) ≠ 0 := by
    refine mul_ne_zero hw ?_
    rw [← hχ]
    intro h0
    have h1 := jacobiChar_mul_self ℓ (-(ZMod.unitOfCoprime N hcop))
    rw [Units.val_neg, ZMod.coe_unitOfCoprime, h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨hd, hfe⟩ := Cadence.fe hc hfr
  refine ⟨Cadence.plain F, Cadence.completed F, Cadence.plain_diff hd, hd, fun s hs => ?_, hfe,
    fun s hs => ?_⟩
  · rw [← Cadence.scale_eq]
    exact Cadence.plain_complete hs
  · rw [Cadence.plain_eq hscore hs]
    exact (twistAtlas A ℓ hℓ).euler hs

end

end ZInQ.Bridge.RootNumber
end
end

section
namespace TwoModels
open ZInQ.Bridge.RootNumber ZInQ.Manuscript OAI.NumberTheory

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic ZInQ.Manuscript
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open CongruenceSubgroup
open scoped NumberTheorySymbols UpperHalfPlane

local instance (p : Nat.Primes) : Fact p.val.Prime := HW.pFact p

theorem curve_isElliptic {ℓ : ℚ} (hℓ : ℓ ≠ 0) : (ZInQ.Manuscript.curve ℓ).IsElliptic :=
  ⟨by rw [curve_Δ]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 6 hℓ))⟩

open ZInQ.Manuscript
theorem sameZero {E : WeierstrassCurve ℚ} {L Λ : ℂ → ℂ}
    (h : RankCircuits.HW.IsCompletion E L Λ) {s : ℂ} (hs : 0 < s.re) :
    Λ s = 0 ↔ L s = 0 := by
  obtain ⟨N,hN,e⟩ := h.2.2.1
  rw [e s hs, mul_eq_zero, or_iff_right]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos hs)


/-- A completed `L`-function of an elliptic curve over `ℚ` does not vanish at `s = 2`: there the archimedean factor
is not zero, and `L(E, 2) ≠ 0` by the registered `Conjectures.Bsd.NonvanishingRational`. -/
theorem completion_two_ne_zero (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] {L Λ : ℂ → ℂ}
    (h : HW.IsCompletion E L Λ) : Λ 2 ≠ 0 := by
  obtain ⟨hLF, -, ⟨N, hN, hc⟩, -⟩ := h
  have hL2 : L 2 ≠ 0 :=
    Conjectures.Bsd.NonvanishingRational E.toAffine L hLF 2 (by norm_num)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [hc 2 (by norm_num)]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hL2
  · rw [Complex.cpow_def_of_ne_zero hN']
    exact Complex.exp_ne_zero _
  · rw [Complex.cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)

/-- **The sign of `E_ℓ` is the sign of `E_{−1}` times `J(−N | ℓ)`.** Let `A` be Euler data of `E_{−1}` with a
level `N`, a cusp form `f` on `Γ₀(N)` with the coefficients of `A`, and `f | W_N = −w f`. For positive squarefree
`ℓ ≡ 3 (mod 4) prime to 3`, every completed `L`-function of `E_ℓ` has the sign `w J(−N | ℓ)`. -/
theorem sign_curve_eq (hm : XL.Modularity) {A : Atlas} (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q)
    {N : ℕ} (hN : A.StrongAt N) {f : CuspForm (Gamma0 N) 2} (hf : Score f A.tune) {w : ℂ}
    (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) {ℓ : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ)
    (h4 : ℓ % 4 = 3) (h3nd : ¬ 3 ∣ ℓ) {L Λ : ℂ → ℂ} (hc : HW.IsCompletion (curve (ℓ : ℚ)) L Λ) {w₁ : ℂ}
    (hw₁ : ∀ s : ℂ, Λ (2 - s) = w₁ * Λ s) :
    w₁ = w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) := by
  have hodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime N ℓ := by
    rw [level_eq hA hN]
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) (Nat.Coprime.pow_left _ ?_)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  have hell : (curve (ℓ : ℚ)).IsElliptic := curve_isElliptic (by exact_mod_cast hℓ.ne')
  have hnz := completion_two_ne_zero (curve (ℓ : ℚ)) hc
  obtain ⟨A₁, -, hA₁⟩ := hm (curve (ℓ : ℚ)) hell
  obtain ⟨L₂, Λ₂, hL₂, hΛ₂, hc₂, hw₂, hE₂⟩ :=
    exists_twist_completion hN.pos hf hw he hℓ hsf hodd hcop
  obtain ⟨⟨hL, hE⟩, hΛ, ⟨N₁, hN₁, hc₁⟩, -⟩ := hc
  have hagree : ∀ᶠ q : Nat.Primes in Filter.cofinite,
      (fun s : ℂ => (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s))) =
        fun s : ℂ => ((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) := by
    filter_upwards [HW.eventually_large (6 * ℓ)] with q hq
    have h2 : q.val ≠ 2 := by omega
    have h3 : q.val ≠ 3 := by omega
    have hd : ¬q.val ∣ ℓ := fun hd => by
      have := Nat.le_of_dvd hℓ hd
      omega
    rw [lp_curve_eq_twist hℓ hA h4 q h2 h3 hd]
  refine sign_eq_of_eulerFactors_eq
    (P₁ := fun q s => (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))
    (P₂ := fun q s => ((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))
    hL hL₂ hΛ hΛ₂ hN₁ (Nat.mul_pos hN.pos (pow_pos hℓ 2)) hc₁ hc₂ hw₁ hw₂ hE hE₂
    (fun q => differentiable_eval₂_cpow _ q) (fun q => differentiable_eval₂_cpow _ q)
    (fun q s hs => ?_) (fun q s hs => atlas_poly_eval_ne _ q hs) hagree ⟨2, hnz⟩
  show (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) ≠ 0
  rw [show HW.lp (curve (ℓ : ℚ)) q = A₁.poly q from hA₁ q]
  exact atlas_poly_eval_ne A₁ q hs


def Detect (t : ℚ) : Prop :=
    ∀ L : ℂ → ℂ, HW.IsLFunction (curve t) L → L 1 ≠ 0



theorem sign_at_finite {t : ℚ} (hc : Detect t)
    {L Λ : ℂ → ℂ} (h : HW.IsCompletion (curve t) L Λ)
    {w : ℂ} (hs : ∀ s : ℂ, Λ (2-s) = w * Λ s) : w = 1 := by
  have h1 : Λ 1 ≠ 0 := mt (sameZero h (by norm_num)).mp (hc L h.1)
  have e := hs 1
  rw [show (2:ℂ)-1=1 by norm_num] at e
  exact mul_right_cancel₀ h1 (by rw [one_mul]; exact e.symm)

open Cadence in
theorem base_sign (hc : Detect (-1)) {A : Atlas}
    (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q)
    {N : ℕ} (hN : A.StrongAt N) {f : CuspForm (Gamma0 N) 2} (hs : Score f A.tune)
    {w : ℂ} (hw : w = 1 ∨ w = -1) (he : fricke N f = -w • (f : ℍ → ℂ)) : w = 1 := by
  let : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨hd, hf⟩ := fe (by rcases hw with rfl | rfl <;> simp) he
  refine sign_at_finite hc (L:=plain f) (Λ:=completed f) ?_ hf
  refine ⟨⟨plain_diff hd, ?_⟩, hd, ⟨N, hN.pos, ?_⟩, w, hw, hf⟩
  · intro s hσ
    rw [plain_eq hs hσ]
    unfold HW.localFactor
    unfold HW.lp at hA
    simp_rw [hA]
    exact A.euler hσ
  · intro s hσ
    rw [← scale_eq]
    exact plain_complete hσ

end TwoModels
end

namespace TwoModels
open ZInQ.Bridge.RootNumber ZInQ.Manuscript OAI.NumberTheory
open RankCircuits RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open scoped NumberTheorySymbols UpperHalfPlane

theorem zero23 (base : Detect (-1)) {ℓ : ℕ} (hp : 0 < ℓ)
    (hs : Squarefree ℓ) (hr : ℓ % 24 = 23) :
    ∃ L : ℂ → ℂ, HW.IsLFunction (curve (ℓ : ℚ)) L ∧ L 1 = 0 := by
  have hm := LT.modularity
  obtain ⟨A, ⟨N,hN⟩, hA⟩ := hm (curve (-1)) (curve_isElliptic (by norm_num))
  obtain ⟨f,hf,hfr⟩ := hN.cusp
  obtain ⟨w,hw,he⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with h|h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  obtain rfl := base_sign base hA hN hf hw he
  have hNZ : (N : ℤ) = 2 ^ N.factorization 2 * 3 ^ N.factorization 3 := by
    exact_mod_cast level_eq hA hN
  have twist : ∀ p : ℕ, 0 < p → Squarefree p → p % 4 = 3 → ¬3 ∣ p →
      ∃ L Λ, HW.IsCompletion (curve (p:ℚ)) L Λ ∧
        ∀ s : ℂ, Λ (2-s) = ((J(-(N:ℤ) | p) : ℤ) : ℂ) * Λ s := by
    intro p pos sq h4 h3
    obtain ⟨L,Λ,hc⟩ := hm.completion (curve (p:ℚ)) (curve_isElliptic (by exact_mod_cast pos.ne'))
    obtain ⟨v,-,hv⟩ := hc.2.2.2
    have ev := sign_curve_eq hm hA hN hf one_ne_zero he pos sq h4 h3 hc hv
    rw [one_mul] at ev
    exact ⟨L,Λ,hc,by rwa [ev] at hv⟩
  have h12 : ℓ % 12 = 11 := by omega
  obtain ⟨L,Λ,hc,hsign⟩ := twist ℓ hp hs (by omega) (by omega)
  refine ⟨L,hc.1,(sameZero hc (by norm_num)).mp ?_⟩
  have eq := hsign 1
  rw [show (2:ℂ)-1=1 by norm_num, hNZ, jacobiSym_neg_two_pow_mul_three_pow h12] at eq

  have hj : J(2 | ℓ) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight,
      show ℓ % 8 = 7 by omega]
    norm_num; omega
  rw [hj] at eq
  push_cast at eq
  simp only [one_pow, neg_one_mul] at eq
  linear_combination eq / 2

end TwoModels

namespace TwoModels
open ZInQ.Manuscript WeierstrassCurve OAI.NumberTheory
open Conjectures.Bsd BridgeLowerMega
open Conjectures.Bsd.MegaC14C15.Endpoint.W32.L
def A (t : ℤ) := -351 * t^2
def B (t : ℤ) := 1890 * t^3

def shift (t : ℤ) : VariableChange ℚ :=
  ⟨⟨1/3,3,by norm_num,by norm_num⟩,-2*t/3,0,0⟩

theorem shift_eq (t : ℤ) : shift t • curve (t:ℚ) = weier (A t) (B t) := by
  rw [variableChange_def]
  ext <;> simp [shift,curve,weier,WeierstrassCurve.map,A,B] <;> ring

theorem short_ok {t : ℤ} (ht : t ≠ 0) : 4*(A t)^3 + 27*(B t)^2 ≠ 0 := by
  rw [show 4*(A t)^3 + 27*(B t)^2 = -76527504*t^6 by unfold A B; ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 ht)


open Conjectures.Bsd.SeedEcTower
open OAI.NumberTheory.RankCircuits
def Positive (t : ℤ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ HasOrder (A t) (B t) k

theorem pos_of_zero {t : ℤ} (ht : t ≠ 0) {L : ℂ → ℂ}
    (hL : HW.IsLFunction (curve t) L) (hz : L 1 = 0) : Positive t := by
  have he := curve_isElliptic (ℓ := (t:ℚ)) (by exact_mod_cast ht)
  obtain ⟨k,hk⟩ := OrderFiniteRational L hL.1
    ⟨3, NonvanishingRational (curve t).toAffine L hL 3 (by norm_num)⟩
  have hpos : 0 < k := by
    by_contra! h
    have hzero : analyticOrderAt L 1 = 0 := by rw [hk,Nat.eq_zero_of_le_zero h,Nat.cast_zero]
    exact ((hL.1.analyticAt 1).analyticOrderAt_eq_zero.mp hzero) hz
  exact ⟨k,hpos,curve t,he,shift t,shift_eq t,L,hL,hk⟩

/-- If the base central value vanishes, take the base model. Otherwise its
functional equation has sign +1 and the 23 twist has sign -1. -/
theorem either_order : Positive (-1) ∨ Positive 23 := by
  by_cases h : Detect (-1)
  · obtain ⟨L,hL,hz⟩ := zero23 h (ℓ := 23) (by decide)
      (Nat.Prime.prime (by norm_num)).squarefree (by decide)
    right
    apply pos_of_zero (by decide) _ hz
    simpa using hL
  · unfold Detect at h
    push Not at h
    obtain ⟨L,hL,hz⟩ := h
    left
    apply pos_of_zero (by decide) _ hz
    simpa using hL

theorem positive_tower :
    ∃ (T : Tower) (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge) (k : ℕ),
      0 < k ∧ HasOrder T.E.a T.E.b k := by
  obtain ⟨t,ht,k,hk,ord⟩ : ∃ t : ℤ, t ≠ 0 ∧ Positive t := by
    rcases either_order with h|h
    · exact ⟨-1, by decide, h⟩
    · exact ⟨23, by decide, h⟩
  obtain ⟨T,eq,laws,levels,⟨bridge⟩⟩ :=
    ClosureP03TowerExistence.exists_tower ⟨A t,B t,short_ok ht⟩
  exact ⟨T,laws,levels,bridge,k,hk,by rw [eq]; exact ord⟩

end TwoModels

/- Post.Twin checks disjointness between different frames. It does not
   require disjointness of the marker and the auxiliary axes within a frame.
   Propagation therefore applies to the same invalid post in two roles.
   The two conclusions force incompatible ranks at the same width. -/

/-!
SPDX-License-Identifier: Apache-2.0

The quantified propagation rule in W32 reaches a post whose own marker
is its fourth auxiliary coordinate. For that post all the horizontal
packets are constant, so its dual origin vanishes. Propagation can use
the same post as `low` or as `final` at the same scale and centre.
The first use forces rank zero in every large width and the second use
supplies a nonzero dual cut at one such width.
-/

noncomputable section
namespace PlaceObstruction

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR (len)
open Conjectures.Bsd.SeedC03.Sheet (Cut)
open Conjectures.Bsd.SeedEcTower (Tower HMat)
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Mix
open Conjectures.Bsd.MegaC14C15.Endpoint.W32
open Conjectures.Bsd.MegaC14C15.Sheet (Back BackAPI MirrorExists)
open ClosureP02DomChargeSpecAux
open scoped Classical

variable {T : Tower} {W : Coh} {a : ℕ}
variable {gs : GaugeSpec T.E} {M : Mix T W a}

namespace Internal

/- Mirror construction adapted from the BSD modules WavebC14BackRules and
   Stage3AxisTicketsL3 (Apache-2.0), using only the W32 foundation imports. -/
private theorem dual : BackAPI := by
  have hm : MirrorExists := by
    constructor
    intro C
    obtain ⟨D, ob, arr, perp, orth, h⟩ := WavebC14BackRulesAux.mirrorBase C
    exact ⟨⟨D, ob, arr, perp, orth⟩,
      { arr_on := h.arr_on
        ob_zero := h.ob_zero
        ob_plus := h.ob_plus
        arr_id := h.arr_id
        arr_comp := h.arr_comp
        arr_add := h.arr_add
        arr_fst := h.arr_fst
        arr_snd := h.arr_snd
        perp_le := h.perp_le
        orth_le := h.orth_le
        perp_orth := h.perp_orth
        orth_perp := h.orth_perp
        perp_anti := h.perp_anti
        orth_anti := h.orth_anti
        perp_comap := h.perp_comap }⟩
  exact @Conjectures.Bsd.ClosureMegaBackApi hm
theorem packet_empty {b : Frame a} (hb : ¬b.Valid) (Q : HMat ℕ)
    (j : ℕ) (z : Ec.dyadic T.E) (u : ℝ) :
    M.hpacket gs b Q j z u = sInf {(W.η.ob (M.obj b Q)).full} := by
  unfold hpacket packet
  let empty : IsEmpty {s : ℚ // 0 ≤ s ∧ (s : ℝ) ≤ u ∧
      b.Fits Q (s • (SeedEcTower.QMat.unitRow j).sq)} :=
    ⟨fun s => hb s.property.2.2.ok.valid⟩
  simp [Set.range_eq_empty]

theorem dual_eq_bot {A : W.C.Ob} {U : (Back W.G).Cut}
    (rank : W.r A = 0) (h : MegaC14C15.Coh.BHost W A U) : U = ⊥ := by
  have e : (W.η.ob A).full = ⊥ := Cut.len_eq_zero.mp rank
  have L := (dual.laws W.G).toLaws
  have z : (MegaC14C15.Coh.H W A).full = ⊥ := by
    exact (L.perp_bot (W.η.ob A)).symm.trans
      ((congrArg (MegaC14C15.Sheet.obPerp (W.η.ob A)) e.symm).trans (L.perp_full (W.η.ob A)))
  exact le_bot_iff.mp (h.le.trans_eq z)

/-- A conflicting post beyond all axes reserved for the five W32 rows. -/
def far (i : Fin a) : Post a := ⟨a * 11 + i.val + 1, i, 11⟩

theorem far_invalid (i : Fin a) : ¬ (far i).fr.Valid := by
  intro h
  apply Finset.disjoint_left.mp h.disj (show (far i).z ∈ (far i).fr.mark from
    Finset.mem_singleton_self _)
  apply Finset.mem_biUnion.mpr
  refine ⟨(i, 11), Finset.mem_singleton_self _, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩⟩
  simp [mu, far, Post.z, xi, Nat.mul_add]

theorem far_twin (i : Fin a) (n : Fin 5) : (post n i).Twin (far i) := by
  refine ⟨⟨Finset.disjoint_left.mpr ?_⟩, rfl⟩
  intro x hx hy
  have bn := Nat.mul_le_mul_left a (show n.val ≤ 4 by omega)
  have bound : x ≤ 8 * (a * 10) := by
    simp only [post, Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with hx | ⟨l, hl, j, _, hj⟩
    · unfold xi at hx
      omega
    · subst l
      simp only [mu, Nat.mul_add] at hj
      omega
  simp only [far, Post.fr, Frame.axes, Frame.unary, Frame.aux, muSupp, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hy
  rcases hy with hy | ⟨l, hl, j, _, hj⟩
  · unfold xi at hy
    omega
  · subst l
    simp only [mu] at hj
    omega

theorem twin_symm {p q : Post a} (t : p.Twin q) : q.Twin p :=
  ⟨⟨t.apart.disj.symm⟩, t.axis.symm⟩

theorem far_five (i : Fin a) : List.Pairwise Post.Twin
    [post 1 i, far i, post 2 i, post 3 i, post 4 i] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨⟨far_twin i _, twin (by decide) i, twin (by decide) i, twin (by decide) i⟩,
    ⟨twin_symm (far_twin i _), twin_symm (far_twin i _),
      twin_symm (far_twin i _)⟩,
    ⟨twin (by decide) i, twin (by decide) i⟩, twin (by decide) i, fun _ e => e.elim, .nil⟩

theorem far_low (i : Fin a) : List.Pairwise Post.Twin
    [post 1 i, post 2 i, post 3 i, far i, post 4 i] := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨⟨twin (by decide) i, twin (by decide) i, far_twin i _, twin (by decide) i⟩,
    ⟨twin (by decide) i, far_twin i _, twin (by decide) i⟩,
    ⟨far_twin i _, twin (by decide) i⟩, twin_symm (far_twin i _), fun _ e => e.elim, .nil⟩

theorem sat_full {A : W.C.Ob} (h : W.Bundle A) :
    W.sat A (W.η.ob A).full = A.full := by
  have reg : W.Reg A (W.η.ob A).full :=
    ⟨⟨h, le_rfl⟩, A.full, le_rfl, W.over.pp.full A (W.over.total.all _)⟩
  let S := W.sat A (W.η.ob A).full
  obtain ⟨hs, he⟩ : W.Saturated A S ∧ W.η.cut S = (W.η.ob A).full := sat_spec reg
  have rank := phi_quot (fun V => len (W.η.cut V)) (rho_map W.η) A S hs.le
  rw [he, show W.η.cut A.full = (W.η.ob A).full from W.over.pp.full A (W.over.total.all A)] at rank
  have z : W.η.cut (A.quot S).full = ⊥ := Cut.len_eq_zero.mp (by linarith)
  have dead : (A.quot S).full = ⊥ := (W.bundle_iff _).mp hs.bundle le_rfl z
  refine le_antisymm hs.le ?_
  have ker : (A.proj S).ker = S := (SeedC03.Sheet.Coker.proj_ker A _ _).trans
    (inf_eq_left.mpr hs.le)
  change A.full ≤ S
  rw [← ker]
  intro x hx
  have src : (A.proj S).src = A := SeedC03.Sheet.Coker.proj_src A _ _
  refine mem_ker.mpr ⟨by rwa [src], mem_bot.mp ?_⟩
  rw [← dead]
  exact W.C.tgt_rule (A.proj S).good x

variable {v : W.Place} {t : ℝ} {A : W.C.Ob}

theorem spec_full (h : W.Bundle A) (ht : 0 ≤ t) :
    v.spec t A (W.η.ob A).full = (v.red t A).full := by
  have reg : W.Reg A (W.η.ob A).full :=
    ⟨⟨h, le_rfl⟩, A.full, le_rfl, W.over.pp.full A (W.over.total.all _)⟩
  rw [v.spec_reg ht reg, sat_full h, SeedC03.Coh.Place.red, SeedC03.Sheet.Rectangle.full_mul]
  rfl

theorem bar_bot (h : W.Bundle A) (ht : 0 ≤ t) :
    MegaC14C15.Coh.Place.bar v t A ⊥ = ⊥ := by
  have e : MegaC14C15.Sheet.obOrth (W.η.ob A) ⊥ = (W.η.ob A).full :=
    (dual.laws W.G).toLaws.orth_bot _
  rw [MegaC14C15.Coh.Place.bar, e, spec_full h ht]
  exact (dual.laws W.C).toLaws.perp_full _

theorem bar_charge (ext : v.Extended) (wt : v.weight = 1) (ht : 0 ≤ t)
    {U : (Back W.G).Cut} (reg : MegaC14C15.Coh.Regular W A U) :
    MegaC14C15.Coh.bmass W (MegaC14C15.Coh.Place.bar v t A U) = t * len U := by
  let K := MegaC14C15.Sheet.obOrth (W.η.ob A) U
  have e : MegaC14C15.Sheet.obPerp (W.η.ob A) K = U :=
    ((dual.laws W.G).perp_orth _ _).trans (inf_eq_left.mpr reg.le)
  have d : len (MegaC14C15.Sheet.obPerp (W.η.ob A) K) =
      len (W.η.ob A).full - len K :=
    (dual.laws W.G).len_perp reg.reg.le
  rw [e] at d
  have b : MegaC14C15.Coh.bmass W (MegaC14C15.Coh.Place.bar v t A U) =
      W.charge (v.red t A).full - W.charge (v.spec t A K) :=
    (dual.laws W.C).charge_perp W.charge
      (ext.spec_le ht reg.reg.toHost)
  rw [b, ← spec_full reg.bundle ht, ext.charge_spec ht ⟨reg.bundle, le_rfl⟩,
      ext.charge_spec ht reg.reg.toHost, wt, one_mul, d, mul_sub]

theorem origin_zero [W.Here] {p : Post a} (hp : ¬p.fr.Valid) (c w : ℚ) (u : ℝ) :
    M.origin gs c p w u = ⊥ := by
  change MegaC14C15.Sheet.obPerp (W.η.ob (M.host c p w))
    (M.hpacket gs p.fr (w • p.ray c) p.z ⟨0, _⟩ u) = ⊥
  rw [packet_empty hp, csInf_singleton]
  exact (dual.laws W.G).toLaws.perp_full _

theorem rank_admissible [W.Here] (ext : v.Extended) (wt : v.weight = 1)
    {p : Post a} (hp : ¬p.fr.Valid) {R : ℝ} (hr : 0 < R)
    {c w : ℚ} {U : (Back W.G).Cut} (h : M.Admissible gs v R c p w U) :
    W.r (M.host c p w) = 0 := by
  let t : ℝ := 1 / 10^13 * R * (w : ℝ)
  have hw := h.pos
  have ht : 0 < t := by unfold t; positivity
  have gap := h.gap
  unfold breach at gap
  rw [origin_zero hp, bar_bot h.bundle ht.le, sup_bot_eq, inf_bot_eq,
    bar_charge ext wt ht.le h.toRegular, (MegaC14C15.Coh.bmass W).zero, sub_zero] at gap
  have hu : len U ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ht
    change t * len U ≤ 1 / 10^27 * (t * len U) at gap
    linarith
  have r := h.rank.trans hu
  have hrank : 0 ≤ W.r (M.host c p w) := by
    change 0 ≤ len (W.η.ob (M.host c p w)).full
    exact Cut.len_nonneg _
  exact le_antisymm (nonpos_of_mul_nonpos_right r (by norm_num)) hrank

end Internal
open Internal

/-- Already returns and propagation contradict each other at a normal place. -/
theorem noPropagation [W.Here] (i : Fin a) {v : W.Place}
    (wt : v.weight = 1) (ext : v.Extended) (propagation : M.Propagates gs)
    (returns : ∀ C : ℝ, ∃ R > C, ∃ c : ℚ, M.Returns gs v R c (post 1 i)) :
    False := by
  obtain ⟨R₀, prop⟩ := propagation
  obtain ⟨R, hR, c, ret⟩ := returns (max R₀ 0)
  have hr : R₀ ≤ R := (le_max_left _ _).trans hR.le
  have hp : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
  obtain ⟨f⟩ := prop R hr wt ext (far_five i) ret
  obtain ⟨l⟩ := prop R hr wt ext (far_low i) ret
  let N := max f.n₀ l.n₀
  have cheap := f.final_cheap (N := N) (le_max_left _ _)
  have adm := l.lo_adm ((show l.n₀ ≤ N from le_max_right _ _).trans cheap.lower)
  have rank := rank_admissible ext wt (far_invalid i) hp adm
  exact cheap.ne_bot (dual_eq_bot rank cheap.toBHost)

/-- No positive-dimensional W32 realization satisfies the declared AtPlace. -/
theorem noPlace [W.Here] (ha : 0 < a) (v : W.Place) : ¬ AtPlace gs M v := by
  intro h
  let i : Fin a := ⟨0, ha⟩
  apply noPropagation (M := M) (gs := gs) i h.weight h.extended h.propagation
  intro C
  obtain ⟨R, hr, c, ret⟩ := h.returns C
  exact ⟨R, hr, c i, (ret i).2⟩

end PlaceObstruction

theorem Conjectures.Cuts.Refute0448739bb4eae63b52ee0d93 : ¬ (Conjectures.Bsd.MegaC14C15.Endpoint.W32.L.OrderSource) := by
  intro src
  obtain ⟨T,laws,levels,bridge,k,hk,ord⟩ := TwoModels.positive_tower
  obtain ⟨W,here,gs,M,v,_,_,_,_,_,_,place⟩ := src T k hk ord
  exact PlaceObstruction.noPlace (M := M) (gs := gs) hk v place
