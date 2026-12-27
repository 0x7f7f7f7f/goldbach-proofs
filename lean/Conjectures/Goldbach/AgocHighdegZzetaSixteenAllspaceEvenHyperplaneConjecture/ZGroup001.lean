import Mathlib

-- SPDX-License-Identifier: Apache-2.0

section
-- Simplex
/- A finite flag in any subset of a four-coordinate simplex.
   Each step records one available height in its own coordinate. -/
open Finset
namespace Sixteen.Front
abbrev Cell := Fin 4 → ℕ
abbrev Code := Σ _ : ℕ, Σ _ : ℕ, ℕ

def simplex (n : ℕ) : Finset Code :=
  (range (n+1)).sigma fun i => (range (n-i+1)).sigma fun j => range (n-i-j+1)

lemma mem_simplex (n : ℕ) (c : Code) :
    c ∈ simplex n ↔ c.1 + c.2.1 + c.2.2 ≤ n := by
  simp only [simplex,mem_sigma,mem_range]
  omega

lemma card_simplex (n : ℕ) : (simplex n).card = (n+3).choose 3 := by
  have row (r : ℕ) : ∑ i ∈ range (r+1), (r-i+1) = (r+2).choose 2 := by
    rw [← sum_range_reflect]
    have he : ∀ i ∈ range (r+1), r-(r+1-1-i)+1 = (i+1).choose 1 := by
      intro i hi
      rw [Nat.choose_one_right]
      have := mem_range.mp hi
      omega
    exact (sum_congr rfl he).trans (Nat.sum_range_add_choose r 1)
  simp only [simplex,card_sigma,card_range,row]
  rw [← sum_range_reflect]
  have he : ∀ i ∈ range (n+1), (n-(n+1-1-i)+2).choose 2 = (i+2).choose 2 := by
    intro i hi
    have := mem_range.mp hi
    congr 1
    omega
  exact (sum_congr rfl he).trans (Nat.sum_range_add_choose n 2)

def pt (n : ℕ) (c : Code) : Cell :=
  ![c.1, c.2.1, c.2.2, n - c.1 - c.2.1 - c.2.2]

lemma pt_injective (n : ℕ) : Function.Injective (pt n) := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  have hi : i = a := congrFun h 0
  have hj : j = b := congrFun h 1
  have hk : k = c := congrFun h 2
  subst_vars
  rfl

def cells (n : ℕ) : Finset Cell := (simplex n).image (pt n)

lemma card_cells (n : ℕ) : (cells n).card = (n+3).choose 3 := by
  rw [cells, card_image_of_injective _ (pt_injective n), card_simplex]

lemma mem_cells (n : ℕ) (x : Cell) : x ∈ cells n ↔ x 0 + x 1 + x 2 + x 3 = n := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    have hc' := (mem_simplex _ _).mp hc
    change c.1 + c.2.1 + c.2.2 + (n-c.1-c.2.1-c.2.2) = n
    omega
  · intro h
    refine mem_image.mpr ⟨⟨x 0,x 1,x 2⟩, (mem_simplex _ _).mpr ?_,?_⟩
    · dsimp
      omega
    · ext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change n - x 0 - x 1 - x 2 = x 3
        omega

def levels (A : Finset Cell) (x : Cell) (i : Fin 4) : Finset ℕ :=
  (A.filter fun y => (∀ j < i, y j = x j) ∧ y i < x i).image (fun y => y i)

lemma mem_levels {A : Finset Cell} {x : Cell} {i : Fin 4} {r : ℕ} :
    r ∈ levels A x i ↔ ∃ y ∈ A, (∀ j < i, y j = x j) ∧ y i < x i ∧ y i = r := by
  simp [levels, and_assoc]

lemma levels_strict {A : Finset Cell} {x y : Cell} {i : Fin 4}
    (hx : x ∈ A) (h : ∀ j < i, x j = y j) (hlt : x i < y i) :
    (levels A x i).card < (levels A y i).card := by
  apply card_lt_card
  refine ⟨?_,fun hsub => ?_⟩
  · intro r hr
    obtain ⟨z,hz,hs,hle,he⟩ := mem_levels.mp hr
    exact mem_levels.mpr ⟨z,hz,fun j hj => (hs j hj).trans (h j hj),hle.trans hlt,he⟩
  · obtain ⟨z,_,_,hl,he⟩ := mem_levels.mp (hsub (mem_levels.mpr ⟨x,hx,h,hlt,rfl⟩))
    exact hl.ne he

def code (A : Finset Cell) (x : Cell) : Code :=
  ⟨(levels A x 0).card,(levels A x 1).card,(levels A x 2).card⟩

lemma code_inj {A : Finset Cell} {n : ℕ} (hA : A ⊆ cells n) :
    Set.InjOn (code A) (A : Set Cell) := by
  intro x hx y hy h
  have aux (i : Fin 4) (h₀ : ∀ j < i, x j = y j)
      (h₁ : (levels A x i).card = (levels A y i).card) : x i = y i := by
    rcases lt_trichotomy (x i) (y i) with hl|he|hg
    · exact False.elim ((levels_strict hx h₀ hl).ne h₁)
    · exact he
    · exact False.elim ((levels_strict hy (fun j hj => (h₀ j hj).symm) hg).ne h₁.symm)
  have h₀ := aux 0 (fun j hj => False.elim (by omega)) (congrArg (fun c : Code => c.1) h)
  have h₁ := aux 1 (fun j hj => by have : j = 0 := by omega
                                   exact this.symm ▸ h₀) (congrArg (fun c : Code => c.2.1) h)
  have h₂ := aux 2 (fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · exact h₀
    · exact h₁) (congrArg (fun c : Code => c.2.2) h)
  have h₃ : x 3 = y 3 := by
    have := (mem_cells n x).mp (hA hx)
    have := (mem_cells n y).mp (hA hy)
    omega
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

def height (A : Finset Cell) (x : Cell) : ℕ :=
  (levels A x 0).card + (levels A x 1).card + (levels A x 2).card

theorem simplex_bound {A : Finset Cell} {n r : ℕ} (hA : A ⊆ cells n)
    (h : ∀ x ∈ A, height A x ≤ r) : A.card ≤ (r+3).choose 3 := by
  rw [← card_simplex]
  exact card_le_card_of_injOn (code A) (fun x hx => (mem_simplex _ _).mpr (h x hx))
    (code_inj hA)

end Sixteen.Front

end

section
-- FrontMass
/- Weighted version of the finite simplex calculation. A single active
   real direction provides half as many digits as two active directions. -/
open Finset
namespace Sixteen.Front
noncomputable section

lemma pay_step {x y b : ℝ} (d : ℕ) (hy : 0 ≤ y) (hxy : y ≤ x) (hb : b ≤ y) (hb₀ : 0 ≤ b) :
    ((d:ℝ)+1) * ((x-y)*b^d) ≤ x^(d+1)-y^(d+1) := by
  rw [← geom_sum₂_mul]
  have h : ((d:ℝ)+1)*b^d ≤ ∑ i ∈ range (d+1), x^i * y^(d+1-1-i) := by
    have hw : ((d:ℝ)+1)*b^d = ∑ _i ∈ range (d+1), b^d := by simp
    rw [hw]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    conv_lhs => rw [show d = i+(d+1-1-i) by omega,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hb₀ (hb.trans hxy) _) (pow_le_pow_left₀ hb₀ hb _)
      (by positivity) (by have := hy.trans hxy; positivity)
  rw [mul_left_comm,mul_comm (x-y)]
  exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy)

def prior (s : ℕ → ℝ) (i : ℕ) : ℝ := ∑ r ∈ range i, s r

lemma prior_mono (s : ℕ → ℝ) {N : ℕ} (h : ∀ j < N, 0 ≤ s j) {i : ℕ} (hi : i ≤ N) :
    prior s i ≤ prior s N :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j hj _ => h j (mem_range.mp hj))

lemma sweep (d n : ℕ) (s p : ℕ → ℝ) {H B : ℝ}
    (hs : ∀ i < n, 0 ≤ s i ∧ s i ≤ B) (hB : 0 ≤ B)
    (hH : prior s n ≤ H)
    (hp : ∀ i < n, p i ≤ s i * (H - prior s i)^d) :
    ((d:ℝ)+1) * (∑ i ∈ range n, p i) ≤ (H+B)^(d+1) := by
  let f (i : ℕ) := H+B-prior s i
  have h : ((d:ℝ)+1) * (∑ i ∈ range n, p i) ≤
      ∑ i ∈ range n, ((f i)^(d+1)-(f (i+1))^(d+1)) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hlt := mem_range.mp hi
    have hs₀ := hs i hlt
    have he : f (i+1) = f i - s i := by simp only [f,prior,sum_range_succ]; ring
    have hw : 0 ≤ H - prior s i :=
      sub_nonneg.mpr ((prior_mono s (fun j hj => (hs j hj).1) hlt.le).trans hH)
    have hw' : H - prior s i ≤ f (i+1) := by
      rw [he]; dsimp [f]; linarith
    have hf : f (i+1) ≤ f i := by rw [he]; linarith
    refine (mul_le_mul_of_nonneg_left (hp i hlt) (by positivity : 0 ≤ (d:ℝ)+1)).trans ?_
    have h' := pay_step d (hw.trans hw') hf hw' hw
    rwa [show f i-f (i+1)=s i by linarith] at h'
  rw [sum_range_sub' (f := fun i => (f i)^(d+1))] at h
  have he : f 0 = H+B := by simp [f,prior]
  have he' : 0 ≤ f n := by dsimp [f]; linarith
  rw [he] at h
  exact h.trans (sub_le_self _ (by positivity))

/-- In dimension at most three a lone direction among eight costs at most
    half of the available slice, even with twice the remaining height. -/
lemma one_line (d : ℕ) (hd : d ≤ 2) {R p : ℝ} (hR : 0 ≤ R)
    (h : 8*p ≤ (2*R)^d) : p ≤ 1/2*R^d := by
  have he := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hd
  rw [mul_pow] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right he (pow_nonneg hR d)]

theorem mixed (d n : ℕ) (hd : d ≤ 2) (s p : ℕ → ℝ) {H B : ℝ} (hB : 0 ≤ B)
    (hH : prior s n ≤ H)
    (h : ∀ i < n, (s i = 0 ∧ p i ≤ 0) ∨
      (s i = B/2 ∧ 8 * p i ≤ (2*(H - prior s i))^d) ∨
      (s i = B ∧ p i ≤ (H - prior s i)^d)) :
    ((d:ℝ)+1)*B * (∑ i ∈ range n, p i) ≤ (H+B)^(d+1) := by
  have hs (i : ℕ) (hi : i < n) : 0 ≤ s i ∧ s i ≤ B := by
    rcases h i hi with h|h|h <;> constructor <;> linarith
  rw [mul_assoc, mul_sum]
  refine sweep d n s (fun i => B*p i) hs hB hH ?_
  intro i hi
  have hR : 0 ≤ H - prior s i :=
    sub_nonneg.mpr ((prior_mono s (fun j hj => (hs j hj).1) hi.le).trans hH)
  rcases h i hi with ⟨e,hm⟩|⟨e,hm⟩|⟨e,hm⟩
  · rw [e,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hB hm
  · rw [e]
    linarith only [mul_le_mul_of_nonneg_left (one_line d hd hR hm) hB]
  · rw [e]
    exact mul_le_mul_of_nonneg_left hm hB
end
end Sixteen.Front

end

section
-- Base
/- Adapted for conductor 16 from @zhengjieji, Seven, Part001 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0 -/
open NumberField Polynomial IsCyclotomicExtension

/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

abbrev K := CyclotomicField 16 ℚ
abbrev O := 𝓞 K

local instance : IsCyclotomicExtension {16} ℚ K :=
  CyclotomicField.isCyclotomicExtension 16 ℚ

def sixteenth : ℤ[X] := X^8 + 1

theorem sixteenth_eq : sixteenth = cyclotomic 16 ℤ := by
  rw [show 16 = 2 ^ (3+1) by rfl, cyclotomic_prime_pow_eq_geom_sum (n:=3) Nat.prime_two]
  simp [sixteenth, Finset.sum_range_succ, add_comm]

def root16 : O := (zeta_spec 16 ℚ K).toInteger

lemma primitive : IsPrimitiveRoot root16 16 :=
  (zeta_spec 16 ℚ K).toInteger_isPrimitiveRoot

set_option maxHeartbeats 800000 in
lemma root_minpoly : minpoly ℤ root16 = sixteenth := by
  rw [sixteenth_eq, ← RingOfIntegers.minpoly_coe root16]
  change minpoly ℤ (zeta 16 ℚ K) = cyclotomic 16 ℤ
  exact (cyclotomic_eq_minpoly (zeta_spec 16 ℚ K) (by decide)).symm

lemma root_equation :
    root16^8 + 1 = 0 := by
  have h := minpoly.aeval ℤ root16
  rw [root_minpoly] at h
  simpa only [sixteenth, map_add, map_sub, map_pow, aeval_X, map_one] using h

def periodBasis : PowerBasis ℤ O := (zeta_spec 16 ℚ K).integralPowerBasis

lemma periodBasis_gen : periodBasis.gen = root16 :=
  (zeta_spec 16 ℚ K).integralPowerBasis_gen

def quotientEquiv : (ℤ[X] ⧸ Ideal.span ({sixteenth} : Set ℤ[X])) ≃+* O := by
  have h : minpoly ℤ periodBasis.gen = sixteenth := by
    rw [periodBasis_gen, root_minpoly]
  exact (AdjoinRoot.equiv' sixteenth periodBasis
    (by rw [h, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [← h]; exact minpoly.aeval ℤ periodBasis.gen)).toRingEquiv

private lemma cube_ann : Polynomial.aeval (root16 ^ 3) (minpoly ℤ periodBasis.gen) = 0 := by
  rw [periodBasis_gen, root_minpoly]
  simp only [sixteenth, map_add, map_pow, Polynomial.aeval_X, map_one]
  linear_combination (root16^16 - root16^8 + 1) * root_equation

def periodRotate : O →+* O :=
  (periodBasis.lift (root16 ^ 3) cube_ann).toRingHom

lemma periodRotate_root : periodRotate root16 = root16 ^ 3 := by
  have h := periodBasis.lift_gen (root16 ^ 3) cube_ann
  rw [periodBasis_gen] at h
  exact h

end
end Sixteen

end

section
-- Principal
/-
Adapted from @zhengjieji, AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
(108bb05fa, Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0).
For conductor 16, the primes over 2 or 17 can be below the
Minkowski bound. We give generators using the factorization modulo 17.
-/

open NumberField Ideal IsCyclotomicExtension.Rat

/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen

theorem sixteen_absNorm_cases {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {16} ℚ K] (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ 0) :
    P.LiesOver (span {(2 : ℤ)}) ∨
      P.LiesOver (span {(17 : ℤ)}) ∨ 33 ≤ P.absNorm := by
  let : P.IsPrime := hp
  let : P.IsMaximal := hp.isMaximal hne
  obtain ⟨q, n, hn, hm, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hgt : 1 < P.absNorm := hnorm.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  let : Fact q.Prime := ⟨hq⟩
  let hlie : P.LiesOver (span {(q : ℤ)}) := by
    have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
    refine ⟨hmax.eq_of_le (inferInstance : (under ℤ P).IsPrime).ne_top ?_⟩
    rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm
  by_cases hd : q ∣ 16
  · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 4 from hd))
    subst q
    exact Or.inl (by simpa using hlie)
  right
  have hcast : (P.absNorm : ZMod 16) = 1 := by
    rw [← Ideal.pow_inertiaDeg q P, inertiaDeg_eq_of_not_dvd q K P hd,
      Nat.cast_pow, pow_orderOf_eq_one]
  have hmod : P.absNorm % 16 = 1 := by
    let : Fact (1 < (16 : ℕ)) := ⟨by decide⟩
    rw [← ZMod.val_natCast, hcast, ZMod.val_one]
  by_cases h : P.absNorm = 17
  · have he : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp
      (h ▸ (hnorm.symm ▸ (dvd_pow_self q hn.ne') : q ∣ P.absNorm))
    subst q
    exact Or.inl (by simpa using hlie)
  omega

theorem sixteen_discr (K : Type) [Field K] [NumberField K] [hK : IsCyclotomicExtension {16} ℚ K] :
    NumberField.discr K = 16777216 := by
  have : IsCyclotomicExtension {2^4} ℚ K := hK
  rw [discr_prime_pow 2 4 K]
  norm_num [show Nat.totient (2^4) = 8 by decide, show Nat.totient 16 = 8 by decide]

private theorem generator_of_seventeen (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (r : ℤ) (g : O) (hg : g ∈ P) (h₅ : g ∣ 17) (hr : g ∣ root16 - r) :
    P.IsPrincipal := by
  refine ⟨g, le_antisymm ?_ ((span_singleton_le_iff_mem P).mpr hg)⟩
  intro x hx
  change x ∈ Ideal.span {g}
  rw [Ideal.mem_span_singleton]
  obtain ⟨f, rfl⟩ := periodBasis.exists_eq_aeval' x
  rw [periodBasis_gen] at hx ⊢
  have hd := map_dvd (Polynomial.aeval root16)
    (Polynomial.X_sub_C_dvd_sub_C_eval (a := r) (p := f))
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, Polynomial.aeval_C] at hd
  have he := dvd_trans hr hd
  have hk : f.eval r ∈ span {(17 : ℤ)} := by
    rw [Ideal.over_def P (span {(17 : ℤ)}), mem_under]
    convert P.sub_mem hx (P.mem_of_dvd he hg) using 1
    ring
  rw [Ideal.mem_span_singleton] at hk
  have hcast := map_dvd (algebraMap ℤ O) hk
  rw [map_ofNat] at hcast
  exact (dvd_sub_left (h₅.trans hcast)).mp he

private lemma residue0 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 + 7) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := x^7 - x^5 + 1
  refine generator_of_seventeen P (-7) g ?_ ?_ ?_
  · have he : g = (x^6 - 7*x^5 + 48*x^4 - 336*x^3 + 2352*x^2 - 16464*x + 115248)*(x + 7) + (-47455:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨-2*x^7 - 3*x^6 + 4*x^5 + 6*x^4 + 9*x^3 + 5*x^2 - x + 7, ?_⟩
    unfold g
    linear_combination (2*x^6 + 3*x^5 - 6*x^4 - 9*x^3 - 5*x^2 + x + 10) * h
  · refine ⟨-x^7 - x^6 + 2*x^5 + 3*x^4 + 4*x^3 + 2*x^2 + 3, ?_⟩
    norm_num
    unfold g
    change (x + 7) = _
    linear_combination (x^6 + x^5 - 3*x^4 - 4*x^3 - 2*x^2 + x + 4) * h

private lemma residue1 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 + 6) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := x^3 + x + 1
  refine generator_of_seventeen P (-6) g ?_ ?_ ?_
  · have he : g = (x^2 - 6*x + 37)*(x + 6) + (-13:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨-9*x^7 + 3*x^6 - x^5 + 6*x^4 - 2*x^3 - 5*x^2 - 4*x + 7, ?_⟩
    unfold g
    linear_combination (9*x^2 - 3*x + 10) * h
  · refine ⟨-3*x^7 + x^6 + 2*x^4 - x^3 - 2*x^2 - x + 3, ?_⟩
    norm_num
    unfold g
    change (x + 6) = _
    linear_combination (3*x^2 - x + 3) * h

private lemma residue2 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 + 5) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := x^3 - x + 1
  refine generator_of_seventeen P (-5) g ?_ ?_ ?_
  · have he : g = (x^2 - 5*x + 24)*(x + 5) + (-7:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨x^7 - 5*x^6 - 9*x^5 - 6*x^4 - 4*x^3 + 3*x^2 + 2*x + 7, ?_⟩
    unfold g
    linear_combination (-x^2 + 5*x + 10) * h
  · refine ⟨-2*x^6 - 3*x^5 - 2*x^4 - x^3 + x^2 + x + 2, ?_⟩
    norm_num
    unfold g
    change (x + 5) = _
    linear_combination (2*x + 3) * h

private lemma residue3 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 + 3) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := -x^7 - x^5 + 1
  refine generator_of_seventeen P (-3) g ?_ ?_ ?_
  · have he : g = (-x^6 + 3*x^5 - 10*x^4 + 30*x^3 - 90*x^2 + 270*x - 810)*(x + 3) + (143:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨4*x^7 + 5*x^6 + 2*x^5 - 6*x^4 + x^3 - 3*x^2 + 9*x + 7, ?_⟩
    unfold g
    linear_combination (4*x^6 + 5*x^5 + 6*x^4 - x^3 + 3*x^2 - 9*x + 10) * h
  · refine ⟨x^7 + x^6 - x^4 + 2*x + 1, ?_⟩
    norm_num
    unfold g
    change (x + 3) = _
    linear_combination (x^6 + x^5 + x^4 - x + 2) * h

private lemma residue4 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 - 3) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := x^7 + x^5 + 1
  refine generator_of_seventeen P (3) g ?_ ?_ ?_
  · have he : g = (x^6 + 3*x^5 + 10*x^4 + 30*x^3 + 90*x^2 + 270*x + 810)*(x - 3) + (143:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨-4*x^7 + 5*x^6 - 2*x^5 - 6*x^4 - x^3 - 3*x^2 - 9*x + 7, ?_⟩
    unfold g
    linear_combination (4*x^6 - 5*x^5 + 6*x^4 + x^3 + 3*x^2 + 9*x + 10) * h
  · refine ⟨x^7 - x^6 + x^4 + 2*x - 1, ?_⟩
    norm_num
    unfold g
    change (x - 3) = _
    linear_combination (-x^6 + x^5 - x^4 - x - 2) * h

private lemma residue5 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 - 5) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := -x^3 + x + 1
  refine generator_of_seventeen P (5) g ?_ ?_ ?_
  · have he : g = (-x^2 - 5*x - 24)*(x - 5) + (-7:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨-x^7 - 5*x^6 + 9*x^5 - 6*x^4 + 4*x^3 + 3*x^2 - 2*x + 7, ?_⟩
    unfold g
    linear_combination (-x^2 - 5*x + 10) * h
  · refine ⟨2*x^6 - 3*x^5 + 2*x^4 - x^3 - x^2 + x - 2, ?_⟩
    norm_num
    unfold g
    change (x - 5) = _
    linear_combination (2*x - 3) * h

private lemma residue6 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 - 6) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := -x^3 - x + 1
  refine generator_of_seventeen P (6) g ?_ ?_ ?_
  · have he : g = (-x^2 - 6*x - 37)*(x - 6) + (-13:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨9*x^7 + 3*x^6 + x^5 + 6*x^4 + 2*x^3 - 5*x^2 + 4*x + 7, ?_⟩
    unfold g
    linear_combination (9*x^2 + 3*x + 10) * h
  · refine ⟨-3*x^7 - x^6 - 2*x^4 - x^3 + 2*x^2 - x - 3, ?_⟩
    norm_num
    unfold g
    change (x - 6) = _
    linear_combination (-3*x^2 - x - 3) * h

private lemma residue7 (P : Ideal O) [P.LiesOver (span {(17 : ℤ)})]
    (h17 : (17 : O) ∈ P) (hx : (root16 - 7) ∈ P) : P.IsPrincipal := by
  let x := root16
  have h : x^8 + 1 = 0 := root_equation
  let g := -x^7 + x^5 + 1
  refine generator_of_seventeen P (7) g ?_ ?_ ?_
  · have he : g = (-x^6 - 7*x^5 - 48*x^4 - 336*x^3 - 2352*x^2 - 16464*x - 115248)*(x - 7) + (-47455:O)*17 := by unfold g; ring
    rw [he]
    exact P.add_mem (P.mul_mem_left _ hx) (P.mul_mem_left _ h17)
  · refine ⟨2*x^7 - 3*x^6 - 4*x^5 + 6*x^4 - 9*x^3 + 5*x^2 + x + 7, ?_⟩
    unfold g
    linear_combination (2*x^6 - 3*x^5 - 6*x^4 + 9*x^3 - 5*x^2 - x + 10) * h
  · refine ⟨-x^7 + x^6 + 2*x^5 - 3*x^4 + 4*x^3 - 2*x^2 - 3, ?_⟩
    norm_num
    unfold g
    change (x - 7) = _
    linear_combination (-x^6 + x^5 + 3*x^4 - 4*x^3 + 2*x^2 + x - 4) * h

theorem principal_over_seventeen (P : Ideal O) (hp : P.IsPrime)
    [P.LiesOver (span {(17 : ℤ)})] : P.IsPrincipal := by
  have h17 : (17 : O) ∈ P := by
    have h : (17:ℤ) ∈ Ideal.span {(17:ℤ)} := Ideal.mem_span_singleton_self _
    rw [Ideal.over_def P (Ideal.span {(17:ℤ)}), Ideal.mem_under] at h
    norm_num at h
    exact h
  let x := root16
  have h8 : x^8 + 1 = 0 := root_equation
  have h : (x + 7)*(x + 6)*(x + 5)*(x + 3)*(x - 3)*(x - 5)*(x - 6)*(x - 7) ∈ P := by
    rw [show (x + 7)*(x + 6)*(x + 5)*(x + 3)*(x - 3)*(x - 5)*(x - 6)*(x - 7) = (-7*x^6 + 287*x^4 - 4653*x^2 + 23347)*17 by
      linear_combination h8]
    exact P.mul_mem_left _ h17
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue7 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue6 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue5 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue4 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue3 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue2 P h17 h
  rcases hp.mem_or_mem h with h | h
  case inr => exact residue1 P h17 h
  exact residue0 P h17 h

theorem sixteen_pid : IsPrincipalIdealRing (𝓞 (CyclotomicField 16 ℚ)) := by
  let K := CyclotomicField 16 ℚ
  let : IsCyclotomicExtension {16} ℚ K := CyclotomicField.isCyclotomicExtension 16 ℚ
  change IsPrincipalIdealRing (𝓞 K)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  rcases sixteen_absNorm_cases (I : Ideal (𝓞 K)) hi (nonZeroDivisors.coe_ne_zero I) with
     h | h | hlo
  · let _ := hi
    have : IsCyclotomicExtension {2^(3+1)} ℚ K := inferInstanceAs
      (IsCyclotomicExtension {16} ℚ K)
    rw [eq_span_zeta_sub_one_of_liesOver 2 3 K (IsCyclotomicExtension.zeta_spec (2^(3+1)) ℚ K) I]
    exact ⟨_,rfl⟩
  · exact principal_over_seventeen I hi
  have hf : Module.finrank ℚ K = 8 := by rw [IsCyclotomicExtension.Rat.finrank 16 K]; decide
  have hc : InfinitePlace.nrComplexPlaces K = 4 := by
    rw [nrComplexPlaces_eq_totient_div_two 16 (K := K)]; decide
  rw [hf, hc, sixteen_discr K] at hI
  have hh : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 33 := by
    refine lt_of_le_of_lt hI ?_
    norm_num [Nat.factorial]
    have hs : Real.sqrt 16777216 ≤ 4096 := by apply Real.sqrt_le_iff.mpr; norm_num
    calc
      _ ≤ (4 / (3 : ℝ)) ^ 4 * (315 / 131072 * 4096) := by
        gcongr
        exact Real.pi_gt_three.le
        all_goals norm_num
      _ < _ := by norm_num
  exact ((not_lt_of_ge hlo) (by exact_mod_cast hh)).elim

end Sixteen

end
