import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Base -/
section

end

/- Source -/
section
/- Adapted from Apache-2.0 sources in CGandGameEngineLearner/goldbach-proofs:
lean/Conjectures/LanglandsBridges/UnitAdjointEulerReconstruction.lean
SHA256 be43978a4bdb63a160fee9ea17bcc51af84eede583f2400bfefa58870647f2fa
lean/Conjectures/LanglandsBridges/AsaiFlipLocalFactor.lean
SHA256 42e9865990a550e623959d88155b03aa79ce5eccab3c3492399d33fa538b85b9
Modifications: selected Euler lemmas and tensor-flip square only, changed imports
and namespaces, omitted unrelated statements. Specialization to the present theorem
is provided separately. License: Apache-2.0. See the LICENSE file at the root of the target repository.

-/
section
namespace LiuAsaiEuler
noncomputable section

def trim (x : ℂ) : ℂ := if ‖x‖ = 1 then x else 0

def lin (d : ℕ) (x : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C x * Polynomial.X ^ d

def block {h : ℕ} (f : Fin h → ℂ) : Polynomial ℂ :=
  ∏ i, lin 1 (f i)

def cut {N : ℕ} {m : ℕ → ℕ} (a : ∀ d, Fin (m d) → Fin N → ℂ) (D : ℕ) :
    Polynomial ℂ :=
  ∏ d ∈ Finset.Icc 1 D, ∏ v : Fin (m d), ∏ i : Fin N, lin d (trim (a d v i))

def euler {N : ℕ} {m : ℕ → ℕ} (a : ∀ d, Fin (m d) → Fin N → ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun j =>
    PowerSeries.coeff j
      (∏ d ∈ Finset.Icc 1 j, ∏ v : Fin (m d), ∏ i : Fin N,
        (1 - PowerSeries.C (trim (a d v i)) * PowerSeries.X^d)⁻¹)

def ghost (f : PowerSeries ℂ) : PowerSeries ℂ :=
  -(PowerSeries.X * PowerSeries.derivative f) * f⁻¹

end
end LiuAsaiEuler
end

section
namespace LiuAsaiEuler
open PowerSeries

theorem recover (F : PowerSeries ℂ) (h : constantCoeff F = 1) :
    ghost F * F = -(X * derivative F) := by
  rw [ghost,mul_assoc,PowerSeries.inv_mul_cancel F (by rw [h]; exact one_ne_zero),mul_one]

theorem ghost_mul (F G : PowerSeries ℂ) (hf : constantCoeff F = 1)
    (hg : constantCoeff G = 1) : ghost (F * G) = ghost F + ghost G := by
  have h : constantCoeff (F*G) = 1 := by rw [map_mul,hf,hg,one_mul]
  have hn : F * G ≠ 0 := fun e => one_ne_zero (h.symm.trans (by rw [e,map_zero]))
  apply mul_right_cancel₀ hn
  rw [recover _ h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul,
    ← mul_assoc (ghost F), recover _ hf, mul_left_comm (ghost G), recover _ hg]
  ring

theorem coeff_congr_mul (F G H : PowerSeries ℂ) (n : ℕ)
    (he : ∀ j, j ≤ n → coeff j F = coeff j G) :
    coeff n (F * H) = coeff n (G * H) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have ho : i + j = n := by simpa using hij
  exact congrArg (· * coeff j H) (he i (by omega))

theorem compare (F G : PowerSeries ℂ) (n : ℕ) (hf : constantCoeff F = 1)
    (hg : constantCoeff G = 1)
    (he : ∀ j, 0 < j → j ≤ n → coeff j (ghost F) = coeff j (ghost G)) :
    ∀ j, j ≤ n → coeff j F = coeff j G := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    cases j with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hf.trans hg.symm
    | succ m =>
      have eq : coeff (m+1) (ghost F * F) = coeff (m+1) (ghost G * G) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ⟨i,l⟩ hil => ?_
        have ho : i + l = m+1 := by simpa using hil
        change coeff i (ghost F) * coeff l F = coeff i (ghost G) * coeff l G
        by_cases hi : i = 0
        · subst i
          simp [ghost]
        · rw [he i (by omega) (by omega), ih l (by omega) (by omega)]
      rw [recover _ hf, recover _ hg, map_neg, map_neg, neg_inj,
        coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative] at eq
      exact mul_right_cancel₀ (show (m:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m) eq

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler

open PowerSeries

theorem ghost_lin (d n : ℕ) (x : ℂ) (hd : 0 < d) (hn : 0 < n) :
    coeff n (ghost ((lin d x : Polynomial ℂ) : PowerSeries ℂ)) =
      if d ∣ n then (d : ℂ) * x^(n/d) else 0 := by
  let f : PowerSeries ℂ := 1 - C x * X^d
  have he : ((lin d x : Polynomial ℂ) : PowerSeries ℂ) = f := by
    simp [lin, f]
  rw [he]
  have hc : constantCoeff f ≠ 0 := by simp [f, hd.ne']
  have h0 : coeff 0 (ghost f) = 0 := by simp [coeff_zero_eq_constantCoeff_apply, ghost]
  have hp : ghost f - C x * (X^d * ghost f) = -(X * derivative f) := by
    calc
      _ = ghost f * f := by unfold f; ring
      _ = _ := by rw [ghost, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]
  have recu (j : ℕ) (hj : 0 < j) :
      coeff j (ghost f) = (if j = d then (j : ℂ) * x else 0) +
        x * (if d ≤ j then coeff (j-d) (ghost f) else 0) := by
    have h := congrArg (coeff (R := ℂ) j) hp
    rw [map_sub, coeff_C_mul, coeff_X_pow_mul', map_neg] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    congr 1
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.succ_eq_add_one, ← pow_one (X : PowerSeries ℂ), coeff_X_pow_mul, coeff_derivative]
    rw [show f = 1 - C x * X^d from rfl, map_sub, coeff_one, coeff_C_mul_X_pow]
    rw [ite_eq_right (show q + 1 ≠ 0 by omega)]
    split_ifs <;> push_cast <;> ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [recu n hn]
    rcases lt_trichotomy n d with hlt | rfl | hgt
    · have hnd : ¬d ∣ n := fun h => hlt.not_ge (Nat.le_of_dvd hn h)
      simp [hlt.ne, hlt.not_ge, hnd]
    · simp [h0, Nat.div_self hd]
    · let t := n - d
      have ht : 0 < t := Nat.sub_pos_of_lt hgt
      have hs : t + d = n := Nat.sub_add_cancel hgt.le
      have heq : n/d = t/d + 1 := by
        calc
          n/d = (t+d)/d := by rw [hs]
          _ = t/d + 1 := Nat.add_div_right t hd
      have hdiv : d ∣ n ↔ d ∣ t := by
        rw [← hs]
        exact Nat.dvd_add_left (dvd_refl d)
      rw [ite_eq_right hgt.ne', ite_eq_left hgt.le, ih t (by omega) ht, heq]
      by_cases htd : d ∣ t
      · rw [ite_eq_left htd, ite_eq_left (hdiv.mpr htd), pow_succ]
        ring
      · rw [ite_eq_right htd, ite_eq_right (mt hdiv.mp htd)]
        ring

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler
open PowerSeries

theorem lin_one (d : ℕ) (hd : 1 ≤ d) (x : ℂ) :
    constantCoeff (lin d x : PowerSeries ℂ) = 1 := by
  rw [lin, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  simp [zero_pow (show d ≠ 0 by omega)]

theorem prod_one {ι : Type} (s : Finset ι) (f : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, constantCoeff (f i : PowerSeries ℂ) = 1) :
    constantCoeff ((∏ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) = 1 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod]
  exact Finset.prod_eq_one h

theorem ghost_prod {ι : Type} (s : Finset ι) (f : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, constantCoeff (f i : PowerSeries ℂ) = 1) :
    ghost ((∏ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ i ∈ s, ghost (f i : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ghost]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, constantCoeff (f j : PowerSeries ℂ) = 1 :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coe_mul,
      ghost_mul _ _ (h i (Finset.mem_insert_self ..)) (prod_one s f hs), ih hs]

theorem block_one {h : ℕ} (f : Fin h → ℂ) :
    constantCoeff (block f : PowerSeries ℂ) = 1 :=
  prod_one _ _ fun _ _ => lin_one _ le_rfl _

theorem cut_one {N : ℕ} {m : ℕ → ℕ} (a : ∀ d, Fin (m d) → Fin N → ℂ) (D : ℕ) :
    constantCoeff (cut a D : PowerSeries ℂ) = 1 := by
  unfold cut
  refine prod_one _ _ fun d hd => prod_one _ _ fun v _ => prod_one _ _ fun i _ => ?_
  exact lin_one d (Finset.mem_Icc.mp hd).1 _

theorem ghost_block {h : ℕ} (f : Fin h → ℂ) {n : ℕ} (hn : 0 < n) :
    coeff n (ghost (block f : PowerSeries ℂ)) = ∑ i, f i ^ n := by
  unfold block
  rw [ghost_prod _ _ (fun _ _ => lin_one _ le_rfl _), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ghost_lin 1 n _ Nat.one_pos hn]; simp

set_option maxHeartbeats 700000 in
theorem ghost_cut {N : ℕ} {m : ℕ → ℕ} (a : ∀ d, Fin (m d) → Fin N → ℂ)
    (D n : ℕ) (hn : 0 < n) (hle : n ≤ D) :
    coeff n (ghost (cut a D : PowerSeries ℂ)) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ n then
        (d : ℂ) * ∑ v : Fin (m d), ∑ i : Fin N, trim (a d v i) ^ (n/d) else 0 := by
  unfold cut
  rw [ghost_prod _ _ (fun d hd => prod_one _ _ fun _ _ => prod_one _ _ fun _ _ =>
    lin_one d (Finset.mem_Icc.mp hd).1 _), map_sum]
  let G := fun d => if d ∣ n then
        (d : ℂ) * ∑ v : Fin (m d), ∑ i : Fin N, trim (a d v i) ^ (n/d) else 0
  refine Eq.trans (b := ∑ d ∈ Finset.Icc 1 D, G d) ?_ ?_
  · apply Finset.sum_congr rfl
    intro d hd
    have hd' := (Finset.mem_Icc.mp hd).1
    rw [ghost_prod _ _ (fun _ _ => prod_one _ _ fun _ _ => lin_one d hd' _), map_sum]
    simp only [ghost_prod _ _ (fun _ _ => lin_one d hd' _), map_sum,
      ghost_lin d n _ hd' hn]
    unfold G
    by_cases h : d ∣ n <;> simp [h, Finset.mul_sum]
  · symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hle)
    intro d hd he
    have hnd : ¬ d ∣ n := fun h =>
      he (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,Nat.le_of_dvd hn h⟩)
    exact ite_eq_right hnd

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler

theorem shift {N : ℕ} {m : ℕ → ℕ} (a b : ∀ d, Fin (m d) → Fin N → ℂ) (D j : ℕ)
    (h : ∀ d, D < d → a d = b d) :
    cut a (D+j) * cut b D = cut b (D+j) * cut a D := by
  have hs : Finset.Icc 1 D ⊆ Finset.Icc 1 (D+j) :=
    Finset.Icc_subset_Icc le_rfl (Nat.le_add_right _ _)
  let factor (c : ∀ d, Fin (m d) → Fin N → ℂ) (d : ℕ) :=
    ∏ v : Fin (m d), ∏ i : Fin N, lin d (trim (c d v i))
  have ht : (∏ d ∈ Finset.Icc 1 (D+j) \ Finset.Icc 1 D, factor a d) =
      ∏ d ∈ Finset.Icc 1 (D+j) \ Finset.Icc 1 D, factor b d := by
    apply Finset.prod_congr rfl
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hd
    unfold factor
    rw [h d (by omega)]
  have hsplit (c : ∀ d, Fin (m d) → Fin N → ℂ) :
      cut c (D+j) = (∏ d ∈ Finset.Icc 1 (D+j) \ Finset.Icc 1 D, factor c d) * cut c D :=
    (Finset.prod_sdiff (f := factor c) hs).symm
  rw [hsplit a, hsplit b, ht, mul_right_comm]

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler

open PowerSeries

private theorem invEulerFactor (x : ℂ) (d : ℕ) (hd : 0 < d) :
    (1 - C x * X^d)⁻¹ * (1 - C x * X^d) = 1 := by
  apply PowerSeries.inv_mul_cancel
  simp [zero_pow hd.ne']

private theorem coeff_mul_invEulerFactor (x : ℂ) (d j : ℕ) (hd : j < d)
    (f : PowerSeries ℂ) :
    coeff j ((1 - C x * X^d)⁻¹ * f) = coeff j f := by
  let g := (1 - C x * X^d)⁻¹ * f
  have h : coeff j (g * (1 - C x * X^d)) = coeff j g := by
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow', ite_eq_right hd.not_ge, sub_zero]
  dsimp [g] at h
  rw [mul_right_comm, invEulerFactor x d (Nat.zero_le j |>.trans_lt hd), one_mul] at h
  exact h.symm

private theorem coeff_mul_prod_stable {ι : Type} (s : Finset ι)
    (j : ℕ) (b : ι → PowerSeries ℂ)
    (h : ∀ i ∈ s, ∀ f, coeff j (b i * f) = coeff j f)
    (f : PowerSeries ℂ) : coeff j ((∏ i ∈ s, b i) * f) = coeff j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, h i (Finset.mem_insert_self ..)]
    exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem euler_cut {N : ℕ} {m : ℕ → ℕ} (a : ∀ d, Fin (m d) → Fin N → ℂ)
    (D n : ℕ) (hn : n ≤ D) :
    PowerSeries.coeff n (euler a * ((cut a D : Polynomial ℂ) : PowerSeries ℂ)) =
      PowerSeries.coeff n (1 : PowerSeries ℂ) := by
  let b (d : ℕ) := ∏ v : Fin (m d), ∏ i : Fin N, (1 - C (trim (a d v i)) * X^d)⁻¹
  let f := ∏ d ∈ Finset.Icc 1 D, b d
  have hstable (j : ℕ) (hj : j ≤ D) : coeff j (euler a) = coeff j f := by
    rw [euler, coeff_mk]
    have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 D := Finset.Icc_subset_Icc le_rfl hj
    change coeff j (∏ d ∈ Finset.Icc 1 j, b d) = coeff j (∏ d ∈ Finset.Icc 1 D, b d)
    rw [← Finset.prod_sdiff hsub]
    symm
    apply coeff_mul_prod_stable
    intro d hd
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hd
    have hd' : j < d := by omega
    intro g
    unfold b
    apply coeff_mul_prod_stable
    intro v _ g'
    apply coeff_mul_prod_stable
    intro i _
    exact coeff_mul_invEulerFactor _ _ _ hd'
  have hcancel : f * (cut a D : PowerSeries ℂ) = 1 := by
    rw [cut, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_prod]
    unfold f b
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro d hd
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro v _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [Polynomial.coeToPowerSeries.ringHom_apply, lin, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    exact invEulerFactor _ d (Finset.mem_Icc.mp hd).1
  calc
    _ = coeff n (f * (cut a D : PowerSeries ℂ)) := by
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro z hz
      have hzn : z.1 + z.2 = n := by simpa using hz
      rw [hstable z.1 ((Nat.le.intro hzn).trans hn)]
    _ = _ := by rw [hcancel]

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler
open PowerSeries

set_option maxHeartbeats 750000 in
theorem rational {N : ℕ} {m : ℕ → ℕ} (a b : ∀ d, Fin (m d) → Fin N → ℂ)
    (D : ℕ) (ht : ∀ d, D < d → a d = b d)
    {h₀ h₁ h₂ : ℕ} (A : Fin h₀ → ℂ) (C : Fin h₁ → ℂ) (B : Fin h₂ → ℂ)
    (hb : ∀ n : ℕ, 0 < n →
      (∑ d ∈ Finset.Icc 1 n, if d ∣ n then
        (d : ℂ) * ∑ x : Fin (m d), ∑ i : Fin N, trim (b d x i) ^ (n/d)
        else 0) = (∑ i, A i ^ n) - (∑ i, C i ^ n) + ∑ i, B i ^ n) :
    euler a * ((block A * block B * cut a D : Polynomial ℂ) : PowerSeries ℂ) =
        ((block C * cut b D : Polynomial ℂ) : PowerSeries ℂ) := by
  let P : PowerSeries ℂ := block C
  let Q : PowerSeries ℂ := (block A : PowerSeries ℂ) * (block B : PowerSeries ℂ)
  have hp : constantCoeff P = 1 := block_one C
  have hq : constantCoeff Q = 1 := by
    unfold Q
    rw [map_mul, block_one, block_one, one_mul]
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul]
  apply PowerSeries.ext
  intro j
  have he : ∀ n, n ≤ j → coeff n (P * (cut b (D+j) : PowerSeries ℂ)) =
      coeff n Q := by
    apply compare
    · rw [map_mul, hp, cut_one, one_mul]
    · exact hq
    intro n hn hnj
    rw [ghost_mul _ _ hp (cut_one b (D+j)),map_add,ghost_cut b _ n hn (by omega),hb n hn]
    unfold Q P
    rw [ghost_mul _ _ (block_one A) (block_one B), map_add,
      ghost_block C hn, ghost_block A hn, ghost_block B hn]
    ring
  have hf : ∀ n, n ≤ j → coeff n (euler a * (cut a (D+j) : PowerSeries ℂ)) =
      coeff n (1 : PowerSeries ℂ) := fun n hn => euler_cut a _ _ (by omega)
  have hc : (cut a (D+j) : PowerSeries ℂ) * (cut b D : PowerSeries ℂ) =
      (cut b (D+j) : PowerSeries ℂ) * (cut a D : PowerSeries ℂ) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, shift a b D j ht]
  change coeff j (euler a * (Q * (cut a D : PowerSeries ℂ))) =
    coeff j (P * (cut b D : PowerSeries ℂ))
  rw [mul_left_comm, ← coeff_congr_mul _ _ _ j he]
  have heq : P * (cut b (D+j) : PowerSeries ℂ) * (euler a * (cut a D : PowerSeries ℂ)) =
      euler a * (cut a (D+j) : PowerSeries ℂ) * (P * (cut b D : PowerSeries ℂ)) := by
    calc
      _ = (P * euler a) * ((cut b (D+j) : PowerSeries ℂ) * (cut a D : PowerSeries ℂ)) := by ring
      _ = _ := by rw [← hc]; ring
  rw [heq, coeff_congr_mul _ _ _ j hf, one_mul]

end LiuAsaiEuler
end

section
namespace LiuAsaiEuler
open Polynomial

private theorem unscaled_ne (x : ℂ) : lin 1 x ≠ 0 := by
  intro he
  have h := congrArg (Polynomial.eval 0) he
  simp [lin] at h

private theorem unit_mult (q : ℕ) (hq : 1 < q) (x : ℂ) :
    (lin 1 ((q : ℂ) * trim x)).rootMultiplicity (q : ℂ)⁻¹ = if x = 1 then 1 else 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  by_cases hx : x = 1
  · subst x
    have he : lin 1 (q : ℂ) = C (-(q : ℂ)) * (X - C (q : ℂ)⁻¹) := by
      rw [lin, pow_one, map_neg, mul_sub, neg_mul, neg_mul, ← map_mul,
        mul_inv_cancel₀ hq', map_one]
      ring
    simp only [trim,norm_one,ite_true,mul_one, he, rootMultiplicity_C_mul (neg_ne_zero.mpr hq'),
      rootMultiplicity_X_sub_C]
  · rw [ite_eq_right hx]
    apply rootMultiplicity_eq_zero
    rw [IsRoot.def]
    have ht : trim x ≠ 1 := by unfold trim; split <;> simp_all
    rw [lin,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,pow_one,
      mul_comm (q : ℂ),mul_assoc,mul_inv_cancel₀ hq',mul_one]
    exact sub_ne_zero.mpr ht.symm

theorem poles (q : ℕ) (hq : 1 < q) {h : ℕ} (L : Fin h → ℂ) :
    (block (fun j => (q : ℂ) * trim (L j))).rootMultiplicity (q : ℂ)⁻¹ =
      (Finset.univ.filter fun j => L j = 1).card := by
  have all (S : Finset (Fin h)) :
      (∏ j ∈ S, lin 1 ((q : ℂ) * trim (L j))).rootMultiplicity (q : ℂ)⁻¹ =
        ∑ j ∈ S, if L j = 1 then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        rootMultiplicity_mul (mul_ne_zero (unscaled_ne _)
          (Finset.prod_ne_zero_iff.mpr (fun _ _ => unscaled_ne _))),
        unit_mult q hq, ih]
  simpa only [block,Finset.sum_boole,Nat.cast_id] using all Finset.univ

private theorem eval_single_ne (q : ℕ) (hq : 1 < q) (d : ℕ) (x : ℂ)
    (hx : ‖x‖ < (q : ℝ)^d) : Polynomial.eval (q : ℂ)⁻¹ (lin d x) ≠ 0 := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [lin,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,inv_pow,← div_eq_mul_inv]
  apply sub_ne_zero.mpr
  intro he
  rw [eq_div_iff (pow_ne_zero _ hq'),one_mul] at he
  rw [← he,norm_pow,Complex.norm_natCast] at hx
  exact (lt_irrefl _ hx)

theorem eval_block (q : ℕ) (hq : 1 < q) {h : ℕ} (A : Fin h → ℂ)
    (ha : ∀ i, ‖A i‖ < q) : Polynomial.eval (q : ℂ)⁻¹ (block A) ≠ 0 := by
  rw [block,eval_prod,Finset.prod_ne_zero_iff]
  exact fun i _ => eval_single_ne q hq 1 (A i) (by simpa using ha i)

end LiuAsaiEuler
end
section
open Matrix Finset
open scoped Kronecker

namespace LiuAsaiFlip
variable {R : Type} [CommRing R] {n : ℕ}

def twist (A B : Matrix (Fin n) (Fin n) R) :=
  (A ⊗ₖ B).submatrix id (Equiv.prodComm (Fin n) (Fin n))

lemma tt (A B X Y : Matrix (Fin n) (Fin n) R) :
    twist A B * twist X Y = (A * Y) ⊗ₖ (B * X) := by
  have h : twist X Y = (Y ⊗ₖ X).submatrix (Equiv.prodComm _ _) id := by
    ext i j
    exact mul_comm _ _
  rw [h, twist, submatrix_mul_equiv, submatrix_id_id, mul_kronecker_mul]
end LiuAsaiFlip
end
end

/- Form -/
section
namespace LiuAsai
open Classical Matrix
set_option maxHeartbeats 1800000 in
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ} {G : Type} [Group G] {H : Subgroup G} {s : G}
variable {t : H →* H} {u : H} {α : H →* M n} {B : M n} {δ e : ℂ}
set_option maxHeartbeats 1800000 in
def sign (x : ℂ) := x=1 ∨ x= -1
set_option maxHeartbeats 1800000 in
theorem sq_sign (h : sign e) : e*e=1 := by rcases h with rfl|rfl <;> simp
set_option maxHeartbeats 1800000 in
theorem twist (hi : ∀ h,(α h)ᵀ*B*α (t h)=B) (hb : Bᵀ=δ • (B*α u))
    (χ : H →* ℂˣ) (hc : ∀ h,χ h*χ (t h)=1) (hu : χ u= -1) :
    let β := fun h => (χ h : ℂ) • α h
    (∀ h,(β h)ᵀ*B*β (t h)=B) ∧ Bᵀ=(-δ) • (B*β u) := by
  intro β;constructor
  · intro h;unfold β
    have he : (χ h : ℂ)*(χ (t h) : ℂ)=1 := congrArg Units.val (hc h)
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,one_smul,hi]
  unfold β;rw [hu,Matrix.mul_smul,smul_smul];simp [hb]
set_option maxHeartbeats 1800000 in
structure Pair (H : Subgroup G) (s : G) (t : H →* H) (u : H) (α : H →* M n)
    (B : M n) (δ e : ℂ) (R : G →* Module.End ℂ (M n)) : Prop where
  pos : 0<n
  cover : ∀ g,g∈H ∨ g*s⁻¹∈H
  unit : IsUnit B
  eqv : ∀ h,(α h)ᵀ*B*α (t h)=B
  flip : Bᵀ=δ • (B*α u)
  sd : sign δ
  se : sign e
  schur : ∀ C : M n,(∀ h,C*α h=α h*C) → ∃ c : ℂ,C=c • (1:M n)
  rh : ∀ h : H,∀ A,R h.val⁻¹ A=(α h)ᵀ*A*α (t h)
  rs : ∀ A,R s⁻¹ A=e • (A*α u)ᵀ
variable {R : G →* Module.End ℂ (M n)}
set_option maxHeartbeats 1800000 in
theorem all_g (cover : ∀ g,g∈H ∨ g*s⁻¹∈H) (P : G → Prop)
    (hh : ∀ h : H,P h.val⁻¹) (hs : P s⁻¹) (hm : ∀ g k,P g → P k → P (g*k)) : ∀ g,P g := by
  intro g
  rcases cover g⁻¹ with h|h
  · simpa using hh ⟨_,h⟩
  have he := hm _ _ hs (hh ⟨_,h⟩);simpa [mul_assoc] using he
namespace Pair
variable (p : Pair H s t u α B δ e R)
include p
set_option maxHeartbeats 1800000 in
theorem nz : B≠0 := by
  let : Nonempty (Fin n) := ⟨⟨0,p.pos⟩⟩
  exact p.unit.ne_zero
set_option maxHeartbeats 1800000 in
theorem line : R s⁻¹ B=(e*δ) • B := by
  have he : (B*α u)ᵀ=δ • B := by
    have hh := congrArg Matrix.transpose p.flip
    rw [transpose_transpose,transpose_smul] at hh
    calc
      _ = (δ*δ) • (B*α u)ᵀ := by rw [sq_sign p.sd,one_smul]
      _ = δ • B := by rw [mul_smul,←hh]
  rw [p.rs,he,smul_smul]
set_option maxHeartbeats 1800000 in
theorem fixedB (he : e=δ) : ∀ g,R g B=B := by
  apply all_g p.cover
  · intro h;rw [p.rh,p.eqv]
  · rw [p.line,he,sq_sign p.sd,one_smul]
  intro g k hg hk;rw [map_mul,mul_apply_eq_comp,hk,hg]
set_option maxHeartbeats 1800000 in
theorem form_surj (A : M n) : ∃ C : M n,Cᵀ*B=A := by
  refine ⟨(A*(↑(p.unit.unit⁻¹) : M n))ᵀ,?_⟩
  rw [transpose_transpose,Matrix.mul_assoc,p.unit.val_inv_mul,mul_one]
set_option maxHeartbeats 1800000 in
theorem conj (h : H) (C : M n) : R h.val⁻¹ (Cᵀ*B)=(α h⁻¹*C*α h)ᵀ*B := by
  have he : (α h⁻¹)ᵀ*B=B*α (t h) := by
    calc
      _ = (α h⁻¹)ᵀ*((α h)ᵀ*B*α (t h)) := by rw [p.eqv]
      _ = _ := by
        rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,←map_mul,mul_inv_cancel,map_one,
          transpose_one,one_mul]
  rw [p.rh,transpose_mul,transpose_mul]
  simp only [Matrix.mul_assoc,he]
set_option maxHeartbeats 1800000 in
theorem scalar {A : M n} (ha : ∀ g,R g A=A) : ∃ c : ℂ,A=c • B := by
  obtain ⟨C,rfl⟩ := p.form_surj A
  have hc (h : H) : C*α h=α h*C := by
    have he := p.conj h C;rw [ha] at he
    have hz := congrArg Matrix.transpose (p.unit.mul_right_cancel he)
    rw [transpose_transpose,transpose_transpose] at hz
    have hh := congrArg (fun x => α h*x) hz
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←map_mul,mul_inv_cancel,map_one,one_mul] at hh
    exact hh.symm
  obtain ⟨c,he⟩ := p.schur C hc
  exact ⟨c,by rw [he,transpose_smul,transpose_one,Matrix.smul_mul,one_mul]⟩
end Pair
end LiuAsai
end

/- Fixed -/
section
namespace LiuAsai
open Classical Matrix
variable {n : ℕ} {G : Type} [Group G] {H : Subgroup G} {s : G}
variable {t : H →* H} {u : H} {α : H →* M n} {B : M n} {δ e : ℂ}
variable {R : G →* Module.End ℂ (M n)}
set_option maxHeartbeats 1500000 in
noncomputable def fixed (R : G →* Module.End ℂ (M n)) :=
  Submodule.span ℂ {A : M n | ∀ g,R g A=A}
set_option maxHeartbeats 1500000 in
theorem fixed_mem {A : M n} : A∈fixed R ↔ ∀ g,R g A=A := by
  refine ⟨?_,fun he => Submodule.subset_span he⟩
  intro hx
  induction hx using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact fun _ => map_zero _
  | add x y _ _ hx hy => intro g;rw [map_add,hx,hy]
  | smul c x _ hx => intro g;rw [map_smul,hx]
namespace Pair
variable (p : Pair H s t u α B δ e R)
include p
set_option maxHeartbeats 1500000 in
theorem sign_of_mul (h : e*δ=1) : e=δ := by
  calc
    e = e*(δ*δ) := by rw [sq_sign p.sd,mul_one]
    _ = δ := by rw [←mul_assoc,h,one_mul]
set_option maxHeartbeats 1500000 in
theorem criterion : (∃ A : M n,A≠0 ∧ ∀ g,R g A=A) ↔ e=δ := by
  refine ⟨?_,fun h => ⟨B,p.nz,p.fixedB h⟩⟩
  rintro ⟨A,ha,hf⟩
  obtain ⟨c,rfl⟩ := p.scalar hf
  have hc : c≠0 := fun h => ha (by rw [h,zero_smul])
  have he := hf s⁻¹
  rw [map_smul,p.line,smul_smul] at he
  have hh := smul_left_injective ℂ p.nz he
  exact p.sign_of_mul (mul_left_cancel₀ hc (hh.trans (mul_one c).symm))
set_option maxHeartbeats 1500000 in
theorem rank : Module.finrank ℂ (fixed R)=(if e=δ then 1 else 0) := by
  split
  · next h =>
      have he : fixed R=Submodule.span ℂ ({B}:Set (M n)) := by
        apply le_antisymm
        · intro x hx;obtain ⟨c,rfl⟩ := p.scalar (fixed_mem.mp hx)
          exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
        apply Submodule.span_le.mpr;rintro x (rfl : x=B);exact fixed_mem.mpr (p.fixedB h)
      rw [he];exact finrank_span_singleton p.nz
  next h =>
    have hz : fixed R=⊥ := by
      apply eq_bot_iff.mpr;intro x hx;change x=0;by_contra hn
      exact h (p.criterion.mp ⟨x,hn,fixed_mem.mp hx⟩)
    rw [hz];simp
end Pair
end LiuAsai
end

/- Trace -/
section
namespace LiuAsai
open Classical Matrix
variable {n : ℕ} {G : Type} [Group G] {H : Subgroup G} {s : G}
variable {t : H →* H} {u : H} {α : H →* M n} {B : M n} {δ e : ℂ}
variable {R : G →* Module.End ℂ (M n)}
set_option maxHeartbeats 1600000 in
theorem trace_rep (hn : 0<n) (g : M n →ₗ[ℂ] ℂ) :
    ∃ T : M n,∀ A,g A=trace (A*T) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T : M n := Matrix.of fun i j => g (single j i 1)
  refine ⟨T,fun A => ?_⟩
  induction A using Matrix.induction_on with
  | h_add x y hx hy => rw [map_add,add_mul,trace_add,hx,hy]
  | h_std_basis i j c =>
    rw [trace_single_mul]
    have he : (single i j c : M n)=c • single i j (1:ℂ) := by
      ext a b;simp [single_apply]
    rw [he,map_smul];rfl
set_option maxHeartbeats 1600000 in
noncomputable def encode (B : M n) : Module.End ℂ (M n) where
  toFun A := Aᵀ*B
  map_add' x y := by rw [transpose_add,add_mul]
  map_smul' c x := by rw [transpose_smul,Matrix.smul_mul];rfl
namespace Pair
variable (p : Pair H s t u α B δ e R)
include p
set_option maxHeartbeats 1600000 in
theorem trace_scalar (g : M n →ₗ[ℂ] ℂ) (hg : ∀ h C,g (α h⁻¹*C*α h)=g C) :
    ∃ c : ℂ,∀ C,g C=c*trace C := by
  obtain ⟨T,ht⟩ := trace_rep p.pos g
  have he (h : H) (C : M n) : trace (C*(T*α h))=trace (C*(α h*T)) := by
    have hx := hg h (α h*C)
    rw [←Matrix.mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul,ht,ht,trace_mul_cycle (α h) C T] at hx
    rw [trace_mul_comm (T*α h) C,Matrix.mul_assoc C (α h) T] at hx
    exact hx.symm
  have hc (h : H) : T*α h=α h*T := by
    ext i j;have hm := he h (single j i 1);simpa [trace_single_mul] using hm
  obtain ⟨c,rfl⟩ := p.schur T hc
  exact ⟨c,fun C => by rw [ht,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul]⟩
set_option maxHeartbeats 1600000 in
theorem dual_ne (f : M n →ₗ[ℂ] ℂ) (hf : f≠0) (hi : ∀ g A,f (R g A)=f A) : f B≠0 := by
  let g := f.comp (encode B)
  have he (h : H) (C : M n) : g (α h⁻¹*C*α h)=g C := by
    change f ((α h⁻¹*C*α h)ᵀ*B)=f (Cᵀ*B)
    rw [←p.conj,hi]
  obtain ⟨c,hc⟩ := p.trace_scalar g he
  have hn : c≠0 := by
    intro hz;apply hf;ext A
    obtain ⟨C,rfl⟩ := p.form_surj A
    change g C=0;rw [hc,hz,zero_mul]
  have h1 := hc 1;change f ((1:M n)ᵀ*B)=_ at h1
  rw [transpose_one,one_mul,trace_one,Fintype.card_fin] at h1
  rw [h1];exact mul_ne_zero hn (Nat.cast_ne_zero.mpr p.pos.ne')
end Pair
end LiuAsai
end

/- Dual -/
section
namespace LiuAsai
open Classical Matrix
variable {n : ℕ} {G : Type} [Group G] {H : Subgroup G} {s : G}
variable {t : H →* H} {u : H} {α : H →* M n} {B : M n} {δ e : ℂ}
variable {R : G →* Module.End ℂ (M n)}
namespace Pair
variable (p : Pair H s t u α B δ e R)
include p
set_option maxHeartbeats 1600000 in
theorem dual : (∃ f : M n →ₗ[ℂ] ℂ,f≠0 ∧ ∀ g A,f (R g A)=f A) ↔ e=δ := by
  constructor
  · rintro ⟨f,hf,hi⟩
    have he := hi s⁻¹ B
    rw [p.line,map_smul,smul_eq_mul] at he
    exact p.sign_of_mul (mul_right_cancel₀ (p.dual_ne f hf hi) (he.trans (one_mul _).symm))
  intro he
  let D : M n := ↑(p.unit.unit⁻¹)
  have hd : B*D=1 := p.unit.mul_val_inv
  let f : M n →ₗ[ℂ] ℂ := {
    toFun := fun A => trace (A*D)
    map_add' := by intro x y;rw [add_mul,trace_add]
    map_smul' := by intro c x;rw [Matrix.smul_mul,trace_smul];rfl }
  have hf (C : M n) : f (Cᵀ*B)=trace C := by
    change trace (Cᵀ*B*D)=_;rw [Matrix.mul_assoc,hd,mul_one,trace_transpose]
  refine ⟨f,?_,?_⟩
  · intro hz;have h1 := hf 1;rw [hz,LinearMap.zero_apply,trace_one,Fintype.card_fin] at h1
    exact (Nat.cast_ne_zero.mpr p.pos.ne') h1.symm
  apply all_g p.cover
  · intro h A
    obtain ⟨C,rfl⟩ := p.form_surj A
    rw [p.conj,hf,hf,trace_mul_cycle,←map_mul,mul_inv_cancel,map_one,one_mul]
  · intro A
    obtain ⟨C,rfl⟩ := p.form_surj A
    have hs : R s⁻¹ (Cᵀ*B)=B*C := by
      have hx := p.fixedB he s⁻¹;rw [p.rs] at hx
      rw [p.rs,Matrix.mul_assoc,transpose_mul,transpose_transpose,←Matrix.smul_mul,hx]
    rw [hs,hf];change trace (B*C*D)=_
    rw [trace_mul_cycle,show D*B=1 from p.unit.val_inv_mul,one_mul]
  intro g h hg hh A;rw [map_mul,mul_apply_eq_comp,hg,hh]
end Pair
end LiuAsai
end

/- Count -/
section
namespace LiuAsai
open Classical
variable {n d : ℕ} {G : Type} [Group G] {J : Subgroup G} {Φ : G}
variable {R : G →* Module.End ℂ (M n)} {L : Fin d → ℂ} {v : Fin d → M n}
set_option maxHeartbeats 1600000 in
theorem arith_fixed (hc : ∀ g : G,∃ h∈J,∃ j : ℤ,g=h*Φ^j)
    {A : M n} (hj : ∀ g∈J,R g A=A) (hf : R Φ⁻¹ A=A) : ∀ g,R g A=A := by
  have he : R Φ A=A := by
    calc
      _ = R Φ (R Φ⁻¹ A) := by rw [hf]
      _ = A := by rw [←mul_apply_eq_comp,←map_mul,mul_inv_cancel,map_one];rfl
  have hp (x : G) (hx : R x A=A) (m : ℕ) : R (x^m) A=A := by
    induction m with
    | zero => rw [pow_zero,map_one];rfl
    | succ m ih => rw [pow_succ,map_mul,mul_apply_eq_comp,hx,ih]
  intro g;obtain ⟨x,hx,j,rfl⟩ := hc g
  have hz : R (Φ^j) A=A := by
    cases j with
    | ofNat m => simpa using hp Φ he m
    | negSucc m => simpa [inv_pow] using hp Φ⁻¹ hf (m+1)
  rw [map_mul,mul_apply_eq_comp,hz,hj x hx]
set_option maxHeartbeats 1600000 in
theorem count (hc : ∀ g : G,∃ h∈J,∃ j : ℤ,g=h*Φ^j) (hl : LinearIndependent ℂ v)
    (hj : ∀ A,((∀ g∈J,R g A=A) ↔ A∈Submodule.span ℂ (Set.range v)))
    (hf : ∀ i,R Φ⁻¹ (v i)=L i • v i ∧ ‖L i‖=1) :
    Module.finrank ℂ (fixed R)=(Finset.univ.filter fun i => L i=1).card := by
  let w := v ∘ (Subtype.val : {i // L i=1} → Fin d)
  have hw : LinearIndependent ℂ w := hl.comp _ Subtype.val_injective
  have he : fixed R=Submodule.span ℂ (Set.range w) := by
    apply le_antisymm
    · intro A ha;have h := fixed_mem.mp ha
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        ((hj A).mp (fun g _ => h g))
      have hz : ∑ i,(c i*(L i-1)) • v i=0 := by
        simp only [mul_sub,mul_one,sub_smul,Finset.sum_sub_distrib]
        have hh := h Φ⁻¹
        simp only [map_sum,map_smul,(fun i => (hf i).1),smul_smul] at hh
        exact sub_eq_zero.mpr hh
      have hd := Fintype.linearIndependent_iff.mp hl _ hz
      apply Submodule.sum_mem;intro i _
      by_cases e : L i=1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,e⟩,rfl⟩)
      rw [(mul_eq_zero.mp (hd i)).resolve_right (sub_ne_zero.mpr e),zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply fixed_mem.mpr
    apply arith_fixed hc
    · exact (hj _).mpr (Submodule.subset_span ⟨i.val,rfl⟩)
    change R Φ⁻¹ (v i.val)=v i.val
    rw [(hf _).1,i.property,one_smul]
  rw [he,finrank_span_eq_card hw,Fintype.card_subtype]
end LiuAsai
end

/- Local -/
section
namespace LiuAsai
open Classical Matrix
open scoped Kronecker
variable {n N : ℕ} {e : ℂ}
set_option maxHeartbeats 1600000 in
abbrev FMat (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ
set_option maxHeartbeats 1600000 in
noncomputable def asai (a b : M n) (inert : Bool) : FMat n :=
  Matrix.of fun i j => if inert then a i.1 j.2*b i.2 j.1 else a i.1 j.1*b i.2 j.2
set_option maxHeartbeats 1600000 in
noncomputable def fac (a b : Fin n → ℂ) (e : ℂ) (inert : Bool) : FMat n :=
  if inert then e • asai (diagonal a) 1 true else asai (diagonal a) (diagonal b) false
set_option maxHeartbeats 1600000 in
theorem square_fac (a b : Fin n → ℂ) (he : sign e) (inert : Bool)
    (ha : ∀ i,‖a i‖=1 ∧ ‖b i‖=1) :
    ∃ D : Fin n × Fin n → ℂ,(∀ i,‖D i‖=1) ∧
      fac a b e inert * fac a b e inert=diagonal D := by
  cases inert with
  | false =>
    have hd : fac a b e false=(diagonal a ⊗ₖ diagonal b) := rfl
    rw [hd,diagonal_kronecker_diagonal,diagonal_mul_diagonal]
    exact ⟨_,fun i => by simp [(ha i.1).1,(ha i.2).2],rfl⟩
  | true =>
    have hd : fac a b e true=e • LiuAsaiFlip.twist (diagonal a) 1 := rfl
    rw [hd,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq_sign he,one_smul,LiuAsaiFlip.tt,
      mul_one,one_mul,diagonal_kronecker_diagonal]
    exact ⟨_,fun i => by simp [(ha i.1).1,(ha i.2).1],rfl⟩
set_option maxHeartbeats 1600000 in
theorem norm_eig (a b : Fin n → ℂ) (he : sign e) (inert : Bool) (ls : Fin N → ℂ)
    (ha : ∀ i,‖a i‖=1 ∧ ‖b i‖=1) (hn : ∀ i,ls i≠0)
    (hd : ∀ z : ℂ,(∏ i,(1-z*ls i))=det (1-z • fac a b e inert)) (i : Fin N) :
    ‖ls i‖=1 := by
  let T := fac a b e inert
  let z := (ls i)⁻¹
  have hz : det (1-z • T)=0 := by
    unfold T;rw [←hd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by unfold z;rw [inv_mul_cancel₀ (hn i),sub_self])
  obtain ⟨D,hD,hT⟩ := square_fac a b he inert ha
  have hdet : det ((1-z • T)*(1+z • T))=0 := by rw [det_mul,hz,zero_mul]
  have hm : (1-z • T)*(1+z • T)=1-(z*z) • diagonal D := by
    rw [sub_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    change 1+z • T-(z • T+(z*z) • (fac a b e inert*fac a b e inert))=_
    rw [hT];abel
  rw [hm,←diagonal_smul,←diagonal_one,diagonal_sub,det_diagonal,Finset.prod_eq_zero_iff] at hdet
  obtain ⟨j,_,hj⟩ := hdet
  have h1 : 1=(z*z)*D j := sub_eq_zero.mp hj
  have hr := congrArg norm h1
  rw [norm_one,norm_mul,hD,mul_one,norm_mul,←sq] at hr
  have hr' : ‖z‖=1 := (sq_eq_one_iff.mp hr.symm).resolve_right (by linarith [norm_nonneg z])
  simpa [z,norm_inv] using hr'
end LiuAsai
end

/- Euler -/
section
namespace LiuAsai
open Classical LiuAsaiEuler
set_option maxHeartbeats 2000000 in
theorem finish {N q h₀ h₁ d : ℕ} {m : ℕ → ℕ} (L : Fin d → ℂ)
    (eig : ∀ j, Fin (m j) → Fin N → ℂ) (A : Fin h₀ → ℂ) (C : Fin h₁ → ℂ)
    (hq : 1 < q) (hL : ∀ i, ‖L i‖ = 1) (hu : ∀ j x i, ‖eig j x i‖ = 1)
    (ha : ∀ i, ‖A i‖ < q) (hc : ∀ i, ‖C i‖ < q)
    (hg : (∀ l : ℕ, (0 < l →
                (∑ j ∈ Finset.Icc 1 l, if j ∣ l then
                  (j : ℂ) * ∑ x : Fin (m j), ∑ i, eig j x i ^ (l/j)
                 else 0) =
                (∑ i, A i ^ l) - (∑ i, C i ^ l) + ∑ i, ((q : ℂ) * L i) ^ l))) :
              let X := (PowerSeries.X : PowerSeries ℂ)
              let z := (q : ℂ)⁻¹
              let F : PowerSeries ℂ := PowerSeries.mk fun k =>
                PowerSeries.coeff k
                  (∏ j ∈ Finset.Icc 1 k, ∏ x : Fin (m j), ∏ i : Fin N,
                    (1 - PowerSeries.C (eig j x i) * X ^ j)⁻¹)
              let series := fun P : Polynomial ℂ => PowerSeries.mk fun i => P.coeff i

                ∃ P Q : Polynomial ℂ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
                  F * series Q = series P ∧ Polynomial.eval z P ≠ 0 ∧
                  Q.rootMultiplicity z = (Finset.univ.filter fun i => L i = 1).card := by
  intro X z F series
  let B := fun i => (q : ℂ) * L i
  have heig (j x i) : trim (eig j x i) = eig j x i := if_pos (hu j x i)
  have hs (P : Polynomial ℂ) : series P = (P : PowerSeries ℂ) := by
    apply PowerSeries.ext
    intro k
    unfold series
    rw [PowerSeries.coeff_mk,Polynomial.coeff_coe]
  have hQ : (block A * block B).coeff 0 = 1 := by
    rw [← Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coe_mul,map_mul,block_one,block_one,one_mul]
  refine ⟨block C,block A * block B,?_,hQ,?_,eval_block q hq C hc,?_⟩
  · rw [← Polynomial.coeff_coe,PowerSeries.coeff_zero_eq_constantCoeff,block_one]
  · have hF : F = euler eig := by simp only [euler,heig];rfl
    have hcut : cut eig 0 = 1 := by simp [cut]
    have H := rational eig eig 0 (fun _ _ => rfl) A C B (by simp only [heig];exact hg)
    rw [hF,hs,hs]
    simpa only [hcut,mul_one] using H
  · have hn : block A * block B ≠ 0 := by
      intro h
      rw [h,Polynomial.coeff_zero] at hQ
      exact zero_ne_one hQ
    rw [Polynomial.rootMultiplicity_mul hn,Polynomial.rootMultiplicity_eq_zero (show
      ¬ Polynomial.IsRoot (block A) z from eval_block q hq A ha),zero_add]
    simpa only [trim,hL,ite_true] using poles q hq L
end LiuAsai
end
