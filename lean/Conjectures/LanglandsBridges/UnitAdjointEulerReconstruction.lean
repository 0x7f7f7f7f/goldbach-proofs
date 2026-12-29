import Mathlib

section
namespace UnitEuler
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

def fixed {Γ I : Type} [Group Γ] {r : ℕ} (σ : Γ →* Equiv.Perm I)
    (t : Γ → I → (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ)) (i : I) :=
  Submodule.span ℂ {v : Fin r → ℂ | ∀ x : Γ, σ x i = i → t x i v = v}

end
end UnitEuler
end

section
namespace UnitEuler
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

end UnitEuler
end

section
namespace UnitEuler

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

end UnitEuler
end

section
namespace UnitEuler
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

theorem block_degree {h : ℕ} (f : Fin h → ℂ) : (block f).natDegree ≤ h := by
  unfold block
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin h, 1 := by
      apply Finset.sum_le_sum
      intro i _
      unfold lin
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    _ = _ := by simp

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

end UnitEuler
end

section
namespace UnitEuler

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

end UnitEuler
end

section
namespace UnitEuler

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

end UnitEuler
end

section
namespace UnitEuler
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

end UnitEuler
end

section
namespace UnitEuler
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

theorem eval_cut (q : ℕ) (hq : 1 < q) {N : ℕ} {m : ℕ → ℕ}
    (a : ∀ d, Fin (m d) → Fin N → ℂ) (D : ℕ) :
    Polynomial.eval (q : ℂ)⁻¹ (cut a D) ≠ 0 := by
  simp only [cut,eval_prod,Finset.prod_ne_zero_iff]
  intro d hd v _ i _
  have hd' : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
  apply eval_single_ne q hq
  refine lt_of_le_of_lt ?_ (one_lt_pow₀ (show 1 < (q : ℝ) by exact_mod_cast hq) hd')
  unfold trim
  split
  · exact le_of_eq (by assumption)
  · simp

end UnitEuler
end

section
namespace UnitEuler

variable {Γ I : Type} [Group Γ] {r : ℕ}
    (σ : Γ →* Equiv.Perm I) (t : Γ → I → (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))

private theorem extend_fixed (htrans : ∀ i j, ∃ x : Γ, σ x i = j)
    (hmul : ∀ x y i v, t (x*y) i v = t x (σ y i) (t y i v))
    (i : I) (a : Fin r → ℂ) (ha : ∀ x, σ x i = i → t x i a = a) :
    ∃ w : I → Fin r → ℂ, w i = a ∧ ∀ x j, t x j (w j) = w (σ x j) := by
  choose g hg using htrans i
  have he (x y : Γ) (h : σ x i = σ y i) : t x i a = t y i a := by
    have hz : σ (y⁻¹ * x) i = i := by
      rw [map_mul, Equiv.Perm.mul_apply, h, map_inv, ← Equiv.Perm.mul_apply, inv_mul_cancel]
      rfl
    calc
      t x i a = t (y*(y⁻¹*x)) i a := by rw [mul_inv_cancel_left]
      _ = t y i a := by rw [hmul, hz, ha _ hz]
  refine ⟨fun j => t (g j) i a, ha _ (hg i), ?_⟩
  intro x j
  have eq := he (x*g j) (g (σ x j)) (by rw [map_mul, Equiv.Perm.mul_apply, hg, hg])
  rw [hmul, hg] at eq
  exact eq

private theorem fixed_of_gen (H : Subgroup Γ) (u : Γ)
    (hmul : ∀ x y i v, t (x*y) i v = t x (σ y i) (t y i v))
    (hgen : ∀ x : Γ, ∃ g ∈ H, ∃ l : ℤ, x = g*u^l)
    (w : I → Fin r → ℂ) (hw : ∀ x ∈ H, ∀ i, t x i (w i) = w (σ x i))
    (hu : ∀ i, t u i (w i) = w (σ u i)) :
    ∀ x i, t x i (w i) = w (σ x i) := by
  let P := fun x : Γ => ∀ i, t x i (w i) = w (σ x i)
  have hone : P 1 := hw 1 H.one_mem
  have hmul' {x y} (hx : P x) (hy : P y) : P (x*y) := by
    intro i
    rw [hmul, hy, hx, map_mul, Equiv.Perm.mul_apply]
  have hi : P u⁻¹ := by
    intro i
    apply (t u (σ u⁻¹ i)).injective
    rw [← hmul, hu, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]
    exact hone i
  intro x
  obtain ⟨g,hg,l,rfl⟩ := hgen x
  exact hmul' (hw g hg) (zpow_induction_left (P := P) hone (fun _ => hmul' hu)
    (fun _ => hmul' hi) l)

set_option maxHeartbeats 800000 in
theorem fixed_dim {Γ I : Type} [Group Γ] [Fintype I] {r h : ℕ}
    (σ : Γ →* Equiv.Perm I) (t : Γ → I → (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))
    (H : Subgroup Γ) (u : Γ)
    (L : Fin h → ℂ) (v : Fin h → I → Fin r → ℂ)
    (htrans : ∀ i j, ∃ x : Γ, σ x i = j)
    (hmul : ∀ x y i v, t (x*y) i v = t x (σ y i) (t y i v))
    (hgen : ∀ x : Γ, ∃ g ∈ H, ∃ l : ℤ, x = g*u^l)
    (hli : LinearIndependent ℂ v)
    (hinv : ∀ w : I → Fin r → ℂ, ((∀ x ∈ H, ∀ i, t x i (w i) = w (σ x i)) ↔
      w ∈ Submodule.span ℂ (Set.range v)))
    (heig : ∀ j i, t u i (v j i) = L j • v j (σ u i)) (i : I) :
    Module.finrank ℂ ↥(fixed σ t i) = (Finset.univ.filter fun j => L j = 1).card := by
  classical
  let J := {j : Fin h // L j = 1}
  let b : J → Fin r → ℂ := fun j => v j.val i
  have hj (j : J) : ∀ x l, t x l (v j.val l) = v j.val (σ x l) := by
    apply fixed_of_gen σ t H u hmul hgen
    · exact (hinv _).mpr (Submodule.subset_span (Set.mem_range_self _))
    · intro l
      rw [heig, j.property, one_smul]
  have hbi : LinearIndependent ℂ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hall : ∑ j : J, c j • v j.val = 0 := by
      funext l
      obtain ⟨x, rfl⟩ := htrans i l
      have hh := congrArg (t x i) hc
      simp only [b, map_sum, map_smul, hj, map_zero] at hh
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using hh
    exact Fintype.linearIndependent_iff.mp (hli.comp (fun j : J => j.val) Subtype.val_injective)
      c hall
  have hs : fixed σ t i = Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro a ha
      obtain ⟨w,hwi,hw⟩ := extend_fixed σ t htrans hmul i a ha
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        ((hinv w).mp (fun x _ => hw x))
      have he : (∑ j, (c j * L j) • v j) = w := by
        funext l
        obtain ⟨p,rfl⟩ := (σ u).surjective l
        have hwp := hw u p
        rw [← hc] at hwp
        simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, heig] at hwp
        rw [← hc]
        simpa only [Finset.sum_apply, Pi.smul_apply, mul_smul] using hwp
      have hz : (∑ j, (c j * (L j - 1)) • v j) = 0 := by
        simp only [mul_sub, mul_one, sub_smul, Finset.sum_sub_distrib, he, hc, sub_self]
      have hm := Fintype.linearIndependent_iff.mp hli _ hz
      rw [← hwi, ← hc, Finset.sum_apply]
      apply Submodule.sum_mem
      intro j _
      rw [Pi.smul_apply]
      by_cases h : L j = 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩)
      · have h0 : c j = 0 := (mul_eq_zero.mp (hm j)).resolve_right (sub_ne_zero.mpr h)
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Submodule.subset_span
      intro x hx
      exact (hj j x i).trans (congrArg (v j.val) hx)
  rw [hs, finrank_span_eq_card hbi]
  exact Fintype.card_subtype (fun j => L j = 1)

end UnitEuler
end

section
namespace UnitEuler

theorem reconstruct (F : PowerSeries ℂ) (P Q R S : Polynomial ℂ) (B N limit : ℕ)
    (hPQ : F * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ)) (hq : Q.coeff 0 = 1)
    (hp : P.natDegree ≤ B) (hq' : Q.natDegree ≤ N) (hr : R.natDegree ≤ B)
    (hs : S.natDegree ≤ N) (hl : B + N ≤ limit)
    (he : ∀ j : ℕ, j ≤ limit → PowerSeries.coeff j (F * (S : PowerSeries ℂ)) = R.coeff j) :
    F * (S : PowerSeries ℂ) = (R : PowerSeries ℂ) := by
  have hcross : F * (S : PowerSeries ℂ) * Q = ((P*S : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_mul, ← hPQ, mul_right_comm]
  have hpoly : P*S = R*Q := by
    ext j
    by_cases hj : j ≤ limit
    · rw [← Polynomial.coeff_coe (P*S), ← hcross, PowerSeries.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro e he'
      have hsum : e.1 + e.2 = j := by simpa using he'
      have hle : e.1 ≤ j := (Nat.le_add_right _ _).trans_eq hsum
      rw [he e.1 (hle.trans hj), Polynomial.coeff_coe]
    · have hps : (P*S).natDegree < j :=
        lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hs))
          (lt_of_le_of_lt hl (not_le.mp hj))
      have hrq : (R*Q).natDegree < j :=
        lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hr hq'))
          (lt_of_le_of_lt hl (not_le.mp hj))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hps, Polynomial.coeff_eq_zero_of_natDegree_lt hrq]
  have hne : (Q : PowerSeries ℂ) ≠ 0 := by
    intro h
    rw [← Polynomial.coeff_coe Q, h, map_zero] at hq
    exact zero_ne_one hq
  apply mul_right_cancel₀ hne
  rw [hcross, hpoly, Polynomial.coe_mul]

end UnitEuler
end

theorem Conjectures.LanglandsBridges.UnitAdjointEulerReconstruction : (by
  classical
  exact
    ∀ (q N g B : ℕ) (m : ℕ → ℕ)
      (a b : ∀ d : ℕ, Fin (m d) → Fin N → ℂ),
      (1 < q → 0 < N →
      (∃ d₀ : ℕ, ∀ d, (d₀ ≤ d → a d = b d)) →
      let unit := fun x : ℂ => if ‖x‖ = 1 then x else 0
      let z := (q : ℂ)⁻¹
      let X := (PowerSeries.X : PowerSeries ℂ)
      let F : PowerSeries ℂ := PowerSeries.mk fun j =>
        PowerSeries.coeff j
          (∏ d ∈ Finset.Icc 1 j, ∏ v : Fin (m d), ∏ i : Fin N,
            (1 - PowerSeries.C (unit (a d v i)) * X^d)⁻¹)
      let series := fun P : Polynomial ℂ => PowerSeries.mk fun i => P.coeff i
      let short := N * (2*g + 2*B)
      let limit := N * (2*g + 2*B + 3)
      ∀ (Γ I : Type) [Group Γ] [Fintype I] [Nonempty I]
        (r : ℕ) (σ : Γ →* Equiv.Perm I)
        (t : Γ → I → (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))
        (H : Subgroup Γ) (u : Γ),
        (Fintype.card I * r = N →
        (∀ i j, ∃ x : Γ, σ x i = j) →
        (∀ x y i v, t (x*y) i v = t x (σ y i) (t y i v)) →
        (∀ x : Γ, ∃ h ∈ H, ∃ l : ℤ, x = h*u^l) →
        let fixed := fun i : I => Submodule.span ℂ {v : Fin r → ℂ |
          ∀ x : Γ, (σ x i = i → t x i v = v)}
        let V := I → Fin r → ℂ
        let inv := fun w : V => ∀ x ∈ H, ∀ i, t x i (w i) = w (σ x i)
        ∀ (h₀ h₁ h₂ : ℕ) (A : Fin h₀ → ℂ) (C : Fin h₁ → ℂ)
          (L : Fin h₂ → ℂ) (v : Fin h₂ → V),
          (h₀ ≤ N → h₂ ≤ N → h₁ ≤ short →
          (∀ i, ‖A i‖ < q) → (∀ i, ‖C i‖ < q) →
          LinearIndependent ℂ v →
          (∀ w : V, (inv w ↔ w ∈ Submodule.span ℂ (Set.range v))) →
          (∀ j i, t u i (v j i) = L j • v j (σ u i)) →
          (∀ n : ℕ, (0 < n →
            (∑ d ∈ Finset.Icc 1 n, if d ∣ n then
              (d : ℂ) * ∑ x : Fin (m d), ∑ i : Fin N, unit (b d x i) ^ (n/d)
             else 0) =
            (∑ i, A i ^ n) - (∑ i, C i ^ n) + ∑ i, ((q : ℂ) * unit (L i)) ^ n)) →
          ∃ P Q : Polynomial ℂ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
            F * series Q = series P ∧ Polynomial.eval z P ≠ 0 ∧
            (∀ i : I, Q.rootMultiplicity z = Module.finrank ℂ ↥(fixed i)) ∧
            (a = b →
              P.natDegree ≤ short ∧ Q.natDegree ≤ 2*N ∧
              ∀ R S : Polynomial ℂ,
                (R.natDegree ≤ short → S.natDegree ≤ 2*N → S.coeff 0 = 1 →
                (∀ j : ℕ, (j ≤ limit → PowerSeries.coeff j (F * series S) = R.coeff j)) →
                F * series S = series R)))))) := by
  classical
  intro q N g B m a b hq _hN htail unit z X F series short limit Γ I _ _ _ r σ t H u
    _hN' htrans hmul hgen fixed V inv h₀ h₁ h₂ A C L v h₀N h₂N h₁S hA hC hli hinv heig htrace
  obtain ⟨D₀, hD₀⟩ := htail
  let D := if a = b then 0 else D₀
  have hD (d : ℕ) (hd : D < d) : a d = b d := by
    by_cases he : a = b
    · rw [he]
    · rw [show D = D₀ from ite_eq_right he] at hd
      exact hD₀ d hd.le
  let E := fun i => (q : ℂ) * UnitEuler.trim (L i)
  let P := UnitEuler.block C * UnitEuler.cut b D
  let Q := UnitEuler.block A * UnitEuler.block E * UnitEuler.cut a D
  have hp : P.coeff 0 = 1 := by
    rw [← Polynomial.constantCoeff_coe]
    unfold P
    rw [Polynomial.coe_mul, map_mul, UnitEuler.block_one, UnitEuler.cut_one, one_mul]
  have hq0 : Q.coeff 0 = 1 := by
    rw [← Polynomial.constantCoeff_coe]
    unfold Q
    rw [Polynomial.coe_mul, Polynomial.coe_mul, map_mul, map_mul,
      UnitEuler.block_one, UnitEuler.block_one, UnitEuler.cut_one, one_mul, one_mul]
  have hrat : F * (Q : PowerSeries ℂ) = (P : PowerSeries ℂ) :=
    UnitEuler.rational a b D hD A C E htrace
  have hser (p : Polynomial ℂ) : series p = (p : PowerSeries ℂ) :=
    (Polynomial.coe_def p).symm
  refine ⟨P,Q,hp,hq0,by rw [hser,hser,hrat],?_,?_,?_⟩
  · unfold P
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (UnitEuler.eval_block q hq C hC) (UnitEuler.eval_cut q hq b D)
  · intro i
    have nQ : Q ≠ 0 := by intro e; simp [e] at hq0
    have nAB : UnitEuler.block A * UnitEuler.block E ≠ 0 := left_ne_zero_of_mul nQ
    have mA : (UnitEuler.block A).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (UnitEuler.eval_block q hq A hA)
    have mD : (UnitEuler.cut a D).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (UnitEuler.eval_cut q hq a D)
    unfold Q
    rw [Polynomial.rootMultiplicity_mul nQ, Polynomial.rootMultiplicity_mul nAB, mD, mA,
      zero_add, add_zero]
    exact (UnitEuler.poles q hq L).trans
      (UnitEuler.fixed_dim σ t H u L v htrans hmul hgen hli hinv heig i).symm
  · intro he
    have hD0 : D = 0 := ite_eq_left he
    have hps : P.natDegree ≤ short := by
      have e : P = UnitEuler.block C := by simp [P, hD0, UnitEuler.cut]
      rw [e]
      exact (UnitEuler.block_degree C).trans h₁S
    have hqs : Q.natDegree ≤ 2*N := by
      have e : Q = UnitEuler.block A * UnitEuler.block E := by simp [Q, hD0, UnitEuler.cut]
      rw [e]
      refine Polynomial.natDegree_mul_le.trans ?_
      have := UnitEuler.block_degree A
      have := UnitEuler.block_degree E
      omega
    refine ⟨hps,hqs,?_⟩
    intro R S hr hs _hsc heq
    rw [hser,hser]
    have hbound : short + 2*N ≤ limit := by
      unfold short limit
      rw [Nat.mul_add N (2*g+2*B) 3]
      omega
    rw [hser] at heq
    exact UnitEuler.reconstruct F P Q R S short (2*N) limit hrat hq0 hps hqs hr hs hbound heq
