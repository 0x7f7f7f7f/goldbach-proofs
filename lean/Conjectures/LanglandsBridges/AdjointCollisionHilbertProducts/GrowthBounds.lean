import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreSet
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreGraph
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Subeigen
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PathCounts
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Adjoin

noncomputable section
open ACG EIC

namespace Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts

private theorem table_mass_le_65 :
    ∀ z ∈ Subeig.table, Subeig.mass Subeig.table z.1 ≤ 65 := by
  decide +kernel

private theorem all_mass_le_65 (x : Letter) :
    Subeig.mass Subeig.table x ≤ 65 := by
  by_cases h : ∃ z ∈ Subeig.table, z.1 = x
  · obtain ⟨z, hz, rfl⟩ := h
    exact table_mass_le_65 z hz
  · rw [Subeig.mass_absent Subeig.table x h]
    omega

private theorem toral_mass_sum :
    390 ≤ ∑ k : Fin 8, Subeig.mass Subeig.table (Sum.inr k) := by
  decide +kernel

open scoped Classical

private def coreVec (i : ↥core) : ℝ :=
  (Subeig.mass Subeig.table i.val : ℝ)

private theorem coreVec_nonneg (i : ↥core) : 0 ≤ coreVec i :=
  Nat.cast_nonneg _

private theorem coreVec_le_65 (i : ↥core) : coreVec i ≤ 65 :=
  Nat.cast_le.mpr (all_mass_le_65 i.val)

private theorem sum_coreVec_ge : (390 : ℝ) ≤ ∑ i : ↥core, coreVec i := by
  let emb : Fin 8 ↪ ↥core :=
    ⟨fun k => ⟨Sum.inr k, mem_core.mpr (by change (0 : ℤ).natAbs ≤ 23; omega)⟩,
      fun a b h => Sum.inr.inj (congrArg Subtype.val h)⟩
  calc
    (390 : ℝ) ≤ (∑ k : Fin 8, Subeig.mass Subeig.table (Sum.inr k) : ℕ) :=
      Nat.cast_le.mpr toral_mass_sum
    _ = ∑ k : Fin 8, coreVec (emb k) := by
      rw [Nat.cast_sum]
      rfl
    _ = ∑ i ∈ Finset.univ.map emb, coreVec i := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ i : ↥core, coreVec i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => coreVec_nonneg i)

private theorem matN_nonneg {A : Type} [DecidableEq A] (N : A → A → Prop)
    (J : Finset A) (i j : ↥J) : 0 ≤ matN N J i j := by
  dsimp [matN]
  split_ifs <;> norm_num

private theorem matN_pow_nonneg {A : Type} [DecidableEq A] (N : A → A → Prop)
    (J : Finset A) (m : ℕ) (i j : ↥J) : 0 ≤ (matN N J ^ m) i j := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (matN_nonneg N J k j)

private theorem core_mulVec_step (i : ↥core) :
    40 * coreVec i ≤ (matN Std core).mulVec coreVec i := by
  have hmul := Subeig.mul_eq Subeig.table
    (fun z hz => mem_core.mpr (Subeig.valid z hz)) i
  change (matN Std core).mulVec coreVec i = (Subeig.bound Subeig.table i.val : ℝ) at hmul
  rw [hmul]
  exact Subeig.cast_bound (Subeig.all_rows i.val)

private theorem core_pow_mulVec_ge (m : ℕ) (i : ↥core) :
    (40 : ℝ) ^ m * coreVec i ≤ ((matN Std core ^ m).mulVec coreVec) i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (matN Std core) m, ← Matrix.mulVec_mulVec]
    change (40 : ℝ) ^ (m + 1) * coreVec i ≤
      ∑ j : ↥core, matN Std core i j * ((matN Std core ^ m).mulVec coreVec) j
    calc
      (40 : ℝ) ^ (m + 1) * coreVec i
        = (40 : ℝ) ^ m * (40 * coreVec i) := by rw [pow_succ]; ring
      _ ≤ (40 : ℝ) ^ m * ((matN Std core).mulVec coreVec i) :=
        mul_le_mul_of_nonneg_left (core_mulVec_step i) (by positivity)
      _ = ∑ j : ↥core, matN Std core i j * ((40 : ℝ) ^ m * coreVec j) := by
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : ↥core, matN Std core i j * ((matN Std core ^ m).mulVec coreVec) j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ih j) (matN_nonneg Std core i j)

theorem twelve_pow_le_numN_univ {n : ℕ} (hn : 0 < n) :
    (12 : ℝ) ^ n ≤ (numN Std Finset.univ n : ℝ) := by
  have hmono : (numN Std core n : ℝ) ≤ (numN Std Finset.univ n : ℝ) :=
    Nat.cast_le.mpr (numN_mono Std (Finset.subset_univ core) n)
  refine le_trans ?_ hmono
  rcases n with _ | m
  · omega
  · rcases m with _ | k
    · have h1 : (numN Std core 1 : ℝ) = (core.card : ℝ) := by
        rw [numN_eq Std core 0]
        simp only [pow_zero, Matrix.one_apply]
        simp
      rw [pow_one, h1, core_card]
      norm_num
    · have h65 : (12 : ℝ) ^ (k + 2) * 65 ≤ (numN Std core (k + 2) : ℝ) * 65 := by
        calc
          (12 : ℝ) ^ (k + 2) * 65 = 9360 * (12 : ℝ) ^ k := by
            rw [pow_succ, pow_succ]; ring
          _ ≤ 15600 * (40 : ℝ) ^ k := by
            have hpow : (12 : ℝ) ^ k ≤ (40 : ℝ) ^ k :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) k
            have hpos : (0 : ℝ) ≤ (40 : ℝ) ^ k := by positivity
            linarith
          _ = 390 * (40 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ (∑ i : ↥core, coreVec i) * (40 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right sum_coreVec_ge (by positivity)
          _ = ∑ i : ↥core, (40 : ℝ) ^ (k + 1) * coreVec i := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i : ↥core, ((matN Std core ^ (k + 1)).mulVec coreVec) i :=
            Finset.sum_le_sum fun i _ => core_pow_mulVec_ge (k + 1) i
          _ = ∑ i : ↥core, ∑ j : ↥core, (matN Std core ^ (k + 1)) i j * coreVec j := rfl
          _ ≤ ∑ i : ↥core, ∑ j : ↥core, (matN Std core ^ (k + 1)) i j * 65 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (coreVec_le_65 j)
                (matN_pow_nonneg Std core (k + 1) i j)
          _ = (numN Std core (k + 2) : ℝ) * 65 := by
            rw [numN_eq Std core (k + 1), Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      linarith

theorem sqrt_bound_le_twelve : Real.sqrt (7562 / 58) ≤ 12 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

theorem sqrt_bound_pow_le_of_twelve {a : ℕ → ℕ}
    (ha : ∀ n, 0 < n → (12 : ℝ) ^ n ≤ (a n : ℝ)) {n : ℕ} (hn : 0 < n) :
    (Real.sqrt (7562 / 58)) ^ n ≤ (a n : ℝ) :=
  le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_bound_le_twelve n) (ha n hn)

private def NonnegPoly (p : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

private theorem nonnegPoly_zero : NonnegPoly 0 := fun _ => by simp

private theorem nonnegPoly_one : NonnegPoly 1 := fun k => by
  rw [Polynomial.coeff_one]
  split_ifs <;> norm_num

private theorem nonnegPoly_X_pow (d : ℕ) : NonnegPoly (Polynomial.X ^ d) := fun k => by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

private theorem nonnegPoly_add {p q : Polynomial ℝ}
    (hp : NonnegPoly p) (hq : NonnegPoly q) : NonnegPoly (p + q) := fun k => by
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp k) (hq k)

private theorem nonnegPoly_mul {p q : Polynomial ℝ}
    (hp : NonnegPoly p) (hq : NonnegPoly q) : NonnegPoly (p * q) := fun k => by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private theorem nonnegPoly_pow {p : Polynomial ℝ} (hp : NonnegPoly p) (m : ℕ) :
    NonnegPoly (p ^ m) := by
  induction m with
  | zero => exact nonnegPoly_one
  | succ m ih => rw [pow_succ]; exact nonnegPoly_mul ih hp

private theorem nonnegPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact nonnegPoly_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact nonnegPoly_add (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem nonnegPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact nonnegPoly_one
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact nonnegPoly_mul (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem coeff_mul_pow_le_eval {p : Polynomial ℝ} (hp : NonnegPoly p)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    p.coeff n * u ^ n ≤ p.eval u := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases hn : n ∈ p.support
  · exact Finset.single_le_sum
      (fun k _ => mul_nonneg (hp k) (pow_nonneg hu k)) hn
  · rw [Polynomial.mem_support_iff, not_not] at hn
    rw [hn, zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (pow_nonneg hu k)

private def pbwPolyFactor (n : ℕ) (l : ℕ → ℕ) (d : ℕ) : Polynomial ℝ :=
  if d % 2 = 1 then (1 + Polynomial.X ^ d) ^ (l d)
  else (∑ j ∈ Finset.range (n + 1), (Polynomial.X ^ d) ^ j) ^ (l d)

private theorem nonnegPoly_pbwPolyFactor (n : ℕ) (l : ℕ → ℕ) (d : ℕ) :
    NonnegPoly (pbwPolyFactor n l d) := by
  unfold pbwPolyFactor
  split_ifs
  · exact nonnegPoly_pow (nonnegPoly_add nonnegPoly_one (nonnegPoly_X_pow d)) (l d)
  · refine nonnegPoly_pow (nonnegPoly_sum _ _ fun j _ => ?_) (l d)
    exact nonnegPoly_pow (nonnegPoly_X_pow d) j

private def polyToPS : Polynomial ℝ →+* PowerSeries ℝ :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

private theorem coeff_polyToPS (p : Polynomial ℝ) (n : ℕ) :
    PowerSeries.coeff n (polyToPS p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, Polynomial.coeff_add]
  | monomial m c =>
    dsimp [polyToPS]
    rw [Polynomial.eval₂_monomial, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]

private theorem eval_pbwPolyFactor_le (n : ℕ) (l : ℕ → ℕ) {d : ℕ} (hd : 1 ≤ d)
    {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    (pbwPolyFactor n l d).eval u ≤ Real.exp (2 * (l d : ℝ) * u ^ d) := by
  have hv0 : 0 ≤ u ^ d := pow_nonneg hu0 d
  have hv1 : u ^ d ≤ u := by
    rcases d with _ | d'
    · omega
    · rw [pow_succ']
      have h1 : u ^ d' ≤ 1 := pow_le_one₀ hu0 (by linarith)
      nlinarith
  have hv2 : u ^ d ≤ 1 / 2 := le_trans hv1 hu2
  unfold pbwPolyFactor
  split_ifs with hodd
  · rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hbase : 1 + u ^ d ≤ Real.exp (2 * u ^ d) := by
      have h1 : 1 + u ^ d ≤ 1 + 2 * u ^ d := by linarith
      have h2 : 1 + 2 * u ^ d ≤ Real.exp (2 * u ^ d) := by
        simpa [add_comm] using Real.add_one_le_exp (2 * u ^ d)
      exact le_trans h1 h2
    calc
      (1 + u ^ d) ^ l d ≤ (Real.exp (2 * u ^ d)) ^ l d :=
        pow_le_pow_left₀ (by linarith) hbase (l d)
      _ = Real.exp (2 * (l d : ℝ) * u ^ d) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  · rw [Polynomial.eval_pow]
    change ((Polynomial.evalRingHom u)
        (∑ j ∈ Finset.range (n + 1), (Polynomial.X ^ d) ^ j)) ^ (l d) ≤ _
    rw [map_sum]
    have hgeom : (∑ j ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom u) ((Polynomial.X ^ d) ^ j)) ≤
        1 + 2 * u ^ d := by
      have hsimp : (∑ j ∈ Finset.range (n + 1),
          (Polynomial.evalRingHom u) ((Polynomial.X ^ d) ^ j)) =
          ∑ j ∈ Finset.range (n + 1), (u ^ d) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hsimp]
      have hmul : (∑ j ∈ Finset.range (n + 1), (u ^ d) ^ j) * (1 - u ^ d) ≤
          (1 + 2 * u ^ d) * (1 - u ^ d) := by
        have hgs := mul_neg_geom_sum (u ^ d) (n + 1)
        have hpow_nn : 0 ≤ (u ^ d) ^ (n + 1) := pow_nonneg hv0 (n + 1)
        have h1 : (∑ j ∈ Finset.range (n + 1), (u ^ d) ^ j) * (1 - u ^ d) =
            1 - (u ^ d) ^ (n + 1) := by linarith
        rw [h1]
        nlinarith
      have hpos : 0 < 1 - u ^ d := by linarith
      exact le_of_mul_le_mul_right hmul hpos
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom u) ((Polynomial.X ^ d) ^ j) := by
      refine Finset.sum_nonneg fun j _ => ?_
      change 0 ≤ Polynomial.eval u ((Polynomial.X ^ d) ^ j)
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      exact pow_nonneg hv0 j
    have hbase : (∑ j ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom u) ((Polynomial.X ^ d) ^ j)) ≤ Real.exp (2 * u ^ d) := by
      refine le_trans hgeom ?_
      simpa [add_comm] using Real.add_one_le_exp (2 * u ^ d)
    calc
      (∑ j ∈ Finset.range (n + 1),
          (Polynomial.evalRingHom u) ((Polynomial.X ^ d) ^ j)) ^ l d
        ≤ (Real.exp (2 * u ^ d)) ^ l d :=
          pow_le_pow_left₀ hsum_nn hbase (l d)
      _ = Real.exp (2 * (l d : ℝ) * u ^ d) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 := h0 a (Finset.mem_cons_self a s)
    have hale := hle a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons.mpr (Or.inr hi))
    have hsle := ih (fun i hi => h0 i (Finset.mem_cons.mpr (Or.inr hi)))
      (fun i hi => hle i (Finset.mem_cons.mpr (Or.inr hi)))
    exact mul_le_mul hale hsle hs0 (le_trans ha0 hale)

theorem limsup_l_ge_sqrt {a l : ℕ → ℕ}
    (ha12 : ∀ n, 0 < n → (12 : ℝ) ^ n ≤ (a n : ℝ))
    (hpbw : ∀ n, (a n : ℝ) = PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
        else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)))
    (x : ℝ) (hx0 : 0 ≤ x) (hx : x < Real.sqrt (7562 / 58)) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ x ^ n < (l n : ℝ) := by
  by_contra hno
  have hno' : ∀ n : ℕ, N < n → (l n : ℝ) ≤ x ^ n := by
    intro n hn
    by_contra hlt
    exact hno ⟨n, hn, lt_of_not_ge hlt⟩
  have hx_lt : x < 229 / 20 := by
    refine lt_of_lt_of_le hx ?_
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  let u : ℝ := 2 / 23
  have hu0 : 0 ≤ u := by norm_num [u]
  have hu2 : u ≤ 1 / 2 := by norm_num [u]
  have hxu_nn : 0 ≤ x * u := mul_nonneg hx0 hu0
  have hxu_le : x * u ≤ 229 / 230 := by
    dsimp [u]
    linarith
  let C : ℝ := ∑ d ∈ Finset.Icc 1 N, 2 * (l d : ℝ) * u ^ d
  have hbound : ∀ n : ℕ, N < n → (24 / 23 : ℝ) ^ n ≤ Real.exp (C + 460) := by
    intro n hnN
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N) hnN
    let P : Polynomial ℝ := ∏ d ∈ Finset.Icc 1 n, pbwPolyFactor n l d
    have hP_nn : NonnegPoly P :=
      nonnegPoly_prod _ _ fun d _ => nonnegPoly_pbwPolyFactor n l d
    have hP_coeff : P.coeff n = (a n : ℝ) := by
      rw [← coeff_polyToPS P n, hpbw n]
      congr 1
      dsimp [P]
      rw [map_prod]
      refine Finset.prod_congr rfl fun d _ => ?_
      dsimp [pbwPolyFactor]
      have hX : polyToPS Polynomial.X = PowerSeries.X := by
        simp [polyToPS]
      split_ifs
      · rw [map_pow, map_add, map_one, map_pow, hX]
      · rw [map_pow, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_pow, map_pow, hX]
    have h1 : (24 / 23 : ℝ) ^ n ≤ P.coeff n * u ^ n := by
      rw [hP_coeff]
      have h24 : (24 / 23 : ℝ) = 12 * u := by norm_num [u]
      rw [h24, mul_pow]
      exact mul_le_mul_of_nonneg_right (ha12 n hn0) (pow_nonneg hu0 n)
    have h2 : P.coeff n * u ^ n ≤ P.eval u := coeff_mul_pow_le_eval hP_nn n hu0
    have h3 : P.eval u ≤ Real.exp (∑ d ∈ Finset.Icc 1 n, 2 * (l d : ℝ) * u ^ d) := by
      dsimp [P]
      rw [Polynomial.eval_prod]
      calc
        (∏ d ∈ Finset.Icc 1 n, Polynomial.eval u (pbwPolyFactor n l d))
          ≤ ∏ d ∈ Finset.Icc 1 n, Real.exp (2 * (l d : ℝ) * u ^ d) := by
            refine prod_le_prod_real (Finset.Icc 1 n) _ _ (fun d _ => ?_) (fun d hd => ?_)
            · exact le_trans (mul_nonneg (nonnegPoly_pbwPolyFactor n l d 0) (by norm_num))
                (coeff_mul_pow_le_eval (nonnegPoly_pbwPolyFactor n l d) 0 hu0)
            · exact eval_pbwPolyFactor_le n l (Finset.mem_Icc.mp hd).1 hu0 hu2
        _ = Real.exp (∑ d ∈ Finset.Icc 1 n, 2 * (l d : ℝ) * u ^ d) :=
          (Real.exp_sum _ _).symm
    have h4 : (∑ d ∈ Finset.Icc 1 n, 2 * (l d : ℝ) * u ^ d) ≤ C + 460 := by
      have hsplit : Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_Icc] at hd1 hd2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      change C + ∑ d ∈ Finset.Icc (N + 1) n, 2 * (l d : ℝ) * u ^ d ≤ C + 460
      refine add_le_add_right ?_ C
      calc
        (∑ d ∈ Finset.Icc (N + 1) n, 2 * (l d : ℝ) * u ^ d)
          ≤ ∑ d ∈ Finset.Icc (N + 1) n, 2 * (229 / 230 : ℝ) ^ d := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdN : N < d := by
              have := (Finset.mem_Icc.mp hd).1
              omega
            have hld : (l d : ℝ) ≤ x ^ d := hno' d hdN
            calc
              2 * (l d : ℝ) * u ^ d ≤ 2 * x ^ d * u ^ d := by
                have hu_pow : 0 ≤ u ^ d := pow_nonneg hu0 d
                nlinarith
              _ = 2 * (x * u) ^ d := by rw [mul_pow]; ring
              _ ≤ 2 * (229 / 230 : ℝ) ^ d := by
                have hpow := pow_le_pow_left₀ hxu_nn hxu_le d
                linarith
        _ ≤ ∑ d ∈ Finset.range (n + 1), 2 * (229 / 230 : ℝ) ^ d := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => by positivity)
            intro d hd
            rw [Finset.mem_range]
            have := (Finset.mem_Icc.mp hd).2
            omega
        _ = 2 * ∑ d ∈ Finset.range (n + 1), (229 / 230 : ℝ) ^ d := by
            rw [Finset.mul_sum]
        _ ≤ 460 := by
            have hgs := mul_neg_geom_sum (229 / 230 : ℝ) (n + 1)
            have hnn : 0 ≤ (229 / 230 : ℝ) ^ (n + 1) := by positivity
            linarith
    exact le_trans h1 (le_trans h2 (le_trans h3 (Real.exp_le_exp.mpr h4)))
  have htend := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 24 / 23 by norm_num)
  have hev := (htend.eventually_gt_atTop (Real.exp (C + 460))).and
    (Filter.eventually_gt_atTop N)
  obtain ⟨n, hgt, hnN⟩ := hev.exists
  exact (not_lt_of_ge (hbound n hnN)) hgt

end Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts
