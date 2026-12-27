import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Survival

open Real

lemma sqrt_average {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (√(1 + a) + √(1 - a)) / 2 ≤ 1 - a ^ 2 / 8 := by
  have hp : 0 ≤ 1 + a := by linarith
  have hm : 0 ≤ 1 - a := by linarith
  have hsq : a ^ 2 ≤ 1 := by nlinarith
  have hcross : √(1 + a) * √(1 - a) ≤ 1 - a ^ 2 / 2 := by
    rw [← sqrt_mul hp, sqrt_le_iff]
    constructor
    · linarith
    · nlinarith only [sq_nonneg (a ^ 2)]
  apply le_of_sq_le_sq
  · nlinarith only [sq_sqrt hp, sq_sqrt hm, hcross, sq_nonneg (a ^ 2)]
  · linarith

lemma clock {u ε a : ℝ} (hu : 0 < u) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : a ≤ 1) (hroom : 7 * ε ≤ a * u) :
    0 < u - ε ^ 2 ∧ exp (4 / (u - ε ^ 2)) * (1 - a ^ 2 / 8) ≤ exp (4 / u) := by
  have hs : 7 * ε ^ 2 ≤ u := by
    nlinarith only [hroom, mul_le_mul_of_nonneg_right ha hu.le, mul_le_mul_of_nonneg_left he' he.le]
  have ht : 0 < u - ε ^ 2 := by nlinarith only [hs, hu]
  have hkey : 32 * ε ^ 2 ≤ a ^ 2 * u * (u - ε ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 7 * ε) hroom 2
    have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ a ^ 2 * u)
    nlinarith only [h1, h2, sq_nonneg ε]
  have hd : 4 / (u - ε ^ 2) - 4 / u ≤ a ^ 2 / 8 := by
    field_simp
    linarith only [hkey]
  refine ⟨ht, ?_⟩
  apply (le_div_iff₀' (exp_pos _)).mp
  rw [← exp_sub]
  linarith only [hd, add_one_le_exp (4 / u - 4 / (u - ε ^ 2))]

def ell (r : ℝ) : ℝ := 4 + log (1 / r)

lemma clock_room {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (small : exp (4 / u) * √r < 1) : 8 ≤ ell r * u := by
  have h := mul_self_lt_mul_self (by positivity : 0 ≤ exp (4 / u) * √r) small
  have he : exp (8 / u) * r < 1 := by
    rw [show 8 / u = 4 / u + 4 / u by ring, exp_add, ← sq_sqrt hr.le]
    nlinarith only [h]
  have hl : 8 / u < log (1 / r) :=
    (lt_log_iff_exp_lt (by positivity)).mpr ((lt_div_iff₀ hr).mpr he)
  unfold ell
  linarith only [hu, (div_lt_iff₀ hu).mp hl]

def potential (l u r : ℝ) : ℝ :=
  if r ≤ l then 0
  else if 1 / 2 ≤ r ∨ u ≤ 0 then 1
  else min 1 (exp (4 / u) * √r)

lemma potential_le_one (l u r : ℝ) : potential l u r ≤ 1 := by
  unfold potential
  split
  · norm_num
  · split
    · exact le_rfl
    · exact min_le_left _ _

lemma potential_le_raw {u : ℝ} (l r : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    potential l u r ≤ exp (4 / u) * √r := by
  unfold potential
  split
  · positivity
  · split
    · next h =>
      have hr : 1 / 2 ≤ r := h.resolve_right (not_le.mpr hu)
      have hs : 1 / 2 ≤ √r := by
        apply le_of_sq_le_sq _ (sqrt_nonneg r)
        rw [sq_sqrt (by linarith : 0 ≤ r)]
        linarith
      have he : 2 ≤ exp (4 / u) := by
        have h1 : 1 ≤ 4 / u := (le_div_iff₀ hu).mpr (by linarith)
        linarith only [h1, add_one_le_exp (4 / u)]
      calc
        (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul he hs (by norm_num) (exp_pos _).le
    · exact min_le_right _ _

structure Valid (l ε : ℝ) (δ : ℝ → ℝ) : Prop where
  lower : 0 ≤ l
  step_pos : 0 < ε
  step_le : ε ≤ 1
  displacement : ∀ r, l < r → r < 1 / 2 →
    0 ≤ δ r ∧ δ r ≤ r ∧ (9 / 10) * ε * r * ell r ≤ δ r

def move (l : ℝ) (δ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ l ∨ 1 / 2 ≤ r then 0 else δ r

private lemma interior {u ε r x : ℝ} (l : ℝ)
    (hu : 0 < u) (hu' : u ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : 0 < r) (hx : 0 ≤ x) (hx' : x ≤ r)
    (speed : (9 / 10) * ε * r * ell r ≤ x)
    (small : exp (4 / u) * √r < 1) :
    (potential l (u - ε ^ 2) (r + x) + potential l (u - ε ^ 2) (r - x)) / 2 ≤
      exp (4 / u) * √r := by
  let a := x / r
  have ha : 0 ≤ a := div_nonneg hx hr.le
  have ha' : a ≤ 1 := (div_le_one hr).mpr hx'
  have hspeed : (9 / 10) * ε * ell r ≤ a := by
    apply (le_div_iff₀ hr).mpr
    linarith only [speed]
  have hroom : 7 * ε ≤ a * u := by
    have h1 := mul_le_mul_of_nonneg_left (clock_room hu hr small) he.le
    linarith only [he, h1, mul_le_mul_of_nonneg_right hspeed hu.le]
  obtain ⟨ht, gain⟩ := clock hu he he' ha' hroom
  have ht' : u - ε ^ 2 ≤ 1 := by linarith only [hu', sq_nonneg ε]
  let c := exp (4 / (u - ε ^ 2))
  have hp : r + x = r * (1 + a) := by unfold a; field_simp
  have hm : r - x = r * (1 - a) := by unfold a; field_simp
  calc
    _ ≤ (c * √(r + x) + c * √(r - x)) / 2 := by
      have h1 := potential_le_raw l (r + x) ht ht'
      have h2 := potential_le_raw l (r - x) ht ht'
      unfold c
      linarith only [h1, h2]
    _ = (c * ((√(1 + a) + √(1 - a)) / 2)) * √r := by
      rw [hp, hm, sqrt_mul hr.le, sqrt_mul hr.le]
      ring
    _ ≤ (c * (1 - a ^ 2 / 8)) * √r := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_average ha ha') (exp_pos _).le) (sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right gain (sqrt_nonneg _)

variable {l ε : ℝ} {δ : ℝ → ℝ}

theorem one_step (ok : Valid l ε δ) {u : ℝ} (hu' : u ≤ 1) (r : ℝ) :
    (potential l (u - ε ^ 2) (r + move l δ r) +
     potential l (u - ε ^ 2) (r - move l δ r)) / 2 ≤ potential l u r := by
  by_cases low : r ≤ l
  · simp [move, low, potential]
  have cap :
      (potential l (u - ε ^ 2) (r + move l δ r) +
       potential l (u - ε ^ 2) (r - move l δ r)) / 2 ≤ 1 := by
    linarith only [potential_le_one l (u - ε ^ 2) (r + move l δ r),
      potential_le_one l (u - ε ^ 2) (r - move l δ r)]
  by_cases done : 1 / 2 ≤ r ∨ u ≤ 0
  · conv_rhs => rw [potential, ite_eq_right low, ite_eq_left done]
    exact cap
  have hu : 0 < u := lt_of_not_ge (fun h => done (Or.inr h))
  have hr : r < 1 / 2 := lt_of_not_ge (fun h => done (Or.inl h))
  conv_rhs => rw [potential, ite_eq_right low, ite_eq_right done]
  apply le_min cap
  rcases lt_or_ge (exp (4 / u) * √r) 1 with small | large
  · have hl := lt_of_not_ge low
    obtain ⟨hx, hx', speed⟩ := ok.displacement r hl hr
    rw [move, ite_eq_right (not_or.mpr ⟨low, not_le.mpr hr⟩)]
    exact interior l hu hu' ok.step_pos ok.step_le (ok.lower.trans_lt hl) hx hx' speed small
  · exact cap.trans large

def finalRate (l : ℝ) (δ : ℝ → ℝ) : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ
  | 0, r, _ => r
  | n + 1, r, ω =>
    let r' := if ω 0 then r + move l δ r else r - move l δ r
    finalRate l δ n r' (fun i => ω i.succ)

theorem absorbed {r : ℝ} (hr : r ≤ l) (n : ℕ) (ω : Fin n → Bool) :
    finalRate l δ n r ω = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finalRate, move, hr, ih]

def survival (l : ℝ) (δ : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (∑ ω : Fin n → Bool, if finalRate l δ n r ω ≤ l then (0 : ℝ) else 1) / 2 ^ n

theorem survival_zero (r : ℝ) : survival l δ 0 r = if r ≤ l then 0 else 1 := by
  simp [survival, finalRate] <;> exact if_congr Iff.rfl rfl rfl

theorem survival_succ (n : ℕ) (r : ℝ) :
    survival l δ (n + 1) r =
    (survival l δ n (r + move l δ r) + survival l δ n (r - move l δ r)) / 2 := by
  let E : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv fun _ => Bool
  let f := fun ω => if finalRate l δ (n + 1) r ω ≤ l then (0 : ℝ) else 1
  have sum : ∑ ω, f ω = ∑ z, f (E z) :=
    (Fintype.sum_equiv E (fun z => f (E z)) f (fun _ => rfl)).symm
  unfold survival
  rw [sum, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [E, Fin.consEquiv, Equiv.coe_fn_mk, f, finalRate, Fin.cons_zero, Fin.cons_succ,
    if_true, Bool.false_eq_true, if_false]
  ring

theorem survival_le_potential (ok : Valid l ε δ) (n : ℕ) (r u : ℝ)
    (hu : u ≤ 1) (enough : u ≤ (n : ℝ) * ε ^ 2) :
    survival l δ n r ≤ potential l u r := by
  induction n generalizing r u with
  | zero =>
    have done : u ≤ 0 := by simpa using enough
    simp only [survival_zero, potential, done, or_true, if_true, le_refl]
  | succ n ih =>
    rw [survival_succ]
    apply le_trans _ (one_step ok hu r)
    have hu' : u - ε ^ 2 ≤ 1 := by linarith only [hu, sq_nonneg ε]
    have enough' : u - ε ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      rw [Nat.cast_succ] at enough
      linarith only [enough]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _ _ hu' enough') (ih _ _ hu' enough')) (by norm_num)

theorem survival_le (ok : Valid l ε δ) (n : ℕ) (r : ℝ) (enough : 1 ≤ (n : ℝ) * ε ^ 2) :
    survival l δ n r ≤ exp 4 * √r := by
  have raw := potential_le_raw l r (by norm_num : (0 : ℝ) < 1) le_rfl
  rw [div_one] at raw
  exact (survival_le_potential ok n r 1 le_rfl enough).trans raw

private lemma exp_half_bound : exp (1 / 2) ≤ 2 := by
  have h := add_one_le_exp (-(1 / 2))
  rw [exp_neg] at h
  have k := mul_le_mul_of_nonneg_left h (exp_pos (1 / 2)).le
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at k
  linarith only [k]

private lemma exp_four_bound : exp 4 < 1000 := by
  calc
    exp 4 = exp (1 / 2) ^ 8 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (exp_pos _).le exp_half_bound _
    _ < 1000 := by norm_num

theorem survival_budget (ok : Valid l ε δ) (n : ℕ) (enough : 1 ≤ (n : ℝ) * ε ^ 2)
    {s N : ℝ} (hs : 0 < s) (hN : 0 < N) :
    survival l δ n ((s / (10000 * N)) ^ 2) < s / (10 * N) := by
  apply lt_of_le_of_lt (survival_le ok n _ enough)
  rw [sqrt_sq (by positivity)]
  calc
    _ < 1000 * (s / (10000 * N)) := mul_lt_mul_of_pos_right exp_four_bound (by positivity)
    _ = _ := by ring

def rounded (ε mesh r : ℝ) : ℝ :=
  mesh * (⌊ε * r * ell r / mesh⌋ : ℝ)

theorem rounded_valid {mesh : ℝ} (hl : 0 < l) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 0 < mesh) (fine : 10 * mesh ≤ ε * l) (speed : 5 * ε ≤ l) :
    Valid l ε (rounded ε mesh) := by
  refine ⟨hl.le, he, he', ?_⟩
  intro r hr hr'
  have pos : 0 < r := hl.trans hr
  have big : 1 ≤ ell r := by
    have hlog := log_nonneg ((le_div_iff₀ pos).mpr (show 1 * r ≤ 1 by linarith))
    unfold ell
    linarith only [hlog]
  have small : r * ell r ≤ 5 := by
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < 1 / r)
    have h := mul_le_mul_of_nonneg_left hlog pos.le
    rw [mul_sub, mul_one_div_cancel pos.ne'] at h
    unfold ell
    linarith only [hr', h]
  have hi : rounded ε mesh r ≤ ε * r * ell r := by
    unfold rounded
    exact (le_div_iff₀' hg).mp (Int.floor_le _)
  have lo : ε * r * ell r < rounded ε mesh r + mesh := by
    have h := (div_lt_iff₀' hg).mp (Int.lt_floor_add_one (ε * r * ell r / mesh))
    simpa only [rounded, mul_add, mul_one] using h
  have base : ε * l ≤ ε * r * ell r := by
    have h1 := mul_le_mul_of_nonneg_left hr.le he.le
    have h2 := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ ε * r)
    linarith only [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hg, lo, base, fine]
  · linarith only [hi, mul_le_mul_of_nonneg_left small he.le, speed, hr]
  · linarith only [lo, base, fine]

theorem walk_valid {d : ℝ} (hd : 2 ≤ d) :
    Valid (1 / d ^ 6) (1 / d ^ 20) (rounded (1 / d ^ 20) (1 / d ^ 50)) := by
  have hd0 : 0 < d := by linarith
  have hpow (n : ℕ) : (2 : ℝ) ^ n ≤ d ^ n := pow_le_pow_left₀ (by norm_num) hd n
  apply rounded_valid (by positivity) (by positivity) _ (by positivity)
  · field_simp
    linarith only [hpow 24]
  · field_simp
    linarith only [hpow 14]
  · field_simp
    linarith only [hpow 20]

theorem walk_survival {d s N : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hN : 0 < N)
    (n : ℕ) (visits : d ^ 40 ≤ (n : ℝ)) :
    survival (1 / d ^ 6) (rounded (1 / d ^ 20) (1 / d ^ 50)) n
      ((s / (10000 * N)) ^ 2) < s / (10 * N) := by
  apply survival_budget (walk_valid hd) n _ hs hN
  have hd0 : 0 < d := by linarith
  field_simp
  exact visits

open Finset

def mean {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card A : ℝ)

private lemma mean_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private lemma mean_add {A : Type} [Fintype A] (f g : A → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean, sum_add_distrib, add_div, mean, mean]

private lemma mean_const {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [mean, mul_div_cancel_left₀ _ h]

private lemma mean_sum {A : Type} [Fintype A] {n : ℕ} (f : A → Fin n → ℝ) :
    mean (fun x => ∑ i, f x i) = ∑ i, mean (fun x => f x i) := by
  simp only [mean, div_eq_mul_inv]
  rw [sum_comm, sum_mul]

private lemma mean_exp_sum {N : ℕ} {A : Fin N → Type} [∀ i, Fintype (A i)]
    (z : ∀ i, A i → ℝ) {c : ℝ} (small : ∀ i, mean (fun x => exp (z i x)) ≤ exp c) :
    mean (fun ω : ∀ i, A i => exp (∑ i, z i (ω i))) ≤ exp (N * c) := by
  calc
    _ = ∏ i, mean (fun x => exp (z i x)) := by
      simp only [mean, exp_sum, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
      rw [Fintype.prod_sum (fun i x => exp (z i x))]
    _ ≤ ∏ _ : Fin N, exp c := by
      apply prod_le_prod₀ _ (fun i _ => small i)
      intro i _
      unfold mean
      exact div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
    _ = _ := by simp [exp_nat_mul]

private lemma exponential_tail {A : Type} [Fintype A] {f g : A → ℝ} {a b : ℝ}
    (major : ∀ x, f x ≤ exp (g x - b)) (moment : mean (fun x => exp (g x)) ≤ exp a) :
    mean f ≤ exp (a - b) := by
  apply (mean_mono major).trans
  simp only [exp_sub, mean, div_eq_mul_inv] at moment ⊢
  simp_rw [← sum_mul]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right moment (by positivity)

variable {N M : ℕ}

def alive (d s : ℝ) (N n : ℕ) (ω : Fin n → Bool) : ℝ :=
  if finalRate (1 / d ^ 6) (rounded (1 / d ^ 20) (1 / d ^ 50))
       n ((s / (10000 * N)) ^ 2) ω ≤ 1 / d ^ 6 then 0 else 1

def manyAlive (d s : ℝ) (n : Fin N → ℕ) : ℝ :=
  mean (fun ω : ∀ i, Fin (n i) → Bool =>
    if s < ∑ i, alive d s N (n i) (ω i) then 1 else 0)

private lemma sign_moment {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hN : 0 < N)
    (n : ℕ) (visits : d ^ 40 ≤ (n : ℝ)) :
    mean (fun ω => exp (alive d s N n ω / 2)) ≤ exp (s / (10 * N)) := by
  have he := exp_half_bound
  have major (ω : Fin n → Bool) : exp (alive d s N n ω / 2) ≤ alive d s N n ω + 1 := by
    unfold alive
    split
    · simp
    · linarith only [he]
  have bound : mean (alive d s N n) < s / (10 * N) := by
    simpa only [mean, alive, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, survival] using
      walk_survival hd hs (by positivity : (0 : ℝ) < N) n visits
  apply (mean_mono major).trans
  rw [mean_add _ (fun _ => 1), mean_const]
  exact (add_le_add_left bound.le 1).trans (add_one_le_exp _)

theorem conditional_tail {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hN : 0 < N)
    (n : Fin N → ℕ) (visits : ∀ i, d ^ 40 ≤ (n i : ℝ)) :
    manyAlive d s n ≤ exp (-(2 * s / 5)) := by
  let z := fun i (ω : Fin (n i) → Bool) => alive d s N (n i) ω / 2
  have moment := mean_exp_sum (A := fun i => Fin (n i) → Bool) z
    (fun i => sign_moment hd hs hN (n i) (visits i))
  have hN' : (0 : ℝ) < N := by positivity
  rw [show -(2 * s / 5) = (N : ℝ) * (s / (10 * N)) - s / 2 by field_simp; ring]
  unfold manyAlive
  refine exponential_tail ?_ moment
  intro ω
  split
  · next h =>
    apply one_le_exp_iff.mpr
    unfold z
    simp only [div_eq_mul_inv, ← sum_mul]
    linarith only [h]
  · exact (exp_pos _).le

def visits (ω : Fin M → Fin N) (i : Fin N) : ℕ :=
  ∑ j, if ω j = i then 1 else 0

private def penalty (i x : Fin N) : ℝ := if x = i then -(1 / 2) else 0

private lemma visit_moment (hN : 0 < N) (i : Fin N) :
    mean (fun x => exp (penalty i x)) ≤ exp (-(1 / (3 * N))) := by
  have he : exp (-(1 / 2)) ≤ 2 / 3 := by
    have h := add_one_le_exp (1 / 2)
    have k := mul_le_mul_of_nonneg_left h (exp_pos (-(1 / 2))).le
    rw [← exp_add, neg_add_cancel, exp_zero] at k
    linarith only [k]
  have major (x : Fin N) :
      exp (penalty i x) ≤ 1 - (if x = i then 1 / 3 else 0) := by
    unfold penalty
    split
    · linarith only [he]
    · simp
  apply (mean_mono major).trans
  apply le_trans _ (add_one_le_exp _)
  simp only [mean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, if_true]
  have hN' : (0 : ℝ) < N := by positivity
  field_simp
  linarith

theorem visits_tail {q : ℝ} (hN : 0 < N) (i : Fin N)
    (enough : 2 * (N : ℝ) * q ≤ (M : ℝ)) :
    mean (fun ω : Fin M → Fin N => if (visits ω i : ℝ) < q then 1 else 0) ≤
      exp (-(q / 6)) := by
  have moment := mean_exp_sum (A := fun _ : Fin M => Fin N) (fun _ => penalty i)
    (fun _ => visit_moment hN i)
  have hN' : (0 : ℝ) < N := by positivity
  have cmp : (M : ℝ) * (-(1 / (3 * N))) - (-(q / 2)) ≤ -(q / 6) := by
    field_simp
    linarith only [enough]
  apply le_trans _ (exp_le_exp.mpr cmp)
  refine exponential_tail ?_ moment
  intro ω
  split
  · next h =>
    apply one_le_exp_iff.mpr
    have cost : ∑ j, penalty i (ω j) = -(1 / 2) * (visits ω i : ℝ) := by
      simp only [visits, Nat.cast_sum, mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      unfold penalty
      split <;> simp
    linarith only [cost, h]
  · exact (exp_pos _).le

theorem full_tail {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hN : 0 < N)
    (enough : 2 * (N : ℝ) * d ^ 40 ≤ (M : ℝ)) :
    mean (fun ω : Fin M → Fin N => manyAlive d s (visits ω)) ≤
      exp (-(2 * s / 5)) + N * exp (-(d ^ 40 / 6)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let bad := fun (ω : Fin M → Fin N) (i : Fin N) =>
      if (visits ω i : ℝ) < d ^ 40 then (1 : ℝ) else 0
  have major (ω : Fin M → Fin N) :
      manyAlive d s (visits ω) ≤ exp (-(2 * s / 5)) + ∑ i, bad ω i := by
    have pos (i : Fin N) (_ : i ∈ univ) : 0 ≤ bad ω i := by
      unfold bad
      split <;> norm_num
    by_cases low : ∃ i, (visits ω i : ℝ) < d ^ 40
    · obtain ⟨i, hi⟩ := low
      have big : 1 ≤ ∑ j, bad ω j := by
        have h := single_le_sum pos (mem_univ i)
        simpa only [bad, hi, if_true] using h
      have unit : manyAlive d s (visits ω) ≤ 1 := by
        unfold manyAlive
        apply le_trans _ (mean_const (A := ∀ i, Fin (visits ω i) → Bool) 1).le
        apply mean_mono
        intro x
        split <;> norm_num
      exact unit.trans (le_add_of_nonneg_of_le (exp_pos _).le big)
    · exact le_add_of_le_of_nonneg
        (conditional_tail hd hs hN (visits ω) fun i => le_of_not_gt fun h => low ⟨i, h⟩)
        (sum_nonneg pos)
  apply (mean_mono major).trans
  rw [mean_add, mean_const, mean_sum]
  apply add_le_add_right
  have bound : ∀ i ∈ univ, mean (fun ω => bad ω i) ≤ exp (-(d ^ 40 / 6)) :=
    fun i _ => visits_tail hN i enough
  simpa using (sum_le_sum bound)

end SampleCompression.Survival
end
