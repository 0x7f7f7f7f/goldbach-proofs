import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitKernel
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.Finite.Basic

section FileOrbitScale

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


def gap (S : ℕ) (v w : ℝ) := forward (rel S) v - reverse (rel S) w

def wasteFactor (β : ℝ) := zetaR (2-β) * zetaR 2

lemma wasteFactor_nn (β : ℝ) : 0 ≤ wasteFactor β := mul_nonneg (zetaR_nn _) (zetaR_nn _)

structure Scale (β d Q T : ℝ) : Prop where
  beta : 0 < β
  upper : β < 1
  dpos : 0 < d
  qpos : 0 < Q
  tnn : 0 ≤ T
  cut : 4 * wasteFactor β * d^β ≤ 1
  minor : 8 * wasteFactor β * T * Q^(1-β) ≤ 1
  major : 2 * (zetaR 2)^2 * T * (1 + 1/d)^2 ≤ 1

variable {β d Q T v w : ℝ}

lemma Scale.waste (h : Scale β d Q T) (S : ℕ) (hv : 1/Q ≤ v)
    (hw : 0 ≤ w) (ht : v*w ≤ T) (hd : v ≤ d) :
    Projective.waste (signed S) v ≤ 1/(2*(2*w+1)) := by
  have hq := h.qpos
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have h₁ := (rel_layer S).waste_bound hv' h.beta h.upper
  rw [← mul_assoc] at h₁
  apply h₁.trans
  change wasteFactor β * v^β ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hf := wasteFactor_nn β
  have hs := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv'.le hd h.beta.le)
    (by positivity : 0 ≤ 4 * wasteFactor β)).trans h.cut
  have hq' : v⁻¹ ≤ Q := by
    rw [one_div] at hv
    exact (inv_le_comm₀ hv' hq).mpr (by simpa using hv)
  have hb : w * v^β ≤ T * Q^(1-β) := by
    have he : w * v^β = v*w * (v⁻¹)^(1-β) := by
      rw [Real.inv_rpow hv'.le, Real.rpow_sub hv', Real.rpow_one, inv_div]
      field_simp
    rw [he]
    exact mul_le_mul ht (Real.rpow_le_rpow (by positivity) hq' (sub_nonneg.mpr h.upper.le))
      (by positivity) h.tnn
  have hm := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8 * wasteFactor β))
  rw [← mul_assoc (8 * wasteFactor β) T] at hm
  linarith [hm.trans h.minor]

lemma Scale.gap_small (h : Scale β d Q T) (S : ℕ) (hv : 1/Q ≤ v)
    (hw : 0 ≤ w) (ht : v*w ≤ T) (hd : v ≤ d) :
    1/(2*(2*w+1)) ≤ gap S v w := by
  have hv' : 0 ≤ v := le_trans (one_div_nonneg.mpr h.qpos.le) hv
  have h₁ := ((rel_layer S).forward_close hv').trans (h.waste S hv hw ht hd)
  have h₂ := (rel_layer S).reverse_lower hw
  have he : 1 / (2*w+1) = 2 * (1 / (2*(2*w+1))) := by field_simp
  unfold gap
  linarith

lemma Scale.gap_large (h : Scale β d Q T) (S : ℕ) (hw : 0 ≤ w)
    (ht : v*w ≤ T) (hd : d ≤ v) :
    forward (rel S) v / 2 ≤ gap S v w := by
  have hv := h.dpos.trans_le hd
  have hinv : 1/v ≤ 1/d := one_div_le_one_div_of_le h.dpos hd
  have he : 2 * (zetaR 2 * (zetaR 2 * w)) ≤ g₀ v := by
    have hb := mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (zetaR 2)^2))
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hinv 1) 2)
      (by positivity) (mul_nonneg (by positivity) h.tnn)
    rw [← mul_assoc] at hb
    have hh := hb.trans h.major
    unfold g₀
    rw [le_div_iff₀ (by positivity)]
    have he : 2 * (zetaR 2 * (zetaR 2 * w)) * (v + 1)^2 =
        2 * zetaR 2 ^ 2 * (v*w) * (1+1/v)^2 * v := by field_simp
    rw [he]
    exact mul_le_of_le_one_left hv.le (by linarith)
  unfold gap
  linarith [(rel_ratio S).forward_lower hv.le, (rel_ratio S).reverse_bound hw]


lemma Scale.gap_nn (h : Scale β d Q T) (S : ℕ) (hv : 1/Q ≤ v)
    (hw : 0 ≤ w) (ht : v*w ≤ T) : 0 ≤ gap S v w := by
  rcases le_total v d with hd | hd
  · exact le_trans (by positivity) (h.gap_small S hv hw ht hd)
  · have hv' := h.dpos.trans_le hd
    exact le_trans (div_nonneg ((rel_ratio S).forward_nn hv'.le) (by norm_num))
      (h.gap_large S hw ht hd)

lemma Scale.moves (h : Scale β d Q T) (S : ℕ) (hv : 1/Q ≤ v)
    (hw : 0 ≤ w) (ht : v*w ≤ T) {θ : ι → ℝ} (htiny : tiny θ) :
    Moves θ (fun i => forward (rel S) (v/(1+θ i))) (forward (rel S) v)
      (64 * gap S v w) := by
  have hv' := le_trans (one_div_nonneg.mpr h.qpos.le) hv
  rcases le_total v d with hd | hd
  · apply ((rel_layer S).difference_moves htiny hv').enlarge
    linarith [h.waste S hv hw ht hd, h.gap_small S hv hw ht hd, h.gap_nn S hv hw ht]
  · apply ((rel_ratio S).forward_moves htiny hv').enlarge
    linarith [h.gap_large S hw ht hd]


/-- The same layer index s occurs in both terms of the divisor switch.
The variable L is A t₀²/(D Q). -/
def price (D : ℕ) (Q L C : ℝ) (s : ℕ) := gap (D*s) (s/Q) (L/s*C)

def coefficient (D : ℕ) (Q : ℝ) (s : ℕ) (a b z : ℝ) :=
  forward (rel (D*s)) (s/(Q*(a*b))) - reverse (rel (D*s)) (z/s)

lemma lower_v (hQ : 0 < Q) {s : ℕ} (hs : 0 < s) : 1/Q ≤ (s:ℝ)/Q :=
  div_le_div_of_nonneg_right (by exact_mod_cast hs) hQ.le

lemma pair_scale {L C : ℝ} (hQ : 0 < Q) {s : ℕ} (hs : 0 < s) :
    (s:ℝ)/Q * (L/s*C) = L*C/Q := by field_simp

variable {D : ℕ} {L C : ℝ} {J : Finset ℕ}

lemma Scale.price_nn (h : Scale β d Q (L*C/Q)) (hl : 0 ≤ L) (hc : 0 ≤ C)
    {s : ℕ} (hs : 0 < s) : 0 ≤ price D Q L C s :=
  h.gap_nn _ (lower_v h.qpos hs) (by positivity) (pair_scale h.qpos hs).le

lemma Scale.price_lower (h : Scale β d Q (L*C/Q)) (hl : 0 ≤ L) (hc : 0 ≤ C)
    {s : ℕ} (hs : 0 < s) (hs' : (s:ℝ) ≤ d * Q) :
    1/(2*(2*(L/s*C)+1)) ≤ price D Q L C s :=
  h.gap_small _ (lower_v h.qpos hs) (by positivity) (pair_scale h.qpos hs).le
    ((div_le_iff₀ h.qpos).mpr hs')

theorem Scale.sieve (h : Scale β d Q (L*C/Q)) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hj : ∀ s ∈ J, 0 < s) {M : ℕ → Matrix ι ι ℝ} (hm : ∀ s ∈ J, (M s).PosSemidef)
    {u x : ι → ℝ} (hu : level u) (hx : ∀ i, x i ∈ Set.Icc 0 C)
    {E : ℝ} (he : 0 ≤ E)
    (hb : ∀ y : ι → ℝ, (∑ s ∈ J, ∑ ij : ι × ι, coef (M s) y y ij *
      coefficient D Q s (u ij.1) (u ij.2) (L * |x ij.1 - x ij.2|)) ≤
        E * ∑ i, (y i)^2) (y : ι → ℝ) :
    massQuad J M (price D Q L C) y ≤ 2 * E * ∑ i, (y i)^2 := by
  refine absorb (a := fun s => forward (rel (D*s)) (s/Q))
    (H := fun s => upperKernel (rel (D*s)) (L/s) x)
    (f := fun s ij => forward (rel (D*s)) (s/Q/(1 + step u ij))) hu hm
    (fun s hs => h.price_nn hl hc (hj s hs)) ?_ ?_ he ?_ y
  · exact fun s _ => (rel_layer (D*s)).gap_psd (by positivity) hc x hx le_rfl
  · exact fun s hs => h.moves _ (lower_v h.qpos (hj s hs)) (by positivity)
      (pair_scale h.qpos (hj s hs)).le hu.tiny
  intro v
  apply le_trans _ (hb v)
  apply le_of_eq
  refine sum_congr rfl fun s _ => sum_congr rfl fun ij _ => ?_
  simp only [coef, coefficient, shifted, Matrix.hadamard_apply, Matrix.sub_apply,
    Matrix.of_apply, upperKernel, step, add_sub_cancel, div_div, div_mul_eq_mul_div]
  ring


end
end AdjacentPair.Projective

end FileOrbitScale

section FileOrbitLayers

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- For a pair of rows, m is the absolute determinant in the lattice. -/
def hit (D s m : ℕ) : ℝ := if D*s ∣ m then 1 else 0
def lifted (D m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => hit D k m / rel D k, by simp⟩

def component (D s m : ℕ) : ℝ := rel D s * (lifted D m * (μ : ArithmeticFunction ℝ)) s

lemma lifted_eq (D m k : ℕ) : lifted D m k = hit D k m / rel D k := rfl
@[simp] lemma component_zero (D m : ℕ) : component D 0 m = 0 := by simp [component]

lemma rel_coprime (D : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    rel D (a*b) = rel D a * rel D b := by
  unfold rel
  rw [Nat.primeFactors_mul ha hb, prod_union h.disjoint_primeFactors, invN_mul, mul_mul_mul_comm]

lemma hit_mul {D m : ℕ} (hd : D ≠ 0) (hm : D ∣ m) {a b : ℕ} (h : a.Coprime b) :
    hit D (a*b) m = hit D a m * hit D b m := by
  obtain ⟨c, rfl⟩ := hm
  have hp := Nat.pos_of_ne_zero hd
  have he : a*b ∣ c ↔ a ∣ c ∧ b ∣ c :=
    ⟨fun t => ⟨dvd_of_mul_right_dvd t, dvd_of_mul_left_dvd t⟩,
      fun t => h.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  simp only [hit, Nat.mul_dvd_mul_iff_left hp, he]
  split_ifs <;> simp_all

lemma lifted_vanish {D m : ℕ} (hm : ¬D ∣ m) : lifted D m = 0 := by
  ext k
  have h : ¬D*k ∣ m := fun t => hm (dvd_of_mul_right_dvd t)
  simp [lifted_eq, hit, h]

lemma component_vanish {D m : ℕ} (hm : ¬D ∣ m) (s : ℕ) : component D s m = 0 := by
  simp [component, lifted_vanish hm]

lemma lifted_multiplicative {D m : ℕ} (hd : D ≠ 0) (hm : D ∣ m) :
    (lifted D m).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [lifted_eq, hit, hm], ?_⟩
  intro a b ha hb h
  rw [lifted_eq, lifted_eq, lifted_eq, hit_mul hd hm h, rel_coprime _ ha hb h, div_mul_div_comm]

lemma component_mul {D : ℕ} (hd : D ≠ 0) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.Coprime b) (m : ℕ) :
    component D (a*b) m = component D a m * component D b m := by
  by_cases hm : D ∣ m
  · have hc : (lifted D m * (μ : ArithmeticFunction ℝ)).IsMultiplicative :=
      (lifted_multiplicative hd hm).mul isMultiplicative_moebius.intCast
    unfold component
    rw [rel_coprime _ ha hb h, hc.map_mul_of_coprime h, mul_mul_mul_comm]
  simp [component_vanish hm]

lemma undo (D m n : ℕ) :
    (∑ d ∈ n.divisors, (lifted D m * (μ : ArithmeticFunction ℝ)) d) = lifted D m n := by
  rw [← coe_mul_zeta_apply, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

lemma component_one (D m : ℕ) : component D 1 m = hit D 1 m := by
  simp [component, lifted_eq]

lemma component_step (D m : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    component D (p^(j+1)) m = hit D (p^(j+1)) m -
      rel (D*p^j) p * hit D (p^j) m := by
  have h := undo D m (p^(j+1))
  have h' := undo D m (p^j)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at h'
  rw [h', add_comm, ← eq_sub_iff_add_eq, lifted_eq, lifted_eq] at h
  rw [component, h, mul_sub, mul_div_cancel₀ _ (rel_pos D (pow_ne_zero _ hp.ne_zero)).ne']
  congr 1
  rw [pow_succ, rel_mul]
  have ht := rel_pos D (pow_ne_zero j hp.ne_zero)
  field_simp

lemma reconstruct (D m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ s ∈ n.divisors, component D s m * rel (D*s) (n/s)) = hit D n m := by
  have h := undo D m n
  apply Eq.trans _ (show rel D n * (∑ s ∈ n.divisors,
    (lifted D m * (μ : ArithmeticFunction ℝ)) s) = hit D n m by
      rw [h, lifted_eq, mul_div_cancel₀ _ (rel_pos D hn).ne'])
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [component, mul_right_comm, ← rel_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hs)]


lemma rel_step_le (D : ℕ) {d s : ℕ} (hd : d ∣ s) :
    rel D s / rel D d ≤ (d:ℝ) * invN s := by
  by_cases hs : s = 0
  · simp [hs]
  have hh : d ≠ 0 := by rintro rfl; simp_all
  obtain ⟨j,rfl⟩ := hd
  rw [rel_mul, invN_mul, mul_div_cancel_left₀ _ (rel_pos D hh).ne', ← mul_assoc,
    show (d:ℝ) * invN d = 1 by unfold invN; field_simp, one_mul]
  exact (rel_ratio _).le j

lemma component_bound (D s : ℕ) {m : ℕ} (hm : m ≠ 0) :
    |component D s m| ≤ ((m:ℝ)+1)^2 * invN s := by
  rw [component, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => lifted D m a * (μ : ArithmeticFunction ℝ) b),
    mul_sum]
  let g (d : ℕ) := rel D s * (lifted D m d * (μ : ArithmeticFunction ℝ) (s/d))
  change |∑ d ∈ s.divisors, g d| ≤ _
  have he : (∑ d ∈ s.divisors, g d) = ∑ d ∈ s.divisors with D*d ∣ m, g d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : D*d ∣ m
    · simp [h]
    simp [h, g, lifted_eq, hit]
  rw [he]
  have hsm (d) (h : d ∈ s.divisors ∧ D*d ∣ m) : d ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (dvd_of_mul_left_dvd h.2)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ range (m+1), ((m:ℝ)+1) * invN s)
  · refine le_trans (sum_le_sum (g := fun _ => ((m:ℝ)+1) * invN s) ?_)
      (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        mul_nonneg (by positivity) (invN_nonneg s)))
    · intro d hd
      obtain ⟨hd', h⟩ := mem_filter.mp hd
      have hμ : |(μ : ArithmeticFunction ℝ) (s/d)| ≤ 1 := by
        rw [intCoe_apply]
        exact_mod_cast (abs_moebius_le_one (n := s/d))
      have hle := rel_step_le D (Nat.dvd_of_mem_divisors hd')
      have hdle : (d:ℝ) ≤ m+1 := by
        exact_mod_cast (hsm d ⟨hd',h⟩).trans (Nat.le_succ m)
      unfold g
      rw [lifted_eq, hit, ite_eq_left h, ← mul_assoc, ← mul_div_assoc, mul_one, abs_mul,
        abs_of_nonneg (div_nonneg ((rel_ratio D).nn s) ((rel_ratio D).nn d))]
      exact (mul_le_of_le_one_right
        (div_nonneg ((rel_ratio D).nn s) ((rel_ratio D).nn d)) hμ).trans
          (hle.trans (mul_le_mul_of_nonneg_right hdle (invN_nonneg s)))
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le (hsm d (mem_filter.mp hd)))
  · simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

lemma component_diagonal_le {D s : ℕ} (hs : s ≠ 0)
    (hn : ∀ k, 0 ≤ component D k 0) : component D s 0 ≤ 1 := by
  have h := single_le_sum (s := s.divisors) (f := fun k => component D k 0 * rel (D*k) (s/k))
    (fun k _ => mul_nonneg (hn k) ((rel_ratio _).nn _)) (Nat.mem_divisors_self s hs)
  rw [reconstruct _ _ hs, Nat.div_self (Nat.pos_of_ne_zero hs), rel_one, mul_one] at h
  simpa [hit] using h


def layers (m : ι → ι → ℕ) (D s : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => component D s (m i j)

def classes (m : ι → ι → ℕ) (q : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if q ∣ m i j then 1 else 0

structure Pencil (m : ι → ι → ℕ) : Prop where
  coarse : ∀ q : ℕ, q ≠ 0 → (classes m q).PosSemidef
  refine : ∀ q : ℕ, q ≠ 0 → ∀ p : ℕ, p.Prime →
    (classes m (q*p) - rel q p • classes m q).PosSemidef

variable {m : ι → ι → ℕ} {D : ℕ}

omit [Fintype ι] in
lemma Pencil.psd (h : Pencil m) (hd : D ≠ 0) (s : ℕ) : (layers m D s).PosSemidef := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | zero =>
    have he : layers m D 0 = 0 := by ext; simp [layers]
    rw [he]
    exact PosSemidef.zero
  | one =>
    simpa only [layers, classes, component_one, hit, mul_one] using h.coarse D hd
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hi := h.refine (D*p^j) (mul_ne_zero hd (pow_ne_zero j hp.ne_zero)) p hp
    convert hi using 1
    ext i l
    simp only [layers, Matrix.of_apply, component_step D _ hp]
    simp only [classes, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hit, pow_succ, mul_assoc]
  | coprime a b ha hb hc ia ib =>
    convert ia.hadamard ib using 1
    ext i j
    exact component_mul hd (by omega) (by omega) hc _


end
end AdjacentPair.Projective

end FileOrbitLayers

section FileOrbitSwitch

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {D m s : ℕ} {a z β Q L C : ℝ}

lemma rate_forward (ha : 0 < a) (hb : 0 < β) (hb' : β < 1) (S s : ℕ) :
    forward (rel S) (s/a) ≤ ((s:ℝ)^β)⁻¹ *
      (zetaR (1+β) * (zetaR (2-β) * a^β)) := by
  apply ((rel_ratio S).forward_bound (by positivity) hb hb').trans
  rw [Real.div_rpow (by positivity) ha.le, inv_div, div_eq_mul_inv]
  exact le_of_eq (by ring)

lemma rate_reverse (hz : 0 ≤ z) (hb' : β < 1) (S s : ℕ) :
    reverse (rel S) (z/s) ≤ ((s:ℝ)^β)⁻¹ * (zetaR 2 * (zetaR 2 * z)) := by
  apply ((rel_ratio S).reverse_bound (by positivity)).trans
  have hn := zetaR_nn 2
  rw [div_eq_mul_inv, mul_left_comm ((s:ℝ)^β)⁻¹ (zetaR 2), mul_left_comm ((s:ℝ)^β)⁻¹ (zetaR 2),
    mul_comm ((s:ℝ)^β)⁻¹ z]
  apply mul_le_mul_of_nonneg_left _ hn
  apply mul_le_mul_of_nonneg_left _ hn
  apply mul_le_mul_of_nonneg_left _ hz
  rcases s.eq_zero_or_pos with hs | hs
  · subst s
    simp
    positivity
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  apply inv_anti₀ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le hs' hb'.le

def switched (D m : ℕ) (a z : ℝ) (s : ℕ) := component D s m *
  (forward (rel (D*s)) (s/a) - reverse (rel (D*s)) (z/s))

lemma capped {r : ℝ} (hm : m ≠ 0) (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t)
    (hr : t ≤ ((s:ℝ)^β)⁻¹ * r) :
    |component D s m| * t ≤ ((s:ℝ)^(1+β))⁻¹ * (((m:ℝ)+1)^2 * r) := by
  apply (mul_le_mul (component_bound D s hm) hr ht
    (mul_nonneg (sq_nonneg _) (invN_nonneg s))).trans
  rw [← invN_mul_pow_inv hb]
  exact le_of_eq (by ring)

def limitCost (m : ℕ) (β a z : ℝ) :=
  ((m:ℝ)+1)^2 * (zetaR (1+β) * (zetaR (2-β) * a^β) + zetaR 2 * (zetaR 2 * z))

lemma switched_bound (hm : m ≠ 0) (ha : 0 < a) (hz : 0 ≤ z) (hb : 0 < β)
    (hb' : β < 1) (D s : ℕ) :
    |switched D m a z s| ≤ ((s:ℝ)^(1+β))⁻¹ * limitCost m β a z := by
  rw [switched, abs_mul]
  apply capped hm hb (abs_nonneg _)
  apply (abs_sub _ _).trans
  have hf := (rel_ratio (D*s)).forward_nn (show 0 ≤ (s:ℝ)/a by positivity)
  have hr := (rel_ratio (D*s)).reverse_nn (show 0 ≤ z/s by positivity)
  rw [abs_of_nonneg hf, abs_of_nonneg hr, mul_add]
  exact add_le_add (rate_forward ha hb hb' _ _) (rate_reverse hz hb' _ _)

lemma profile_sum (hm : m ≠ 0) {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, HasSum (fun j => rel (D*i) j * f (i*j)) (g i))
    (hs : Summable (fun i => |component D i m| * g i)) :
    HasSum (fun j => hit D j m * f j) (∑' i, component D i m * g i) := by
  refine triangular_sum (b := fun i => rel (D*i)) ?_ (component_zero D m)
    (fun i => rel_zero _) (fun i => (rel_ratio _).nn) hf hg hs
  intro n
  by_cases hn : n = 0
  · subst n
    simp [hit, hm]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => component D i m * rel (D*i) j)]
  exact reconstruct D m hn


lemma forward_summable (hm : m ≠ 0) (ha : 0 < a) (D : ℕ) :
    Summable (fun i : ℕ => |component D i m| * forward (rel (D*i)) (i/a)) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) ((rel_ratio _).forward_nn (by positivity))) ?_
      ((zetaR_sum (by norm_num : (1:ℝ) < 1+1/2)).summable.mul_right
        (((m:ℝ)+1)^2 * (zetaR (1+1/2) * (zetaR (2-1/2) * a^((1:ℝ)/2)))))
  intro i
  exact capped hm (by norm_num) ((rel_ratio _).forward_nn (by positivity))
    (rate_forward ha (by norm_num) (by norm_num) _ _)

lemma reverse_summable (hm : m ≠ 0) (hz : 0 ≤ z) (D : ℕ) :
    Summable (fun i : ℕ => |component D i m| * reverse (rel (D*i)) (z/i)) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) ((rel_ratio _).reverse_nn (by positivity))) ?_
      ((zetaR_sum (by norm_num : (1:ℝ) < 1+1/2)).summable.mul_right
        (((m:ℝ)+1)^2 * (zetaR 2 * (zetaR 2 * z))))
  intro i
  exact capped hm (by norm_num) ((rel_ratio _).reverse_nn (by positivity))
    (rate_reverse hz (by norm_num) _ _)

lemma linear_forward (hm : m ≠ 0) (ha : 0 < a) (D : ℕ) :
    HasSum (fun j : ℕ => hit D j m * weight (j/a))
      (∑' i : ℕ, component D i m * forward (rel (D*i)) (i/a)) := by
  refine profile_sum hm (fun j => weight_nn (by positivity)) ?_ (forward_summable hm ha D)
  intro i
  convert (rel_ratio (D*i)).forward_sum (show 0 ≤ (i:ℝ)/a by positivity) using 1
  ext j
  rw [Nat.cast_mul, ← mul_div_assoc, mul_comm (j:ℝ)]

lemma linear_reverse (hm : m ≠ 0) (hz : 0 ≤ z) (D : ℕ) :
    HasSum (fun j : ℕ => hit D j m * weight (z/j))
      (∑' i : ℕ, component D i m * reverse (rel (D*i)) (z/i)) := by
  refine profile_sum hm (fun j => weight_nn (by positivity)) ?_ (reverse_summable hm hz D)
  intro i
  convert (rel_ratio (D*i)).reverse_sum (show 0 ≤ z/i by positivity) using 1
  ext j
  rw [Nat.cast_mul, div_div]

lemma hit_total {k : ℕ} (hd : D ≠ 0) (hk : k ≠ 0) (f : ℕ → ℝ) :
    (∑' j, hit D j (D*k) * f j) = ∑ j ∈ k.divisors, f j := by
  rw [tsum_eq_sum (s := k.divisors)]
  · refine sum_congr rfl fun j hj => ?_
    simp [hit, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd), Nat.dvd_of_mem_divisors hj]
  · intro j hj
    simp [Nat.mem_divisors, hk] at hj
    simp [hit, Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd), hj]

lemma exchange (hm : m ≠ 0) (hd : D ≠ 0) (hz : z = (m:ℝ)/(D*a)) :
    (∑' j : ℕ, hit D j m * weight (j/a)) = ∑' j : ℕ, hit D j m * weight (z/j) := by
  by_cases h : D ∣ m
  · obtain ⟨k,rfl⟩ := h
    have hk := (mul_ne_zero_iff.mp hm).2
    rw [hit_total hd hk, hit_total hd hk, ← Nat.sum_div_divisors k (fun j => weight (j/a))]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hj), hz, Nat.cast_mul,
      mul_div_mul_left _ _ (by exact_mod_cast hd : (D:ℝ) ≠ 0), div_right_comm]
    exact_mod_cast (Nat.pos_of_mem_divisors hj).ne'
  have he (j : ℕ) : hit D j m = 0 := by
    simp [hit, show ¬D*j ∣ m from fun a => h (dvd_of_mul_right_dvd a)]
  simp [he]


theorem switched_hasSum (hm : m ≠ 0) (hd : D ≠ 0) (ha : 0 < a) (hz : z = (m:ℝ)/(D*a)) :
    HasSum (switched D m a z) 0 := by
  have hz' : 0 ≤ z := by rw [hz]; positivity
  have h₁ : Summable (fun i : ℕ => component D i m * forward (rel (D*i)) (i/a)) := by
    apply Summable.of_norm
    have hb (i : ℕ) := (rel_ratio (D*i)).forward_nn (show 0 ≤ (i:ℝ)/a by positivity)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb _)]
    exact forward_summable hm ha D
  have h₂ : Summable (fun i : ℕ => component D i m * reverse (rel (D*i)) (z/i)) := by
    apply Summable.of_norm
    have hb (i : ℕ) := (rel_ratio (D*i)).reverse_nn (show 0 ≤ z/(i:ℝ) by positivity)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb _)]
    exact reverse_summable hm hz' D
  have hh := h₁.hasSum.sub h₂.hasSum
  rw [← (linear_forward hm ha D).tsum_eq, ← (linear_reverse hm hz' D).tsum_eq,
    exchange hm hd hz, sub_self] at hh
  unfold switched
  simpa only [mul_sub] using hh

lemma switched_zero (D m : ℕ) (a z : ℝ) : switched D m a z 0 = 0 := by
  simp [switched]

lemma cost_nn (m : ℕ) (β : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ limitCost m β a z := by
  have h1 := zetaR_nn (1+β)
  have h2 := zetaR_nn (2-β)
  have h3 := zetaR_nn 2
  unfold limitCost
  positivity

lemma pseries_tail {U : ℕ} (hu : 0 < U) (hs : U < s) :
    ((s:ℝ)^(1+(1:ℝ)/2))⁻¹ ≤ ((s:ℝ)^(1+(1:ℝ)/4))⁻¹ * ((U:ℝ)^((1:ℝ)/4))⁻¹ := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hu.trans hs
  have hq : 0 < (U:ℝ) := by positivity
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  have hh : (U:ℝ)^((1:ℝ)/4) ≤ (s:ℝ)^((1:ℝ)/4) :=
    Real.rpow_le_rpow hq.le (by exact_mod_cast hs.le) (by norm_num)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (s:ℝ)^(1+(1:ℝ)/4))).trans
  rw [← Real.rpow_add hp, show 1+(1:ℝ)/4+1/4=1+1/2 by norm_num]


lemma finite_complement {f g : ℕ → ℝ} {B : ℝ} (J : Finset ℕ) (hf : HasSum f 0)
    (hg : HasSum g B) (hn : ∀ s, 0 ≤ g s) (h : ∀ s ∉ J, |f s| ≤ g s) :
    |∑ s ∈ J, f s| ≤ B := by
  have ht : HasSum (fun s => if s ∈ J then f s else 0) (∑ s ∈ J, f s) := by
    have hu := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := J)
      (f := fun s => if s ∈ J then f s else 0) (fun s hs => by simp [hs])
    rwa [sum_congr rfl (g := f) (fun s hs => ite_eq_left hs)] at hu
  have hb := ht.sub hf
  rw [sub_zero] at hb
  have hle (s) : |(if s ∈ J then f s else 0) - f s| ≤ g s := by
    by_cases hs : s ∈ J
    · simpa [hs] using hn s
    simpa [hs] using h s hs
  exact abs_le.mpr ⟨hasSum_le (fun s => (abs_le.mp (hle s)).1) hg.neg hb,
    hasSum_le (fun s => (abs_le.mp (hle s)).2) hb hg⟩

def tailCost (m : ℕ) (a z : ℝ) (U : ℕ) :=
  zetaR (1+1/4) * (((U:ℝ)^((1:ℝ)/4))⁻¹ * limitCost m (1/2) a z)

theorem switched_tail (hm : m ≠ 0) (hd : D ≠ 0) (ha : 0 < a) (hz : z = (m:ℝ)/(D*a))
    {U : ℕ} (hu : 0 < U) :
    |∑ s ∈ Icc 1 U, switched D m a z s| ≤ tailCost m a z U := by
  have hz' : 0 ≤ z := by rw [hz]; positivity
  have hc := cost_nn m (1/2) ha.le hz'
  refine finite_complement _ (switched_hasSum hm hd ha hz)
    ((zetaR_sum (by norm_num : (1:ℝ) < 1+1/4)).mul_right
      (((U:ℝ)^((1:ℝ)/4))⁻¹ * limitCost m (1/2) a z)) (fun s => by positivity) ?_
  intro s hs
  by_cases hn : s = 0
  · rw [hn, switched_zero, abs_zero]
    positivity
  have hl : U < s := by simp only [mem_Icc] at hs; omega
  apply (switched_bound hm ha hz' (by norm_num : (0:ℝ) < 1/2) (by norm_num) D s).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pseries_tail hu hl) hc


def outerCost := zetaR (1+1/4) *
  (zetaR (1+1/2) * zetaR (2-1/2) + zetaR 2 * zetaR 2)

lemma outerCost_nn : 0 ≤ outerCost :=
  mul_nonneg (zetaR_nn _) (add_nonneg (mul_nonneg (zetaR_nn _) (zetaR_nn _))
    (mul_nonneg (zetaR_nn _) (zetaR_nn _)))

variable {Y U : ℕ}

lemma tail_uniform (hd : D ≠ 0) (ha : 1 ≤ a) (hz : z = (m:ℝ)/(D*a))
    (hm : (m:ℝ)+1 ≤ Y) (hay : a ≤ Y) :
    tailCost m a z (Y^16) ≤ outerCost / Y := by
  have ha' : 0 < a := by linarith
  have hy : 0 < (Y:ℝ) := by linarith
  have hz' : 0 ≤ z := by rw [hz]; positivity
  have hda : 1 ≤ (D:ℝ)*a := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd) ha
  have hzy : z ≤ Y := by
    rw [hz]
    exact (div_le_self (by positivity) hda).trans (by linarith)
  have ha2 : a ^ ((1:ℝ)/2) ≤ Y := by
    apply le_trans _ hay
    simpa using Real.rpow_le_rpow_of_exponent_le ha (show (1:ℝ)/2 ≤ 1 by norm_num)
  let k := zetaR (1+1/2) * zetaR (2-1/2) + zetaR 2 * zetaR 2
  have hc : limitCost m (1/2) a z ≤ (Y:ℝ)^2 * (k*Y) := by
    unfold limitCost
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) ?_
      (add_nonneg (mul_nonneg (zetaR_nn _) (mul_nonneg (zetaR_nn _) (by positivity)))
        (mul_nonneg (zetaR_nn _) (mul_nonneg (zetaR_nn _) hz'))) (by positivity)
    unfold k
    rw [add_mul, mul_assoc, mul_assoc (zetaR 2) (zetaR 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 (zetaR_nn _))
      (zetaR_nn _)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzy (zetaR_nn _))
      (zetaR_nn _))
  have hp : (((Y^16:ℕ):ℝ))^((1:ℝ)/4) = (Y:ℝ)^4 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hy.le]
    norm_num
  rw [tailCost, hp]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ ((Y:ℝ)^4)⁻¹)) (zetaR_nn (1+1/4))).trans
  change _ ≤ zetaR (1+1/4) * k / Y
  field_simp
  exact le_rfl

lemma pseries_cut (_hb : 0 < β) (hb' : β < 1) (hs : s ∈ Icc 1 U) :
    ((s:ℝ)^β)⁻¹ ≤ ((s:ℝ)^(2-β))⁻¹ * (U:ℝ)^(2*(1-β)) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hs
  have hp : 0 < (s:ℝ) := by exact_mod_cast h₁
  rw [← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.le (by exact_mod_cast h₂ : (s:ℝ) ≤ (U:ℝ))
      (show 0 ≤ 2*(1-β) by linarith)) (by positivity : 0 ≤ (s:ℝ)^(-(2-β))))
  rw [← Real.rpow_add hp, show -(2-β)+2*(1-β) = -β by ring]


def diagonalCost (β Q : ℝ) (Y : ℕ) :=
  zetaR (2-β) * ((Y:ℝ)^(32*(1-β)) * (zetaR (1+β) * (zetaR (2-β) * (4*Q))))

lemma diagonalCost_nn (hQ : 0 ≤ Q) : 0 ≤ diagonalCost β Q Y := by
  have h1 := zetaR_nn (2-β)
  have h2 := zetaR_nn (1+β)
  unfold diagonalCost
  positivity

lemma diagonal_bound (hn : ∀ k, 0 ≤ component D k 0)
    (ha : 1 ≤ a) (hq : a ≤ 4*Q) (hb : 0 < β) (hb' : β < 1) (Y : ℕ) :
    (∑ s ∈ Icc 1 (Y^16), switched D 0 a 0 s) ≤ diagonalCost β Q Y := by
  have ha' : 0 < a := by linarith
  have hq' : 0 < Q := by linarith
  have h1 := zetaR_nn (2-β)
  have h2 := zetaR_nn (1+β)
  let W := zetaR (1+β) * (zetaR (2-β) * (4*Q))
  let scale := (Y:ℝ)^(32*(1-β)) * W
  have hw : 0 ≤ W := by unfold W; positivity
  have hs : 0 ≤ scale := by unfold scale; positivity
  have hz := (zetaR_sum (by linarith : 1 < 2-β)).mul_right scale
  apply le_trans _ (hz.summable.sum_le_tsum (Icc 1 (Y^16)) (fun i _ => by positivity)
    |>.trans hz.tsum_eq.le)
  refine sum_le_sum fun s h => ?_
  rw [switched, zero_div, reverse_zero, sub_zero]
  apply (mul_le_of_le_one_left ((rel_ratio _).forward_nn (by positivity))
    (component_diagonal_le (Nat.ne_of_gt (mem_Icc.mp h).1) hn)).trans
  apply (rate_forward ha' hb hb' _ _).trans
  unfold scale
  rw [← mul_assoc _ ((Y:ℝ)^(32*(1-β))) W]
  have hx : a^β ≤ 4*Q := by
    apply le_trans _ hq
    simpa using Real.rpow_le_rpow_of_exponent_le ha hb'.le
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx h1) h2) (by positivity) (by positivity)
  have ht := pseries_cut hb hb' h
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    show ((16:ℕ):ℝ) * (2*(1-β)) = 32*(1-β) by push_cast; ring] at ht
  exact ht


end
end AdjacentPair.Projective

end FileOrbitSwitch

section FileOrbitSieve

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


lemma box_sum (y : ι → ℝ) (F : ι → ι → ℝ) {d e : ℝ}
    (he : 0 ≤ e) (hd : ∀ i, F i i ≤ d) (ho : ∀ i j, i ≠ j → |F i j| ≤ e) :
    (∑ ij : ι × ι, y ij.1 * y ij.2 * F ij.1 ij.2) ≤
      (d + Fintype.card ι * e) * ∑ i, (y i)^2 := by
  have hm (i j) : y i * y j * F i j ≤ (if j = i then d * (y i)^2 else 0) +
      (e/2) * ((y i)^2 + (y j)^2) := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ← pow_two, mul_comm ((y i)^2)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _))
        (by positivity)
    rw [ite_eq_right (Ne.symm h), zero_add]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (ho i j h) (abs_nonneg _)).trans
    have h' : |y i*y j| ≤ ((y i)^2+(y j)^2)/2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (y i+y j)], by nlinarith [sq_nonneg (y i-y j)]⟩
    apply (mul_le_mul_of_nonneg_right h' he).trans
    exact le_of_eq (by ring)
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hm i j).trans
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

structure Window (m : ι → ι → ℕ) (D Y : ℕ) (Q L C : ℝ) (x u : ι → ℝ) : Prop where
  hd : D ≠ 0
  hy : 0 < Y
  hq : 1 ≤ Q
  hqy : 4*Q ≤ Y
  hl : 0 ≤ L
  hc : 0 ≤ C
  height : level u
  inside : ∀ i, x i ∈ Set.Icc 0 C
  fact : ∀ i j, (m i j : ℝ) = D * (Q * (u i * u j)) * (L * |x i - x j|)
  apart : ∀ i j, i ≠ j → m i j ≠ 0
  size : ∀ i j, (m i j:ℝ) + 1 ≤ Y
  count : Fintype.card ι ≤ Y

variable {m : ι → ι → ℕ} {D Y : ℕ} {Q L C β d : ℝ} {x u : ι → ℝ}

lemma Window.diagonal (h : Window m D Y Q L C x u) (i) : m i i = 0 := by
  have he := h.fact i i
  simpa using he

lemma Window.arg (h : Window m D Y Q L C x u) (i j) :
    1 ≤ Q * (u i * u j) ∧ Q * (u i * u j) ≤ 4*Q := by
  have hu := h.height
  have hq := h.hq
  refine ⟨one_le_mul_of_one_le_of_one_le hq
    (one_le_mul_of_one_le_of_one_le (hu i).1 (hu j).1), ?_⟩
  rw [mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact (mul_le_mul (hu i).2 (hu j).2 (by linarith [(hu j).1]) (by norm_num)).trans (by norm_num)

lemma Window.ratio (h : Window m D Y Q L C x u) (i j) :
    L * |x i - x j| = (m i j:ℝ)/(D*(Q*(u i * u j))) := by
  have hp : 0 < Q*(u i*u j) := zero_lt_one.trans_le (h.arg i j).1
  have hd := h.hd
  rw [h.fact i j, mul_div_cancel_left₀ _ (by positivity)]


def sumCost (β Q : ℝ) (Y : ℕ) := diagonalCost β Q Y + outerCost

lemma sumCost_nn (hQ : 0 ≤ Q) : 0 ≤ sumCost β Q Y := add_nonneg (diagonalCost_nn hQ) outerCost_nn

theorem Window.switched (h : Window m D Y Q L C x u) (hp : Pencil m)
    (hb : 0 < β) (hb' : β < 1) (y : ι → ℝ) :
    (∑ s ∈ Icc 1 (Y^16), ∑ ij : ι × ι, coef (layers m D s) y y ij *
      coefficient D Q s (u ij.1) (u ij.2) (L * |x ij.1 - x ij.2|)) ≤
        sumCost β Q Y * ∑ i, (y i)^2 := by
  let F (i j : ι) := ∑ s ∈ Icc 1 (Y^16),
    Projective.switched D (m i j) (Q * (u i * u j)) (L * |x i - x j|) s
  have hd (i) : F i i ≤ diagonalCost β Q Y := by
    have hn (s) : 0 ≤ component D s 0 := by
      have ht := (hp.psd h.hd s).diag_nonneg (i := i)
      simpa only [layers, Matrix.of_apply, h.diagonal] using ht
    unfold F
    rw [h.diagonal, sub_self, abs_zero, mul_zero]
    exact diagonal_bound hn (h.arg i i).1 (h.arg i i).2 hb hb' _
  have hy := h.hy
  have he := div_nonneg outerCost_nn (show 0 ≤ (Y:ℝ) by positivity)
  have ho (i j) (hij : i ≠ j) : |F i j| ≤ outerCost / Y := by
    have ht := h.arg i j
    exact (switched_tail (h.apart i j hij) h.hd (zero_lt_one.trans_le ht.1) (h.ratio i j)
      (pow_pos hy 16)).trans (tail_uniform h.hd ht.1 (h.ratio i j) (h.size i j)
      (ht.2.trans h.hqy))
  rw [sum_comm]
  apply le_trans _ ((box_sum y F he hd ho).trans ?_)
  · apply le_of_eq
    refine sum_congr rfl fun ij _ => ?_
    unfold F
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [coef, layers, Matrix.of_apply, coefficient, Projective.switched]
    ring
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold sumCost
  apply add_le_add_right
  have ht : (Fintype.card ι:ℝ) ≤ Y := by exact_mod_cast h.count
  apply (mul_le_mul_of_nonneg_right ht he).trans
  rw [mul_div_cancel₀ _ (by positivity)]


/-- Large sieve in a single height interval. In the application Q dominates both
the requested band and the square root of the normalized area. -/
theorem Window.sieve (h : Window m D Y Q L C x u) (hp : Pencil m)
    (hs : Scale β d Q (L*C/Q)) {R : ℝ} (hr : 0 < R)
    {J : Finset ℕ} (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ d*Q ∧ s ≤ Y^16)
    (y : ι → ℝ) :
    (∑ s ∈ J, pair (layers m D s) y y) ≤
      (2 * (2*(L/R*C)+1)) * (2 * sumCost β Q Y) * ∑ i, (y i)^2 := by
  have ht : ∀ s ∈ Icc 1 (Y^16), 0 < s := fun s h' => (mem_Icc.mp h').1
  have hsum := hs.sieve (D := D) (M := layers m D) h.hl h.hc ht (fun s _ => hp.psd h.hd s)
    h.height h.inside (sumCost_nn hs.qpos.le) (h.switched hp hs.beta hs.upper) y
  have hj' : J ⊆ Icc 1 (Y^16) := by
    intro s h'
    exact mem_Icc.mpr ⟨show 0 < s by exact_mod_cast hr.trans_le (hj s h').1,
      (hj s h').2.2⟩
  have hn (s) := pair_nonneg (hp.psd h.hd s) y
  have hl := h.hl
  have hc := h.hc
  have hb : 0 < 2*(2*(L/R*C)+1) := by positivity
  rw [mul_assoc (2*(2*(L/R*C)+1)), ← div_le_iff₀' hb, sum_div]
  apply le_trans _ hsum
  unfold massQuad
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hj' (fun s ht' _ =>
    mul_nonneg (hs.price_nn h.hl h.hc (ht s ht')) (hn s)))
  refine sum_le_sum fun s h' => ?_
  have h₁ := hs.price_lower (D := D) h.hl h.hc (ht s (hj' h')) (hj s h').2.1
  have h₂ := div_le_div_of_nonneg_left hl hr (hj s h').1
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  rw [← one_div]
  apply le_trans _ h₁
  apply one_div_le_one_div_of_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right h₂ hc]


end
end AdjacentPair.Projective

end FileOrbitSieve

section FileOrbitFlags

namespace AdjacentPair.Projective

open Finset Filter
open Matrix hiding mul_inv_rev
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


section Coloring
variable {α : Type*}

def matchMat (f : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if f i = f j then 1 else 0

lemma match_psd (f : ι → α) : (matchMat f).PosSemidef := by
  let e (a : α) (i : ι) : ℝ := if f i = a then 1 else 0
  have h := Matrix.posSemidef_sum (univ.image f) (fun a _ => posSemidef_vecMulVec_self_star (e a))
  convert h using 1
  ext i j
  rw [Matrix.sum_apply, sum_eq_single_of_mem (f i) (mem_image_of_mem f (mem_univ i))]
  · simp [matchMat, e, vecMulVec, @eq_comm _ (f i) (f j)]
  · intro b _ hb
    simp [e, vecMulVec, Ne.symm hb]

omit [Fintype ι] in
lemma center_psd [Fintype α] [Nonempty α] (f : ι → α) :
    (matchMat f - flat ι ((Fintype.card α : ℝ)⁻¹)).PosSemidef := by
  let c : ℝ := (Fintype.card α : ℝ)⁻¹
  let e (a : α) (i : ι) : ℝ := (if f i = a then 1 else 0) - c
  have h := Matrix.posSemidef_sum univ (fun a _ => posSemidef_vecMulVec_self_star (e a))
  convert h using 1
  ext i j
  have he (a : α) : vecMulVec (e a) (star (e a)) i j =
      (if f i = a then (if f j = a then 1 else 0) else 0) -
      (if f i = a then c else 0) - (if f j = a then c else 0) + c^2 := by
    simp only [e, vecMulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    split_ifs <;> ring
  rw [Matrix.sum_apply]
  have hc : (Fintype.card α:ℝ) * c = 1 := by
    unfold c
    have hp := Fintype.card_pos (α := α)
    field_simp
  simp only [matchMat, Matrix.sub_apply, Matrix.of_apply, flat_apply, he, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
    pow_two, ← mul_assoc, hc, one_mul, @eq_comm _ (f j) (f i)]
  change _ - c = _
  ring

end Coloring

abbrev Frame := Matrix.SpecialLinearGroup (Fin 2) ℤ

def crossing (A B : Frame) : ℤ := A 1 0 * B 1 1 - A 1 1 * B 1 0

lemma det_frame (A : Frame) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

lemma crossing_eq (A B : Frame) : crossing A B = (A * B⁻¹) 1 0 := by
  simp [crossing, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

lemma crossing_same (A B C : Frame) : crossing (A*C) (B*C) = crossing A B := by
  rw [crossing_eq, crossing_eq, mul_inv_rev]
  rw [← mul_assoc, mul_inv_cancel_right]

lemma crossing_trans (A B C : Frame) {q : ℕ} (h : (q:ℤ) ∣ crossing A B)
    (h' : (q:ℤ) ∣ crossing B C) : (q:ℤ) ∣ crossing A C := by
  rw [crossing_eq] at h h' ⊢
  rw [show A*C⁻¹ = (A*B⁻¹)*(B*C⁻¹) by group]
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h' _)

def boundary (q : ℕ) : Setoid Frame where
  r A B := (q:ℤ) ∣ crossing A B
  iseqv := {
    refl := fun A => by simp [crossing, mul_comm]
    symm := fun {A B} h => by
      rw [show crossing B A = -crossing A B by unfold crossing; ring]
      exact dvd_neg.mpr h
    trans := fun {A B C} => crossing_trans A B C
  }

def flag (q : ℕ) (A : Frame) := Quotient.mk (boundary q) A
lemma flag_eq (q : ℕ) (A B : Frame) : flag q A = flag q B ↔ (q:ℤ) ∣ crossing A B :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := boundary q) (a := A) (b := B) h⟩

def detTable (F : ι → Frame) (i j : ι) := (crossing (F i) (F j)).natAbs

omit [Fintype ι] in
lemma classes_flag (F : ι → Frame) (q : ℕ) :
    classes (detTable F) q = matchMat (fun i => flag q (F i)) := by
  ext i j
  simp only [classes, matchMat, Matrix.of_apply, detTable, flag_eq, Int.natCast_dvd]
  by_cases h : q ∣ (crossing (F i) (F j)).natAbs <;> simp [h]


variable {q p : ℕ}

lemma color_refine {α : Type*} [Fintype α] [Nonempty α] (F : ι → Frame)
    (c : Frame → α) (hcard : rel q p = (Fintype.card α : ℝ)⁻¹)
    (h : ∀ A B, (↑(q*p:ℕ):ℤ) ∣ crossing A B ↔ (q:ℤ) ∣ crossing A B ∧ c A = c B) :
    (classes (detTable F) (q*p) - rel q p • classes (detTable F) q).PosSemidef := by
  have hh := (match_psd (fun i => flag q (F i))).hadamard (center_psd (fun i => c (F i)))
  convert hh using 1
  ext i j
  rw [classes_flag, classes_flag, hcard]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, smul_eq_mul,
    matchMat, Matrix.of_apply, flat_apply, flag_eq, h]
  by_cases hl : (q:ℤ) ∣ crossing (F i) (F j) <;> simp [hl]

section Prime
variable [Fact p.Prime]

def direction (a b : ZMod p) : Option (ZMod p) :=
  if b = 0 then none else some (a/b)

lemma direction_eq {a b c d : ZMod p} (hab : b = 0 → a ≠ 0) (hcd : d = 0 → c ≠ 0) :
    direction a b = direction c d ↔ a*d - b*c = 0 := by
  by_cases hb : b = 0
  · by_cases hd : d = 0
    · simp [direction, hb, hd]
    · simp [direction, hb, hd, hab hb]
  by_cases hd : d = 0
  · simp [direction, hb, hd, hcd hd]
  simp only [direction, ite_eq_right hb, ite_eq_right hd, Option.some.injEq, sub_eq_zero]
  rw [div_eq_div_iff hb hd, mul_comm c b]

lemma row_ne_zero (A : Frame) (hb : (A 1 1 : ZMod p) = 0) : (A 1 0 : ZMod p) ≠ 0 := by
  intro ha
  have he := congrArg (Int.cast : ℤ → ZMod p) (det_frame A)
  simp [ha, hb] at he

def point (p : ℕ) [Fact p.Prime] (A : Frame) := direction (A 1 0 : ZMod p) (A 1 1)

lemma point_eq (A B : Frame) : point p A = point p B ↔ (p:ℤ) ∣ crossing A B := by
  rw [point, point, direction_eq (row_ne_zero A) (row_ne_zero B),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [crossing]

lemma first_refine (F : ι → Frame) (hp : p.Prime) (h : ¬ p ∣ q) :
    (classes (detTable F) (q*p) - rel q p • classes (detTable F) q).PosSemidef := by
  apply color_refine F (point p)
  · simp [rel_prime hp, h, Fintype.card_option, ZMod.card]
  intro A B
  rw [point_eq, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
  exact ⟨fun t => ⟨dvd_of_mul_right_dvd t, dvd_of_mul_left_dvd t⟩,
    fun t => (hp.coprime_iff_not_dvd.mpr h).symm.mul_dvd_of_dvd_of_dvd t.1 t.2⟩

end Prime


def relativeFrame (q : ℕ) (A : Frame) : Frame := A * (flag q A).out⁻¹
def quotientCoord (q : ℕ) (A : Frame) : ℤ := (relativeFrame q A) 1 0 / (q:ℤ)

lemma relative_coord (q : ℕ) (A : Frame) :
    (relativeFrame q A) 1 0 = q * quotientCoord q A := by
  have hf : flag q A = flag q (flag q A).out := (Quotient.out_eq (flag q A)).symm
  have hd := (flag_eq _ _ _).mp hf
  rw [crossing_eq] at hd
  exact (Int.mul_ediv_cancel' hd).symm

lemma relative_cross {A B : Frame} (h : (q:ℤ) ∣ crossing A B) :
    crossing A B = q * (quotientCoord q A * (relativeFrame q B) 1 1 -
      (relativeFrame q A) 1 1 * quotientCoord q B) := by
  have hf := (flag_eq _ _ _).mpr h
  have ht : crossing (relativeFrame q A) (relativeFrame q B) = crossing A B := by
    unfold relativeFrame
    rw [hf, crossing_same]
  rw [← ht]
  unfold crossing
  rw [relative_coord, relative_coord]
  ring

section Repeat
variable [Fact p.Prime]

def slope (p q : ℕ) [Fact p.Prime] (A : Frame) :=
  (quotientCoord q A : ZMod p) / ((relativeFrame q A) 1 1 : ZMod p)

lemma relative_unit (h : p ∣ q) (A : Frame) : ((relativeFrame q A) 1 1 : ZMod p) ≠ 0 := by
  intro he
  apply row_ne_zero (relativeFrame q A) he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, relative_coord]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _

lemma repeated_refine (F : ι → Frame) (hp : p.Prime) (hq : q ≠ 0) (h : p ∣ q) :
    (classes (detTable F) (q*p) - rel q p • classes (detTable F) q).PosSemidef := by
  apply color_refine F (slope p q)
  · simp [rel_prime hp, h, ZMod.card]
  intro A B
  rw [Nat.cast_mul]
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq
  by_cases h' : (q:ℤ) ∣ crossing A B
  · rw [and_iff_right h', relative_cross h', mul_dvd_mul_iff_left hq',
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, slope, slope,
      div_eq_div_iff (relative_unit h A) (relative_unit h B)]
    push_cast
    rw [sub_eq_zero, mul_comm _ ((relativeFrame q A) 1 1 : ZMod p)]
  · exact iff_of_false (fun t => h' (dvd_of_mul_right_dvd t)) (fun t => h' t.1)
end Repeat

theorem frame_pencil (F : ι → Frame) : Pencil (detTable F) := by
  constructor
  · intro q _
    rw [classes_flag]
    exact match_psd _
  intro q hq p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ q
  · exact repeated_refine F hp hq h
  · exact first_refine F hp h


end
end AdjacentPair.Projective

end FileOrbitFlags

section FileOrbitBand

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-- Relative and absolute layers for coprime factors of the target level. -/
lemma rel_free {D s : ℕ} (hd : D ≠ 0) (hs : s ≠ 0) (h : D.Coprime s) :
    rel D s = rel 1 s := by
  have hi := rel_coprime 1 hd hs h
  rw [rel_mul, one_mul] at hi
  exact mul_left_cancel₀ (rel_pos 1 hd).ne' hi

lemma free_lifted {D s : ℕ} (hd : D ≠ 0) (hs : s ≠ 0) (h : D.Coprime s) (m : ℕ) :
    lifted D m s = hit 1 D m * lifted 1 m s := by
  rw [lifted_eq, lifted_eq, rel_free hd hs h, ← mul_div_assoc]
  have he : D*s ∣ m ↔ D ∣ m ∧ s ∣ m :=
    ⟨fun t => ⟨dvd_of_mul_right_dvd t, dvd_of_mul_left_dvd t⟩,
      fun t => h.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  simp only [hit, one_mul, he]
  split_ifs <;> simp_all

lemma component_free {D s : ℕ} (hd : D ≠ 0) (hs : s ≠ 0) (h : D.Coprime s) (m : ℕ) :
    component D s m = hit 1 D m * component 1 s m := by
  rw [component, component, rel_free hd hs h, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, mul_left_comm (hit 1 D m), mul_sum (s := s.divisorsAntidiagonal)
      (a := hit 1 D m)]
  congr 1
  refine sum_congr rfl fun d hd' => ?_
  have ht := (Nat.mem_divisorsAntidiagonal.mp hd').1
  have h1 : d.1 ≠ 0 := fun t => hs (by rw [← ht, t, zero_mul])
  have h2 := h.of_dvd_right (show d.1 ∣ s from ⟨d.2,ht.symm⟩)
  rw [free_lifted hd h1 h2, mul_assoc]

variable {m : ι → ι → ℕ} {D s : ℕ}

omit [Fintype ι] in
lemma Pencil.base_difference (hp : Pencil m) (hd : D ≠ 0) :
    (classes m D - layers m 1 D).PosSemidef := by
  have he : classes m D =
      ∑ s ∈ D.divisors, rel s (D/s) • layers m 1 s := by
    ext i j
    rw [Matrix.sum_apply]
    have h := reconstruct 1 (m i j) hd
    simp only [one_mul, hit, mul_comm (component _ _ _)] at h
    simpa only [classes, layers, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using h.symm
  rw [he, ← add_sum_erase _ _ (Nat.mem_divisors_self D hd),
    Nat.div_self (Nat.pos_of_ne_zero hd), rel_one, one_smul, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ (fun k _ => (hp.psd one_ne_zero k).smul ((rel_ratio k).nn _))

omit [Fintype ι] in
lemma Pencil.free_difference (hp : Pencil m) (hd : D ≠ 0) (hs : s ≠ 0) (h : D.Coprime s) :
    (layers m D s - layers m 1 (D*s)).PosSemidef := by
  convert (hp.base_difference hd).hadamard (hp.psd one_ne_zero s) using 1
  ext i j
  simp only [layers, Matrix.sub_apply, Matrix.of_apply, Matrix.hadamard_apply,
    classes, component_free hd hs h, component_mul one_ne_zero hd hs h, sub_mul, hit, one_mul]


lemma pair_sub (M N : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pair (M - N) x y = pair M x y - pair N x y := by
  simp only [pair, coef, Matrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

lemma Pencil.free_le (hp : Pencil m) (hd : D ≠ 0) (hs : s ≠ 0) (h : D.Coprime s)
    (y : ι → ℝ) :
    pair (layers m 1 (D*s)) y y ≤ pair (layers m D s) y y := by
  have hn := pair_nonneg (hp.free_difference hd hs h) y
  rw [pair_sub] at hn
  exact sub_nonneg.mp hn

structure Chart (m : ι → ι → ℕ) (A : ℝ) (x u : ι → ℝ) : Prop where
  nn : 0 ≤ A
  height : level u
  inside : ∀ i, x i ∈ Set.Icc 0 1
  fact : ∀ i j, (m i j : ℝ) = A * (u i * u j) * |x i - x j|
  apart : ∀ i j, i ≠ j → m i j ≠ 0

variable {x u : ι → ℝ} {A Q L β d : ℝ} {Y : ℕ}

omit [Fintype ι] in
lemma Chart.separation (h : Chart m A x u) (i j) :
    (m i j:ℝ) ≤ 4*A * |x i - x j| := by
  rw [h.fact, mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ h.nn
  have hu := h.height
  exact (mul_le_mul (hu i).2 (hu j).2 (by linarith [(hu j).1]) (by norm_num)).trans (by norm_num)

omit [Fintype ι] in
lemma Chart.size (h : Chart m A x u) (i j) :
    (m i j:ℝ) ≤ 4*A := by
  apply (h.separation i j).trans
  apply mul_le_of_le_one_right (mul_nonneg (by norm_num) h.nn)
  have hi := h.inside i
  have hj := h.inside j
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hi.2, hj.1], by linarith [hi.1, hj.2]⟩

lemma Chart.count (h : Chart m A x u) (hy : 4*A + 1 ≤ Y) : Fintype.card ι ≤ Y := by
  let f (i : ι) := 4*A*x i
  have h₁ (i) : 0 ≤ f i := mul_nonneg (mul_nonneg (by norm_num) h.nn) (h.inside i).1
  have h₂ (i) : f i < Y := (mul_le_of_le_one_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nn) (h.inside i).2).trans_lt (by linarith)
  let g (i : ι) : Fin Y := ⟨⌊f i⌋₊, (Nat.floor_lt (h₁ i)).mpr (h₂ i)⟩
  have hg : Function.Injective g := by
    intro i j he
    have hh : ⌊f i⌋₊ = ⌊f j⌋₊ := congrArg Fin.val he
    by_contra hij
    have hm : 1 ≤ (m i j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (h.apart i j hij)
    have hlt : |f i - f j| < 1 := by
      have hi := Nat.lt_floor_add_one (f i)
      have hi' := Nat.floor_le (h₁ i)
      rw [hh] at hi hi'
      exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (f j)], by linarith [Nat.floor_le (h₁ j)]⟩
    unfold f at hlt
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.nn)] at hlt
    exact (hm.trans (h.separation i j)).not_gt hlt
  simpa using Fintype.card_le_of_injective g hg

lemma Chart.window (h : Chart m A x u) (hd : D ≠ 0) (hy : 4*A + 1 ≤ Y)
    (hq : 1 ≤ Q) (hq' : 4*Q ≤ Y) : Window m D Y Q (A/(D*Q)) 1 x u := by
  have hQ : 0 < Q := by linarith
  have hY : 0 < Y := by exact_mod_cast (by linarith : 0 < (Y:ℝ))
  refine ⟨hd,hY,hq,hq',div_nonneg h.nn (by positivity), zero_le_one, h.height, h.inside,
    ?_, h.apart, fun i j => by linarith [h.size i j], h.count hy⟩
  intro i j
  rw [h.fact]
  field_simp


def costFactor (β : ℝ) := zetaR (2-β) * (zetaR (1+β) * (zetaR (2-β) * 4)) + outerCost

lemma costFactor_nn (β : ℝ) : 0 ≤ costFactor β := add_nonneg
  (mul_nonneg (zetaR_nn _) (mul_nonneg (zetaR_nn _)
    (mul_nonneg (zetaR_nn _) (by norm_num)))) outerCost_nn

lemma sumCost_bound (hb : β < 1) (hq : 1 ≤ Q) (hy : 0 < Y) :
    sumCost β Q Y ≤ costFactor β * (Y:ℝ)^(32*(1-β)) * Q := by
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hx := Real.one_le_rpow hy' (show 0 ≤ 32*(1-β) by linarith)
  have he := le_mul_of_one_le_right outerCost_nn (one_le_mul_of_one_le_of_one_le hx hq)
  unfold sumCost diagonalCost costFactor
  linarith

structure Permit (β d P : ℝ) (Y : ℕ) : Prop where
  beta : 0 < β
  upper : β < 1
  dpos : 0 < d
  cut : 4 * wasteFactor β * d^β ≤ 1
  pone : 1 ≤ P
  band : 2 ≤ d*P
  minor : 8 * wasteFactor β * (Y:ℝ)^(1-β) ≤ P^2
  major : 2 * (zetaR 2)^2 * (1 + 1/d)^2 ≤ P^2

variable {P R : ℝ}

lemma Permit.scale (h : Permit β d P Y) (hQ : 0 < Q) (hQ' : Q ≤ Y)
    (hL : 0 ≤ L) (ht : L * P^2 ≤ Q) : Scale β d Q (L*1/Q) := by
  refine ⟨h.beta, h.upper, h.dpos, hQ, by positivity, h.cut, ?_, ?_⟩
  · have he := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hQ.le hQ' (sub_nonneg.mpr h.upper.le))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (wasteFactor_nn β))
    have hf := (mul_le_mul_of_nonneg_left (he.trans h.minor) hL).trans ht
    rw [mul_one, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hQ, one_mul]
    linarith
  · have hf := (mul_le_mul_of_nonneg_left h.major hL).trans ht
    rw [mul_one, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hQ, one_mul]
    linarith

def bandSize (A : ℝ) (D : ℕ) (R : ℝ) : ℝ := R + A / (D*R)

lemma band_lo {A R : ℝ} (D : ℕ) (ha : 0 ≤ A) (hr : 1 ≤ R) : R ≤ bandSize A D R := by
  have hr' : 0 < R := by linarith
  exact le_add_of_nonneg_right (by positivity)

lemma choice_scale (hd : D ≠ 0) (ha : 0 ≤ A) (hr : 1 ≤ R) (hp : 1 ≤ P)
    (he : Q = P * bandSize A D R) :
    1 ≤ Q ∧ A / (D*Q) * P ≤ R ∧ A / (D*Q) * P^2 ≤ Q := by
  have hr' : 0 < R := by linarith
  have hl := band_lo D ha hr
  have hq := he.symm ▸ one_le_mul_of_one_le_of_one_le hp (hr.trans hl)
  have hq' : 0 < Q := by linarith
  have hh : A / (D*R) ≤ bandSize A D R := le_add_of_nonneg_left hr'.le
  have hp' : 0 < P := by linarith
  have h₁ : A / (D*Q) * P ≤ R := by
    have hh' := mul_le_mul_of_nonneg_left hh hp'.le
    rw [← he, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hh'
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hq, h₁, ?_⟩
  have he' := mul_le_mul_of_nonneg_left hl hp'.le
  rw [← he] at he'
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ hp'.le).trans (by rwa [mul_comm R P])


theorem Chart.band (h : Chart m A x u) (hm : Pencil m) (hd : D ≠ 0)
    (hr : 1 ≤ R) (hp : Permit β d P Y) (ha : 4*A + 1 ≤ Y)
    (hq : 4*(P * bandSize A D R) ≤ Y)
    {J : Finset ℕ} (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R) (y : ι → ℝ) :
    (∑ s ∈ J, pair (layers m D s) y y) ≤
      (12 * costFactor β * (Y:ℝ)^(32*(1-β)) * P) * bandSize A D R * ∑ i, (y i)^2 := by
  let Q := P * bandSize A D R
  let L := A / (D*Q)
  obtain ⟨hq₁, h₁,h₂⟩ := choice_scale hd h.nn hr hp.pone (show Q = _ by rfl)
  have hq₀ : 0 < Q := by linarith
  change 4 * Q ≤ Y at hq
  have hw := h.window hd ha hq₁ hq
  have hl : 0 ≤ L := hw.hl
  have hs := hp.scale hq₀ (by linarith) hl h₂
  have hr' : 0 < R := by linarith
  have hrq : R ≤ Q :=
    (band_lo D h.nn hr).trans (le_mul_of_one_le_left
      (hr'.le.trans (band_lo _ h.nn hr)) hp.pone)
  have hlim : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ d*Q ∧ s ≤ Y^16 := by
    intro s hj'
    obtain ⟨h₃,h₄⟩ := hj s hj'
    have h₅ := mul_le_mul_of_nonneg_right hp.band hr'.le
    have h₆ := mul_le_mul_of_nonneg_left (band_lo D h.nn hr)
      (mul_nonneg hp.dpos.le (zero_le_one.trans hp.pone))
    rw [mul_assoc d P (bandSize A D R)] at h₆
    have h₇ : (s:ℝ) ≤ Y := by linarith
    exact ⟨h₃, h₄.trans (h₅.trans h₆), (show s ≤ Y by exact_mod_cast h₇).trans
      (Nat.le_self_pow (by norm_num) _)⟩
  apply (hw.sieve hm hs hr' hlim y).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hL : L/R ≤ 1 :=
    (div_le_one hr').mpr ((le_mul_of_one_le_right hl hp.pone).trans h₁)
  rw [mul_one]
  have he : 2*(2*(L/R)+1) ≤ 6 := by linarith
  apply (mul_le_mul he (mul_le_mul_of_nonneg_left
    (sumCost_bound hp.upper hq₁ hw.hy) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (sumCost_nn hq₀.le)) (by norm_num)).trans
  unfold Q
  exact le_of_eq (by ring)

theorem Chart.band_free (h : Chart m A x u) (hm : Pencil m) (hd : D ≠ 0)
    (hr : 1 ≤ R) (hp : Permit β d P Y) (ha : 4*A + 1 ≤ Y)
    (hq : 4*(P * bandSize A D R) ≤ Y)
    {J : Finset ℕ} (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R ∧ D.Coprime s) (y : ι → ℝ) :
    (∑ s ∈ J, pair (layers m 1 (D*s)) y y) ≤
      (12 * costFactor β * (Y:ℝ)^(32*(1-β)) * P) * bandSize A D R * ∑ i, (y i)^2 := by
  apply le_trans _ (h.band hm hd hr hp ha hq (J := J)
    (fun s hs => ⟨(hj s hs).1, (hj s hs).2.1⟩) y)
  apply sum_le_sum
  intro s hs
  have hs' : 1 ≤ (s:ℝ) := hr.trans (hj s hs).1
  exact hm.free_le hd (Nat.ne_of_gt (by exact_mod_cast hs' : 0 < s)) (hj s hs).2.2 y


end
end AdjacentPair.Projective

end FileOrbitBand

section FileOrbitUniform

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


lemma cut_exists {β : ℝ} (hb : 0 < β) :
    ∃ d : ℝ, 0 < d ∧ 4 * wasteFactor β * d^β ≤ 1 := by
  have hn := wasteFactor_nn β
  refine ⟨(4 * wasteFactor β + 1)⁻¹ ^ β⁻¹, by positivity, ?_⟩
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hb.ne', Real.rpow_one,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

lemma permit_later {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) :
    ∃ d : ℝ, ∀ᶠ Y : ℕ in atTop, Permit (1-τ) d ((Y:ℝ)^τ) Y := by
  let β := 1-τ
  have hb : 0 < β := sub_pos.mpr ht'
  have hb' : β < 1 := sub_lt_self _ ht
  obtain ⟨d, hd, hc⟩ := cut_exists hb
  have hr : Tendsto (fun Y : ℕ => (Y:ℝ)^τ) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  refine ⟨d, ?_⟩
  filter_upwards [hr.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop (2/d)),
    hr.eventually (eventually_ge_atTop (8*wasteFactor β)),
    hr.eventually (eventually_ge_atTop (2*zetaR 2 ^ 2*(1+1/d)^2))] with Y h1 h2 h3 h4
  refine ⟨hb,hb',hd,hc,h1,(div_le_iff₀' hd).mp h2,?_,?_⟩
  · rw [sub_sub_cancel, sq]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · exact le_trans h4 (le_self_pow₀ h1 (by norm_num))

def penalty (β P : ℝ) (Y : ℕ) := 12 * costFactor β * (Y:ℝ)^(32*(1-β)) * P

lemma penalty_pow {τ : ℝ} {X : ℕ} (hx : 0 < X) :
    penalty (1-τ) (((X^4:ℕ):ℝ)^τ) (X^4) =
      12 * costFactor (1-τ) * (X:ℝ)^(132*τ) := by
  have hx' : 0 < (X:ℝ) := by positivity
  rw [penalty, Nat.cast_pow, sub_sub_cancel, mul_assoc, ← Real.rpow_add (by positivity),
    ← Real.rpow_natCast_mul hx'.le, show ((4:ℕ):ℝ) * (32*τ + τ) = 132*τ by push_cast; ring]


structure Uniform (X : ℕ) (ε : ℝ) : Prop where
  large : 8 ≤ (X:ℝ)
  choices : ∃ β d P, Permit β d P (X^4) ∧ P ≤ X ∧ penalty β P (X^4) ≤ (X:ℝ)^ε

lemma uniform_later {ε : ℝ} (he : 0 < ε) : ∀ᶠ X : ℕ in atTop, Uniform X ε := by
  let τ := min (1/8 : ℝ) (ε/200)
  have ht : 0 < τ := by unfold τ; positivity
  have ht1 : 4*τ ≤ 1 := by linarith [min_le_left (1/8:ℝ) (ε/200)]
  have ht2 : 132*τ < ε := by linarith [min_le_right (1/8:ℝ) (ε/200)]
  obtain ⟨d, hd⟩ := permit_later ht (by linarith)
  have hlim : Tendsto (fun X : ℕ => X^4) atTop atTop := by
    exact tendsto_atTop_mono (f := id) (fun n => Nat.le_self_pow (by norm_num) n) tendsto_id
  have hr : Tendsto (fun X : ℕ => (X:ℝ)^(ε-132*τ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ht2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually hd, eventually_ge_atTop 8,
    hr.eventually (eventually_ge_atTop (12 * costFactor (1-τ)))] with X h hp hc
  have hx : (8:ℝ) ≤ X := by exact_mod_cast hp
  have hx' : 0 < (X:ℝ) := by linarith
  refine ⟨hx, 1-τ, d, ((X^4:ℕ):ℝ)^τ, h, ?_, ?_⟩
  · rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx'.le]
    have ha := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (X:ℝ)) ht1
    norm_num at ha ⊢
    exact ha
  · rw [penalty_pow (by omega : 0 < X)]
    change 12 * costFactor (1-τ) ≤ (X:ℝ)^(ε-132*τ) at hc
    rwa [Real.rpow_sub hx', le_div_iff₀ (by positivity)] at hc


variable {X D : ℕ} {A R ε P : ℝ}

lemma Uniform.bounds (h : Uniform X ε) (hd : D ≠ 0) (ha : 0 ≤ A) (ha' : A ≤ X)
    (hr : 1 ≤ R) (hr' : R ≤ X) (_hp : 1 ≤ P) (hp' : P ≤ X) :
    4 * A + 1 ≤ ((X^4:ℕ):ℝ) ∧ 4 * (P * bandSize A D R) ≤ ((X^4:ℕ):ℝ) := by
  have hx := h.large
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hx2 : 8 * (X:ℝ)^2 ≤ (X:ℝ)^4 := by
    rw [show (X:ℝ)^4 = (X:ℝ)^2 * (X:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hdx : 1 ≤ (D:ℝ)*R :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.pos_of_ne_zero hd) hr
  have hb : bandSize A D R ≤ 2*(X:ℝ) := by
    unfold bandSize
    linarith [div_le_self ha hdx]
  have hb' := band_lo D ha hr
  have hle := mul_le_mul hp' hb (by linarith) (by positivity)
  rw [Nat.cast_pow]
  exact ⟨by nlinarith, by linarith⟩

variable {m : ι → ι → ℕ} {x u : ι → ℝ} {J : Finset ℕ}

theorem Uniform.relative (h : Uniform X ε) (hc : Chart m A x u) (hm : Pencil m)
    (hd : D ≠ 0) (ha : A ≤ X) (hr : 1 ≤ R) (hr' : R ≤ X)
    (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R) (y : ι → ℝ) :
    (∑ s ∈ J, pair (layers m D s) y y) ≤ (X:ℝ)^ε * bandSize A D R * ∑ i, (y i)^2 := by
  obtain ⟨β,d,P,hp,hp',he⟩ := h.choices
  obtain ⟨h₁,h₂⟩ := h.bounds hd hc.nn ha hr hr' hp.pone hp'
  have hb := (zero_le_one.trans hr).trans (band_lo D hc.nn hr)
  exact (hc.band hm hd hr hp h₁ h₂ hj y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hb) (by positivity))

theorem Uniform.absolute (h : Uniform X ε) (hc : Chart m A x u) (hm : Pencil m)
    (hd : D ≠ 0) (ha : A ≤ X) (hr : 1 ≤ R) (hr' : R ≤ X)
    (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R ∧ D.Coprime s) (y : ι → ℝ) :
    (∑ s ∈ J, pair (layers m 1 (D*s)) y y) ≤ (X:ℝ)^ε * bandSize A D R * ∑ i, (y i)^2 := by
  obtain ⟨β,d,P,hp,hp',he⟩ := h.choices
  obtain ⟨h₁,h₂⟩ := h.bounds hd hc.nn ha hr hr' hp.pone hp'
  have hb := (zero_le_one.trans hr).trans (band_lo D hc.nn hr)
  exact (hc.band_free hm hd hr hp h₁ h₂ hj y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hb) (by positivity))

theorem Uniform.single (h : Uniform X ε) (hc : Chart m A x u) (hm : Pencil m)
    (hd : D ≠ 0) (ha : A ≤ X) (y : ι → ℝ) :
    pair (classes m D) y y ≤ (X:ℝ)^ε * (1+A/D) * ∑ i, (y i)^2 := by
  have he : layers m D 1 = classes m D := by
    ext i j
    simp [layers, classes, component_one, hit]
  have hl := h.large
  have ht := h.relative hc hm hd ha (R := 1) le_rfl (by linarith)
    (J := {1}) (fun s hs => by simp only [mem_singleton] at hs; norm_num [hs]) y
  simpa [he, bandSize] using ht


end
end AdjacentPair.Projective

end FileOrbitUniform
