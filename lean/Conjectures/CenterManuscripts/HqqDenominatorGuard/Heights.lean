import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.IntegerWitnesses

namespace HqqRepair

open MvPolynomial HqqWitness

def Projects (D : ℚ → Prop) : Prop :=
  ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ,
    (∃ w : Fin m → ℚ, aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0) ↔ D q

variable {α : Type}

noncomputable def points (i : α) (s : Finset ℚ) : MvPolynomial α ℤ :=
  ∏ a ∈ s, (X i * C (a.den : ℤ) - C a.num)

theorem eval_points (i : α) (s : Finset ℚ) (x : α → ℚ) :
    aeval x (points i s) = 0 ↔ x i ∈ s := by
  have factor (a : ℚ) : aeval x (X i * C (a.den : ℤ) - C a.num) = 0 ↔ x i = a := by
    simp [sub_eq_zero]
    rw [← Rat.mul_den_eq_num a]
    exact mul_left_inj' (Nat.cast_ne_zero.mpr a.den_ne_zero)
  rw [points, map_prod, Finset.prod_eq_zero_iff]
  simp only [factor]
  simp

/-- Multiply by the polynomial of the values to restore. A single inverse
coordinate excludes all exceptional values before the multiplication. -/
theorem change_finite {D : ℚ → Prop} (h : Projects D) (remove add : Finset ℚ) :
    Projects (fun q => q ∈ add ∨ D q ∧ q ∉ remove) := by
  obtain ⟨m, P, hp⟩ := h
  let link : Fin (m+1) → Fin (m+2) := Fin.cases 0 (fun i => i.succ.succ)
  let F : MvPolynomial (Fin (m+2)) ℤ :=
    points 0 add * ((rename link P)^2 + (X 1 * points 0 remove - 1)^2)
  have key (q u : ℚ) (w : Fin m → ℚ) :
      aeval (Fin.cons q (Fin.cons u w) : Fin (m+2) → ℚ) F = 0 ↔
        q ∈ add ∨ aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0 ∧
          u * aeval (Fin.cons q (Fin.cons u w) : Fin (m+2) → ℚ) (points 0 remove) = 1 := by
    have e : (Fin.cons q (Fin.cons u w) : Fin (m+2) → ℚ) ∘ link =
        (Fin.cons q w : Fin (m+1) → ℚ) := by
      funext j
      cases j using Fin.cases <;> simp [link]
    simp only [F, map_mul, mul_eq_zero, eval_points, map_add, map_pow, sq_add_sq_eq_zero,
      aeval_rename, e, map_sub, map_one, sub_eq_zero, aeval_X, Fin.cons_zero, Fin.cons_one]
  have constant (q u : ℚ) (w : Fin m → ℚ) :
      aeval (Fin.cons q (Fin.cons u w) : Fin (m+2) → ℚ) (points 0 remove) =
        aeval (fun _ : Fin (m+2) => q) (points 0 remove) := by
    simp only [points, map_prod, map_sub, map_mul, aeval_C, aeval_X, Fin.cons_zero]
  refine ⟨m+1, F, fun q => ?_⟩
  constructor
  · rintro ⟨v, hv⟩
    have h := (key q (v 0) (Fin.tail v)).mp (by simpa using hv)
    rcases h with ha | ⟨hw, he⟩
    · exact Or.inl ha
    · refine Or.inr ⟨(hp q).mp ⟨_, hw⟩, fun hb => ?_⟩
      rw [constant, (eval_points 0 remove (fun _ : Fin (m+2) => q)).mpr hb, mul_zero] at he
      exact zero_ne_one he
  · rintro (ha | ⟨hq, hb⟩)
    · exact ⟨Fin.cons 0 0, (key q 0 0).mpr (Or.inl ha)⟩
    obtain ⟨w, hw⟩ := (hp q).mpr hq
    let b := aeval (fun _ : Fin (m+2) => q) (points 0 remove)
    have hn : b ≠ 0 := mt (eval_points 0 remove (fun _ : Fin (m+2) => q)).mp hb
    refine ⟨Fin.cons b⁻¹ w, (key q _ w).mpr (Or.inr ⟨hw, ?_⟩)⟩
    rw [constant]
    exact inv_mul_cancel₀ hn

theorem recover {D : ℚ → Prop} (h : Projects D)
    (miss : {q : ℚ | (∃ z : ℤ, (z : ℚ) = q) ∧ ¬ D q}.Finite)
    (extra : {q : ℚ | D q ∧ ¬ ∃ z : ℤ, (z : ℚ) = q}.Finite) : IntegerTest := by
  classical
  obtain ⟨m, P, hp⟩ := change_finite h extra.toFinset miss.toFinset
  refine ⟨m, P, fun q => (hp q).trans ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  tauto

end HqqRepair

namespace HqqContact

open Height HqqRepair

/-- Signed discrepancy between a rational input and an integer index. -/
def delta (q : ℚ) (n : ℤ) : ℤ := q.num - (q.den : ℤ) * n

theorem exact_of_zero (q : ℚ) (n : ℤ) (h : delta q n = 0) : (n : ℚ) = q := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.den_ne_zero : (q.den : ℚ) ≠ 0)
  rw [Rat.mul_den_eq_num, mul_comm]
  have hq := (sub_eq_zero.mp h).symm
  exact_mod_cast hq

theorem discrepancy_le (q : ℚ) (n : ℤ) :
    ((delta q n).natAbs : ℝ) ≤ mulHeight₁ q * (1 + (n.natAbs : ℝ)) := by
  have h : (delta q n).natAbs ≤ max q.num.natAbs q.den * (1 + n.natAbs) := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_add, mul_one]
    exact Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [Rat.mulHeight₁_eq_max]
  exact_mod_cast h

/-- One copy of each prime is enough, with no lower bound on its multiplicity. -/
theorem estimate {q : ℚ} {n : ℤ} {m : ℕ} (h : delta q n ≠ 0)
    (hm : 0 < m) (hd : m ∣ (delta q n).natAbs) :
    Real.log (m : ℝ) ≤ logHeight₁ q + (n.natAbs : ℝ) := by
  have h₁ : (m : ℝ) ≤ (delta q n).natAbs :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)
  have ht : 0 < 1 + (n.natAbs : ℝ) := by positivity
  refine (Real.log_le_log (Nat.cast_pos.mpr hm) (h₁.trans (discrepancy_le q n))).trans ?_
  rw [Real.log_mul (mulHeight₁_pos q).ne' ht.ne', logHeight₁_eq_log_mulHeight₁]
  linarith [Real.log_le_sub_one_of_pos ht]

variable {M : ℚ → ℕ} {B : ℝ}

def Price (M : ℚ → ℕ) (B : ℝ) : Prop :=
  ∀ x : ℚ, 0 < M x ∧ logHeight₁ x ≤ B + 7 * Real.log (M x : ℝ)

def Hits (M : ℚ → ℕ) (q : ℚ) (n : ℤ) (x : ℚ) : Prop :=
  M x ∣ (delta q n).natAbs

noncomputable def fee (B : ℝ) : ℝ := (totalWeight ℚ : ℝ) * Real.log 2 + 2 * B

theorem shifted (hm : Price M B) {q s x : ℚ} {n : ℤ} (h : delta q n ≠ 0)
    (hs : Hits M q n s) (hx : Hits M q n (s+x)) :
    logHeight₁ x ≤ fee B + 14 * (logHeight₁ q + (n.natAbs : ℝ)) := by
  have ha := estimate h (hm s).1 hs
  have hb := estimate h (hm (s+x)).1 hx
  have he := logHeight₁_sub_le (s+x) s
  rw [add_sub_cancel_left] at he
  unfold fee
  linarith only [he, ha, hb, (hm s).2, (hm (s+x)).2]

/-- Using the fifteenth power leaves one full copy of the input height after
subtracting the fourteen copies from the two shifted contacts. -/
theorem input_height (hm : Price M B) {q s : ℚ} {n : ℤ} (h : delta q n ≠ 0)
    (hs : Hits M q n s) (hq : Hits M q n (s+q^15)) :
    logHeight₁ q ≤ fee B + 14 * (n.natAbs : ℝ) := by
  have hq' := shifted hm h hs hq
  rw [logHeight₁_pow, show ((15 : ℕ) : ℝ) = 15 by norm_num] at hq'
  linarith only [hq']

theorem index_bound {r b L : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ L)
    (he : r^2 ≤ L * (1 + 30*b + 420*r)) :
    r ≤ 1 + |L * (1 + 30*b)| + 420*L := by
  by_cases h : r ≤ 1
  · linarith [abs_nonneg (L * (1 + 30*b))]
  have ht := lt_of_not_ge h
  have hprod := le_mul_of_one_le_right (abs_nonneg (L * (1 + 30*b))) ht.le
  apply le_of_mul_le_mul_right _ (show 0 < r by linarith)
  linarith only [hr, he, hprod, le_abs_self (L * (1 + 30*b))]

/-- The first two shifts couple the input to the index. The other two
control the two coordinates of a point on a curve over a quadratic field. -/
def Witness (M : ℚ → ℕ) (L : ℝ) (q : ℚ) : Prop :=
  ∃ (n : ℤ) (s x y : ℚ), (n.natAbs : ℝ)^2 ≤ L * (1 + logHeight₁ x + logHeight₁ y) ∧
    Hits M q n s ∧ Hits M q n (s+q^15) ∧ Hits M q n (s+x) ∧ Hits M q n (s+y)

theorem finite_errors (hm : Price M B) {L : ℝ} (hl : 0 ≤ L) :
    {q : ℚ | Witness M L q ∧ ¬ ∃ n : ℤ, (n : ℚ) = q}.Finite := by
  let R := 1 + |L * (1 + 30*fee B)| + 420*L
  refine (NumberField.finite_setOfPred_logHeight₁_le ℚ (fee B + 14*R)).subset ?_
  rintro q ⟨⟨n, s, x, y, he, hs, hq, hx, hy⟩, hnot⟩
  have hd : delta q n ≠ 0 := fun h => hnot ⟨n, exact_of_zero q n h⟩
  have hu := input_height hm hd hs hq
  have hx' := shifted hm hd hs hx
  have hy' := shifted hm hd hs hy
  have hr : (n.natAbs : ℝ) ≤ R := by
    apply index_bound (by positivity) hl
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hl)
    linarith only [hu, hx', hy']
  change logHeight₁ q ≤ _
  linarith only [hu, hr]

end HqqContact

namespace HqqGrowth

open Height WeierstrassCurve WeierstrassCurve.Affine

theorem lower_difference (f : ℕ → ℝ) (hz : f 0 = 0) (ho : 1 ≤ f 1)
    (h : ∀ n : ℕ, (2 : ℝ) ≤ f (n+2) + f n - 2 * f (n+1)) (n : ℕ) :
    (n : ℝ)^2 ≤ f n := by
  have hd (k : ℕ) : 2 * (k : ℝ) + 1 ≤ f (k+1) - f k := by
    induction k with
    | zero => simpa [hz] using ho
    | succ k ih =>
      rw [Nat.cast_succ]
      exact by linarith only [ih, h k]
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih, hd n]

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem cast_height_nat (K : Type*) [Field K] [AdmissibleAbsValues K] (n : ℕ) :
    logHeight₁ (n : K) ≤ (totalWeight K : ℝ) * Real.log n := by
  simpa using logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))

theorem cast_height (K : Type*) [Field K] [AdmissibleAbsValues K] [CharZero K] (q : ℚ) :
    logHeight₁ (q : K) ≤ 2 * (totalWeight K : ℝ) * logHeight₁ q := by
  have small (m : ℕ) (hm : m ≤ max q.num.natAbs q.den) :
      logHeight₁ (m : K) ≤ (totalWeight K : ℝ) * logHeight₁ q := by
    rcases eq_or_ne m 0 with rfl | h
    · simp only [Nat.cast_zero, logHeight₁_zero]
      exact mul_nonneg (by positivity) (zero_le_logHeight₁ _)
    refine (cast_height_nat K m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Rat.logHeight₁_eq_log_max]
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hm)
  have ht : logHeight₁ (q.num : K) = logHeight₁ (q.num.natAbs : K) := by
    rcases Int.natAbs_eq q.num with he | he
    · rw [he, Int.cast_natCast, Int.natAbs_natCast]
    · rw [he, Int.cast_neg, Int.cast_natCast, logHeight₁_neg, Int.natAbs_neg, Int.natAbs_natCast]
  rw [Rat.cast_def, div_eq_mul_inv]
  apply (logHeight₁_mul_le _ _).trans
  rw [ht, logHeight₁_inv]
  linarith only [small _ (le_max_left _ _), small _ (le_max_right _ _)]

theorem coordinates [CharZero F] (a : F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℚ,
      logHeight₁ ((x : F) + (y : F) * a) ≤ L * (1 + logHeight₁ x + logHeight₁ y) := by
  let d : ℝ := totalWeight F
  let B := d * Real.log 2 + logHeight₁ a
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : 0 ≤ B := by
    exact add_nonneg (mul_nonneg hd (Real.log_nonneg (by norm_num))) (zero_le_logHeight₁ a)
  refine ⟨B + 2*d, by positivity, fun x y => ?_⟩
  refine (logHeight₁_add_le _ _).trans ?_
  have hx := cast_height F x
  have hy := cast_height F y
  have he := logHeight₁_mul_le (y : F) a
  change logHeight₁ (x : F) ≤ 2*d*logHeight₁ x at hx
  change logHeight₁ (y : F) ≤ 2*d*logHeight₁ y at hy
  have hp := mul_nonneg hb (add_nonneg (zero_le_logHeight₁ x) (zero_le_logHeight₁ y))
  change d * Real.log 2 + _ + _ ≤ _
  unfold B at hp ⊢
  linarith only [hx, hy, he, hp, hd]

variable [DecidableEq F] {E : Affine F}

theorem high_multiples (Q : E.Point) (C : ℝ)
    (he : ∀ U V : E.Point,
      |(U+V).naiveHeight + (U-V).naiveHeight - 2 * (U.naiveHeight + V.naiveHeight)| ≤ C)
    (hc : C + 2 ≤ Q.naiveHeight) (n : ℤ) :
    (n.natAbs : ℝ)^2 ≤ (n • Q).naiveHeight := by
  have h₀ : 0 ≤ C := (abs_nonneg _).trans (he Q Q)
  let f := fun k : ℕ => (k • Q).naiveHeight
  have h (k : ℕ) : (2 : ℝ) ≤ f (k+2) + f k - 2 * f (k+1) := by
    have ht := (abs_le.mp (he ((k+1) • Q) Q)).1
    rw [← succ_nsmul, show (k+1) • Q - Q = k • Q by rw [succ_nsmul, add_sub_cancel_right]] at ht
    unfold f
    linarith only [hc, h₀, ht]
  have hz : f 0 = 0 := by simp [f, Point.naiveHeight_eq_logHeight₁]
  have ho : 1 ≤ f 1 := by simpa [f] using (show 1 ≤ Q.naiveHeight by linarith)
  have ht := lower_difference f hz ho h n.natAbs
  unfold f at ht
  rcases Int.natAbs_eq n with hn | hn
  · rw [hn]
    simpa only [Int.natAbs_natCast, natCast_zsmul] using ht
  · rw [hn]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, neg_smul, natCast_zsmul,
      Point.naiveHeight, Point.xRep_neg] using ht

theorem quadratic [E.IsElliptic] [Northcott (logHeight₁ (K := F))]
    (P : E.Point) (hp : ¬ IsOfFinAddOrder P) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℤ, (n.natAbs : ℝ)^2 ≤ (n • (k • P)).naiveHeight := by
  obtain ⟨C, he⟩ := approx_parallelogram_law E
  have hi := Set.infinite_range_of_injective
    (injective_zsmul_iff_not_isOfFinAddOrder.mpr hp)
  have hf : {Q : E.Point | Q.naiveHeight ≤ C+2}.Finite := finite_naiveHeight_le E (C+2)
  obtain ⟨Q, ⟨k, rfl⟩, hq⟩ := Set.not_subset.mp (fun hs => hi (hf.subset hs))
  have h : C + 2 < (k • P).naiveHeight := lt_of_not_ge hq
  have hk : k ≠ 0 := by
    intro hz
    rw [hz, zero_smul, Point.naiveHeight_eq_logHeight₁, Point.xRep_zero] at h
    simp at h
    linarith [(abs_nonneg _).trans (he P P)]
  exact ⟨k, hk, high_multiples _ C he h.le⟩

end HqqGrowth

namespace HqqSparse

open Height HqqContact HqqRepair WeierstrassCurve

variable {F : Type*} [Field F] [CharZero F] [AdmissibleAbsValues F]
variable [DecidableEq F] {E : Affine F}

/-- Index and coordinates are only needed in the proof of soundness.
They are not additional variables of the Diophantine predicate. -/
def Certified (M : ℚ → ℕ) (a : F) (Q : E.Point) (D : ℚ → Prop) : Prop :=
  ∀ q, D q → ∃ (n : ℤ) (s x y : ℚ), (n • Q).xRep 0 = (x : F) + (y : F) * a ∧
    Hits M q n s ∧ Hits M q n (s+q^15) ∧ Hits M q n (s+x) ∧ Hits M q n (s+y)

variable [E.IsElliptic] [Northcott (logHeight₁ (K := F))]

theorem certified_errors {M : ℚ → ℕ} {B : ℝ} (hm : Price M B) (a : F)
    (P : E.Point) (hp : ¬ IsOfFinAddOrder P) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ D, Certified M a (k • P) D →
      {q : ℚ | D q ∧ ¬ ∃ z : ℤ, (z : ℚ) = q}.Finite := by
  obtain ⟨k, hk, hQ⟩ := HqqGrowth.quadratic P hp
  obtain ⟨L, hL, he⟩ := HqqGrowth.coordinates a
  refine ⟨k, hk, fun D hd => (finite_errors hm hL).subset ?_⟩
  rintro q ⟨hq, hn⟩
  obtain ⟨n, s, x, y, hc, hs, hu, hx, hy⟩ := hd q hq
  refine ⟨⟨n, s, x, y, ?_, hs, hu, hx, hy⟩, hn⟩
  specialize hQ n
  rw [Affine.Point.naiveHeight_eq_logHeight₁, hc] at hQ
  exact hQ.trans (he x y)

theorem integers_of_all_nonzero {D : ℚ → Prop} (proj : Projects D)
    (complete : ∀ z : ℤ, z ≠ 0 → D z)
    (h : {q : ℚ | D q ∧ ¬ ∃ z : ℤ, (z : ℚ) = q}.Finite) :
    HqqWitness.IntegerTest := by
  refine HqqRepair.recover proj ((Set.finite_singleton 0).subset ?_) h
  rintro q ⟨⟨n, rfl⟩, hn⟩
  have he : n = 0 := Classical.byContradiction fun ht => hn (complete n ht)
  simp [he]

end HqqSparse
