import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Disc

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {x y z : F k} {u : O k} {m n : ℤ}

theorem inc_inj (k : Type) [Field k] : Function.Injective (inc k) :=
  IsFractionRing.injective (O k) (F k)

theorem tau_ne (k : Type) [Field k] : tau k ≠ 0 :=
  (map_ne_zero_iff (inc k) (inc_inj k)).mpr PowerSeries.X_ne_zero

theorem intg_inc (u : O k) : Intg (inc k u) := ⟨u, rfl⟩

theorem intg_zero : Intg (0 : F k) := ⟨0, (map_zero _).symm⟩

theorem intg_one : Intg (1 : F k) := ⟨1, (map_one _).symm⟩

theorem Intg.add (hx : Intg x) (hy : Intg y) : Intg (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (map_add _ _ _).symm⟩

theorem Intg.neg (hx : Intg x) : Intg (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, (map_neg _ _).symm⟩

theorem Intg.sub (hx : Intg x) (hy : Intg y) : Intg (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Intg.mul (hx : Intg x) (hy : Intg y) : Intg (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, (map_mul _ _ _).symm⟩

theorem Intg.pow (hx : Intg x) (r : ℕ) : Intg (x ^ r) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ r, (map_pow _ _ _).symm⟩

theorem intg_intCast (r : ℤ) : Intg (r : F k) := ⟨r, (map_intCast _ _).symm⟩

theorem intg_natCast (r : ℕ) : Intg (r : F k) := ⟨r, (map_natCast _ _).symm⟩

theorem level_zero_iff : Level 0 z ↔ Intg z := by simp [Level]

theorem level_zero (n : ℤ) : Level n (0 : F k) := by
  rw [Level, mul_zero]
  exact intg_zero

theorem Intg.level (hx : Intg x) : Level 0 x := level_zero_iff.mpr hx

theorem Level.add (hx : Level n x) (hy : Level n y) : Level n (x + y) := by
  unfold Level at *
  rw [mul_add]
  exact hx.add hy

theorem Level.neg (hx : Level n x) : Level n (-x) := by
  unfold Level at *
  rw [mul_neg]
  exact hx.neg

theorem Level.sub (hx : Level n x) (hy : Level n y) : Level n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Level.mul (hx : Level n x) (hy : Level m y) : Level (n + m) (x * y) := by
  unfold Level at *
  rw [neg_add, zpow_add₀ (tau_ne k), mul_mul_mul_comm]
  exact hx.mul hy

theorem level_iff : Level n z ↔ ∃ u : O k, z = tau k ^ n * inc k u := by
  unfold Level Intg
  rw [zpow_neg]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha, mul_inv_cancel_left₀ (zpow_ne_zero n (tau_ne k))]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, inv_mul_cancel_left₀ (zpow_ne_zero n (tau_ne k)) _⟩

theorem Level.mono (hx : Level n x) (h : m ≤ n) : Level m x := by
  have hp : Intg (tau k ^ (n - m)) := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr h), zpow_natCast]
    exact (intg_inc _).pow _
  unfold Level at *
  rw [show -m = (n - m) + -n by omega, zpow_add₀ (tau_ne k), mul_assoc]
  exact hp.mul hx

theorem Level.mul_intg (hx : Level n x) (hy : Intg y) : Level n (x * y) := by
  simpa using hx.mul hy.level

theorem Intg.mul_level (hx : Intg x) (hy : Level n y) : Level n (x * y) := by
  simpa using hx.level.mul hy

theorem Level.intg (hx : Level n x) (h : 0 ≤ n) : Intg x :=
  level_zero_iff.mp (hx.mono h)

theorem Level.pow (hx : Level n x) (r : ℕ) : Level (n * r) (x ^ r) := by
  induction r with
  | zero => simpa using (intg_one (k := k)).level
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hx

theorem level_sum {ι : Type} (s : Finset ι) {g : ι → F k}
    (h : ∀ i ∈ s, Level n (g i)) : Level n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact level_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem intg_sum {ι : Type} (s : Finset ι) {g : ι → F k}
    (h : ∀ i ∈ s, Intg (g i)) : Intg (∑ i ∈ s, g i) :=
  level_zero_iff.mp (level_sum s fun i hi => (h i hi).level)

theorem Exact.level (hx : Exact n x) : Level n x := hx.1

theorem Exact.ne (hx : Exact n x) : x ≠ 0 := by
  rintro rfl
  exact hx.2 (level_zero _)

theorem Exact.ge (hx : Exact n x) (hy : Level m x) : m ≤ n := by
  by_contra h
  exact hx.2 (hy.mono (by omega))

theorem Exact.mono (hx : Exact n x) (h : m ≤ n) : Level m x := hx.level.mono h

theorem Exact.unique (hx : Exact n x) (hy : Exact m x) : n = m :=
  le_antisymm (hy.ge hx.level) (hx.ge hy.level)

theorem Exact.level_iff (hx : Exact n x) : Level m x ↔ m ≤ n :=
  ⟨hx.ge, hx.mono⟩

theorem Exact.intg_iff (hx : Exact n x) : Intg x ↔ 0 ≤ n := by
  rw [← level_zero_iff, hx.level_iff]

theorem Exact.add_high (hx : Exact n x) (hy : Level (n + 1) y) : Exact n (x + y) :=
  ⟨hx.level.add (hy.mono (by omega)), fun h => hx.2 (by simpa using h.sub hy)⟩

theorem Exact.sub_high (hx : Exact n x) (hy : Level (n + 1) y) : Exact n (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add_high hy.neg

theorem Exact.neg (hx : Exact n x) : Exact n (-x) :=
  ⟨hx.level.neg, fun h => hx.2 (by simpa using h.neg)⟩

private theorem next_level_iff (n : ℤ) (u : O k) :
    Level (n + 1) (tau k ^ n * inc k u) ↔ PowerSeries.X ∣ u := by
  rw [level_iff]
  constructor
  · rintro ⟨v, hv⟩
    rw [zpow_add₀ (tau_ne k), zpow_one, mul_assoc] at hv
    refine ⟨v, (inc_inj k) ?_⟩
    rw [map_mul]
    exact mul_left_cancel₀ (zpow_ne_zero n (tau_ne k)) hv
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    rw [map_mul, zpow_add₀ (tau_ne k), zpow_one, mul_assoc]
    rfl

private theorem normalized_exact (n : ℤ) (u : O k) :
    Exact n (tau k ^ n * inc k u) ↔ IsUnit u := by
  have h : Level n (tau k ^ n * inc k u) := level_iff.mpr ⟨u, rfl⟩
  rw [Exact, and_iff_right h, next_level_iff, PowerSeries.X_dvd_iff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

theorem exact_iff : Exact n z ↔ ∃ u : O k, IsUnit u ∧ z = tau k ^ n * inc k u := by
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := level_iff.mp hz.level
    exact ⟨a, (normalized_exact _ _).mp hz, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (normalized_exact _ _).mpr ha

theorem Exact.mul (hx : Exact n x) (hy : Exact m y) : Exact (n + m) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := exact_iff.mp hx
  obtain ⟨b, hb, rfl⟩ := exact_iff.mp hy
  refine exact_iff.mpr ⟨a * b, ha.mul hb, ?_⟩
  rw [map_mul, zpow_add₀ (tau_ne k), mul_mul_mul_comm]

theorem Exact.inv (hx : Exact n x) : Exact (-n) x⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := exact_iff.mp hx
  let b : O k := ↑(ha.unit⁻¹)
  have hab : a * b = 1 := ha.unit.val_inv
  have hb : inc k b = (inc k a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, hab, map_one]
  refine exact_iff.mpr ⟨b, (ha.unit⁻¹).isUnit, ?_⟩
  rw [zpow_neg, hb, mul_inv]

theorem Exact.div (hx : Exact n x) (hy : Exact m y) : Exact (n - m) (x / y) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem exact_inc (hu : IsUnit u) : Exact 0 (inc k u) := by
  simpa using (normalized_exact 0 u).mpr hu

theorem exact_one : Exact 0 (1 : F k) := by
  simpa using (exact_inc (u := (1 : O k)) isUnit_one)

theorem exact_tau (k : Type) [Field k] : Exact 1 (tau k) := by
  simpa using (normalized_exact 1 (1 : O k)).mpr isUnit_one

theorem Exact.pow (hx : Exact n x) (r : ℕ) : Exact (n * r) (x ^ r) := by
  induction r with
  | zero => simpa using (exact_one (k := k))
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hx

theorem Exact.zpow (hx : Exact n x) (r : ℤ) : Exact (n * r) (x ^ r) := by
  cases r with
  | ofNat r => simpa using hx.pow r
  | negSucc r =>
    rw [show Int.negSucc r = -((r + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, mul_neg]
    exact (hx.pow (r + 1)).inv

theorem exact_series (hu : u ≠ 0) : Exact (PowerSeries.order u).toNat (inc k u) := by
  refine exact_iff.mpr ⟨PowerSeries.divXPowOrder u, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hu
  · rw [zpow_natCast, tau, ← map_pow, ← map_mul,
      PowerSeries.X_pow_order_mul_divXPowOrder]

theorem exact_order_one (hu : PowerSeries.order u = 1) : Exact 1 (inc k u) := by
  have hn : u ≠ 0 := by
    intro h
    rw [h, PowerSeries.order_zero] at hu
    simp at hu
  simpa [hu] using exact_series hn

theorem exists_exact (hz : z ≠ 0) : ∃ n : ℤ, Exact n z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (O k) z
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hz
    exact hz rfl
  exact ⟨_, (exact_series ha).div (exact_series (nonZeroDivisors.ne_zero hb))⟩

end ERL
