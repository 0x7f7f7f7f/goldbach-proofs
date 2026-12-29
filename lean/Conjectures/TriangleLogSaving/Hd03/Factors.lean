import Conjectures.TriangleLogSaving.Hd03.Sieving
import Mathlib.NumberTheory.LSeries.WeakPNT

-- BoxCoeff
section
open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace HD03.Box

def smooth (Z V : ℕ) := (Icc 1 V).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Z

def gain (S : Finset ℕ) : ℝ := ∑ n ∈ S, (n:ℝ)⁻¹

theorem gain_full_upper (V : ℕ) : gain (Icc 1 V) ≤ 1 + Real.log V := by
  have h := harmonic_le_one_add_log V
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

theorem gain_full_lower {V : ℕ} (hp : 0 < V) : Real.log V ≤ gain (Icc 1 V) := by
  have h := log_add_one_le_harmonic V
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact (log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast Nat.le_succ V)).trans h

theorem gain_mono {S T : Finset ℕ} (h : S ⊆ T) : gain S ≤ gain T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem gain_smooth_one (Z V : ℕ) (hv : 0 < V) : 1 ≤ gain (smooth Z V) := by
  have h : {1} ⊆ smooth Z V := by
    apply singleton_subset_iff.mpr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hv⟩,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  simpa [gain] using gain_mono h

theorem div_gain {V d : ℕ} {S : Finset ℕ} (hd : 0 < d) (hs : S ⊆ Icc 1 V) :
    (d:ℝ) * gain (S.filter (d ∣ ·)) ≤ gain (Icc 1 (V/d)) := by
  let T := Icc 1 (V/d)
  refine (div_image_bound hd ((filter_subset _ _).trans hs)
    (fun _ h => (mem_filter.mp h).2) (T := T) ?_).trans (gain_mono (filter_subset _ _))
  intro n hn
  obtain ⟨hn,hh⟩ := mem_filter.mp hn
  obtain ⟨hp,hu⟩ := mem_Icc.mp (hs hn)
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hh) hd,Nat.div_le_div_right hu⟩

def muR (k : ℕ) : ℝ := ArithmeticFunction.moebius k

theorem muR_sq (k : ℕ) (hk : Squarefree k) : muR k ^ 2 = 1 := by
  unfold muR
  exact_mod_cast moebius_sq_eq_one_of_squarefree hk

theorem muR_abs (k : ℕ) : |muR k| ≤ 1 := by
  unfold muR
  exact_mod_cast abs_moebius_le_one (n := k)

theorem muR_sum (k : ℕ) : (∑ d ∈ k.divisors, muR d) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f k)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

theorem muR_upper {k l : ℕ} (hk : 0 < k) :
    (∑ d ∈ k.divisors, if l ∣ d then muR (k/d) else 0) = if k = l then 1 else 0 := by
  by_cases hd : l ∣ k
  · have hp : 0 < l := Nat.pos_of_dvd_of_pos hd hk
    have hq : 0 < k/l := Nat.div_pos (Nat.le_of_dvd hk hd) hp
    have hf : k.divisors.filter (fun d => l ∣ k/d) = (k/l).divisors := by
      ext d
      constructor
      · intro h
        obtain ⟨hm,h'⟩ := mem_filter.mp h
        have hd' := Nat.dvd_of_mem_divisors hm
        rw [Nat.dvd_div_iff_mul_dvd hd',mul_comm] at h'
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr h', hq.ne'⟩
      · intro h
        have hd' := Nat.dvd_of_mem_divisors h
        have hm := hd'.trans (Nat.div_dvd_of_dvd hd)
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm,hk.ne'⟩,
          (Nat.dvd_div_iff_mul_dvd hm).mpr (by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hd).mp hd')⟩
    have he : k/l = 1 ↔ k = l := by
      constructor
      · intro h
        simpa [h] using (Nat.div_mul_cancel hd).symm
      · rintro rfl
        exact Nat.div_self hk
    calc
      _ = ∑ d ∈ k.divisors, if l ∣ k/d then muR d else 0 := by
        rw [← Nat.sum_div_divisors k (fun d => if l ∣ d then muR (k/d) else 0)]
        refine sum_congr rfl fun d hm => ?_
        have hd' := Nat.dvd_of_mem_divisors hm
        rw [Nat.div_div_self hd' hk.ne']
      _ = _ := by rw [← sum_filter,hf,muR_sum]; simp only [he]
  · rw [ite_eq_right (show k ≠ l from fun h => hd (h ▸ dvd_refl _))]
    exact sum_eq_zero fun _ h => ite_eq_right fun h' => hd (h'.trans (Nat.dvd_of_mem_divisors h))

def part (n d : ℕ) : ℝ :=
  if d ∣ rad n then muR (rad n/d) * muR (rad n) * (n:ℝ)⁻¹ else 0

def coef (S : Finset ℕ) (d : ℕ) := (d:ℝ) * ∑ n ∈ S, part n d

theorem coef_one (S : Finset ℕ) : coef S 1 = gain S := by
  simp only [coef,part,Nat.cast_one,one_mul,one_dvd,ite_true,Nat.div_one,gain]
  exact sum_congr rfl fun n _ => by rw [← sq,muR_sq _ (rad_sq n),one_mul]

theorem coef_abs {V d : ℕ} {S : Finset ℕ} (hd : 0 < d) (hs : S ⊆ Icc 1 V) :
    |coef S d| ≤ 1 + Real.log V := by
  rw [coef,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  calc
    _ ≤ (d:ℝ) * ∑ n ∈ S, |part n d| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (d:ℝ) * gain (S.filter (d ∣ ·)) := by
      rw [gain,sum_filter]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity)
      rw [part]
      by_cases h : d ∣ rad n
      · rw [ite_eq_left h,ite_eq_left (h.trans (rad_dvd n)),abs_mul,abs_mul,
          abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_mul (muR_abs _) (muR_abs _) (abs_nonneg _) zero_le_one).trans (by norm_num))
      · rw [ite_eq_right h,abs_zero]
        split <;> positivity
    _ ≤ gain (Icc 1 (V/d)) := div_gain hd hs
    _ ≤ gain (Icc 1 V) := gain_mono (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
    _ ≤ _ := gain_full_upper _

theorem coef_sum {V : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 V) :
    (∑ d ∈ Icc 1 V, |coef S d|) ≤ (V:ℝ) * (1 + Real.log V) := by
  refine (sum_le_sum fun d hd => coef_abs (d := d) (mem_Icc.mp hd).1 hs).trans ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,le_refl]

theorem coef_zero {Z V n d : ℕ} (hn : Rough Z n) (hd : d ∣ n) (he : d ≠ 1) :
    coef (smooth Z V) d = 0 := by
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd he
  rw [coef,sum_eq_zero,mul_zero]
  intro m hm
  exact ite_eq_right fun h => (hn p hp (hdp.trans hd)).not_ge
    ((mem_filter.mp hm).2 p hp (hdp.trans (h.trans (rad_dvd m))))

end HD03.Box
end
end

-- BoxAbel
section
open Finset Real Filter
open scoped Classical
noncomputable section
namespace HD03.Box

def primeLog (n : ℕ) : ℝ := ∑ p ∈ primes (Ioc 0 n), log p / p

def avg (n : ℕ) : ℝ := Chebyshev.theta n / n

theorem primeLog_diff {m n : ℕ} (h : m ≤ n) :
    (∑ p ∈ primes (Ioc m n), log p / p) = primeLog n - primeLog m := by
  simp only [primeLog,primes,sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le m) h, add_sub_cancel_left]

theorem theta_diff {x y : ℝ} (h : x ≤ y) :
    (∑ p ∈ primes (Ioc ⌊x⌋₊ ⌊y⌋₊), log p) =
      Chebyshev.theta y - Chebyshev.theta x := by
  simp only [Chebyshev.theta,primes,sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono h), add_sub_cancel_left]

theorem primeLog_step (n : ℕ) :
    primeLog (n+1) - primeLog n =
      (Chebyshev.theta (n+1:ℕ) - Chebyshev.theta n) / (n+1:ℕ) := by
  rw [← primeLog_diff (Nat.le_succ n), ← theta_diff
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n))]
  simp only [Nat.floor_natCast,Nat.Ioc_succ_singleton,primes,sum_filter,sum_singleton]
  split <;> simp

def rest (n : ℕ) := primeLog n - avg n

theorem rest_step {n : ℕ} (hn : 0 < n) :
    rest (n+1) - rest n = avg n * ((n+1:ℕ):ℝ)⁻¹ := by
  unfold rest avg
  have h := primeLog_step n
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  rw [sub_sub_sub_comm, h]
  field_simp
  push_cast
  ring

def ham (n : ℕ) : ℝ := harmonic n

theorem ham_step (n : ℕ) :
    ham (n+1) = ham n + ((n+1:ℕ):ℝ)⁻¹ := by
  simp [ham,harmonic,sum_range_succ]

theorem rest_diff {m n : ℕ} {a b : ℝ} (hm : 0 < m) (h : m ≤ n)
    (hh : ∀ k : ℕ, m ≤ k → a ≤ avg k ∧ avg k ≤ b) :
    a * (ham n - ham m) ≤ rest n - rest m ∧
      rest n - rest m ≤ b * (ham n - ham m) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hu := rest_step (hm.trans_le hn)
    obtain ⟨hl,hr⟩ := hh n hn
    have hp : 0 ≤ ((n+1:ℕ):ℝ)⁻¹ := by positivity
    rw [ham_step]
    constructor
    · linarith only [ih.1,hu,mul_le_mul_of_nonneg_right hl hp]
    · linarith only [ih.2,hu,mul_le_mul_of_nonneg_right hr hp]

def band (X u v : ℝ) := primes (Ioc ⌊exp (u*X)⌋₊ ⌊exp (v*X)⌋₊)

theorem mem_band {X u v : ℝ} {p : ℕ} :
    p ∈ band X u v ↔ p.Prime ∧ u*X < log p ∧ log p ≤ v*X := by
  rw [band,mem_primes,mem_Ioc,and_comm]
  refine and_congr_right fun hp => ?_
  have h : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Nat.floor_lt (exp_pos _).le,Nat.le_floor_iff (exp_pos _).le,
    ← lt_log_iff_exp_lt h,← log_le_iff_le_exp h]

def bandSum (X u v : ℝ) := ∑ p ∈ band X u v, log p / p

def Regular (x₀ : ℝ) : Prop := 1 ≤ x₀ ∧
  ∀ x : ℝ, x₀ ≤ x → 0.99999999999 ≤ Chebyshev.theta x / x ∧
    Chebyshev.theta x / x ≤ 1.00000000001

theorem regular_exists : ∃ x₀, Regular x₀ := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    ((eventually_gt_nhds (by norm_num : (0.99999999999:ℝ) < 1)).and
      (eventually_lt_nhds (by norm_num : (1:ℝ) < 1.00000000001)))
  obtain ⟨x,hx⟩ := h.exists_forall_of_atTop
  exact ⟨max 1 x,le_max_left _ _,fun y hy =>
    ⟨(hx y ((le_max_right _ _).trans hy)).1.le,(hx y ((le_max_right _ _).trans hy)).2.le⟩⟩

structure GoodLog (X : ℝ) : Prop where
  big : 100000000000 ≤ X
  band : ∀ u v : ℝ, 0.1 ≤ u → u ≤ v → v ≤ 3 →
    (v-u-0.000000001)*X ≤ bandSum X u v ∧ bandSum X u v ≤ (v-u+0.000000001)*X
  dyad : ∀ A : ℝ, 0 < A → 0.1 * X ≤ log A →
    0.999999 * A ≤ ∑ p ∈ primes (interval A A), log p

end HD03.Box
end
end

-- BoxGrid
section
open Finset Real
open scoped Classical
noncomputable section
namespace HD03.Box

def lead (i : ℕ) := 1 + (i:ℝ) * (23 / 5120)
def cap (i : ℕ) := 11008000 / (5120 + 23*i) + 1

def edge (i : ℕ) := (0.232:ℝ) + (i:ℝ) * (67 / 6000)
def num (i : ℕ) := 1392 + 67*(i+1)
def quota (i : ℕ) := 36000000000 / (num i * (6000 - num i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem sum_cap : (∑ i ∈ range 256, cap i) = 367055 := by decide

theorem sum_quota : (∑ i ∈ range 24, quota i) = 106395 := by decide

theorem lead_step (i : ℕ) : lead (i+1) = lead i + 23 / 5120 := by
  unfold lead
  push_cast
  ring

theorem lead_bounds {i : ℕ} (hi : i ∈ range 256) : 1 ≤ lead i ∧ lead (i+1) ≤ 2.15 := by
  have ht : (i:ℝ) ≤ 255 := by
    exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [lead_step]
  unfold lead
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem cap_bound (i : ℕ) :
    2150 ≤ lead i * cap i := by
  let d := 5120 + 23*i
  have hd : 0 < d := by unfold d;omega
  have h : 11008000 ≤ d * cap i := by
    change 11008000 ≤ d * (11008000 / d + 1)
    rw [mul_add,mul_one]
    have hm := Nat.mod_add_div 11008000 d
    have hh := Nat.mod_lt 11008000 hd
    omega
  have h' : (11008000:ℝ) ≤ (d:ℝ) * cap i := by exact_mod_cast h
  unfold d at h'
  push_cast at h'
  unfold lead
  linarith

theorem cap_lower {i : ℕ} (hi : i ∈ range 256) : 1000 ≤ (cap i:ℝ) := by
  have hl := (lead_bounds hi).2
  rw [lead_step] at hl
  have h := mul_le_mul_of_nonneg_right (show lead i ≤ 2.15 by linarith)
    (Nat.cast_nonneg (cap i) : (0:ℝ) ≤ _)
  linarith [cap_bound i]

theorem edge_step (i : ℕ) : edge (i+1) = edge i + 67 / 6000 := by
  unfold edge
  push_cast
  ring

theorem edge_bounds {i : ℕ} (hi : i ∈ range 24) : 0.232 ≤ edge i ∧ edge (i+1) ≤ 1/2 := by
  have ht : (i:ℝ) ≤ 23 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  rw [edge_step]
  unfold edge
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem quota_bound {i : ℕ} (hi : i ∈ range 24) :
    (quota i:ℝ) * (edge (i+1) * (1 - edge (i+1))) ≤ 1000 := by
  have ht : num i ≤ 6000 := by
    have := mem_range.mp hi
    unfold num
    omega
  have h : (quota i:ℝ) * (((num i):ℝ) * ((6000 - num i:ℕ):ℝ)) ≤ 36000000000 := by
    exact_mod_cast Nat.div_mul_le_self 36000000000 (num i * (6000 - num i))
  rw [Nat.cast_sub ht] at h
  unfold num at h
  unfold edge
  push_cast at h ⊢
  linarith

end HD03.Box
end
end

-- BoxPnt
section
open Finset Real Filter
open scoped Classical
noncomputable section
namespace HD03.Box

theorem dyad_lower {x₀ A : ℝ} (h : Regular x₀) (ha : x₀ ≤ A) :
    0.999999 * A ≤ ∑ p ∈ primes (interval A A), log p := by
  let D := 1.9999999*A
  have hp : 0 < A := by linarith [h.1]
  have hd : A ≤ D := by unfold D;linarith
  have hD : D < A + A := by unfold D;linarith
  have hs : primes (Ioc ⌊A⌋₊ ⌊D⌋₊) ⊆ primes (interval A A) := by
    intro p hm
    obtain ⟨hj,hn⟩ := mem_primes.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    exact mem_primes.mpr ⟨mem_interval.mpr ⟨((Nat.floor_lt hp.le).mp hl).le,
      ((Nat.le_floor_iff (hp.le.trans hd)).mp hu).trans_lt hD⟩,hn⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [theta_diff hd]
    have ht := (le_div_iff₀ (hp.trans_le hd)).mp (h.2 _ (ha.trans hd)).1
    have ht' := (div_le_iff₀ hp).mp (h.2 A ha).2
    unfold D at ht ⊢
    linarith
  · intro p hm _
    exact log_nonneg (by exact_mod_cast (mem_primes.mp hm).2.pos)

theorem band_bounds {x₀ X u v : ℝ} (h : Regular x₀)
    (hx : 100000000000 ≤ X) (he : x₀ + 1 ≤ exp (0.1 * X))
    (hu : 0.1 ≤ u) (huv : u ≤ v) (hv : v ≤ 3) :
    (v-u-0.000000001)*X ≤ bandSum X u v ∧ bandSum X u v ≤ (v-u+0.000000001)*X := by
  have hx' : 0 < X := by linarith
  let m := ⌊exp (u*X)⌋₊
  let n := ⌊exp (v*X)⌋₊
  have hm : x₀ ≤ m := by
    have hd := he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu hx'.le))
    have ht := Nat.lt_floor_add_one (exp (u*X))
    unfold m
    linarith
  have hn : m ≤ n := Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hx'.le))
  have hm' : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith [h.1])
  have ha : ∀ k : ℕ, m ≤ k → 0.99999999999 ≤ avg k ∧ avg k ≤ 1.00000000001 :=
    fun k hk => h.2 k (hm.trans (Nat.cast_le.mpr hk))
  have hd := rest_diff hm' hn ha
  have hb {z : ℝ} (hz : 0 ≤ z) :
      z ≤ ham ⌊exp z⌋₊ ∧ ham ⌊exp z⌋₊ ≤ 1 + z := by
    simpa [ham] using And.intro (log_le_harmonic_floor (exp z) (exp_pos _).le)
      (harmonic_floor_le_one_add_log (exp z) (one_le_exp_iff.mpr hz))
  have hm₂ : u*X ≤ ham m ∧ ham m ≤ 1 + u*X :=
    hb (mul_nonneg (by linarith) hx'.le)
  have hn₂ : v*X ≤ ham n ∧ ham n ≤ 1 + v*X :=
    hb (mul_nonneg (by linarith) hx'.le)
  have hvu := mul_le_mul_of_nonneg_right (show v-u ≤ 3 by linarith) hx'.le
  change _ ≤ ∑ p ∈ primes (Ioc m n), log p / p ∧
    (∑ p ∈ primes (Ioc m n), log p / p) ≤ _
  rw [primeLog_diff hn]
  unfold rest at hd
  constructor <;> linarith only [hx,hvu,hm₂,hn₂,hd,ha m le_rfl,ha n hn]

theorem goodLog_eventually : ∀ᶠ X : ℝ in atTop, GoodLog X := by
  obtain ⟨x₀,h⟩ := regular_exists
  filter_upwards [eventually_ge_atTop (100000000000:ℝ),
    eventually_ge_atTop (10*log (x₀+1))] with X hX hx
  have he : x₀ + 1 ≤ exp (0.1 * X) :=
    (log_le_iff_le_exp (by linarith [h.1])).mp (by linarith)
  refine ⟨hX, fun u v => band_bounds h hX he, fun A ha hX' => dyad_lower h ?_⟩
  exact (le_add_of_nonneg_right zero_le_one).trans (he.trans ((le_log_iff_exp_le ha).mp hX'))

end HD03.Box
end
end
