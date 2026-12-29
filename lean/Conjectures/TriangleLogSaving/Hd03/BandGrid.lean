import Conjectures.TriangleLogSaving.Hd03.Sieving
import Conjectures.TriangleLogSaving.Hd03.Characters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- BandDef
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

open Real Filter

/-- Arithmetic data for one dyadic interval of large primes. Here D=N/I. -/
structure Packet (Y X Z B M s : ℕ) (D c : ℝ) where
  S : Finset ℕ
  w : ℕ → ℝ
  h : ℕ → ℕ
  bound : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ 1
  rangeA : ∀ a ∈ S, D ≤ (a:ℝ) ∧ (a:ℝ) ≤ 4*D
  shape : ∀ a ∈ S, (h a = 1 ∧ Box.Rough Z a) ∨
    ((h a).Prime ∧ h a ≤ Y^187000000 ∧ ∃ u, a = h a * u ∧ Box.Rough Z u)
  lower : c*D ≤ (s:ℝ) * ∑ a ∈ S.filter (fun a => h a = 1), w a
  match_small : ∀ k : ℕ, [NeZero k] → k ≤ B → ∀ (F : ℕ → ℂ) (E : ℝ), 0 ≤ E →
    (∀ x : ℝ, ∃ f : ZMod k → ℂ, ∀ a ∈ S, x ≤ (a:ℝ) → (a:ℝ) ≤ x+4*D/M →
      ‖F a - f (a : ZMod k)‖ ≤ E) →
    ‖∑ a ∈ S, ((if h a = 1 then w a else -w a : ℝ) : ℂ) * F a‖ ≤ 16*X*E

def Available : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop,
  let Y : ℕ := 2^s
  let X := Y^1000000000
  ∀ D : ℝ, (X:ℝ) ≤ D*Y^6 → D ≤ X →
    Nonempty (Packet Y X (Y^187500001) (Y^10000) (Y^100000) s D c)

end HD03.Band
end
end

-- BandScale
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

/-- Parameters for a single head interval, with D allowed to be real. -/
structure Scale where
  s : ℕ
  Y : ℕ
  X : ℕ
  Z : ℕ
  B : ℕ
  M : ℕ
  D : ℝ
  hs : 1 ≤ s
  hy : Y = 2^s
  hx : X = Y^1000000000
  hz : Z = Y^187500001
  hb : B = Y^10000
  hm : M = Y^100000
  lo : (X:ℝ) ≤ D * Y^6
  hi : D ≤ X
  boxes : Box.Bounds Y Z B M

namespace Scale
variable (c : Scale)

theorem y_two : 2 ≤ c.Y := by
  rw [c.hy]
  exact Nat.le_self_pow (Nat.ne_of_gt c.hs) 2

theorem y_pos : 0 < c.Y := lt_of_lt_of_le (by decide) c.y_two

theorem yR : 1 < (c.Y : ℝ) := by exact_mod_cast (show 1 < c.Y from c.y_two)

theorem sR : (1:ℝ) ≤ c.s := by exact_mod_cast c.hs

theorem mR : (1:ℝ) ≤ c.M := by
  rw [c.hm, Nat.cast_pow]
  exact one_le_pow₀ c.yR.le

theorem xR : 0 < (c.X : ℝ) := by
  have h : 0 < c.X := c.hx.symm ▸ pow_pos c.y_pos 1000000000
  exact_mod_cast h

theorem dR : 0 < c.D := pos_of_mul_pos_left (lt_of_lt_of_le c.xR c.lo) (by positivity)

theorem dLo : (c.Y:ℝ)^999999994 ≤ c.D := by
  have h := c.lo
  rw [c.hx, Nat.cast_pow, show (1000000000:ℕ) = 999999994 + 6 by rfl, pow_add] at h
  exact le_of_mul_le_mul_right h (pow_pos (zero_lt_one.trans c.yR) _)

theorem dHi : c.D ≤ (c.Y:ℝ)^1000000000 := by
  simpa only [c.hx, Nat.cast_pow] using c.hi

theorem zR : 1 < (c.Z:ℝ) := by
  have hz : 1 < c.Z := by
    have aux {i : ℕ} (hi : c.Z = c.Y^i) (hi0 : i ≠ 0) : 1 < c.Z := by
      rw [hi]
      exact one_lt_pow₀ (show 1 < c.Y from c.y_two) hi0
    exact aux (i := 187500001) c.hz (by decide)
  exact_mod_cast hz

/-- The upper band is indexed by true, the lower by false. -/
def power (b : Bool) := if b then (188000000:ℕ) else 186800000

def J (b : Bool) (j : ℕ) : ℝ := (c.Y:ℝ)^(power b) * 2^j

theorem jMin (b : Bool) (j : ℕ) : (c.Y:ℝ)^186800000 ≤ c.J b j := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ (c.Y:ℝ)^power b)
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)))
  exact pow_le_pow_right₀ c.yR.le (by cases b <;> decide)

theorem jMax (b : Bool) {j : ℕ} (hj : j < c.s) : 2 * c.J b j ≤ (c.Y:ℝ)^(power b + 1) := by
  have h : (2:ℝ)^(j+1) ≤ c.Y := by
    rw [c.hy, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hj
  rw [J, pow_succ, mul_left_comm, ← pow_succ']
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem jLo (b : Bool) (j : ℕ) : (c.Y:ℝ)^186750000 ≤ c.J b j :=
  (pow_le_pow_right₀ c.yR.le (by decide : 186750000 ≤ (186800000:ℕ))).trans (c.jMin b j)

theorem jOne (b : Bool) (j : ℕ) : 1 < c.J b j :=
  lt_of_lt_of_le (one_lt_pow₀ c.yR (by decide)) (c.jLo b j)

theorem jHi (b : Bool) {j : ℕ} (hj : j < c.s) : c.J b j ≤ (c.Y:ℝ)^188250000 := by
  apply (le_mul_of_one_le_left (zero_lt_one.trans (c.jOne b j)).le (by norm_num : (1:ℝ) ≤ 2)).trans
  exact (c.jMax b hj).trans (pow_le_pow_right₀ c.yR.le (by cases b <;> decide))

def lower (j i : ℕ) (b : Bool) : ℝ := c.J b j + i * (c.J b j / c.M)

def A (j i : ℕ) (b : Bool) : ℝ := c.D / c.lower j i b

theorem start_min (j i : ℕ) (b : Bool) : c.J b j ≤ c.lower j i b := by
  have h := zero_lt_one.trans (c.jOne b j)
  exact le_add_of_nonneg_right (by positivity)

theorem start_pos (j i : ℕ) (b : Bool) : 0 < c.lower j i b :=
  (zero_lt_one.trans (c.jOne b j)).trans_le (c.start_min j i b)

theorem start_max (j : ℕ) {i : ℕ} (b : Bool) (hi : i < c.M) :
    c.lower j i b ≤ 2 * c.J b j := by
  have hm := zero_lt_one.trans_le c.mR
  have h := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ c.M by exact_mod_cast hi.le)
    (div_pos (zero_lt_one.trans (c.jOne b j)) hm).le
  rw [mul_div_cancel₀ _ hm.ne'] at h
  rw [lower, two_mul]
  exact add_le_add le_rfl h

theorem aPos (j i : ℕ) (b : Bool) : 0 < c.A j i b := div_pos c.dR (c.start_pos j i b)

theorem aLo {j i : ℕ} (hj : j < c.s) (hi : i < c.M) (b : Bool) :
    (c.Z : ℝ)^432 ≤ (c.A j i b)^100 := by
  have hsl : c.lower j i b ≤ (c.Y:ℝ)^188000001 :=
    ((c.start_max j b hi).trans (c.jMax b hj)).trans
      (pow_le_pow_right₀ c.yR.le (by cases b <;> decide))
  have h : (c.Y:ℝ)^811999993 ≤ c.A j i b := by
    rw [A, le_div_iff₀ (c.start_pos j i b)]
    apply (mul_le_mul_of_nonneg_left hsl (by positivity)).trans
    rw [← pow_add]
    exact c.dLo
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 100)
  rw [c.hz, Nat.cast_pow, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ c.yR.le (by decide)

theorem aHi (j i : ℕ) (b : Bool) : (c.A j i b)^100 ≤ (c.Z : ℝ)^434 := by
  have h : c.A j i b ≤ (c.Y:ℝ)^813200000 := by
    rw [A, div_le_iff₀ (c.start_pos j i b)]
    apply le_trans _ (mul_le_mul_of_nonneg_left ((c.jMin b j).trans (c.start_min j i b))
      (by positivity))
    rw [← pow_add]
    exact c.dHi
  apply (pow_le_pow_left₀ (c.aPos j i b).le h 100).trans
  rw [c.hz, Nat.cast_pow, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ c.yR.le (by decide)

end Scale
end HD03.Band
end
end

-- BandKeys
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale

abbrev Pick := Σ _j : ℕ, ℕ × ℕ
abbrev Key := Σ _p : Pick, ℕ

def Pick.bin (p : Pick) (b : Bool) := if b then p.2.1 else p.2.2

variable (c : Scale)

def picks : Finset Pick :=
  (range c.s).sigma fun j =>
    Box.primeBins (c.J true j) c.M ×ˢ Box.primeBins (c.J false j) c.M

def bins (p : Pick) (b : Bool) : Finset ℕ :=
  Box.roughBins c.Z (c.A p.1 (p.bin b) b) c.M

def keys : Finset Key := c.picks.sigma fun p => c.bins p true ∩ c.bins p false

def T (r : Key) (b : Bool) := Box.primes (Box.bin (c.J b r.1.1) c.M (r.1.bin b))

def U (r : Key) (b : Bool) :=
  Box.rough c.Z (Box.bin (c.A r.1.1 (r.1.bin b) b) c.M r.2)

theorem mem_picks {p : Pick} : p ∈ c.picks ↔ p.1 < c.s ∧
    ∀ b, p.bin b ∈ Box.primeBins (c.J b p.1) c.M := by
  simp only [picks, mem_sigma, mem_range, mem_product, Bool.forall_bool, Pick.bin]
  simp [and_comm]

theorem mem_keys {r : Key} :
    r ∈ c.keys ↔ r.1 ∈ c.picks ∧ ∀ b, r.2 ∈ c.bins r.1 b := by
  simp only [keys, mem_sigma, mem_inter, Bool.forall_bool]
  simp [and_comm]

theorem bin_lt {p : Pick} (hp : p ∈ c.picks) (b : Bool) : p.bin b < c.M :=
  mem_range.mp (mem_filter.mp ((c.mem_picks.mp hp).2 b)).1

theorem k_lt {r : Key} (hr : r ∈ c.keys) : r.2 < c.M :=
  mem_range.mp (mem_filter.mp ((c.mem_keys.mp hr).2 true)).1

theorem j_lt {r : Key} (hr : r ∈ c.keys) : r.1.1 < c.s :=
  (c.mem_picks.mp (c.mem_keys.mp hr).1).1

theorem prime_size {j : ℕ} (hj : j < c.s) (b : Bool) :
    (c.M:ℝ)/200 ≤ ((Box.primeBins (c.J b j) c.M).card:ℝ) :=
  c.boxes.prime_many _ (c.jLo b j) (c.jHi b hj)

theorem rough_size {p : Pick} (hp : p ∈ c.picks) (b : Bool) :
    0.51 * (c.M:ℝ) ≤ ((c.bins p b).card:ℝ) :=
  c.boxes.rough_many _ (c.aPos _ _ _) (c.aLo (c.mem_picks.mp hp).1 (c.bin_lt hp b) b)
    (c.aHi _ _ _)

theorem common_size {p : Pick} (hp : p ∈ c.picks) :
    0.02 * (c.M:ℝ) ≤ ((c.bins p true ∩ c.bins p false).card:ℝ) := by
  have sub (b) : c.bins p b ⊆ range c.M := filter_subset _ _
  have le := card_le_card (union_subset (sub true) (sub false))
  rw [card_range] at le
  have hr := Nat.cast_le (α := ℝ) |>.mpr le
  have he := congrArg (Nat.cast (R := ℝ)) (card_union_add_card_inter (c.bins p true)
    (c.bins p false))
  rw [Nat.cast_add, Nat.cast_add] at he
  linarith [c.rough_size hp true, c.rough_size hp false]

theorem picks_lower : (c.s:ℝ) * ((c.M:ℝ)/200)^2 ≤ (c.picks.card:ℝ) := by
  rw [picks, card_sigma, Nat.cast_sum]
  calc
    _ = ∑ _j ∈ range c.s, ((c.M:ℝ)/200)^2 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [card_product, Nat.cast_mul, pow_two]
      exact mul_le_mul (c.prime_size (mem_range.mp hj) true)
        (c.prime_size (mem_range.mp hj) false) (by positivity) (by positivity)

theorem keys_lower : (c.s:ℝ) * c.M^3 / 2000000 ≤ (c.keys.card:ℝ) := by
  rw [keys, card_sigma, Nat.cast_sum]
  calc
    _ = (c.s:ℝ) * ((c.M:ℝ)/200)^2 * (0.02*c.M) := by ring
    _ ≤ (c.picks.card:ℝ) * (0.02*c.M) :=
      mul_le_mul_of_nonneg_right c.picks_lower (by positivity)
    _ = ∑ _p ∈ c.picks, 0.02*(c.M:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun _ hp => c.common_size hp

theorem picks_upper : c.picks.card ≤ c.s * c.M^2 := by
  rw [picks, card_sigma]
  calc
    _ ≤ ∑ _j ∈ range c.s, c.M^2 := by
      apply sum_le_sum
      intro j _
      rw [card_product, pow_two]
      have h (b) : (Box.primeBins (c.J b j) c.M).card ≤ c.M :=
        (card_le_card (filter_subset _ _)).trans_eq (card_range _)
      exact Nat.mul_le_mul (h true) (h false)
    _ = _ := by simp

theorem keys_upper : c.keys.card ≤ c.s * c.M^3 := by
  rw [keys, card_sigma]
  calc
    _ ≤ ∑ _p ∈ c.picks, c.M := by
      apply sum_le_sum
      intro p _
      have h : c.bins p true ⊆ range c.M := filter_subset _ _
      exact (card_le_card ((inter_subset_left.trans h))).trans_eq (card_range _)
    _ = c.picks.card * c.M := by simp
    _ ≤ _ := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ c.picks_upper

end Scale
end HD03.Band
end
end

-- BandMass
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Band

namespace Scale
variable (c : Scale)

def mass := c.D / ((10:ℝ)^24 * c.s^2 * c.M^3)

theorem mass_pos : 0 < c.mass := by
  have hs := zero_lt_one.trans_le c.sR
  have hm := zero_lt_one.trans_le c.mR
  exact div_pos c.dR (by positivity)

theorem total_lower : (1/((10:ℝ)^24 * 2000000))*c.D ≤
    (c.s:ℝ) * ((c.keys.card:ℝ) * c.mass) := by
  have hs := zero_lt_one.trans_le c.sR
  have hm := zero_lt_one.trans_le c.mR
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right c.keys_lower c.mass_pos.le) hs.le)
  rw [mass]
  exact le_of_eq (by field_simp)

theorem total_upper : (c.keys.card:ℝ) * c.mass ≤ c.D := by
  have hs := zero_lt_one.trans_le c.sR
  have hm := zero_lt_one.trans_le c.mR
  have hkeys : (c.keys.card:ℝ) ≤ (c.s:ℝ) * c.M^3 := by exact_mod_cast c.keys_upper
  apply (mul_le_mul_of_nonneg_right hkeys c.mass_pos.le).trans
  rw [mass, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ c.D]
  apply mul_le_mul_of_nonneg_left _ c.dR.le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [c.sR]

private theorem log_upper {x : ℝ} (hx : 0 < x) (h : x ≤ (c.Y:ℝ)^1000000000) :
    Real.log x ≤ 1000000000 * (c.s:ℝ) := by
  apply (Real.log_le_log hx h).trans
  rw [Real.log_pow, c.hy, Nat.cast_pow, Real.log_pow]
  have h2 : Real.log ((2:ℕ):ℝ) ≤ 1 := by
    apply (Real.log_le_sub_one_of_pos (by norm_num)).trans
    norm_num
  have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c.s)
  rw [mul_one] at hh
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem logJ (b : Bool) {j : ℕ} (hj : j < c.s) :
    Real.log (c.J b j) ≤ 1000000000 * (c.s:ℝ) :=
  c.log_upper (zero_lt_one.trans (c.jOne b j))
    ((c.jHi b hj).trans (pow_le_pow_right₀ c.yR.le
      (by decide : 188250000 ≤ (1000000000:ℕ))))

theorem logZ : Real.log c.Z ≤ 1000000000 * (c.s:ℝ) := by
  apply c.log_upper (zero_lt_one.trans c.zR)
  rw [c.hz, Nat.cast_pow]
  exact pow_le_pow_right₀ c.yR.le (by decide : 187500001 ≤ (1000000000:ℕ))

private theorem mass_bound_aux {D J A s M l r : ℝ} (hd : 0 < D) (hj : 0 < J)
    (ha : 0 < A) (hs : 0 < s) (hm : 0 < M)
    (_hl : 0 < l) (hr : 0 < r) (hl' : l ≤ 1000000000*s) (hr' : r ≤ 1000000000*s)
    (hda : D ≤ 2*J*A) :
    D / (10^24*s^2*M^3) * (1000 / (((J/M) / l) * ((A/M)/(1.65*r)))) ≤ 1/(10*M) := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hl' hr' hr.le (by positivity)) hd.le
  have h2 := mul_le_mul_of_nonneg_right hda (sq_nonneg s)
  field_simp
  nlinarith only [h1, h2, mul_pos hd (sq_pos_of_pos hs)]

theorem mass_bound (r : Key) (hr : r ∈ c.keys) (b : Bool) :
    c.mass * (1000 / (((c.J b r.1.1/c.M) / Real.log (c.J b r.1.1)) *
      ((c.A r.1.1 (r.1.bin b) b / c.M)/(1.65*Real.log c.Z)))) ≤ 1/(10*c.M) := by
  have hJ := c.jOne b r.1.1
  have hA := c.aPos r.1.1 (r.1.bin b) b
  apply mass_bound_aux c.dR (zero_lt_one.trans hJ) hA (zero_lt_one.trans_le c.sR)
    (zero_lt_one.trans_le c.mR) (Real.log_pos hJ) (Real.log_pos c.zR)
    (c.logJ b (c.j_lt hr)) c.logZ
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (c.start_max _ b (c.bin_lt (c.mem_keys.mp hr).1 b)) hA.le)
  rw [A, mul_div_cancel₀ _ (c.start_pos _ _ _).ne']

end Scale
end HD03.Band
end
end
