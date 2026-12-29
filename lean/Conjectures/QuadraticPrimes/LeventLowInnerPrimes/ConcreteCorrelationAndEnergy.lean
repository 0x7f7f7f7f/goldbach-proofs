import Conjectures.QuadraticPrimes.LeventLowInnerPrimes.PairOrbitSpectral


noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Matrix
open scoped MatrixGroups ComplexConjugate Classical

structure PhysicalBand where
  K : ℕ
  hK : 5 ≤ K
  f : ℤ → ℝ
  M : ℝ
  hM : 0 ≤ M
  bound : ∀ k, |f k| ≤ M
  supp : ∀ k, f k ≠ 0 → (K : ℤ) ≤ |k| ∧ |k| ≤ 2 * (K : ℤ)

namespace PhysicalBand

variable (w : PhysicalBand)

def band : Finset ℤ :=
  (Finset.Icc (-(2 * (w.K : ℤ))) (2 * (w.K : ℤ))).filter
    fun k => (w.K : ℤ) ≤ |k|

def steps := Finset.Icc (-(2 * (w.K : ℤ)) - 1) (2 * (w.K : ℤ))

def variation := ∑ k ∈ w.steps, |w.f (k + 1) - w.f k|

def cost (V : ℝ) := 25 * (w.M + V) ^ 2

theorem mem (k : ℤ) :
    k ∈ w.band ↔ (w.K : ℤ) ≤ |k| ∧ |k| ≤ 2 * (w.K : ℤ) := by
  rw [band, Finset.mem_filter, Finset.mem_Icc, ← abs_le, and_comm]

theorem neg_mem {k : ℤ} (hk : k ∈ w.band) : -k ∈ w.band := by
  simpa only [w.mem, abs_neg] using hk

theorem card : w.band.card ≤ 5 * w.K := by
  unfold band
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  have := w.hK
  omega

theorem mass : ∑ k ∈ w.band, |w.f k| ≤ 5 * (w.K : ℝ) * w.M := by
  refine (Finset.sum_le_sum (s := w.band) (fun k _ => w.bound k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.card) w.hM

private def phase {d : ℕ} (j : ZMod d) (k : ℤ) : ℝ :=
  (((k : ZMod d) + j).val : ℝ) / d

private theorem jump {d : ℕ} [NeZero d] (j : ZMod d) (k : ℤ) :
    phase j (k - 1) - phase j k =
      (if (k : ZMod d) = -j then (1 : ℝ) else 0) - 1 / (d : ℝ) := by
  let a := ((k - 1 : ℤ) : ZMod d) + j
  have ha : ((a.val + 1 : ℕ) : ZMod d) = (k : ZMod d) + j := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    dsimp [a]
    push_cast
    ring
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  change (a.val : ℝ) / d - (((k : ZMod d) + j).val : ℝ) / d = _
  simp only [← add_eq_zero_iff_eq_neg, ← ha]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt a)).eq_or_lt with h | h
  · have he : (a.val : ℝ) + 1 = (d : ℝ) := by exact_mod_cast h
    rw [show a.val + 1 = d from h, ZMod.natCast_self, if_pos rfl, ZMod.val_zero,
      Nat.cast_zero]
    field_simp <;> linarith
  · have ht := ZMod.val_natCast_of_lt (show a.val + 1 < d from h)
    have hn : ((a.val + 1 : ℕ) : ZMod d) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at ht
      omega
    rw [if_neg hn, ht, Nat.cast_add, Nat.cast_one]
    ring

private theorem parts (u : ℤ → ℝ) :
    (∑ k ∈ w.band, w.f k * (u (k - 1) - u k)) =
      ∑ k ∈ w.steps, (w.f (k + 1) - w.f k) * u k := by
  let T := Finset.Icc (-(2 * (w.K : ℤ))) (2 * (w.K : ℤ) + 1)
  have hz (k : ℤ) (hk : k ∉ w.band) : w.f k = 0 :=
    Classical.byContradiction fun h => hk ((w.mem k).mpr (w.supp k h))
  have hs : w.band ⊆ w.steps := by
    intro k hk
    have h := abs_le.mp ((w.mem k).mp hk).2
    rw [steps, Finset.mem_Icc]
    omega
  have ht : w.band ⊆ T := by
    intro k hk
    have h := abs_le.mp ((w.mem k).mp hk).2
    rw [Finset.mem_Icc]
    omega
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine (Finset.sum_subset (f := fun k => w.f k * u (k - 1)) ht
      (fun k _ hk => by rw [hz k hk, zero_mul])).trans ?_
    symm
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      simp only [steps, T, Finset.mem_Icc] at hk ⊢
      omega
    · intro i _ j _ h
      omega
    · intro k hk
      refine ⟨k - 1, ?_, by omega⟩
      simp only [steps, T, Finset.mem_Icc] at hk ⊢
      omega
    · intro k _
      simp only [add_sub_cancel_right]
  · exact Finset.sum_subset hs fun k _ hk => by rw [hz k hk, zero_mul]

theorem bv {d : ℕ} [NeZero d] {H V : ℝ} (hH : 0 ≤ H)
    (hv : w.variation ≤ V) (j : ZMod d) :
    |physWindow d H w.f w.band j| ≤ H * V := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have he :
      (∑ k ∈ w.band.filter (fun k : ℤ => (k : ZMod d) = -j), w.f k) -
        1 / (d : ℝ) * ∑ k ∈ w.band, w.f k =
      ∑ k ∈ w.band, w.f k * (phase j (k - 1) - phase j k) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jump]
    split_ifs <;> ring
  rw [physWindow, abs_mul, abs_of_nonneg hH, he, w.parts]
  apply mul_le_mul_of_nonneg_left _ hH
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hv)
  unfold variation
  refine Finset.sum_le_sum fun k _ => ?_
  have hp : |phase j k| ≤ 1 := by
    unfold phase
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hd, one_mul]
    exact_mod_cast (ZMod.val_lt ((k : ZMod d) + j)).le
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hp

theorem hits {d : ℕ} [NeZero d] (hd : w.K ≤ d) (j : ZMod d) :
    (w.band.filter (fun k : ℤ => (k : ZMod d) = -j)).card ≤ 5 := by
  let S := w.band.filter (fun k : ℤ => (k : ZMod d) = -j)
  let ι (k : ℤ) := (k : ℝ)
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h := card_separated_in_interval (S := S.image ι)
    (a := -(2 * (w.K : ℝ))) (W := 4 * (w.K : ℝ)) (by positivity) hp
  have hm : ∀ x ∈ S.image ι, -(2 * (w.K : ℝ)) ≤ x ∧
      x ≤ -(2 * (w.K : ℝ)) + 4 * (w.K : ℝ) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hh := abs_le.mp ((w.mem k).mp (Finset.mem_filter.mp hk).1).2
    have hh' : -(2 * (w.K : ℝ)) ≤ ι k ∧ ι k ≤ 2 * (w.K : ℝ) := by
      dsimp [ι]
      exact_mod_cast hh
    constructor <;> linarith
  have hs : ∀ x ∈ S.image ι, ∀ y ∈ S.image ι, x ≠ y → (d : ℝ) ≤ |x - y| := by
    intro x hx y hy hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    have he : (d : ℤ) ∣ k - l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2, sub_self]
    have hne : k - l ≠ 0 := sub_ne_zero.mpr (fun e => hn (congrArg ι e))
    have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp he)
    have hb' : (d : ℤ) ≤ |k - l| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hb
    dsimp [ι]
    exact_mod_cast hb'
  have hr := h hm hs
  rw [Finset.card_image_of_injOn (show Set.InjOn ι (S : Set ℤ) from
    fun _ _ _ _ he => Int.cast_injective he)] at hr
  have hdiv : 4 * (w.K : ℝ) / d ≤ 4 :=
    (div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num))
  exact_mod_cast (show (S.card : ℝ) ≤ 5 by linarith)

theorem wide {d : ℕ} [NeZero d] (hd : w.K ≤ d) {H : ℝ} (hH : 0 ≤ H) :
    ∑ j : ZMod d, physWindow d H w.f w.band j ^ 2 ≤
      25 * w.M ^ 2 * H ^ 2 * w.K := by
  have hm := w.hM
  refine (sum_sq_physWindow_le hH hm w.f w.band (fun k _ => w.bound k)
    (w.hits hd)).trans ?_
  exact (mul_le_mul_of_nonneg_left w.mass (by positivity :
    0 ≤ H ^ 2 * ((5 : ℕ) : ℝ) * w.M)).trans_eq (by norm_num <;> ring)

theorem hits16 {d : ℕ} [NeZero d] (hd : w.K ≤ 16 * d) (j : ZMod d) :
    (w.band.filter (fun k : ℤ => (k : ZMod d) = -j)).card ≤ 65 := by
  let S := w.band.filter (fun k : ℤ => (k : ZMod d) = -j)
  let ι (k : ℤ) := (k : ℝ)
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h := card_separated_in_interval (S := S.image ι)
    (a := -(2 * (w.K : ℝ))) (W := 4 * (w.K : ℝ)) (by positivity) hp
  have hm : ∀ x ∈ S.image ι, -(2 * (w.K : ℝ)) ≤ x ∧
      x ≤ -(2 * (w.K : ℝ)) + 4 * (w.K : ℝ) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hh := abs_le.mp ((w.mem k).mp (Finset.mem_filter.mp hk).1).2
    have hh' : -(2 * (w.K : ℝ)) ≤ ι k ∧ ι k ≤ 2 * (w.K : ℝ) := by
      dsimp [ι]
      exact_mod_cast hh
    constructor <;> linarith
  have hs : ∀ x ∈ S.image ι, ∀ y ∈ S.image ι, x ≠ y → (d : ℝ) ≤ |x - y| := by
    intro x hx y hy hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    have he : (d : ℤ) ∣ k - l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2, sub_self]
    have hne : k - l ≠ 0 := sub_ne_zero.mpr (fun e => hn (congrArg ι e))
    have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp he)
    have hb' : (d : ℤ) ≤ |k - l| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hb
    dsimp [ι]
    exact_mod_cast hb'
  have hr := h hm hs
  rw [Finset.card_image_of_injOn (show Set.InjOn ι (S : Set ℤ) from
    fun _ _ _ _ he => Int.cast_injective he)] at hr
  have hdR : (w.K : ℝ) ≤ 16 * (d : ℝ) := by exact_mod_cast hd
  have hdiv : 4 * (w.K : ℝ) / d ≤ 64 :=
    (div_le_iff₀ hp).mpr (by linarith)
  exact_mod_cast (show (S.card : ℝ) ≤ 65 by linarith)

theorem wide16 {d : ℕ} [NeZero d] (hd : w.K ≤ 16 * d) {H : ℝ} (hH : 0 ≤ H) :
    ∑ j : ZMod d, physWindow d H w.f w.band j ^ 2 ≤
      325 * w.M ^ 2 * H ^ 2 * w.K := by
  have hm := w.hM
  refine (sum_sq_physWindow_le hH hm w.f w.band (fun k _ => w.bound k)
    (w.hits16 hd)).trans ?_
  exact (mul_le_mul_of_nonneg_left w.mass (by positivity :
    0 ≤ H ^ 2 * ((65 : ℕ) : ℝ) * w.M)).trans_eq (by norm_num <;> ring)

theorem square {d : ℕ} [NeZero d] {H V : ℝ} (hH : 0 ≤ H)
    (hV : 0 ≤ V) (hv : w.variation ≤ V) :
    ∑ j : ZMod d, physWindow d H w.f w.band j ^ 2 ≤
      w.cost V * H ^ 2 * w.K := by
  have hm := w.hM
  unfold cost
  rcases le_total d w.K with hd | hd
  · have ht := shiftT_sq_small (d := d) (physWindow d H w.f w.band)
      (A := H * V) (fun j => by
        rw [shiftT_physWindow (dvd_refl d)]
        exact w.bv hH hv j)
    simp_rw [shiftT_physWindow (dvd_refl d)] at ht
    refine ht.trans ?_
    calc
      _ = V ^ 2 * H ^ 2 * d := by ring
      _ ≤ _ := by
        have ht' : V ^ 2 ≤ 25 * (w.M + V) ^ 2 := by nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right ht' (sq_nonneg H))
          (Nat.cast_le.mpr hd) (Nat.cast_nonneg _) (by positivity)
  · refine (w.wide hd hH).trans ?_
    have ht := pow_le_pow_left₀ hm
      (le_add_of_nonneg_right hV : w.M ≤ w.M + V) 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 25))
      (sq_nonneg H)) (Nat.cast_nonneg _)

theorem eq28 {d : ℕ} [NeZero d] {H V : ℝ} (hH : 0 ≤ H)
    (hV : 0 ≤ V) (hv : w.variation ≤ V) :
    (∑ j ∈ Finset.range d, physWindow d H w.f w.band (j : ZMod d) ^ 2) ≤
      25 * H ^ 2 * w.K * (w.M + V) ^ 2 := by
  have h := w.square (d := d) hH hV hv
  refine le_trans (le_of_eq ?_) (h.trans_eq (by unfold cost; ring))
  refine Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod d)) ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro a ha b hb he
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val he
  · exact fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x),
      ZMod.natCast_zmod_val x⟩
  · exact fun _ _ => rfl

theorem shift_square {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    {H V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hv : w.variation ≤ V) :
    (∑ j ∈ Finset.range d,
      shiftT (physWindow q H w.f w.band) d (j : ZMod d) ^ 2) ≤
      25 * H ^ 2 * w.K * (w.M + V) ^ 2 := by
  simp_rw [shiftT_physWindow hd]
  exact w.eq28 hH hV hv

theorem orbit_bound {a b e : ℕ} [NeZero a] [NeZero b]
    (he : e ∣ pairGcd a b) {H V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hv : w.variation ≤ V) :
    |affineOrbitMass (physWindow a H w.f w.band) (physWindow b H w.f w.band)
      (pairGcd a b) e| ≤
        (e.divisors.card : ℝ) * (w.cost V * H ^ 2 * w.K) := by
  have hh : 0 < pairGcd a b := Nat.gcd_pos_of_pos_left b (NeZero.pos a)
  refine affineOrbitMass_le _ _ hh he fun d hd => ?_
  letI : NeZero d := ⟨ne_zero_of_dvd_ne_zero hh.ne' hd⟩
  refine (shiftT_cauchy _ _ d).trans ?_
  simp_rw [shiftT_physWindow (hd.trans (Nat.gcd_dvd_left a b)),
    shiftT_physWindow (hd.trans (Nat.gcd_dvd_right a b))]
  rw [← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact w.square hH hV hv

theorem joint_mass {a b s : ℕ} [NeZero a] [NeZero b]
    (ha : Squarefree a) (hb : Squarefree b) (hs : s ∣ pairGcd a b)
    {H V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hv : w.variation ≤ V) :
    let e := pairGcd a b / s
    |∑ z ∈ orbitIndices (pairLcm a b) e,
      pairAffineWeight (physWindow a H w.f w.band) (physWindow b H w.f w.band) e z| ≤
        (e.divisors.card : ℝ) * (w.cost V * H ^ 2 * w.K) := by
  intro e
  have he : e ∣ pairGcd a b := Nat.div_dvd_of_dvd hs
  rw [pairAffineWeight_sum _ _ ha hb he]
  exact w.orbit_bound he hH hV hv

end PhysicalBand

abbrev SqMod := {q : ℕ // Squarefree q}

instance sqModNe (a : SqMod) : NeZero a.val := ⟨a.property.ne_zero⟩

namespace SqMod

def moves (a : SqMod) (g : SL2Z) (x y : ZMod a.val) : Prop :=
  ∀ p : PairPrime a.val, pairLineAct p.val g (some (x.val : ZMod p.val)) =
    some (y.val : ZMod p.val)

def gate (a : SqMod) (g : SL2Z) (x y : ZMod a.val) : ℝ :=
  if a.moves g x y then 1 else 0

def form (a : SqMod) (g : SL2Z) (F : ZMod a.val → ℝ) : ℝ :=
  ∑ x : ZMod a.val, ∑ y : ZMod a.val, F x * F y * a.gate g x y

variable (a : SqMod)

theorem gate_nn (g : SL2Z) (x y : ZMod a.val) : 0 ≤ a.gate g x y := by
  unfold gate
  split <;> norm_num

theorem form_nn (g : SL2Z) {F : ZMod a.val → ℝ} (hf : ∀ x, 0 ≤ F x) :
    0 ≤ a.form g F :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hf x) (hf y)) (a.gate_nn g x y)

private theorem residue_ext {x y : ZMod a.val}
    (h : ∀ p : PairPrime a.val, (x.val : ZMod p.val) = (y.val : ZMod p.val)) :
    x = y := by
  have ht : (a.val : ℤ) ∣ (x.val : ℤ) - y.val := by
    apply (pair_squarefree_dvd_iff a.property _).mpr
    intro p
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h p, sub_self]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at ht
  exact ht

theorem unique_out {g : SL2Z} {x y z : ZMod a.val}
    (hy : a.moves g x y) (hz : a.moves g x z) : y = z :=
  a.residue_ext fun p => Option.some.inj ((hy p).symm.trans (hz p))

theorem unique_in {g : SL2Z} {x y z : ZMod a.val}
    (hx : a.moves g x z) (hy : a.moves g y z) : x = y := by
  apply a.residue_ext
  intro p
  letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  exact Option.some.inj ((sl2ActP_bijective p.val (pair_det g)).1
    ((hx p).trans (hy p).symm))

private theorem single {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (h : ∀ i j, p i → p j → i = j) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i, c * (if p i then 1 else 0)) ≤ c := by
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [hi]
    · intro j _ hj
      rw [if_neg (fun h' => hj (h j i h' hi)), mul_zero]
  · have hn (i : α) : ¬ p i := fun hi => he ⟨i, hi⟩
    simpa [hn] using hc

theorem left (g : SL2Z) (F : ZMod a.val → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (∑ x, ∑ y, F x * a.gate g x y) ≤ ∑ x, F x := by
  exact Finset.sum_le_sum fun x _ =>
    single (a.moves g x) (fun _ _ => a.unique_out) (hf x)

theorem right (g : SL2Z) (F : ZMod a.val → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (∑ x, ∑ y, F y * a.gate g x y) ≤ ∑ y, F y := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ =>
    single (fun x => a.moves g x y) (fun _ _ => a.unique_in) (hf y)

theorem cauchy (g : SL2Z) (F : ZMod a.val → ℝ) :
    a.form g (fun x => |F x|) ≤ ∑ x, F x ^ 2 := by
  have ht := add_le_add (a.left g (fun x => F x ^ 2) (fun _ => sq_nonneg _))
    (a.right g (fun x => F x ^ 2) (fun _ => sq_nonneg _))
  have h : 2 * a.form g (fun x => |F x|) ≤ (∑ x, F x ^ 2) + ∑ x, F x ^ 2 := by
    refine le_trans ?_ ht
    unfold form
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (|F x| - |F y|), sq_abs (F x), sq_abs (F y)])
      (a.gate_nn g x y)
  linarith only [h]

theorem majorant (g : SL2Z) (F P : ZMod a.val → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ F x) (hp : ∀ x, 0 ≤ P x) (hd : ∀ x, F x ≤ P x + c) :
    a.form g F ≤ a.form g P + c * ((∑ x, P x) + ∑ y, F y) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (a.left g P hp) (a.right g F hf)) hc))
  unfold form
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h₁ := mul_le_mul_of_nonneg_right (hd x) (hf y)
  have h₂ := mul_le_mul_of_nonneg_left (hd y) (hp x)
  have e : F x * F y ≤ P x * P y + c * (P x + F y) := by linarith only [h₁, h₂]
  exact (mul_le_mul_of_nonneg_right e (a.gate_nn g x y)).trans_eq (by ring)

end SqMod

def spikeGap (g : SL2Z) (j l : ℤ) :=
  g 0 0 * j + g 0 1 - l * (g 1 0 * j + g 1 1)

theorem spike_dvd (a : SqMod) (g : SL2Z) (j l : ℤ)
    (h : a.moves g (j : ZMod a.val) (l : ZMod a.val)) :
    a.val ∣ (spikeGap g j l).natAbs := by
  rw [← Int.natCast_dvd, pair_squarefree_dvd_iff a.property]
  intro p
  letI : Fact p.val.Prime := ⟨pairPrime_prime p⟩
  let π := ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)
  have hc (k : ℤ) : ((k : ZMod a.val).val : ZMod p.val) = (k : ZMod p.val) := by
    rw [← map_natCast π, ZMod.natCast_zmod_val, map_intCast]
  have he := h p
  rw [hc, hc] at he
  simp only [pairLineAct, sl2ActP] at he
  split_ifs at he with hn
  have he' := Option.some.inj he
  unfold spikeGap
  push_cast
  rw [sub_eq_zero, ← he', mul_assoc, inv_mul_cancel₀ hn, mul_one]

structure CorrelationFamily where
  w : PhysicalBand
  Q : ℕ
  hQ : w.K ≤ 16 * Q
  β : ℕ → ℂ
  B : ℝ
  hB : 0 ≤ B
  beta_le : ∀ q ∈ Finset.Icc Q (2 * Q), ‖β q‖ ≤ B

namespace CorrelationFamily

variable (P : CorrelationFamily)

def mods : Finset SqMod := (Finset.Icc P.Q (2 * P.Q)).subtype Squarefree

def H : ℝ := 16 * (P.Q : ℝ) / P.w.K

def scale (a : SqMod) : ℝ := ‖P.β a.val‖ / P.Q

def F (a : SqMod) : ZMod a.val → ℝ := physWindow a.val P.H P.w.f P.w.band

def corr (g : SL2Z) :=
  ∑ a ∈ P.mods, P.scale a ^ 2 * a.form g (P.F a)

def plus (g : SL2Z) :=
  ∑ a ∈ P.mods, P.scale a ^ 2 * a.form g (fun x => |P.F a x|)

theorem Qpos : 0 < (P.Q : ℝ) := by
  have hk := P.w.hK
  have hq := P.hQ
  exact_mod_cast (show 0 < P.Q by omega)

theorem Hge : 1 ≤ P.H := by
  have hk : 0 < (P.w.K : ℝ) := by
    exact_mod_cast (show 0 < P.w.K from lt_of_lt_of_le (by decide : 0 < 5) P.w.hK)
  exact (one_le_div hk).mpr (by exact_mod_cast P.hQ)

theorem Hnn : 0 ≤ P.H := zero_le_one.trans P.Hge

theorem HK : P.H * P.w.K = 16 * P.Q := by
  have hk := P.w.hK
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : P.w.K ≠ 0))

theorem mod_mem {a : SqMod} (ha : a ∈ P.mods) :
    P.Q ≤ a.val ∧ a.val ≤ 2 * P.Q := Finset.mem_Icc.mp (Finset.mem_subtype.mp ha)

theorem mod_card : P.mods.card ≤ 2 * P.Q := by
  have h : P.mods.card ≤ (Finset.Icc 1 (2 * P.Q)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
      Subtype.val_injective.injOn
    exact Finset.mem_Icc.mpr ⟨NeZero.pos a.val, (P.mod_mem ha).2⟩
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h

theorem scale_nn (a : SqMod) : 0 ≤ P.scale a := by unfold scale; positivity

theorem scale_le {a : SqMod} (ha : a ∈ P.mods) : P.scale a ≤ P.B / P.Q :=
  div_le_div_of_nonneg_right (P.beta_le a.val (Finset.mem_subtype.mp ha)) P.Qpos.le

theorem plus_nn (g : SL2Z) : 0 ≤ P.plus g :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (a.form_nn g (fun _ => abs_nonneg _))

theorem weighted {t : SqMod → ℝ} (ht : ∀ a ∈ P.mods, 0 ≤ t a) :
    (∑ a ∈ P.mods, P.scale a ^ 2 * t a) ≤
      (P.B / P.Q) ^ 2 * ∑ a ∈ P.mods, t a := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P.scale_nn a) (P.scale_le ha) 2)
      (ht a ha)

theorem plus_le (g : SL2Z) :
    P.plus g ≤ 10400 * P.B ^ 2 * P.w.M ^ 2 * P.H := by
  have hq := P.Qpos
  have hh := P.Hnn
  refine (P.weighted (t := fun a => a.form g (fun x => |P.F a x|))
    (fun a _ => a.form_nn g (fun _ => abs_nonneg _))).trans ?_
  have hc : (P.mods.card : ℝ) ≤ 2 * (P.Q : ℝ) := by exact_mod_cast P.mod_card
  calc
    _ ≤ (P.B / P.Q) ^ 2 * ∑ _a ∈ P.mods, 325 * P.w.M ^ 2 * P.H ^ 2 * P.w.K := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun a ha => (a.cauchy g (P.F a)).trans
        (P.w.wide16 (P.hQ.trans (Nat.mul_le_mul_left 16 (P.mod_mem ha).1)) hh)
    _ ≤ (P.B / P.Q) ^ 2 *
        (2 * (P.Q : ℝ) * (325 * P.w.M ^ 2 * P.H ^ 2 * P.w.K)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
        (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [show 325 * P.w.M ^ 2 * P.H ^ 2 * P.w.K =
        5200 * P.w.M ^ 2 * P.H * P.Q by
          have := P.HK
          linear_combination 325 * P.w.M ^ 2 * P.H * this]
      field_simp <;> ring

def peak (a : SqMod) (x : ZMod a.val) : ℝ :=
  ∑ k ∈ P.w.band, if ((-k : ℤ) : ZMod a.val) = x then P.H * P.w.M else 0

theorem peak_nn (a : SqMod) (x : ZMod a.val) : 0 ≤ P.peak a x := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact mul_nonneg P.Hnn P.w.hM
  · exact le_rfl

theorem test_peak (a : SqMod) (t : ZMod a.val → ℝ) :
    (∑ x, P.peak a x * t x) =
      ∑ k ∈ P.w.band, P.H * P.w.M * t ((-k : ℤ) : ZMod a.val) := by
  simp only [peak, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem peak_mass (a : SqMod) :
    (∑ x, P.peak a x) ≤ 80 * (P.Q : ℝ) * P.w.M := by
  have ht := P.test_peak a (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at ht
  rw [ht]
  have hc : (P.w.band.card : ℝ) ≤ 5 * (P.w.K : ℝ) := by exact_mod_cast P.w.card
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg P.Hnn P.w.hM)).trans_eq
    (by have := P.HK; linear_combination 5 * P.w.M * this)

theorem abs_mass (a : SqMod) :
    (∑ x, |P.F a x|) ≤ 160 * (P.Q : ℝ) * P.w.M := by
  have hh := P.Hnn
  refine (sum_abs_physWindow_le (q := a.val) hh P.w.f P.w.band).trans ?_
  exact (mul_le_mul_of_nonneg_left P.w.mass (by positivity :
    0 ≤ 2 * P.H)).trans_eq (by have := P.HK; linear_combination 10 * P.w.M * this)

theorem abs_peak {a : SqMod} (ha : a ∈ P.mods) (x : ZMod a.val) :
    |P.F a x| ≤ P.peak a x + 80 * P.w.M := by
  have hh := P.Hnn
  have hm := P.w.hM
  have hq : 0 < (a.val : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hqa : (P.Q : ℝ) ≤ a.val := by exact_mod_cast (P.mod_mem ha).1
  unfold F physWindow
  rw [abs_mul, abs_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hh).trans ?_
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh).trans ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    unfold peak
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Int.cast_neg, neg_eq_iff_eq_neg]
    split
    · exact mul_le_mul_of_nonneg_left (P.w.bound k) hh
    · rw [mul_zero]
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / a.val)]
    have ht : |∑ k ∈ P.w.band, P.w.f k| ≤ 5 * (P.w.K : ℝ) * P.w.M :=
      (Finset.abs_sum_le_sum_abs _ _).trans P.w.mass
    calc
      _ ≤ P.H * (1 / (a.val : ℝ) * (5 * (P.w.K : ℝ) * P.w.M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hh
      _ = (80 * P.w.M * P.Q) / a.val := by
          have := P.HK
          field_simp [hq.ne']
          linear_combination 5 * P.w.M * this
      _ ≤ _ := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hqa (by positivity))

def doubleHit (a : SqMod) (g : SL2Z) :=
  ∑ j ∈ P.w.band, ∑ l ∈ P.w.band,
    a.gate g ((-j : ℤ) : ZMod a.val) ((-l : ℤ) : ZMod a.val)

theorem peak_form (a : SqMod) (g : SL2Z) :
    a.form g (P.peak a) = (P.H * P.w.M) ^ 2 * P.doubleHit a g := by
  calc
    _ = ∑ x, P.peak a x * ∑ y, P.peak a y * a.gate g x y := by
      simp only [SqMod.form, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [P.test_peak, doubleHit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P.test_peak, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem single_plus {a : SqMod} (ha : a ∈ P.mods) (g : SL2Z) :
    a.form g (fun x => |P.F a x|) ≤
      (P.H * P.w.M) ^ 2 * P.doubleHit a g + 19200 * (P.Q : ℝ) * P.w.M ^ 2 := by
  have hm := P.w.hM
  have h := a.majorant g (fun x => |P.F a x|) (P.peak a)
    (by positivity : 0 ≤ 80 * P.w.M) (fun _ => abs_nonneg _)
    (P.peak_nn a) (P.abs_peak ha)
  rw [P.peak_form] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add (P.peak_mass a) (P.abs_mass a))
    (by positivity : 0 ≤ 80 * P.w.M)).trans_eq (by ring)

end CorrelationFamily

def slSize (g : SL2Z) : ℕ :=
  max (g 0 0).natAbs (max (g 0 1).natAbs (max (g 1 0).natAbs (g 1 1).natAbs))

def sl2MaxNorm (g : SL2Z) : ℝ := slSize g

theorem size_le {g : SL2Z} {R : ℕ} :
    slSize g ≤ R ↔ ∀ i j, (g i j).natAbs ≤ R := by
  unfold slSize
  simp only [max_le_iff]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩ i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · exact fun h => ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩

theorem size_pos (g : SL2Z) : 1 ≤ slSize g := by
  by_contra! h
  have h₀ := size_le.mp (show slSize g ≤ 0 by omega)
  have hz (i j : Fin 2) : g i j = 0 := by
    have := h₀ i j
    omega
  have hd := pair_det g
  simp [hz] at hd

def signedBox (R : ℕ) := Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem signed_mem {x : ℤ} {R : ℕ} : x ∈ signedBox R ↔ x.natAbs ≤ R := by
  rw [signedBox, Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

theorem signed_card (R : ℕ) : (signedBox R).card = 2 * R + 1 := by
  rw [signedBox, Int.card_Icc]
  omega

def fourBox (R : ℕ) :=
  signedBox R ×ˢ signedBox R ×ˢ signedBox R ×ˢ signedBox R

def entries (g : SL2Z) := (g 0 0, g 0 1, g 1 0, g 1 1)

theorem entries_inj : Function.Injective entries := by
  intro g h he
  simp only [entries, Prod.mk.injEq] at he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

def slBox (R : ℕ) : Finset SL2Z :=
  (fourBox R).preimage entries entries_inj.injOn

theorem slBox_mem {g : SL2Z} {R : ℕ} : g ∈ slBox R ↔ slSize g ≤ R := by
  simp only [slBox, Finset.mem_preimage, fourBox, entries, Finset.mem_product,
    signed_mem, slSize, max_le_iff]

private theorem triangular_count (S : Finset SL2Z) (R : ℕ)
    (f : SL2Z → ℤ × ℤ × ℤ × ℤ)
    (hi : Function.Injective f)
    (hm : ∀ g ∈ S, f g ∈ fourBox R ∧
      (f g).1 * (f g).2.2.2 - (f g).2.1 * (f g).2.2.1 = 1 ∧
        (f g).2.2.1 = 0) :
    S.card ≤ 2 * (2 * R + 1) := by
  refine le_trans ?_ (card_sl2_c_zero_box R)
  exact Finset.card_le_card_of_injOn f (fun g hg => Finset.mem_filter.mpr (hm g hg))
    hi.injOn

theorem count_c_zero (S : Finset SL2Z) (R : ℕ)
    (hs : ∀ g ∈ S, slSize g ≤ R) (hc : ∀ g ∈ S, g 1 0 = 0) :
    S.card ≤ 2 * (2 * R + 1) := by
  refine triangular_count S R entries entries_inj fun g hg => ?_
  have hm : entries g ∈ fourBox R := by
    have ht := slBox_mem.mpr (hs g hg)
    exact Finset.mem_preimage.mp ht
  exact ⟨hm, pair_det g, hc g hg⟩

private theorem count_b_zero (S : Finset SL2Z) (R : ℕ)
    (hs : ∀ g ∈ S, slSize g ≤ R) (hb : ∀ g ∈ S, g 0 1 = 0) :
    S.card ≤ 2 * (2 * R + 1) := by
  let f (g : SL2Z) := (g 0 0, g 1 0, g 0 1, g 1 1)
  have hi : Function.Injective f := by
    intro g h he
    simp only [f, Prod.mk.injEq] at he
    exact entries_inj (Prod.ext he.1 (Prod.ext he.2.2.1
      (Prod.ext he.2.1 he.2.2.2)))
  refine triangular_count S R f hi fun g hg => ?_
  have hr := size_le.mp (hs g hg)
  refine ⟨?_, ?_, hb g hg⟩
  · simp only [f, fourBox, Finset.mem_product, signed_mem]
    exact ⟨hr 0 0, hr 1 0, hr 0 1, hr 1 1⟩
  · dsimp only [f]
    rw [mul_comm (g 1 0)]
    exact pair_det g

def divCap (N : ℕ) : ℕ := (Finset.range (N + 1)).sup fun n => n.divisors.card

theorem divCap_le {n N : ℕ} (hn : n ≤ N) : n.divisors.card ≤ divCap N :=
  Finset.le_sup (f := fun k : ℕ => k.divisors.card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem card_sl2_box_le (S : Finset SL2Z) {R N : ℕ} (hr : 1 ≤ R)
    (hs : ∀ g ∈ S, slSize g ≤ R) (hn : R ^ 2 + 1 ≤ N) :
    S.card ≤ (12 + 18 * divCap N) * R ^ 2 := by
  let A := S.filter fun g => g 1 0 = 0
  let B := S.filter fun g => g 0 1 = 0
  let T := S.filter fun g => g 0 0 * g 1 1 ≠ 1
  have ha := count_c_zero A R (fun g hg => hs g (Finset.mem_filter.mp hg).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hb := count_b_zero B R (fun g hg => hs g (Finset.mem_filter.mp hg).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hu : S ⊆ (A ∪ B) ∪ T := by
    intro g hg
    by_cases ht : g 0 0 * g 1 1 = 1
    · have hbc : g 0 1 * g 1 0 = 0 := by linarith only [ht, pair_det g]
      apply Finset.mem_union.mpr
      left
      rcases mul_eq_zero.mp hbc with h | h
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, h⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hg, ht⟩))
  let ad (g : SL2Z) := (g 0 0, g 1 1)
  have ht : T.card ≤ (2 * R + 1) ^ 2 * (2 * divCap N) := by
    have hmap : Set.MapsTo ad (T : Set SL2Z) ↑(signedBox R ×ˢ signedBox R) := by
      intro g hg
      have h := size_le.mp (hs g (Finset.mem_filter.mp hg).1)
      exact Finset.mem_product.mpr ⟨signed_mem.mpr (h 0 0), signed_mem.mpr (h 1 1)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _p ∈ signedBox R ×ˢ signedBox R, 2 * divCap N := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases h : p.1 * p.2 = 1
        · have hem : T.filter (fun g => ad g = p) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro g hg
            obtain ⟨hg', rfl⟩ := Finset.mem_filter.mp hg
            exact (Finset.mem_filter.mp hg').2 h
          rw [hem, Finset.card_empty]
          exact Nat.zero_le _
        have h₁ := signed_mem.mp (Finset.mem_product.mp hp).1
        have h₂ := signed_mem.mp (Finset.mem_product.mp hp).2
        have hd : (p.1 * p.2 - 1).natAbs ≤ N := by
          refine (Int.natAbs_sub_le _ _).trans (le_trans ?_ hn)
          rw [Int.natAbs_mul, sq]
          exact Nat.add_le_add (Nat.mul_le_mul h₁ h₂) le_rfl
        refine (sl2_card_fixed_diagonal_le _ h (fun g hg => ?_)).trans
          (Nat.mul_le_mul_left 2 (divCap_le hd))
        exact ⟨congrArg Prod.fst (Finset.mem_filter.mp hg).2,
          congrArg Prod.snd (Finset.mem_filter.mp hg).2⟩
      _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, signed_card, sq]
  have h₁ : (2 * R + 1) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
  have h₂ := Nat.mul_le_mul_right (2 * divCap N) h₁
  have h₃ := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have h₄ := Finset.card_union_le A B
  have h₅ : 8 * R + 4 ≤ 12 * R ^ 2 := by nlinarith
  linarith only [h₃, h₄, ha, hb, ht, h₂, h₅]

def exceptional (w : PhysicalBand) (g : SL2Z) : Prop :=
  g 1 0 = 0 ∨ ∃ j ∈ w.band, ∃ l ∈ w.band, spikeGap g j l = 0

theorem spike_parameters (g : SL2Z) {j l : ℤ} (hz : spikeGap g j l = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      g 0 0 = g 1 0 * l + ε ∧ g 1 1 = ε - g 1 0 * j ∧
      g 0 1 = -(g 1 0) * j * l + ε * (l - j) ∧
      ∀ j' l' : ℤ, g 1 0 ≠ 0 → g 0 0 = g 1 0 * l' + ε →
        g 1 1 = ε - g 1 0 * j' → j = j' ∧ l = l' := by
  have he := sub_eq_zero.mp
    (show g 0 0 * j + g 0 1 - l * (g 1 0 * j + g 1 1) = 0 from hz)
  have hid := spike_zero_case_identity (pair_det g) he
  obtain ⟨ε, _, ha, hd, hb⟩ := spike_zero_case_param (pair_det g) he
  have h₁ : g 0 0 - g 1 0 * l = ε := by linarith only [ha]
  have h₂ : g 1 0 * j + g 1 1 = ε := by linarith only [hd]
  rw [h₁, h₂] at hid
  have hu := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hid
  exact ⟨ε, hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
    ha, hd, hb, fun _ _ hc ha' hd' =>
      spike_zero_case_unique_given_eps (b := g 0 1) hc ha hd ha' hd'⟩

theorem count_exceptional (w : PhysicalBand) (S : Finset SL2Z) {R : ℕ}
    (hr : 1 ≤ R) (hs : ∀ g ∈ S, slSize g ≤ R)
    (he : ∀ g ∈ S, exceptional w g) : S.card ≤ 506 * R := by
  let A := S.filter fun g => g 1 0 = 0
  let T := S.filter fun g => g 1 0 ≠ 0
  have ha := count_c_zero A R (fun g hg => hs g (Finset.mem_filter.mp hg).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  let n := (R + 4 * w.K) / w.K ^ 2
  let C := (signedBox n).erase 0
  let E : Finset ℤ := {1, -1}
  let X := E ×ˢ C ×ˢ w.band ×ˢ w.band
  let enc (t : ℤ × ℤ × ℤ × ℤ) :=
    let ε := t.1
    let c := t.2.1
    let j := t.2.2.1
    let l := t.2.2.2
    (c * l + ε, -c * j * l + ε * (l - j), c, ε - c * j)
  have hk := w.hK
  have hk' : 0 < w.K ^ 2 := by
    have : 0 < w.K := by omega
    positivity
  have hmap : Set.MapsTo entries (T : Set SL2Z) ↑(X.image enc) := by
    intro g hg
    obtain ⟨hgS, hc⟩ := Finset.mem_filter.mp hg
    obtain ⟨j, hj, l, hl, hz⟩ := (he g hgS).resolve_left hc
    obtain ⟨ε, hε, had, hd, hb, _⟩ := spike_parameters g hz
    have hbR : |g 0 1| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast size_le.mp (hs g hgS) 0 1
    have hj' := (w.mem j).mp hj
    have hl' := (w.mem l).mp hl
    have hbound := spike_zero_case_c_bound (by positivity : (0 : ℤ) ≤ w.K)
      hε hb hbR hj'.1 hj'.2 hl'.1 hl'.2
    have hn : (g 1 0).natAbs ≤ n := by
      apply (Nat.le_div_iff_mul_le hk').mpr
      rw [← Int.natCast_natAbs] at hbound
      exact_mod_cast hbound
    have hC : g 1 0 ∈ C := Finset.mem_erase.mpr ⟨hc, signed_mem.mpr hn⟩
    have hE : ε ∈ E := by
      simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hε
    refine Finset.mem_image.mpr ⟨(ε, g 1 0, j, l),
      Finset.mem_product.mpr ⟨hE, Finset.mem_product.mpr
        ⟨hC, Finset.mem_product.mpr ⟨hj, hl⟩⟩⟩, ?_⟩
    exact Prod.ext had.symm (Prod.ext hb.symm (Prod.ext rfl hd.symm))
  have hT := (Finset.card_le_card_of_injOn entries hmap entries_inj.injOn).trans
    Finset.card_image_le
  have hC : C.card = 2 * n := by
    have h0 : (0 : ℤ) ∈ signedBox n := signed_mem.mpr (Nat.zero_le n)
    dsimp only [C]
    rw [Finset.card_erase_of_mem h0, signed_card]
    omega
  have hE : E.card = 2 := by norm_num [E]
  have hX : X.card ≤ 100 * (n * w.K ^ 2) := by
    simp only [X, Finset.card_product, hE, hC]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 * n)
      (Nat.mul_le_mul w.card w.card))).trans_eq (by ring)
  have hn : n * w.K ^ 2 ≤ 5 * R := by
    have ht : n * w.K ^ 2 ≤ R + 4 * w.K := Nat.div_mul_le_self _ _
    by_cases h : n = 0
    · simp [h]
    have h₁ := Nat.mul_le_mul_right (w.K ^ 2) (show 1 ≤ n by omega)
    have h₂ : w.K ≤ R := by nlinarith
    omega
  have hsum : A.card + T.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun g => g 1 0 = 0)
  omega

private theorem roll_sum {α β γ : Type} (s : Finset α) (t : Finset β)
    (u : Finset γ) (f : α → β → γ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z) =
      ∑ z ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y z := by
  calc
    _ = ∑ x ∈ s, ∑ z ∈ u, ∑ y ∈ t, f x y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

namespace CorrelationFamily

variable (P : CorrelationFamily)

def limit (R : ℕ) := R ^ 2 + 1 + (2 * P.w.K + 1) ^ 2 * R

def generic (R : ℕ) : ℝ :=
  P.B ^ 2 * P.w.M ^ 2 * (38400 + 6400 * (divCap (P.limit R) : ℝ))

def rare : ℝ := 10400 * P.B ^ 2 * P.w.M ^ 2

def boxFactor (R : ℕ) : ℝ := 4 * (12 + 18 * (divCap (P.limit R) : ℝ))

theorem gap_le {g : SL2Z} {R : ℕ} (hg : slSize g ≤ R)
    {j l : ℤ} (hj : j ∈ P.w.band) (hl : l ∈ P.w.band) :
    (spikeGap g j l).natAbs ≤ P.limit R := by
  have h (t : ℤ) (ht : t ∈ P.w.band) : t.natAbs ≤ 2 * P.w.K := by
    have hh := ((P.w.mem t).mp ht).2
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have he := size_le.mp hg
  have ht (i : Fin 2) : (g i 0 * j + g i 1).natAbs ≤ R * (2 * P.w.K) + R := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (he i 0) (h j hj)) (he i 1)
  unfold spikeGap limit
  refine (Int.natAbs_sub_le _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
  rw [Int.natAbs_mul]
  exact (Nat.add_le_add (ht 0) (Nat.mul_le_mul (h l hl) (ht 1))).trans_eq (by ring)

theorem sum_gate {g : SL2Z} {R : ℕ} (hg : slSize g ≤ R)
    (hn : ¬ exceptional P.w g) {j l : ℤ} (hj : j ∈ P.w.band) (hl : l ∈ P.w.band) :
    (∑ a ∈ P.mods, a.gate g (j : ZMod a.val) (l : ZMod a.val)) ≤
      (divCap (P.limit R) : ℝ) := by
  have hz : spikeGap g j l ≠ 0 := fun h => hn (Or.inr ⟨j, hj, l, hl, h⟩)
  let A := P.mods.filter fun a => a.moves g (j : ZMod a.val) (l : ZMod a.val)
  have hA : A.card ≤ (spikeGap g j l).natAbs.divisors.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
      Subtype.val_injective.injOn
    exact Nat.mem_divisors.mpr ⟨spike_dvd a g j l (Finset.mem_filter.mp ha).2,
      Int.natAbs_ne_zero.mpr hz⟩
  unfold SqMod.gate
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hA.trans (divCap_le (P.gap_le hg hj hl))

theorem double_sum {g : SL2Z} {R : ℕ} (hg : slSize g ≤ R)
    (hn : ¬ exceptional P.w g) :
    (∑ a ∈ P.mods, P.doubleHit a g) ≤
      (5 * (P.w.K : ℝ)) ^ 2 * divCap (P.limit R) := by
  unfold doubleHit
  rw [← roll_sum]
  calc
    _ ≤ ∑ _j ∈ P.w.band, ∑ _l ∈ P.w.band, (divCap (P.limit R) : ℝ) :=
      Finset.sum_le_sum fun _ hj => Finset.sum_le_sum fun _ hl =>
        P.sum_gate hg hn (P.w.neg_mem hj) (P.w.neg_mem hl)
    _ = (P.w.band.card : ℝ) ^ 2 * divCap (P.limit R) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hc : (P.w.band.card : ℝ) ≤ 5 * (P.w.K : ℝ) := by
        exact_mod_cast P.w.card
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
        (Nat.cast_nonneg _)

theorem generic_le {g : SL2Z} {R : ℕ} (hg : slSize g ≤ R)
    (hn : ¬ exceptional P.w g) : P.plus g ≤ P.generic R := by
  have hq := P.Qpos
  have hc : (P.mods.card : ℝ) ≤ 2 * (P.Q : ℝ) := by exact_mod_cast P.mod_card
  refine (P.weighted (t := fun a => a.form g (fun x => |P.F a x|))
    (fun a _ => a.form_nn g (fun _ => abs_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun a ha => P.single_plus ha g)) (sq_nonneg (P.B / P.Q))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (P.double_sum hg hn) (sq_nonneg (P.H * P.w.M)))
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 19200 * (P.Q : ℝ) * P.w.M ^ 2)))
    (sq_nonneg (P.B / P.Q))).trans_eq ?_
  have he : (P.H * P.w.M) ^ 2 * ((5 * (P.w.K : ℝ)) ^ 2 * divCap (P.limit R)) =
      6400 * (P.Q : ℝ) ^ 2 * P.w.M ^ 2 * divCap (P.limit R) := by
    have := P.HK
    have hsq : (P.H * P.w.K) ^ 2 = (16 * (P.Q : ℝ)) ^ 2 := congrArg (· ^ 2) this
    linear_combination 25 * P.w.M ^ 2 * (divCap (P.limit R) : ℝ) * hsq
  rw [he, generic]
  field_simp <;> ring

theorem lemma1 (U : Finset SL2Z) (m : ℕ)
    (hu : ∀ g ∈ U, slSize g < 2 ^ m) :
    (∑ g ∈ U, P.plus g ^ 2 / (1 + sl2MaxNorm g)) ≤
      P.boxFactor (2 ^ m) * P.generic (2 ^ m) ^ 2 * ((2 ^ m : ℕ) : ℝ) +
      1012 * (P.rare * P.H) ^ 2 * m := by
  let E := U.filter (exceptional P.w)
  have h₀ : 0 ≤ P.boxFactor (2 ^ m) := by unfold boxFactor; positivity
  have hb : 0 ≤ P.generic (2 ^ m) := by unfold generic; positivity
  have hr : 0 ≤ P.rare * P.H :=
    mul_nonneg (by unfold rare; positivity) P.Hnn
  refine lemma1_dyadic_reference_kernel_sum_le U E slSize P.plus m _ _ _ _
    h₀ hb hr (fun g hg => ⟨size_pos g, hu g hg⟩) (fun g _ => P.plus_nn g)
    (fun g hg he => P.generic_le (hu g hg).le
      (fun h => he (Finset.mem_filter.mpr ⟨hg, h⟩)))
    (fun g _ _ => P.plus_le g) ?_ ?_
  · intro k hk
    let T := U.filter fun g => 2 ^ k ≤ slSize g ∧ slSize g < 2 ^ (k + 1)
    have ht : ∀ g ∈ T, slSize g ≤ 2 ^ (k + 1) :=
      fun g hg => (Finset.mem_filter.mp hg).2.2.le
    have he : (2 ^ (k + 1) : ℕ) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) hk
    have hn : (2 ^ (k + 1) : ℕ) ^ 2 + 1 ≤ P.limit (2 ^ m) := by
      unfold limit
      exact le_trans (Nat.add_le_add (Nat.pow_le_pow_left he 2) le_rfl)
        (Nat.le_add_right _ _)
    have h := card_sl2_box_le T Nat.one_le_two_pow ht hn
    refine (show (T.card : ℝ) ≤ _ from Nat.cast_le.mpr h).trans_eq ?_
    unfold boxFactor
    push_cast
    ring
  · intro k _
    let T := (U.filter fun g => 2 ^ k ≤ slSize g ∧ slSize g < 2 ^ (k + 1)).filter
      fun g => g ∈ E
    have ht : ∀ g ∈ T, slSize g ≤ 2 ^ (k + 1) :=
      fun g hg => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2.2.le
    have h := count_exceptional P.w T Nat.one_le_two_pow ht
      (fun g hg => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).2).2)
    refine (show (T.card : ℝ) ≤ _ from Nat.cast_le.mpr h).trans_eq ?_
    push_cast
    ring

end CorrelationFamily

theorem gcd_sum_le {α : Type} (A : Finset α) (q : α → ℕ)
    (hi : Function.Injective q) (N : ℕ) (h : ∀ a ∈ A, 1 ≤ q a ∧ q a ≤ N) :
    (∑ a ∈ A, ∑ b ∈ A, (Nat.gcd (q a) (q b) : ℝ)) ≤
      (N : ℝ) ^ 2 * (1 + Real.log N) := by
  let D := Finset.Icc 1 N
  let t (a b : α) (d : ℕ) : ℝ := if d ∣ q a ∧ d ∣ q b then (d : ℝ) else 0
  have ht (a b : α) (d : ℕ) : 0 ≤ t a b d := by unfold t; split <;> positivity
  have hl (a : α) (ha : a ∈ A) (b : α) :
      (Nat.gcd (q a) (q b) : ℝ) ≤ ∑ d ∈ D, t a b d := by
    have hm : Nat.gcd (q a) (q b) ∈ D :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (h a ha).1,
        (Nat.le_of_dvd (h a ha).1 (Nat.gcd_dvd_left _ _)).trans (h a ha).2⟩
    simpa only [t, Nat.gcd_dvd_left, Nat.gcd_dvd_right, and_self, if_true] using
      Finset.single_le_sum (f := t a b) (fun d _ => ht a b d) hm
  have hu (d : ℕ) (hd : d ∈ D) :
      (∑ a ∈ A, ∑ b ∈ A, t a b d) ≤ (N : ℝ) ^ 2 * (1 / (d : ℝ)) := by
    have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'
    let S := A.filter fun a => d ∣ q a
    have hS : S.card ≤ N / d := by
      have hcard : (Finset.Icc 1 (N / d)).card = N / d := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [← hcard]
      apply Finset.card_le_card_of_injOn (fun a => q a / d)
      · intro a ha
        obtain ⟨ha', had⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h a ha').1 had) hd',
          Nat.div_le_div_right (h a ha').2⟩
      · intro a ha b hb he
        apply hi
        exact (Nat.div_mul_cancel (Finset.mem_filter.mp ha).2).symm.trans
          ((congrArg (fun n => n * d) he).trans
            (Nat.div_mul_cancel (Finset.mem_filter.mp hb).2))
    have hm : (S.card : ℝ) * d ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_right d hS).trans (Nat.div_mul_le_self _ _)
    have he (a : α) : (∑ b ∈ A, t a b d) =
        if d ∣ q a then (S.card : ℝ) * d else 0 := by
      by_cases ha : d ∣ q a
      · simp only [t, ha, true_and, if_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp [t, ha]
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    apply (le_div_iff₀ hdR).mpr
    change (S.card : ℝ) * (S.card * (d : ℝ)) * d ≤ _
    exact le_trans (le_of_eq (by ring :
      (S.card : ℝ) * (S.card * (d : ℝ)) * d = ((S.card : ℝ) * d) ^ 2))
      (pow_le_pow_left₀ (by positivity) hm 2)
  have hh : (∑ d ∈ D, 1 / (d : ℝ)) ≤ 1 + Real.log N := by
    simpa only [D, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, one_div] using harmonic_le_one_add_log N
  refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ => hl a ha b).trans ?_
  rw [roll_sum]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

abbrev OrbitDiv (a b : SqMod) := ↥(pairGcd a.val b.val).divisors

abbrev OrbitKey := Σ p : SqMod × SqMod, OrbitDiv p.1 p.2

namespace CorrelationFamily

variable (P : CorrelationFamily)

def indices : Finset OrbitKey :=
  (P.mods ×ˢ P.mods).sigma fun p => (pairGcd p.1.val p.2.val).divisors.attach

def datum (a b : SqMod) (e : OrbitDiv a b) : PairOrbitData :=
  affineOrbitData a.property b.property (Nat.dvd_of_mem_divisors e.property)
    (P.F a) (P.F b) ((P.scale a * P.scale b : ℝ) : ℂ)

def data (i : OrbitKey) := P.datum i.1.1 i.1.2 i.2

theorem indices_sum (f : PairOrbitData → ℝ) :
    (∑ i ∈ P.indices, f (P.data i)) =
      ∑ a ∈ P.mods, ∑ b ∈ P.mods, ∑ e ∈ (pairGcd a.val b.val).divisors.attach,
        f (P.datum a b e) := by
  rw [indices, Finset.sum_sigma, Finset.sum_product] <;> rfl

def tau : ℝ := divCap (2 * P.Q)

def haarCoeff (V : ℝ) :=
  8192 * P.B ^ 4 * P.tau ^ 2 * (P.w.cost V) ^ 2

def haarBound (V : ℝ) :=
  4 * P.tau * P.haarCoeff V * (1 + Real.log (2 * (P.Q : ℝ)))

theorem tau_nn : 0 ≤ P.tau := by unfold tau; positivity

theorem gcd_cap {a b : SqMod} (ha : a ∈ P.mods) :
    ((pairGcd a.val b.val).divisors.card : ℝ) ≤ P.tau := by
  have ht := (Nat.le_of_dvd (NeZero.pos a.val) (Nat.gcd_dvd_left a.val b.val)).trans
    (P.mod_mem ha).2
  exact Nat.cast_le.mpr (divCap_le ht)

theorem level_bound {a b : SqMod} (ha : a ∈ P.mods) (hb : b ∈ P.mods)
    (e : OrbitDiv a b) :
    32 / ((P.datum a b e).level : ℝ) ≤
      32 * (pairGcd a.val b.val : ℝ) / (P.Q : ℝ) ^ 2 := by
  have he : 1 ≤ e.val := Nat.pos_of_mem_divisors e.property
  have h₁ : P.Q ^ 2 ≤ pairGcd a.val b.val * (P.datum a b e).level := by
    change P.Q ^ 2 ≤ Nat.gcd a.val b.val * (Nat.lcm a.val b.val * e.val)
    rw [← mul_assoc, Nat.gcd_mul_lcm, sq]
    exact (Nat.mul_le_mul (P.mod_mem ha).1 (P.mod_mem hb).1).trans
      (Nat.le_mul_of_pos_right _ he)
  have h₂ : (P.Q : ℝ) ^ 2 ≤
      (pairGcd a.val b.val : ℝ) * ((P.datum a b e).level : ℝ) := by exact_mod_cast h₁
  have hq := P.Qpos
  have hn : 0 < ((P.datum a b e).level : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  exact (div_le_div_iff₀ hn (by positivity)).mpr (by linarith only [h₂])

theorem one_haar {V : ℝ} (hV : 0 ≤ V) (hv : P.w.variation ≤ V)
    {a b : SqMod} (ha : a ∈ P.mods) (hb : b ∈ P.mods) (e : OrbitDiv a b) :
    (P.datum a b e).haarCost ≤
      P.haarCoeff V * P.H ^ 2 / (P.Q : ℝ) ^ 4 * (pairGcd a.val b.val : ℝ) := by
  have ht := P.tau_nn
  have hq := P.Qpos
  have hh := P.Hnn
  have hB := P.hB
  have hw : 0 ≤ P.w.cost V := by unfold PhysicalBand.cost; positivity
  have he := Nat.dvd_of_mem_divisors e.property
  have hd : (e.val.divisors.card : ℝ) ≤ P.tau := by
    have he' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b.val (NeZero.pos a.val)) he
    have ha' := Nat.le_of_dvd (NeZero.pos a.val) (Nat.gcd_dvd_left a.val b.val)
    exact Nat.cast_le.mpr (divCap_le (he'.trans (ha'.trans (P.mod_mem ha).2)))
  have hm := P.w.orbit_bound he P.Hnn hV hv
  have hsc := mul_le_mul (P.scale_le ha) (P.scale_le hb) (P.scale_nn b)
    (div_nonneg hB hq.le)
  have hws : ‖(P.datum a b e).weightSum‖ ≤
      (P.B / P.Q * (P.B / P.Q)) * (P.tau * (P.w.cost V * P.H * (16 * P.Q))) := by
    rw [datum, affineOrbitData_weightSum, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (P.scale_nn a) (P.scale_nn b)),
      Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul hsc (hm.trans ?_) (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right hd (by positivity :
      0 ≤ P.w.cost V * P.H ^ 2 * P.w.K)).trans_eq ?_
    have := P.HK
    linear_combination P.tau * P.w.cost V * P.H * this
  unfold PairOrbitData.haarCost
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hws 2)
    (P.level_bound ha hb e) (by positivity) (sq_nonneg _)).trans_eq ?_
  unfold haarCoeff
  field_simp <;> ring

theorem hm {V : ℝ} (hV : 0 ≤ V) (hv : P.w.variation ≤ V) :
    (∑ i ∈ P.indices, (P.data i).haarCost) ≤
      P.haarBound V * P.H ^ 2 / (P.Q : ℝ) ^ 2 := by
  have ht := P.tau_nn
  have hq := P.Qpos
  let t := P.haarCoeff V * P.H ^ 2 / (P.Q : ℝ) ^ 4
  have htn : 0 ≤ t := by unfold t haarCoeff; positivity
  have hg := gcd_sum_le P.mods Subtype.val Subtype.val_injective (2 * P.Q)
    (fun a ha => ⟨NeZero.pos a.val, (P.mod_mem ha).2⟩)
  rw [P.indices_sum PairOrbitData.haarCost]
  calc
    _ ≤ ∑ a ∈ P.mods, ∑ b ∈ P.mods,
        P.tau * t * (pairGcd a.val b.val : ℝ) := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      refine (Finset.sum_le_sum (s := (pairGcd a.val b.val).divisors.attach)
        (fun e _ => P.one_haar hV hv ha hb e)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
      exact (mul_le_mul_of_nonneg_right (P.gcd_cap (b := b) ha)
        (mul_nonneg htn (Nat.cast_nonneg _))).trans_eq (mul_assoc _ _ _).symm
    _ ≤ P.tau * t * (((2 * P.Q : ℕ) : ℝ) ^ 2 *
        (1 + Real.log ((2 * P.Q : ℕ) : ℝ))) := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hg (mul_nonneg ht htn)
    _ = _ := by
      unfold t haarBound
      push_cast
      field_simp <;> ring

end CorrelationFamily

namespace ConcreteOrbit

variable (a b : SqMod)

def point (F : ZMod a.val → ℝ) (G : ZMod b.val → ℝ)
    (z : PairPoint (pairLcm a.val b.val)) : ℝ :=
  ∑ x : ZMod a.val, ∑ y : ZMod b.val,
    if pairAffine a.val b.val x.val y.val = z then F x * G y else 0

theorem point_abs (F : ZMod a.val → ℝ) (G : ZMod b.val → ℝ)
    (z : PairPoint (pairLcm a.val b.val)) :
    |point a b F G z| ≤ point a b (fun x => |F x|) (fun y => |G y|) z := by
  unfold point
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  split <;> simp [abs_mul]

theorem motion (g : SL2Z) (x u : ZMod a.val) (y v : ZMod b.val) :
    g • pairAffine a.val b.val x.val y.val = pairAffine a.val b.val u.val v.val ↔
      a.moves g x u ∧ b.moves g y v := by
  have hn := (pairLcm_squarefree a.property b.property).ne_zero
  constructor
  · intro h
    constructor
    · intro p
      let r : PairPrime (pairLcm a.val b.val) :=
        ⟨p.val, Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn p.property⟩
      have he : pairLineAct p.val g (pairAffine a.val b.val x.val y.val r).1 =
          (pairAffine a.val b.val u.val v.val r).1 := congrArg Prod.fst (congrFun h r)
      simpa [pairAffine, pairGlue, r, p.property] using he
    · intro p
      let r : PairPrime (pairLcm a.val b.val) :=
        ⟨p.val, Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hn p.property⟩
      have he : pairLineAct p.val g (pairAffine a.val b.val x.val y.val r).2 =
          (pairAffine a.val b.val u.val v.val r).2 := congrArg Prod.snd (congrFun h r)
      simpa [pairAffine, pairGlue, r, p.property] using he
  · rintro ⟨hx, hy⟩
    funext p
    change (pairLineAct p.val g (pairAffine a.val b.val x.val y.val p).1,
      pairLineAct p.val g (pairAffine a.val b.val x.val y.val p).2) =
        pairAffine a.val b.val u.val v.val p
    have hp := pairPrime_prime p
    have ht := hp.dvd_or_dvd_of_dvd_lcm (a := a.val) (b := b.val)
      (Nat.dvd_of_mem_primeFactors p.property)
    by_cases ha : p.val ∈ a.val.primeFactors
    · have h₁ : pairLineAct p.val g (some (x.val : ZMod p.val)) =
          some (u.val : ZMod p.val) := hx ⟨p.val, ha⟩
      by_cases hb : p.val ∈ b.val.primeFactors
      · have h₂ : pairLineAct p.val g (some (y.val : ZMod p.val)) =
            some (v.val : ZMod p.val) := hy ⟨p.val, hb⟩
        simp only [pairAffine, pairGlue, ha, hb, ↓reduceIte, ↓reduceDIte]
        exact Prod.ext h₁ h₂
      · simp only [pairAffine, pairGlue, ha, hb, ↓reduceIte, ↓reduceDIte]
        exact Prod.ext h₁ h₁
    · have hb := hp.mem_primeFactors
        (ht.resolve_left (fun hd => ha (hp.mem_primeFactors hd a.property.ne_zero)))
        b.property.ne_zero
      have h₂ : pairLineAct p.val g (some (y.val : ZMod p.val)) =
          some (v.val : ZMod p.val) := hy ⟨p.val, hb⟩
      simp only [pairAffine, pairGlue, ha, hb, ↓reduceIte, ↓reduceDIte]
      exact Prod.ext h₂ h₂

theorem integrate (F : ZMod a.val → ℝ) (G : ZMod b.val → ℝ)
    (t : PairPoint (pairLcm a.val b.val) → ℝ) (e : OrbitDiv a b) :
    (∑ v ∈ orbitIndices (pairLcm a.val b.val) e.val,
      t v.val * point a b F G v.val) =
    ∑ x : ZMod a.val, ∑ y : ZMod b.val,
      if pairAffineIndex (pairGcd a.val b.val) x.val y.val = e.val
      then t (pairAffine a.val b.val x.val y.val) * (F x * G y) else 0 := by
  unfold point
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hw := pairAffine_mem a.property b.property x.val y.val
  by_cases h : pairAffineIndex (pairGcd a.val b.val) x.val y.val = e.val
  · rw [h] at hw
    let z : ↥(pairOrbit (pairLcm a.val b.val) e.val) := ⟨_, hw⟩
    rw [if_pos h, Finset.sum_eq_single_of_mem z (mem_orbitIndices z)]
    · rw [if_pos (show pairAffine a.val b.val x.val y.val = z.val from rfl)]
    · intro v _ hv
      rw [if_neg (show pairAffine a.val b.val x.val y.val ≠ v.val from
        fun he => hv (Subtype.ext he.symm)), mul_zero]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : pairAffine a.val b.val x.val y.val ≠ v.val := by
      intro hv
      exact h (pair_orbit_unique (pairLcm_squarefree a.property b.property)
        ((pairAffineIndex_dvd _ _ _).trans (pairGcd_dvd_pairLcm _ _))
        ((Nat.dvd_of_mem_divisors e.property).trans (pairGcd_dvd_pairLcm _ _))
        hw (hv.symm ▸ v.property))
    rw [if_neg hne, mul_zero]

def value (F : ZMod a.val → ℝ) (G : ZMod b.val → ℝ) (e : OrbitDiv a b)
    (g : SL2Z) : ℝ :=
  ∑ v ∈ orbitIndices (pairLcm a.val b.val) e.val,
    point a b F G (g • v.val) * point a b F G v.val

private theorem product_four {α β : Type} [Fintype α] [Fintype β]
    (A : α → α → ℝ) (B : β → β → ℝ) :
    (∑ x, ∑ u, A x u) * (∑ y, ∑ v, B y v) =
      ∑ x, ∑ y, ∑ u, ∑ v, A x u * B y v := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem partition (F : ZMod a.val → ℝ) (G : ZMod b.val → ℝ) (g : SL2Z) :
    (∑ e ∈ (pairGcd a.val b.val).divisors.attach, value a b F G e g) =
      a.form g F * b.form g G := by
  have he (e : OrbitDiv a b) := integrate a b F G (fun z => point a b F G (g • z)) e
  unfold value SqMod.form
  simp_rw [he]
  rw [product_four, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hh := Nat.gcd_pos_of_pos_left b.val (NeZero.pos a.val)
  let e : OrbitDiv a b :=
    ⟨pairAffineIndex (pairGcd a.val b.val) x.val y.val,
      Nat.mem_divisors.mpr ⟨pairAffineIndex_dvd _ _ _, hh.ne'⟩⟩
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_attach _ _)]
  · rw [if_pos (show pairAffineIndex (pairGcd a.val b.val) x.val y.val = e.val from rfl)]
    unfold point
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [show (pairAffine a.val b.val u.val v.val =
      g • pairAffine a.val b.val x.val y.val) ↔
        a.moves g x u ∧ b.moves g y v from eq_comm.trans (motion a b g x u y v)]
    by_cases ha : a.moves g x u <;> by_cases hb : b.moves g y v <;>
      simp [SqMod.gate, ha, hb] <;> ring
  · intro i _ hi
    exact if_neg (fun h => hi (Subtype.ext h.symm))

end ConcreteOrbit

private theorem restrict_kernel {E : Type} [NormedAddCommGroup E]
    (p : SL2Z → Prop) [DecidablePred p] (U : Finset SL2Z) (K : SL2Z → E)
    (h : ∀ g ∉ U, K g = 0) :
    (∑' g : {g : SL2Z // p g}, K g.val) = ∑ g ∈ U, if p g then K g else 0 := by
  change (∑' g : ({g : SL2Z | p g} : Set SL2Z), K g.val) = ∑ g ∈ U, if p g then K g else 0
  rw [tsum_subtype {g : SL2Z | p g} K]
  refine (tsum_eq_sum (s := U) (fun g hg => ?_)).trans ?_
  · simp [Set.indicator, h g hg]
  · exact Finset.sum_congr rfl fun g _ => by simp [Set.indicator]

private theorem fold_kernel {L e : ℕ} (w : PairPoint L → ℝ) (c : ℝ)
    (U : Finset SL2Z) (K : SL2Z → ℝ) :
    (∑ u ∈ orbitIndices L e, ∑ v ∈ orbitIndices L e,
      (c * w u.val) * (c * w v.val) *
        ∑ g ∈ U, if g • v.val = u.val then K g else 0) =
      ∑ g ∈ U, K g * (c ^ 2 *
        ∑ v ∈ orbitIndices L e, w (g • v.val) * w v.val) := by
  simp only [Finset.mul_sum]
  rw [roll_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : g • v.val ∈ pairOrbit L e := by
    change ∃ h : SL2Z, h • pairBase L e = g • v.val
    exact ⟨g * orbitRep v, by rw [mul_smul, orbitRep_spec]⟩
  let u : ↥(pairOrbit L e) := ⟨_, hv⟩
  rw [Finset.sum_eq_single_of_mem u (mem_orbitIndices u)]
  · rw [if_pos (show g • v.val = u.val from rfl)]
    dsimp only [u]
    ring
  · intro t _ ht
    rw [if_neg (show g • v.val ≠ t.val from fun h => ht (Subtype.ext h.symm)), mul_zero]

def realWindow (j : ℤ) (R : ℝ) (g : SL2Z) :=
  standardFrameWindow (R ^ 2) (pairReal (ModularGroup.T ^ j * g))

def conjugated (j : ℤ) (g : SL2Z) :=
  ModularGroup.T ^ j * g * (ModularGroup.T ^ j)⁻¹

def refWeight (j : ℤ) (Z : ℝ) (g : SL2Z) :=
  dyadicReferenceSmoothEnvelope Z (pairReal (conjugated j g))

theorem ref_nn (j : ℤ) {Z : ℝ} (hz : 1 ≤ Z) (g : SL2Z) :
    0 ≤ refWeight j Z g :=
  ((dyadic_reference_smooth_envelope_properties hz).2.2 _).1

namespace CorrelationFamily

open ConcreteOrbit

variable (P : CorrelationFamily)

theorem raw_one (a b : SqMod) (e : OrbitDiv a b) (j : ℤ) (R : ℝ)
    (U : Finset SL2Z) (hu : ∀ g ∉ U, realWindow j R g = 0) :
    ((P.datum a b e).raw j (R ^ 2)).re =
      ∑ g ∈ U, pairWindowWeight j R g *
        ((P.scale a * P.scale b) ^ 2 * value a b (P.F a) (P.F b) e g) := by
  let c := P.scale a * P.scale b
  let w := point a b (P.F a) (P.F b)
  refine Eq.trans ?_ (fold_kernel (e := e.val) w c U (pairWindowWeight j R))
  rw [PairOrbitData.raw, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ht : (orbitEntry j (R ^ 2) u v).re =
      ∑ g ∈ U, if g • v.val = u.val then pairWindowWeight j R g else 0 := by
    refine (congrArg Complex.re
      (restrict_kernel (fun g => g • v.val = u.val) U (realWindow j R) hu)).trans ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split <;> rfl
  change (conj ((c : ℂ) * (w u.val : ℂ)) *
    ((c : ℂ) * (w v.val : ℂ)) * orbitEntry j (R ^ 2) u v).re = _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    ht, zero_mul, sub_zero]
  congr 1

theorem energy_one (a b : SqMod) (e : OrbitDiv a b) (j : ℤ) {Z : ℝ} (hz : 1 ≤ Z)
    (U : Finset SL2Z) (hu : ∀ g ∉ U, refWeight j Z g = 0) :
    (P.datum a b e).energy j Z ≤
      ∑ g ∈ U, refWeight j Z g * ((P.scale a * P.scale b) ^ 2 *
        value a b (fun x => |P.F a x|) (fun y => |P.F b y|) e g) := by
  let c := P.scale a * P.scale b
  let w := point a b (fun x => |P.F a x|) (fun y => |P.F b y|)
  let D := P.datum a b e
  letI : NeZero e.val := ⟨(Nat.pos_of_mem_divisors e.property).ne'⟩
  have hc : 0 ≤ c := mul_nonneg (P.scale_nn a) (P.scale_nn b)
  have hw (u : ↥(pairOrbit D.L D.e)) : ‖D.weight u‖ ≤ c * w u.val := by
    change ‖(c : ℂ) * (point a b (P.F a) (P.F b) u.val : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (point_abs a b _ _ _) hc
  refine le_trans ?_ (le_of_eq (fold_kernel (e := e.val) w c U (refWeight j Z)))
  unfold PairOrbitData.energy finitePointReferenceEnergy
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have hker : periodizedReferenceEnvelope D.level Z (orbitX j u, orbitX j v) =
      ∑ g ∈ U, if g • v.val = u.val then refWeight j Z g else 0 :=
    (orbit_reference_x D.squarefree D.e_dvd u v j Z).trans
      (restrict_kernel (fun g => g • v.val = u.val) U (refWeight j Z) hu)
  rw [hker]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (hw u) (hw v) (norm_nonneg _) ((norm_nonneg _).trans (hw u))) ?_
  refine Finset.sum_nonneg fun g _ => ?_
  split
  · exact ref_nn j hz g
  · exact le_rfl

theorem collect (F₀ : (a : SqMod) → ZMod a.val → ℝ)
    (U : Finset SL2Z) (K : SL2Z → ℝ) :
    (∑ a ∈ P.mods, ∑ b ∈ P.mods, ∑ e ∈ (pairGcd a.val b.val).divisors.attach,
      ∑ g ∈ U, K g * ((P.scale a * P.scale b) ^ 2 * value a b (F₀ a) (F₀ b) e g)) =
      ∑ g ∈ U, K g * (∑ a ∈ P.mods, P.scale a ^ 2 * a.form g (F₀ a)) ^ 2 := by
  have h (a b : SqMod) :
      (∑ e ∈ (pairGcd a.val b.val).divisors.attach,
        ∑ g ∈ U, K g * ((P.scale a * P.scale b) ^ 2 * value a b (F₀ a) (F₀ b) e g)) =
      ∑ g ∈ U, K g * ((P.scale a * P.scale b) ^ 2 *
        (a.form g (F₀ a) * b.form g (F₀ b))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ConcreteOrbit.partition]
  simp_rw [h]
  rw [roll_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem hexp (j : ℤ) (R : ℝ) (U : Finset SL2Z)
    (hu : ∀ g ∉ U, realWindow j R g = 0) :
    (∑ g ∈ U, pairWindowWeight j R g * P.corr g ^ 2) =
      (∑ i ∈ P.indices, (P.data i).raw j (R ^ 2)).re := by
  rw [Complex.re_sum, P.indices_sum (fun D => (D.raw j (R ^ 2)).re)]
  symm
  refine Eq.trans ?_ (P.collect P.F U (pairWindowWeight j R))
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e _ => P.raw_one a b e j R U hu

theorem aggregate_energy (j : ℤ) {Z : ℝ} (hz : 1 ≤ Z) (U : Finset SL2Z)
    (hu : ∀ g ∉ U, refWeight j Z g = 0) :
    (∑ i ∈ P.indices, (P.data i).energy j Z) ≤
      ∑ g ∈ U, refWeight j Z g * P.plus g ^ 2 := by
  rw [P.indices_sum (fun D => D.energy j Z)]
  refine le_trans ?_ (le_of_eq (P.collect (fun a x => |P.F a x|) U (refWeight j Z)))
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun e _ => P.energy_one a b e j hz U hu

end CorrelationFamily

theorem entry_bound (g : SL2Z) (i j : Fin 2) :
    |(g i j : ℝ)| ≤ sl2MaxNorm g := by
  have h : |g i j| ≤ (slSize g : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast size_le.mp (le_refl (slSize g)) i j
  unfold sl2MaxNorm
  exact_mod_cast h

theorem size_mul (g h : SL2Z) : slSize (g * h) ≤ 2 * slSize g * slSize h := by
  apply size_le.mpr
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hg := size_le.mp (le_refl (slSize g))
  have hh := size_le.mp (le_refl (slSize h))
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul (hg i 0) (hh 0 j))
    (Nat.mul_le_mul (hg i 1) (hh 1 j))).trans_eq (by ring)

def shearFactor (J : ℕ) : ℕ := 4 * (1 + J) ^ 2

theorem shear_ge (J : ℕ) : 1 ≤ (shearFactor J : ℝ) := by
  have h : 0 < shearFactor J := by unfold shearFactor; positivity
  exact_mod_cast (show 1 ≤ shearFactor J from h)

theorem shear_le {j : ℤ} {J : ℕ} (hj : j.natAbs ≤ J) (g : SL2Z) :
    sl2MaxNorm g ≤ (shearFactor J : ℝ) * sl2MaxNorm (conjugated j g) := by
  have ht (k : ℤ) (hk : k.natAbs ≤ J) : slSize (ModularGroup.T ^ k) ≤ 1 + J := by
    simp [slSize, ModularGroup.coe_T_zpow] <;> omega
  have hi : slSize ((ModularGroup.T ^ j)⁻¹) ≤ 1 + J := by
    have hneg : (ModularGroup.T ^ j)⁻¹ = ModularGroup.T ^ (-j) := by group
    rw [hneg]
    exact ht _ (by simpa using hj)
  let t := ModularGroup.T ^ j
  let h := conjugated j g
  have he : t⁻¹ * h * t = g := by unfold h conjugated t; group
  have hn : slSize g ≤ shearFactor J * slSize h := by
    calc
      _ = slSize (t⁻¹ * h * t) := congrArg slSize he.symm
      _ ≤ 2 * (2 * (1 + J) * slSize h) * (1 + J) := by
        refine (size_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ?_) (ht j hj))
        exact (size_mul _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi))
      _ = _ := by unfold shearFactor; ring
  unfold sl2MaxNorm
  exact_mod_cast hn

def envConst : ℝ := (∑' i, angularReferenceWeight i) * (14 * Real.pi * Real.sqrt 360)

theorem envConst_nn : 0 ≤ envConst :=
  mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by positivity)

private theorem env_scalar (Z : ℝ) (g : RealSL2) :
    dyadicReferenceSmoothEnvelope Z g ≤
      envConst * (Real.sqrt (1 + frameRadialInvariant g))⁻¹ := by
  have hu : 0 ≤ frameRadialInvariant g := hyperbolic_pair_invariant_nonneg _ _
  have hc : 0 ≤ ∑' i, angularReferenceWeight i := tsum_nonneg (fun _ => sq_nonneg _)
  unfold dyadicReferenceSmoothEnvelope
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 360)]
  refine (mul_le_of_le_one_right (by positivity)
    (Real.smoothTransition.le_one _)).trans_eq ?_
  unfold envConst
  rw [div_eq_mul_inv]
  ring

theorem size_radial (g : SL2Z) :
    sl2MaxNorm g ≤ 4 * Real.sqrt (1 + frameRadialInvariant (pairReal g)) := by
  have hd : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast pair_det g
  have he := (skew_kernel_entry_majorant (by norm_num : (0 : ℝ) < 1) hd).2.1
  simp only [div_one, one_mul] at he
  rw [frameRadialInvariant, hyperbolic_pair_invariant_swap, sl2_base_point_frobenius_radius]
  refine le_trans ?_ he
  have h (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
    have ht := congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs x)
    simpa only [Int.cast_natCast, Int.cast_abs] using ht
  simp only [sl2MaxNorm, slSize, Nat.cast_max, h, max_le_iff]
  have h₁ := abs_nonneg (g 0 0 : ℝ)
  have h₂ := abs_nonneg (g 0 1 : ℝ)
  have h₃ := abs_nonneg (g 1 0 : ℝ)
  have h₄ := abs_nonneg (g 1 1 : ℝ)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

def refConst (J : ℕ) := 5 * (shearFactor J : ℝ) * envConst

theorem ref_bound {j : ℤ} {J : ℕ} (hj : j.natAbs ≤ J) (Z : ℝ) (g : SL2Z) :
    refWeight j Z g ≤ refConst J / (1 + sl2MaxNorm g) := by
  let h := conjugated j g
  let u := frameRadialInvariant (pairReal h)
  have hu : 0 ≤ u := hyperbolic_pair_invariant_nonneg _ _
  have hr : 1 ≤ Real.sqrt (1 + u) := Real.one_le_sqrt.mpr (by linarith)
  have hs := shear_ge J
  have h₁ : 1 ≤ (shearFactor J : ℝ) * Real.sqrt (1 + u) :=
    one_le_mul_of_one_le_of_one_le hs hr
  have h₂ := (shear_le hj g).trans
    (mul_le_mul_of_nonneg_left (size_radial h) (Nat.cast_nonneg _))
  have h₃ : 1 + sl2MaxNorm g ≤ 5 * (shearFactor J : ℝ) * Real.sqrt (1 + u) := by
    dsimp only [u, h] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  refine (env_scalar Z (pairReal h)).trans ?_
  rw [← div_eq_mul_inv, refConst]
  have hd : 0 < 1 + sl2MaxNorm g := by unfold sl2MaxNorm; positivity
  apply (div_le_div_iff₀ (zero_lt_one.trans_le hr) hd).mpr
  exact (mul_le_mul_of_nonneg_left h₃ envConst_nn).trans_eq (by unfold u; ring)

theorem ref_support {j : ℤ} {J : ℕ} (hj : j.natAbs ≤ J) {Z : ℝ} (hz : 1 ≤ Z)
    (g : SL2Z) (hg : refWeight j Z g ≠ 0) :
    sl2MaxNorm g ≤ 160 * (shearFactor J : ℝ) * Z := by
  let h := conjugated j g
  let u := frameRadialInvariant (pairReal h)
  have hu : u ≤ 1440 * Z ^ 2 := by
    by_contra! hn
    have ht : 2 ≤ u / (720 * Z ^ 2) :=
      (le_div_iff₀ (by positivity : 0 < 720 * Z ^ 2)).mpr (by linarith)
    apply hg
    change dyadicReferenceSmoothEnvelope Z (pairReal h) = 0
    rw [dyadicReferenceSmoothEnvelope, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ht), mul_zero]
  have hr : Real.sqrt (1 + u) ≤ 40 * Z := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hh := (size_radial h).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4))
  exact (shear_le hj g).trans
    ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring))

def refRadius (J : ℕ) (Z : ℝ) : ℕ := ⌊160 * (shearFactor J : ℝ) * Z⌋₊

def refDepth (J : ℕ) (Z : ℝ) := Nat.log 2 (refRadius J Z) + 1

theorem depth_le (J : ℕ) {Z : ℝ} (hz : 1 ≤ Z) :
    ((2 ^ refDepth J Z : ℕ) : ℝ) ≤ 320 * (shearFactor J : ℝ) * Z := by
  have h₁ := shear_ge J
  have hp : 1 ≤ 160 * (shearFactor J : ℝ) * Z :=
    one_le_mul_of_one_le_of_one_le (by linarith) hz
  have hn : 1 ≤ refRadius J Z := Nat.le_floor (by simpa using hp)
  have h := Nat.pow_log_le_self 2 (show refRadius J Z ≠ 0 by omega)
  have hc : ((2 ^ Nat.log 2 (refRadius J Z) : ℕ) : ℝ) ≤
      160 * (shearFactor J : ℝ) * Z :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le (zero_le_one.trans hp))
  rw [refDepth, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hc]

namespace CorrelationFamily

variable (P : CorrelationFamily)

def energyBound (J : ℕ) : ℝ :=
  let m := refDepth J (P.H ^ 2)
  refConst J * (P.boxFactor (2 ^ m) * P.generic (2 ^ m) ^ 2 *
    (320 * (shearFactor J : ℝ)) + 1012 * P.rare ^ 2 * m)

theorem energyBound_nn (J : ℕ) : 0 ≤ P.energyBound J := by
  have := envConst_nn
  unfold energyBound refConst boxFactor
  positivity

theorem energy_le {j : ℤ} {J : ℕ} (hj : j.natAbs ≤ J) :
    (∑ i ∈ P.indices, (P.data i).energy j (P.H ^ 2)) ≤
      P.energyBound J * P.H ^ 2 := by
  let Z := P.H ^ 2
  let m := refDepth J Z
  let U := slBox (refRadius J Z)
  have hz : 1 ≤ Z := one_le_pow₀ P.Hge
  have hu (g : SL2Z) (hg : g ∉ U) : refWeight j Z g = 0 := by
    by_contra hn
    exact hg (slBox_mem.mpr (Nat.le_floor (ref_support hj hz g hn)))
  have hm (g : SL2Z) (hg : g ∈ U) : slSize g < 2 ^ m :=
    lt_of_le_of_lt (slBox_mem.mp hg) (Nat.lt_pow_succ_log_self (by decide) _)
  have hc : 0 ≤ refConst J := by
    have := envConst_nn
    unfold refConst
    positivity
  have hb : 0 ≤ P.boxFactor (2 ^ m) := by unfold boxFactor; positivity
  refine (P.aggregate_energy j hz U hu).trans ?_
  calc
    _ ≤ refConst J * ∑ g ∈ U, P.plus g ^ 2 / (1 + sl2MaxNorm g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      exact (mul_le_mul_of_nonneg_right (ref_bound hj Z g) (sq_nonneg _)).trans_eq
        (by ring)
    _ ≤ refConst J * (P.boxFactor (2 ^ m) * P.generic (2 ^ m) ^ 2 *
        (320 * (shearFactor J : ℝ) * Z) + 1012 * (P.rare * P.H) ^ 2 * m) := by
      refine mul_le_mul_of_nonneg_left ((P.lemma1 U m hm).trans ?_) hc
      exact add_le_add (mul_le_mul_of_nonneg_left (depth_le J hz)
        (mul_nonneg hb (sq_nonneg _))) le_rfl
    _ = _ := by dsimp only [energyBound, m, Z]; ring

end CorrelationFamily

def slShell (C₀ G : ℝ) : Finset SL2Z :=
  (slBox ⌊C₀ * G⌋₊).filter fun g =>
    G ≤ |(g 1 0 : ℝ)| ∧ |(g 1 0 : ℝ)| < 2 * G ∧ sl2MaxNorm g ≤ C₀ * G

theorem slShell_mem {C₀ G : ℝ} {g : SL2Z} :
    g ∈ slShell C₀ G ↔
      G ≤ |(g 1 0 : ℝ)| ∧ |(g 1 0 : ℝ)| < 2 * G ∧ sl2MaxNorm g ≤ C₀ * G := by
  rw [slShell, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨slBox_mem.mpr (Nat.le_floor h.2.2), h⟩⟩

def windowJ (C₀ : ℝ) := ⌈2 * C₀ ^ 2 + 2⌉₊

def windowM (C₀ : ℝ) := ⌈4 + C₀ ^ 2⌉₊

def windows (C₀ : ℝ) : Finset (ℤ × ℕ) :=
  signedBox (windowJ C₀) ×ˢ Finset.range (windowM C₀ + 1)

def multiplier (k : ℤ × ℕ) := (Real.sqrt 2) ^ k.2

def windowR (G : ℝ) (k : ℤ × ℕ) := multiplier k * G

theorem windowR_ge {G : ℝ} (hg : 0 ≤ G) (k : ℤ × ℕ) : G ≤ windowR G k :=
  le_mul_of_one_le_left hg (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)))

private theorem vertical {G d : ℝ} (hd : G ^ 2 ≤ d) (M : ℕ)
    (ht : d ≤ (2 : ℝ) ^ M * G ^ 2) :
    ∃ m ≤ M, (2 : ℝ) ^ m * G ^ 2 ≤ d ∧ d ≤ 2 * ((2 : ℝ) ^ m * G ^ 2) := by
  induction M with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩ <;> norm_num at ht ⊢ <;> nlinarith
  | succ n ih =>
    rcases le_total d ((2 : ℝ) ^ n * G ^ 2) with h | h
    · obtain ⟨m, hm, he⟩ := ih h
      exact ⟨m, Nat.le_succ_of_le hm, he⟩
    · refine ⟨n, Nat.le_succ n, h, ?_⟩
      rw [pow_succ] at ht
      linarith only [ht]

private theorem window_choice {C₀ G d u : ℝ} (hg : 1 ≤ G)
    (hd : G ^ 2 ≤ d) (ht : d ≤ (4 + C₀ ^ 2) * G ^ 2)
    (hu : |u| ≤ 2 * C₀ ^ 2 * G ^ 2) :
    ∃ k ∈ windows C₀,
      u / d + (k.1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
      windowR G k ^ 2 * (1 / d) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity : 0 < G ^ 2) hd
  have hv : 4 + C₀ ^ 2 ≤ (2 : ℝ) ^ windowM C₀ := by
    have h₁ : 4 + C₀ ^ 2 ≤ (windowM C₀ : ℝ) := Nat.le_ceil _
    refine h₁.trans ?_
    exact_mod_cast (show windowM C₀ < 2 ^ windowM C₀ from Nat.lt_two_pow_self).le
  obtain ⟨m, hm, h₁, h₂⟩ := vertical hd (windowM C₀)
    (ht.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))
  let x := u / d
  let j : ℤ := 1 - ⌊x⌋
  have hx : |x| ≤ 2 * C₀ ^ 2 := by
    rw [show x = u / d from rfl, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hu.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hxj : x + (j : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    unfold j
    push_cast
    constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x]
  have hj : j ∈ signedBox (windowJ C₀) := by
    have hJ : 2 * C₀ ^ 2 + 2 ≤ (windowJ C₀ : ℝ) := Nat.le_ceil _
    have hj' : -(windowJ C₀ : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (windowJ C₀ : ℝ) := by
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
      constructor <;> linarith only [hx₁, hx₂, hxj.1, hxj.2, hJ]
    rw [signedBox, Finset.mem_Icc]
    exact_mod_cast hj'
  refine ⟨(j, m), Finset.mem_product.mpr ⟨hj, Finset.mem_range.mpr
    (Nat.lt_succ_of_le hm)⟩, hxj, ?_⟩
  have he : windowR G (j, m) ^ 2 = (2 : ℝ) ^ m * G ^ 2 := by
    change ((Real.sqrt 2) ^ m * G) ^ 2 = _
    rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [he, ← mul_div_assoc, mul_one]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [h₂]),
    (div_le_iff₀ hp).mpr (by simpa using h₁)⟩

def rowSq (g : SL2Z) := (g 1 0 : ℝ) ^ 2 + (g 1 1 : ℝ) ^ 2

def rowDot (g : SL2Z) := (g 0 0 : ℝ) * (g 1 0 : ℝ) +
  (g 0 1 : ℝ) * (g 1 1 : ℝ)

theorem window_coords (g : SL2Z) (j : ℤ) (hd : 0 < rowSq g) :
    let z := pairReal (ModularGroup.T ^ j * g) • UpperHalfPlane.I
    z.re = rowDot g / rowSq g + j ∧ z.im = 1 / rowSq g := by
  intro z
  let t := ModularGroup.T ^ j * g
  have ha (i : Fin 2) : pairReal t 0 i = (g 0 i : ℝ) + (j : ℝ) * (g 1 i : ℝ) := by
    change (t 0 i : ℝ) = _
    simp [t, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hb (i : Fin 2) : pairReal t 1 i = (g 1 i : ℝ) := by
    change (t 1 i : ℝ) = _
    simp [t, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
      Matrix.mul_apply, Fin.sum_univ_two]
  have h := sl2_real_mobius_gram_coordinates (pairReal t)
  simp only [ha, hb] at h
  refine ⟨h.1.trans ?_, h.2⟩
  have hn := hd.ne'
  unfold rowSq at hn
  unfold rowDot rowSq
  field_simp <;> ring

theorem concrete_cover {C₀ G : ℝ} (h₀ : 2 ≤ C₀) (hg : 1 ≤ G)
    (g : SL2Z) (hs : g ∈ slShell C₀ G) :
    1 ≤ ∑ k ∈ windows C₀, pairWindowWeight k.1 (windowR G k) g := by
  obtain ⟨hc, hc', hr⟩ := slShell_mem.mp hs
  have ht (i j : Fin 2) : |(g i j : ℝ)| ≤ C₀ * G := (entry_bound g i j).trans hr
  have hd : G ^ 2 ≤ rowSq g := by
    unfold rowSq
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ G) hc 2,
      sq_abs (g 1 0 : ℝ), sq_nonneg (g 1 1 : ℝ)]
  have hd' : rowSq g ≤ (4 + C₀ ^ 2) * G ^ 2 := by
    unfold rowSq
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hc'.le 2,
      pow_le_pow_left₀ (abs_nonneg _) (ht 1 1) 2, sq_abs (g 1 0 : ℝ),
      sq_abs (g 1 1 : ℝ)]
  have hu : |rowDot g| ≤ 2 * C₀ ^ 2 * G ^ 2 := by
    have hp : 0 ≤ C₀ * G := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (ht 0 0) (ht 1 0) (abs_nonneg _) hp)
      (mul_le_mul (ht 0 1) (ht 1 1) (abs_nonneg _) hp)).trans_eq (by ring)
  obtain ⟨k, hk, hx, hy⟩ := window_choice hg hd hd' hu
  have hxy := window_coords g k.1 (lt_of_lt_of_le (by positivity : 0 < G ^ 2) hd)
  let z := pairReal (ModularGroup.T ^ k.1 * g) • UpperHalfPlane.I
  have hw : standardWindowTest2D (z.re, windowR G k ^ 2 * z.im) = 1 := by
    apply standardWindowTest2D_core
    · rw [show z.re = _ from hxy.1]
      exact hx
    · rw [show z.im = _ from hxy.2]
      exact hy
  have he : pairWindowWeight k.1 (windowR G k) g = 1 := congrArg Complex.re hw
  exact he.ge.trans (Finset.single_le_sum
    (f := fun t : ℤ × ℕ => pairWindowWeight t.1 (windowR G t) g)
    (fun _ _ => pairWindowWeight_nonneg _ _ _) hk)

private theorem window_finite (j : ℤ) {R : ℝ} (hr : 1 ≤ R) :
    ∃ U : Finset SL2Z, ∀ g ∉ U, realWindow j R g = 0 := by
  have hs : HasCompactSupport (standardFrameWindow (R ^ 2)) :=
    (unskewed_frame_test_compact_properties (show 1 ≤ R ^ 2 from one_le_pow₀ hr)
      standardUnskewedTest_smooth standardUnskewedTest_support).2
  have he : Topology.IsClosedEmbedding pairReal :=
    Int.isClosedEmbedding_coe_real.specialLinearGroup_map
  have hc : IsCompact (pairReal ⁻¹' tsupport (standardFrameWindow (R ^ 2))) :=
    he.isCompact_preimage hs
  let f (g : SL2Z) := ModularGroup.T ^ j * g
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel h
  refine ⟨hc.finite_of_discrete.toFinset.preimage f hi.injOn, fun g hg => ?_⟩
  by_contra hn
  apply hg
  rw [Finset.mem_preimage, Set.Finite.mem_toFinset]
  exact subset_tsupport (standardFrameWindow (R ^ 2)) hn

theorem concrete_lemma2_autocorrelation_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CorrelationFamily) {C₀ G V : ℝ},
      2 ≤ C₀ → P.H ^ 2 ≤ G → 0 ≤ V → P.w.variation ≤ V →
      (∑ g ∈ slShell C₀ G, P.corr g ^ 2) ≤
        (∑ k ∈ windows C₀, C * (1 + Real.log (windowR G k ^ 2)) *
          (P.H ^ 2 * P.H ^ 2) ^ η * P.energyBound (windowJ C₀) *
          multiplier k ^ (3 / 2 : ℝ)) * (G ^ (3 / 2 : ℝ) * P.H) +
        (∑ k ∈ windows C₀, 40 * P.haarBound V * multiplier k ^ 2) *
          (G ^ 2 * P.H ^ 2 / (P.Q : ℝ) ^ 2) := by
  obtain ⟨C, hC, hspec⟩ := uniform_standard_automorphic_normalized_bound hη
  refine ⟨C, hC, ?_⟩
  intro P C₀ G V h₀ hG hV hv
  have hg : 1 ≤ G := (one_le_pow₀ P.Hge).trans hG
  have hgp : 0 ≤ G := zero_le_one.trans hg
  have ht (k : ℤ × ℕ) := window_finite k.1 (hg.trans (windowR_ge hgp k))
  choose T hT using ht
  let S := slShell C₀ G
  let W := windows C₀
  let U := S ∪ W.biUnion T
  have hsu : S ⊆ U := Finset.subset_union_left
  have hu (k : ℤ × ℕ) (hk : k ∈ W) (g : SL2Z) (hn : g ∉ U) :
      realWindow k.1 (windowR G k) g = 0 :=
    hT k g fun h => hn (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)))
  have hx (k : ℤ × ℕ) (hk : k ∈ W) :
      (∑ i ∈ P.indices, (P.data i).energy k.1 (P.H ^ 2)) ≤
        P.energyBound (windowJ C₀) * P.H ^ 2 :=
    P.energy_le (signed_mem.mp (Finset.mem_product.mp hk).1)
  have hy := P.energy_le (j := 0) (J := windowJ C₀) (by simp)
  have hi := lemma2_of_finite_cover P.indices P.data W Prod.fst (windowR G)
    S U P.corr hsu hC hspec P.Hge (fun k _ => hG.trans (windowR_ge hgp k))
    (P.energyBound_nn (windowJ C₀)) (concrete_cover h₀ hg)
    (fun k hk => P.hexp k.1 (windowR G k) U (hu k hk)) hx hy (P.hm hV hv)
  refine hi.trans_eq ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm : 0 ≤ multiplier k := by unfold multiplier; positivity
  have he : windowR G k ^ (3 / 2 : ℝ) =
      multiplier k ^ (3 / 2 : ℝ) * G ^ (3 / 2 : ℝ) := by
    unfold windowR
    rw [Real.mul_rpow hm hgp]
  rw [he, show windowR G k ^ 2 = multiplier k ^ 2 * G ^ 2 from mul_pow _ _ _]
  ring

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes

end
