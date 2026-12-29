import Mathlib

namespace Conjectures.LanglandsBridges.E6MovingQuadraticDominance

-- ============================================================
-- Core definitions matching the target statement verbatim
-- ============================================================
abbrev D := Fin 6 → ℤ

def root (u : ℕ) : D := fun i => Int.ofNat (u / 10 ^ (5 - i.val) % 10)

def pair (r : D) : D :=
  ![2 * r 0 - r 1 - r 2 - r 4, 2 * r 1 - r 0,
    2 * r 2 - r 0 - r 3, 2 * r 3 - r 2,
    2 * r 4 - r 0 - r 5, 2 * r 5 - r 4]

def rt (r : D) : Prop := (∑ i, r i * pair r i) = 2

def e (i : Fin 6) : D := fun j => if j = i then 1 else 0

def flip (r : D) : D := ![r 0, r 1, r 4, r 5, r 2, r 3]

def X : List D := [100, 1100, 101100, 101110, 111100, 111110, 211110, 212110].map root

def W : List D := [101111, 111111, 211111, 211121, 212111, 212121, 312121, 322121].map root

def inner : List D := [10, 1000, 10000, 100000, 100010, 101000, 110000,
  101010, 110010, 111000, 111010, 211010].map root

def roots : List D := X ++ W ++ X.map flip ++ inner

abbrev rows (k : Type*) [Field k] := (D → PowerSeries k) × (Fin 6 → PowerSeries k)

noncomputable def init {k : Type*} [Field k] (c : PowerSeries k) : rows k :=
  (fun s => if ∃ i, s = -e i then 1 else if s = root 211010 then c else 0, 0)

open Classical in
noncomputable def act {k : Type*} [Field k] (x : D → PowerSeries k)
    (f : rows k) (r : D) : rows k :=
  let z := x r
  (fun s => f.1 s + (if rt (s - r) then z * f.1 (s - r) else 0) +
    (if s = r then z * (∑ i, (pair r i : PowerSeries k) * f.2 i) + z ^ 2 * f.1 (-r) else 0),
   fun i => f.2 i + (r i : PowerSeries k) * z * f.1 (-r))

def pos (n : ℕ) (m : D) : D := fun i => (n : ℤ) * e 3 i - pair m i

def L (n : ℕ) (m : D) : ℕ := n - (m 3).toNat

def test {k : Type*} [Field k] (n : ℕ) (c : PowerSeries k)
    (m : D) (x : D → PowerSeries k) (P : PowerSeries k) : Prop :=
  (∀ i, 0 ≤ m i ∧ 0 ≤ pos n m i) ∧
  (∀ r ∈ roots, (PowerSeries.X : PowerSeries k) ∣ x r) ∧
  (∀ r ∈ roots, (PowerSeries.X : PowerSeries k) ^ (∑ i, r i * pos n m i).toNat ∣
    (roots.foldl (act x) (init c)).1 r) ∧
  ((L n m : ℤ) ≤ pos n m 3) ∧
  (PowerSeries.X : PowerSeries k) ^ L n m ∣ x (e 3) - P

def bound (n : ℕ) : D := fun i => (((n - 2) / 2 : ℕ) : ℤ) * root 212210 i

def orbit : D → Prop := Relation.ReflTransGen
  (fun p q : D => ∃ i : Fin 6, ∀ j, q j = p j - p i * pair (e i) j) (e 3)

-- ============================================================
-- Fast R6 tuple representation for decidable root checks
-- ============================================================
abbrev R6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

instance instDecidableEqR6 : DecidableEq R6 := fun a b =>
  if h0 : a.1 = b.1 then
    if h1 : a.2.1 = b.2.1 then
      if h2 : a.2.2.1 = b.2.2.1 then
        if h3 : a.2.2.2.1 = b.2.2.2.1 then
          if h4 : a.2.2.2.2.1 = b.2.2.2.2.1 then
            if h5 : a.2.2.2.2.2 = b.2.2.2.2.2 then
              isTrue (by rcases a with ⟨a0, a1, a2, a3, a4, a5⟩; rcases b with ⟨b0, b1, b2, b3, b4, b5⟩; simp_all)
            else isFalse (fun h => h5 (by rw [h]))
          else isFalse (fun h => h4 (by rw [h]))
        else isFalse (fun h => h3 (by rw [h]))
      else isFalse (fun h => h2 (by rw [h]))
    else isFalse (fun h => h1 (by rw [h]))
  else isFalse (fun h => h0 (by rw [h]))

def toR6 (r : D) : R6 := (r 0, r 1, r 2, r 3, r 4, r 5)

def ofR6 (r : R6) : D := ![r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2]

def addR6 (a b : R6) : R6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def negR6 (a : R6) : R6 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2)

def subR6 (a b : R6) : R6 := addR6 a (negR6 b)

def htR6 (a : R6) : ℤ := a.1 + a.2.1 + a.2.2.1 + a.2.2.2.1 + a.2.2.2.2.1 + a.2.2.2.2.2

def ht (r : D) : ℤ := ∑ i : Fin 6, r i

def normR6 (a : R6) : ℤ :=
  let (r0, r1, r2, r3, r4, r5) := a
  r0 * (2 * r0 - r1 - r2 - r4) + r1 * (2 * r1 - r0) +
  r2 * (2 * r2 - r0 - r3) + r3 * (2 * r3 - r2) +
  r4 * (2 * r4 - r0 - r5) + r5 * (2 * r5 - r4)

def rtR6 (a : R6) : Bool := decide (normR6 a = 2)

lemma toR6_ofR6 (a : R6) : toR6 (ofR6 a) = a := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩; rfl

lemma ofR6_toR6 (r : D) : ofR6 (toR6 r) = r := by
  ext i; fin_cases i <;> rfl

lemma toR6_inj {a b : D} (h : toR6 a = toR6 b) : a = b := by
  rw [← ofR6_toR6 a, ← ofR6_toR6 b, h]

lemma toR6_add (a b : D) : toR6 (a + b) = addR6 (toR6 a) (toR6 b) := rfl
lemma toR6_neg (a : D) : toR6 (-a) = negR6 (toR6 a) := rfl
lemma toR6_sub (a b : D) : toR6 (a - b) = subR6 (toR6 a) (toR6 b) := by
  simp [toR6, subR6, addR6, negR6, sub_eq_add_neg]

lemma ht_eq_htR6 (r : D) : ht r = htR6 (toR6 r) := by
  simp only [ht, htR6, toR6, Fin.sum_univ_six]

lemma rt_iff_rtR6 (r : D) : rt r ↔ rtR6 (toR6 r) = true := by
  rw [rt, rtR6, decide_eq_true_eq]
  simp only [normR6, toR6, pair, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

lemma rt_neg {r : D} (h : rt r) : rt (-r) := by
  rw [rt_iff_rtR6] at h ⊢
  simp only [rtR6, decide_eq_true_eq] at h ⊢
  simp only [normR6, toR6, Pi.neg_apply] at h ⊢
  linarith

def XR6 : List R6 := X.map toR6
def WR6 : List R6 := W.map toR6
def XfR6 : List R6 := (X.map flip).map toR6
def innerR6 : List R6 := inner.map toR6
def rootsR6 : List R6 := roots.map toR6

lemma mem_roots_iff_toR6 (r : D) : r ∈ roots ↔ toR6 r ∈ rootsR6 := by
  simp only [rootsR6, List.mem_map]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨s, hs, h⟩ => toR6_inj h ▸ hs⟩

lemma mem_X_iff_toR6 (r : D) : r ∈ X ↔ toR6 r ∈ XR6 := by
  simp only [XR6, List.mem_map]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨s, hs, h⟩ => toR6_inj h ▸ hs⟩

lemma mem_W_iff_toR6 (r : D) : r ∈ W ↔ toR6 r ∈ WR6 := by
  simp only [WR6, List.mem_map]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨s, hs, h⟩ => toR6_inj h ▸ hs⟩

lemma mem_Xf_iff_toR6 (r : D) : r ∈ X.map flip ↔ toR6 r ∈ XfR6 := by
  simp only [XfR6, List.mem_map]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨s, hs, h⟩ => toR6_inj h ▸ hs⟩

lemma mem_inner_iff_toR6 (r : D) : r ∈ inner ↔ toR6 r ∈ innerR6 := by
  simp only [innerR6, List.mem_map]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨s, hs, h⟩ => toR6_inj h ▸ hs⟩

-- ============================================================
-- PowerSeries k helpers in CharP k 2
-- ============================================================
lemma charP_powerSeries_two {k : Type*} [Field k] [CharP k 2] : CharP (PowerSeries k) 2 := by
  constructor
  intro n
  constructor
  · intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp only [map_natCast, map_zero] at h0
    exact (CharP.cast_eq_zero_iff k 2 n).mp h0
  · intro h
    rw [← map_natCast (PowerSeries.C (R := k)), (CharP.cast_eq_zero_iff k 2 n).mpr h, map_zero]

lemma add_self_char2 {R : Type*} [CommRing R] [CharP R 2] (a : R) : a + a = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc a + a = 2 * a := (two_mul a).symm
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

lemma intCast_mod_two {R : Type*} [CommRing R] [CharP R 2] (z : ℤ) :
    (z : R) = if z % 2 = 0 then 0 else 1 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hdiv : z = 2 * (z / 2) + z % 2 := by omega
  conv_lhs => rw [hdiv]
  push_cast
  rw [h2, zero_mul, zero_add]
  have hm : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hm with h | h <;> simp [h]

lemma X_pow_dvd_mono {k : Type*} [Field k] {a b : ℕ} {f : PowerSeries k}
    (hab : a ≤ b) (h : (PowerSeries.X : PowerSeries k) ^ b ∣ f) :
    (PowerSeries.X : PowerSeries k) ^ a ∣ f :=
  dvd_trans (pow_dvd_pow PowerSeries.X hab) h

lemma X_pow_dvd_mul_pow {k : Type*} [Field k] {a b : ℕ} {f g : PowerSeries k}
    (hf : (PowerSeries.X : PowerSeries k) ^ a ∣ f)
    (hg : (PowerSeries.X : PowerSeries k) ^ b ∣ g) :
    (PowerSeries.X : PowerSeries k) ^ (a + b) ∣ f * g := by
  rw [pow_add]; exact mul_dvd_mul hf hg

lemma X_dvd_iff_coeff_zero {k : Type*} [Field k] (f : PowerSeries k) :
    (PowerSeries.X : PowerSeries k) ∣ f ↔ PowerSeries.coeff 0 f = 0 := by
  rw [← pow_one (PowerSeries.X : PowerSeries k), PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h; exact h 0 (by omega)
  · intro h m hm; have : m = 0 := by omega
    subst this; exact h

lemma X_sq_dvd_iff {k : Type*} [Field k] (f : PowerSeries k) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ f ↔
      PowerSeries.coeff 0 f = 0 ∧ PowerSeries.coeff 1 f = 0 := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ m hm
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> assumption

lemma coeff_mul_of_coeff_zero {k : Type*} [Field k] (f g : PowerSeries k)
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i f * PowerSeries.coeff j g) 2]
  simp [Finset.sum_range_succ, hf, hg]

lemma X_pow_dvd_cancel_ord1 {k : Type*} [Field k] {u f : PowerSeries k} {m : ℕ}
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u ≠ 0)
    (hd : (PowerSeries.X : PowerSeries k) ^ (m + 1) ∣ u * f) :
    (PowerSeries.X : PowerSeries k) ^ m ∣ f := by
  obtain ⟨u', hu'⟩ := (X_dvd_iff_coeff_zero u).mpr hu0
  have hu'0 : PowerSeries.constantCoeff u' ≠ 0 := by
    have h1 : PowerSeries.coeff 1 u = PowerSeries.constantCoeff u' := by
      rw [hu', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    rwa [← h1]
  have hunit : IsUnit u' := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu'0)
  rw [hu', mul_assoc, pow_succ'] at hd
  have hd2 : (PowerSeries.X : PowerSeries k) ^ m ∣ u' * f := by
    rcases hd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hXne : (PowerSeries.X : PowerSeries k) ≠ 0 := PowerSeries.X_ne_zero
    exact mul_left_cancel₀ hXne (by linear_combination hq)
  exact hunit.dvd_mul_left.mp hd2

lemma X_pow_5_not_dvd_cu3 {k : Type*} [Field k] {c u : PowerSeries k}
    (hc0 : PowerSeries.coeff 0 c = 0) (hc1 : PowerSeries.coeff 1 c ≠ 0)
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u ≠ 0) :
    ¬ ((PowerSeries.X : PowerSeries k) ^ 5 ∣ c * u ^ 3) := by
  intro hd
  have h1 : (PowerSeries.X : PowerSeries k) ^ 4 ∣ u ^ 3 :=
    X_pow_dvd_cancel_ord1 hc0 hc1 hd
  have h2 : (PowerSeries.X : PowerSeries k) ^ 3 ∣ u ^ 2 :=
    X_pow_dvd_cancel_ord1 hu0 hu1 (show (PowerSeries.X : PowerSeries k) ^ 4 ∣ u * u ^ 2 by
      rw [← pow_succ']; exact h1)
  have h3 : (PowerSeries.X : PowerSeries k) ^ 2 ∣ u :=
    X_pow_dvd_cancel_ord1 hu0 hu1 (show (PowerSeries.X : PowerSeries k) ^ 3 ∣ u * u by
      rw [← sq]; exact h2)
  exact hu1 ((X_sq_dvd_iff u).mp h3).2

lemma X_sq_dvd_of_X_cube_dvd_sq {k : Type*} [Field k] {y : PowerSeries k}
    (hy : (PowerSeries.X : PowerSeries k) ∣ y)
    (hd : (PowerSeries.X : PowerSeries k) ^ 3 ∣ y ^ 2) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ y := by
  have hy0 : PowerSeries.coeff 0 y = 0 := (X_dvd_iff_coeff_zero y).mp hy
  have hc2 : PowerSeries.coeff 2 (y ^ 2) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hd 2 (by omega)
  rw [sq, coeff_mul_of_coeff_zero y y hy0 hy0] at hc2
  exact (X_sq_dvd_iff y).mpr ⟨hy0, mul_self_eq_zero.mp hc2⟩

lemma X_sq_dvd_of_X_pow4_dvd_uy2 {k : Type*} [Field k] {u y : PowerSeries k}
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u ≠ 0)
    (hy : (PowerSeries.X : PowerSeries k) ∣ y)
    (hd : (PowerSeries.X : PowerSeries k) ^ 4 ∣ u * y ^ 2) :
    (PowerSeries.X : PowerSeries k) ^ 2 ∣ y :=
  X_sq_dvd_of_X_cube_dvd_sq hy (X_pow_dvd_cancel_ord1 hu0 hu1 hd)

-- ============================================================
-- Verified GF(2) multivariate polynomial sparse evaluator for `act`
-- ============================================================
abbrev Mon := List ℕ
abbrev Poly2 := List Mon

def insertNat (v : ℕ) : Mon → Mon
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertNat v xs

def toggleMon (m : Mon) : Poly2 → Poly2
  | [] => [m]
  | x :: xs => if m == x then xs else x :: toggleMon m xs

def addPoly (p q : Poly2) : Poly2 :=
  p.foldl (fun acc m => toggleMon m acc) q

def mulVar (v : ℕ) (p : Poly2) : Poly2 :=
  p.foldl (fun acc m => toggleMon (insertNat v m) acc) []

def evalMon {R : Type*} [CommRing R] (env : ℕ → R) : Mon → R
  | [] => 1
  | v :: vs => env v * evalMon env vs

def evalPoly {R : Type*} [CommRing R] (env : ℕ → R) : Poly2 → R
  | [] => 0
  | m :: ms => evalMon env m + evalPoly env ms

lemma evalMon_insertNat {R : Type*} [CommRing R] (env : ℕ → R) (v : ℕ) (m : Mon) :
    evalMon env (insertNat v m) = env v * evalMon env m := by
  induction m with
  | nil => simp [insertNat, evalMon]
  | cons x xs ih =>
    simp only [insertNat]
    split_ifs
    · rfl
    · simp only [evalMon, ih]; ring

lemma evalPoly_toggleMon {R : Type*} [CommRing R] [CharP R 2] (env : ℕ → R) (m : Mon) (p : Poly2) :
    evalPoly env (toggleMon m p) = evalMon env m + evalPoly env p := by
  induction p with
  | nil => simp [toggleMon, evalPoly]
  | cons x xs ih =>
    simp only [toggleMon, beq_iff_eq]
    by_cases h : m = x
    · subst h
      simp only [↓reduceIte, evalPoly]
      rw [← add_assoc, add_self_char2, zero_add]
    · simp only [h, ↓reduceIte, evalPoly, ih]
      ring

lemma evalPoly_addPoly {R : Type*} [CommRing R] [CharP R 2] (env : ℕ → R) (p q : Poly2) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  dsimp only [addPoly]
  induction p generalizing q with
  | nil => simp [evalPoly]
  | cons m ms ih =>
    simp only [List.foldl_cons, evalPoly, ih, evalPoly_toggleMon]
    ring

lemma evalPoly_mulVar {R : Type*} [CommRing R] [CharP R 2] (env : ℕ → R) (v : ℕ) (p : Poly2) :
    evalPoly env (mulVar v p) = env v * evalPoly env p := by
  have hgen : ∀ (acc : Poly2),
      evalPoly env (p.foldl (fun a m => toggleMon (insertNat v m) a) acc) =
        env v * evalPoly env p + evalPoly env acc := by
    induction p with
    | nil => intro acc; simp [evalPoly]
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons, ih, evalPoly_toggleMon, evalMon_insertNat, evalPoly]
      ring
  simpa [mulVar, evalPoly] using hgen []

def lookupPoly : List (R6 × Poly2) → R6 → Poly2
  | [], _ => []
  | (r, v) :: rest, b => if b == r then v else lookupPoly rest b

def dedupR6 : List R6 → List R6
  | [] => []
  | r :: rs => let t := dedupR6 rs; if t.contains r then t else r :: t

lemma lookupPoly_of_not_mem (m : List (R6 × Poly2)) (b : R6) (h : b ∉ m.map Prod.fst) :
    lookupPoly m b = [] := by
  induction m with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupPoly, beq_iff_eq, h.1, ↓reduceIte]
    exact ih h.2

lemma mem_dedupR6_iff (l : List R6) (r : R6) : r ∈ dedupR6 l ↔ r ∈ l := by
  induction l generalizing r with
  | nil => simp [dedupR6]
  | cons x xs ih =>
    simp only [dedupR6]
    by_cases hc : (dedupR6 xs).contains x = true
    · simp only [hc, ↓reduceIte, ih, List.mem_cons]
      have hx : x ∈ xs := (ih x).mp (by simpa [List.contains_eq_mem] using hc)
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact hx; exact h
    · have hcf : (dedupR6 xs).contains x = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

lemma dedupR6_nodup (l : List R6) : (dedupR6 l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedupR6]
    by_cases hc : (dedupR6 xs).contains x = true
    · simp only [hc, ↓reduceIte]; exact ih
    · have hcf : (dedupR6 xs).contains x = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hnm : x ∉ dedupR6 xs := by simpa [List.contains_eq_mem] using hc
      exact List.nodup_cons.mpr ⟨hnm, ih⟩

lemma lookupPoly_filterMap (l : List R6) (hl : l.Nodup) (f : R6 → Poly2) (b : R6) :
    lookupPoly (l.filterMap fun r => if (f r).isEmpty then none else some (r, f r)) b =
      if b ∈ l ∧ (f b).isEmpty = false then f b else [] := by
  induction l with
  | nil => simp [lookupPoly]
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filterMap_cons]
    by_cases hz : (f x).isEmpty = true
    · simp only [hz, ↓reduceIte, ih hl.2]
      by_cases hbx : b = x
      · subst hbx; simp [hl.1, hz]
      · simp [hbx]
    · have hzf : (f x).isEmpty = false := Bool.eq_false_iff.mpr hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte, lookupPoly, beq_iff_eq]
      by_cases hbx : b = x
      · subst hbx; simp [hzf]
      · simp only [hbx, ↓reduceIte, List.mem_cons, false_or]
        exact ih hl.2

abbrev State2 := List (R6 × Poly2) × (Fin 6 → Poly2)

def pairR6 (a : R6) : Fin 6 → ℤ := pair (ofR6 a)

def actSparse (st : State2) (p : R6 × ℕ) : State2 :=
  let a := p.1
  let v := p.2
  let fneg := lookupPoly st.1 (negR6 a)
  let hsum : Poly2 :=
    (List.finRange 6).foldl (fun acc i =>
      if pairR6 a i % 2 = 0 then acc else addPoly acc (st.2 i)) []
  let cands := dedupR6 (st.1.map Prod.fst ++ [a] ++
    (st.1.map fun q => addR6 q.1 a).filter rtR6)
  let new1 := cands.filterMap fun b =>
    let cur := lookupPoly st.1 b
    let ba := subR6 b a
    let t1 := if rtR6 ba then mulVar v (lookupPoly st.1 ba) else []
    let t2 := if b == a then addPoly (mulVar v hsum) (mulVar v (mulVar v fneg)) else []
    let val := addPoly (addPoly cur t1) t2
    if val.isEmpty then none else some (b, val)
  let new2 : Fin 6 → Poly2 := fun i =>
    if (ofR6 a i) % 2 = 0 then st.2 i else addPoly (st.2 i) (mulVar v fneg)
  (new1, new2)

def initSparse : State2 :=
  ([((-1, 0, 0, 0, 0, 0), [[]]),
    ((0, -1, 0, 0, 0, 0), [[]]),
    ((0, 0, -1, 0, 0, 0), [[]]),
    ((0, 0, 0, -1, 0, 0), [[]]),
    ((0, 0, 0, 0, -1, 0), [[]]),
    ((0, 0, 0, 0, 0, -1), [[]]),
    ((2, 1, 1, 0, 1, 0), [[0]])],
   fun _ => [])

def StateAgrees {k : Type*} [Field k] (env : ℕ → PowerSeries k)
    (f : rows k) (st : State2) : Prop :=
  (∀ s : D, rt s → f.1 s = evalPoly env (lookupPoly st.1 (toR6 s))) ∧
  (∀ i : Fin 6, f.2 i = evalPoly env (st.2 i))

lemma stateAgrees_init {k : Type*} [Field k] (c : PowerSeries k) (env : ℕ → PowerSeries k)
    (hc : env 0 = c) : StateAgrees env (init c) initSparse := by
  constructor
  · intro s _
    simp only [init, initSparse]
    by_cases hneg : ∃ i : Fin 6, s = -e i
    · rcases hneg with ⟨i, rfl⟩
      simp only [show ∃ i' : Fin 6, -e i = -e i' from ⟨i, rfl⟩, ↓reduceIte]
      have hl : lookupPoly initSparse.1 (toR6 (-e i)) = [[]] := by fin_cases i <;> decide
      change (1 : PowerSeries k) = evalPoly env (lookupPoly initSparse.1 (toR6 (-e i)))
      rw [hl]; simp [evalPoly, evalMon]
    · by_cases h21 : s = root 211010
      · subst h21
        simp only [hneg, ↓reduceIte]
        have hl : lookupPoly initSparse.1 (toR6 (root 211010)) = [[0]] := by decide
        change c = evalPoly env (lookupPoly initSparse.1 (toR6 (root 211010)))
        rw [hl]; simp [evalPoly, evalMon, hc]
      · simp only [hneg, h21, ↓reduceIte]
        have hnm : toR6 s ∉ initSparse.1.map Prod.fst := by
          intro hm
          simp only [initSparse, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h | h | h | h | h
          · exact hneg ⟨0, toR6_inj (by rw [h]; decide)⟩
          · exact hneg ⟨1, toR6_inj (by rw [h]; decide)⟩
          · exact hneg ⟨2, toR6_inj (by rw [h]; decide)⟩
          · exact hneg ⟨3, toR6_inj (by rw [h]; decide)⟩
          · exact hneg ⟨4, toR6_inj (by rw [h]; decide)⟩
          · exact hneg ⟨5, toR6_inj (by rw [h]; decide)⟩
          · exact h21 (toR6_inj (by rw [h]; decide))
        change (0 : PowerSeries k) = evalPoly env (lookupPoly initSparse.1 (toR6 s))
        rw [lookupPoly_of_not_mem _ _ hnm]; rfl
  · intro i; rfl

lemma eval_actSparse {k : Type*} [Field k] [CharP k 2]
    (env : ℕ → PowerSeries k) (x : D → PowerSeries k)
    (f : rows k) (st : State2) (p : R6 × ℕ)
    (hag : StateAgrees env f st) (hrt : rtR6 p.1 = true)
    (hx : x (ofR6 p.1) = env p.2) :
    StateAgrees env (act x f (ofR6 p.1)) (actSparse st p) := by
  have : CharP (PowerSeries k) 2 := charP_powerSeries_two
  have hrta : rt (ofR6 p.1) := (rt_iff_rtR6 _).mpr (by rwa [toR6_ofR6])
  have hrtneg : rt (-ofR6 p.1) := rt_neg hrta
  have hfneg : f.1 (-ofR6 p.1) = evalPoly env (lookupPoly st.1 (negR6 p.1)) := by
    rw [hag.1 _ hrtneg, toR6_neg, toR6_ofR6]
  have hsum_eq : (∑ i : Fin 6, (pair (ofR6 p.1) i : PowerSeries k) * f.2 i) =
      evalPoly env ((List.finRange 6).foldl (fun acc i =>
        if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []) := by
    have hfold : ∀ (l : List (Fin 6)) (acc : Poly2),
        evalPoly env (l.foldl (fun a i =>
          if pairR6 p.1 i % 2 = 0 then a else addPoly a (st.2 i)) acc) =
          evalPoly env acc + (l.map fun i => (pair (ofR6 p.1) i : PowerSeries k) * f.2 i).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons i is ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [intCast_mod_two (pair (ofR6 p.1) i), hag.2 i]
        by_cases hm : pairR6 p.1 i % 2 = 0
        · have hm' : pair (ofR6 p.1) i % 2 = 0 := hm
          simp only [hm, hm', ↓reduceIte, zero_mul, zero_add]
        · have hm' : pair (ofR6 p.1) i % 2 ≠ 0 := hm
          simp only [hm, hm', ↓reduceIte, one_mul, evalPoly_addPoly]; ring
    have hfr := hfold (List.finRange 6) []
    simp only [evalPoly, zero_add] at hfr
    rw [hfr]
    have h6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
    rw [h6]
    simp only [Fin.sum_univ_six, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    ring
  constructor
  · intro s hs
    classical
    simp only [act, hx]
    have hcur : f.1 s = evalPoly env (lookupPoly st.1 (toR6 s)) := hag.1 s hs
    have hba_iff : rt (s - ofR6 p.1) ↔ rtR6 (subR6 (toR6 s) p.1) = true := by
      rw [rt_iff_rtR6, toR6_sub, toR6_ofR6]
    have ht1 : (if rt (s - ofR6 p.1) then env p.2 * f.1 (s - ofR6 p.1) else 0) =
        evalPoly env (if rtR6 (subR6 (toR6 s) p.1) then
          mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []) := by
      by_cases hba : rt (s - ofR6 p.1)
      · have hbaR := hba_iff.mp hba
        simp only [hba, hbaR, ↓reduceIte, evalPoly_mulVar]
        rw [hag.1 _ hba, toR6_sub, toR6_ofR6]
      · have hbaR : rtR6 (subR6 (toR6 s) p.1) = false :=
          Bool.eq_false_iff.mpr (mt hba_iff.mpr hba)
        simp [hba, hbaR, evalPoly]
    have heq_iff : s = ofR6 p.1 ↔ toR6 s = p.1 :=
      ⟨fun h => by rw [h, toR6_ofR6], fun h => toR6_inj (by rwa [toR6_ofR6])⟩
    have ht2 : (if s = ofR6 p.1 then
          env p.2 * (∑ i : Fin 6, (pair (ofR6 p.1) i : PowerSeries k) * f.2 i) +
            env p.2 ^ 2 * f.1 (-ofR6 p.1) else 0) =
        evalPoly env (if toR6 s == p.1 then
          addPoly (mulVar p.2 ((List.finRange 6).foldl (fun acc i =>
            if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []))
            (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []) := by
      by_cases hse : s = ofR6 p.1
      · have hseR := heq_iff.mp hse
        rw [hseR]
        simp only [hse, beq_self_eq_true, ↓reduceIte, evalPoly_addPoly, evalPoly_mulVar,
          hsum_eq, hfneg]
        ring
      · have hseR : ¬ toR6 s = p.1 := mt heq_iff.mpr hse
        simp [hse, hseR, evalPoly]
    rw [hcur, ht1, ht2]
    dsimp only [actSparse]
    set hsum := (List.finRange 6).foldl (fun acc i =>
      if pairR6 p.1 i % 2 = 0 then acc else addPoly acc (st.2 i)) []
    set cands := dedupR6 (st.1.map Prod.fst ++ [p.1] ++
      (st.1.map fun q => addR6 q.1 p.1).filter rtR6)
    set val := addPoly (addPoly (lookupPoly st.1 (toR6 s))
      (if rtR6 (subR6 (toR6 s) p.1) then mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []))
      (if toR6 s == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else [])
    have hval_eval : evalPoly env val =
        evalPoly env (lookupPoly st.1 (toR6 s)) +
        evalPoly env (if rtR6 (subR6 (toR6 s) p.1) then mulVar p.2 (lookupPoly st.1 (subR6 (toR6 s) p.1)) else []) +
        evalPoly env (if toR6 s == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []) := by
      simp only [val, evalPoly_addPoly]
    have hlup : lookupPoly (cands.filterMap fun b =>
        let cur := lookupPoly st.1 b
        let ba := subR6 b p.1
        let t1 := if rtR6 ba then mulVar p.2 (lookupPoly st.1 ba) else []
        let t2 := if b == p.1 then addPoly (mulVar p.2 hsum) (mulVar p.2 (mulVar p.2 (lookupPoly st.1 (negR6 p.1)))) else []
        let v := addPoly (addPoly cur t1) t2
        if v.isEmpty then none else some (b, v)) (toR6 s) =
        if toR6 s ∈ cands ∧ val.isEmpty = false then val else [] :=
      lookupPoly_filterMap cands (dedupR6_nodup _) _ (toR6 s)
    rw [← hval_eval, hlup]
    by_cases hval_emp : val.isEmpty = true
    · have hv0 : val = [] := List.isEmpty_iff.mp hval_emp
      rw [hv0]; simp [evalPoly]
    · have hval_ne : val.isEmpty = false := Bool.eq_false_iff.mpr hval_emp
      have hmem : toR6 s ∈ cands := by
        rw [mem_dedupR6_iff, List.mem_append, List.mem_append]
        by_cases hm1 : toR6 s ∈ st.1.map Prod.fst
        · exact Or.inl (Or.inl hm1)
        · by_cases hsp : toR6 s = p.1
          · exact Or.inl (Or.inr (by simp [hsp]))
          · right
            have hcur0 : lookupPoly st.1 (toR6 s) = [] := lookupPoly_of_not_mem _ _ hm1
            have hbaR : rtR6 (subR6 (toR6 s) p.1) = true := by
              by_contra hnot
              have hbf : rtR6 (subR6 (toR6 s) p.1) = false := Bool.eq_false_iff.mpr hnot
              apply hval_emp
              simp [val, hcur0, hbf, hsp, addPoly]
            have hba_mem : subR6 (toR6 s) p.1 ∈ st.1.map Prod.fst := by
              by_contra hnm
              have h0 := lookupPoly_of_not_mem _ _ hnm
              apply hval_emp
              simp [val, hcur0, hbaR, h0, hsp, mulVar, addPoly]
            rw [List.mem_filter]
            refine ⟨?_, (rt_iff_rtR6 s).mp hs⟩
            rw [List.mem_map] at hba_mem ⊢
            rcases hba_mem with ⟨q, hqm, hq1⟩
            refine ⟨q, hqm, ?_⟩
            rw [hq1]
            rcases toR6 s with ⟨s0, s1, s2, s3, s4, s5⟩
            rcases p.1 with ⟨a0, a1, a2, a3, a4, a5⟩
            simp only [subR6, addR6, negR6]
            ext <;> ring
      simp only [hmem, hval_ne, and_self, ↓reduceIte]
  · intro i
    simp only [act, hx, actSparse, hag.2 i, hfneg]
    rw [intCast_mod_two (ofR6 p.1 i)]
    split_ifs with hm
    · simp
    · rw [evalPoly_addPoly, evalPoly_mulVar]; ring

lemma eval_foldl_actSparse {k : Type*} [Field k] [CharP k 2]
    (env : ℕ → PowerSeries k) (x : D → PowerSeries k)
    (l : List (R6 × ℕ)) (f : rows k) (st : State2)
    (hag : StateAgrees env f st)
    (hrt : ∀ p ∈ l, rtR6 p.1 = true)
    (hx : ∀ p ∈ l, x (ofR6 p.1) = env p.2) :
    StateAgrees env ((l.map fun p => ofR6 p.1).foldl (act x) f) (l.foldl actSparse st) := by
  induction l generalizing f st with
  | nil => exact hag
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (eval_actSparse env x f st p hag (hrt p (by simp)) (hx p (by simp)))
      (fun q hq => hrt q (by simp [hq])) (fun q hq => hx q (by simp [hq]))

-- ============================================================
-- Cartan inversion & pure integer arithmetic dominance theorem!
-- ============================================================
lemma cartan_inv_formulas (n : ℕ) (m : D) :
    let p := pos n m
    3 * m 0 = 6 * (n : ℤ) - (18 * p 0 + 9 * p 1 + 12 * p 2 + 6 * p 3 + 12 * p 4 + 6 * p 5) ∧
    3 * m 1 = 3 * (n : ℤ) - (9 * p 0 + 6 * p 1 + 6 * p 2 + 3 * p 3 + 6 * p 4 + 3 * p 5) ∧
    3 * m 2 = 5 * (n : ℤ) - (12 * p 0 + 6 * p 1 + 10 * p 2 + 5 * p 3 + 8 * p 4 + 4 * p 5) ∧
    3 * m 3 = 4 * (n : ℤ) - (6 * p 0 + 3 * p 1 + 5 * p 2 + 4 * p 3 + 4 * p 4 + 2 * p 5) ∧
    3 * m 4 = 4 * (n : ℤ) - (12 * p 0 + 6 * p 1 + 8 * p 2 + 4 * p 3 + 10 * p 4 + 5 * p 5) ∧
    3 * m 5 = 2 * (n : ℤ) - (6 * p 0 + 3 * p 1 + 4 * p 2 + 2 * p 3 + 5 * p 4 + 4 * p 5) := by
  simp only [pos, pair, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by norm_num; ring, by norm_num; ring, by norm_num; ring,
    by norm_num; ring, by norm_num; ring, by norm_num; ring⟩

private lemma p0124_cases {p0 p1 p2 p4 : ℤ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp4 : 0 ≤ p4)
    (hsum : p0 + p1 + p2 + p4 ≤ 1) :
    (p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p4 = 0) ∨
    (p0 = 1 ∧ p1 = 0 ∧ p2 = 0 ∧ p4 = 0) ∨
    (p0 = 0 ∧ p1 = 1 ∧ p2 = 0 ∧ p4 = 0) ∨
    (p0 = 0 ∧ p1 = 0 ∧ p2 = 1 ∧ p4 = 0) ∨
    (p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p4 = 1) := by omega

private lemma cartan_arith_core (n : ℕ) (hn : 5 ≤ n) (h : ℤ)
    (hh_def : 2 * h ≤ (n : ℤ) - 2 ∧ (n : ℤ) - 3 ≤ 2 * h)
    (hh_even : Even n → 2 * h = (n : ℤ) - 2)
    (hh_odd : Odd n → 2 * h = (n : ℤ) - 3)
    (m0 m1 m2 m3 m4 m5 p0 p1 p2 p3 p4 p5 : ℤ)
    (_hm0 : 0 ≤ m0) (_hm1 : 0 ≤ m1) (_hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3) (_hm4 : 0 ≤ m4) (hm5 : 0 ≤ m5)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5)
    (he0 : 3 * m0 = 6 * (n : ℤ) - (18 * p0 + 9 * p1 + 12 * p2 + 6 * p3 + 12 * p4 + 6 * p5))
    (he1 : 3 * m1 = 3 * (n : ℤ) - (9 * p0 + 6 * p1 + 6 * p2 + 3 * p3 + 6 * p4 + 3 * p5))
    (he2 : 3 * m2 = 5 * (n : ℤ) - (12 * p0 + 6 * p1 + 10 * p2 + 5 * p3 + 8 * p4 + 4 * p5))
    (he3 : 3 * m3 = 4 * (n : ℤ) - (6 * p0 + 3 * p1 + 5 * p2 + 4 * p3 + 4 * p4 + 2 * p5))
    (he4 : 3 * m4 = 4 * (n : ℤ) - (12 * p0 + 6 * p1 + 8 * p2 + 4 * p3 + 10 * p4 + 5 * p5))
    (he5 : 3 * m5 = 2 * (n : ℤ) - (6 * p0 + 3 * p1 + 4 * p2 + 2 * p3 + 5 * p4 + 4 * p5))
    (hLp3 : ((n - m3.toNat : ℕ) : ℤ) ≤ p3)
    (hobs1 : p0 + p1 + p2 + p4 ≤ 1)
    (hobs1b : p0 = 1 → p3 = 0 ∨ p5 = 0)
    (hobs2a : 2 ≤ n - m3.toNat → p3 ≤ 4)
    (hobs2b : 2 ≤ n - m3.toNat → p3 = 4 → p0 + p1 + p2 + p4 + p5 = 0)
    (hobs2c : 2 ≤ n - m3.toNat → p3 = 3 → p2 = 1 → p5 = 0)
    (hobs3 : 2 ≤ n - m3.toNat → p3 = 3 → (p1 = 1 ∨ p4 = 1) → p5 ≤ 1) :
    (n : ℤ) - 3 ≤ m3 ∧
    (10 ≤ n → Even n → (n : ℤ) - 2 ≤ m3) ∧
    ((2 * h ≤ m0 ∧ h ≤ m1 ∧ 2 * h ≤ m2 ∧ 2 * h ≤ m3 ∧ h ≤ m4 ∧ 0 ≤ m5) ∨
      (m3 = (n : ℤ) - 3 ∧
        ((n = 6 ∧ p0 = 0 ∧ p1 = 1 ∧ p2 = 0 ∧ p3 = 3 ∧ p4 = 0 ∧ p5 = 0) ∨
         (n = 8 ∧ ((p0 = 0 ∧ p1 = 1 ∧ p2 = 0 ∧ p3 = 3 ∧ p4 = 0 ∧ p5 = 1) ∨
                   (p0 = 0 ∧ p1 = 0 ∧ p2 = 1 ∧ p3 = 3 ∧ p4 = 0 ∧ p5 = 0)))))) ∧
    (11 ≤ n → Odd n → m3 = (n : ℤ) - 3 →
      m0 = 2 * h ∧ m1 = h ∧ m2 = 2 * h ∧ m3 = 2 * h ∧ m4 = h ∧ m5 = 0) := by
  by_cases hL : n - m3.toNat ≤ 1
  · have hm3_ge : (n : ℤ) - 1 ≤ m3 := by
      clear he0 he1 he2 he3 he4 he5 hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hh_def hh_even hh_odd
      omega
    have hc1 : (n : ℤ) - 3 ≤ m3 := by omega
    have hc2 : 10 ≤ n → Even n → (n : ℤ) - 2 ≤ m3 := fun _ _ => by omega
    have hc4 : 11 ≤ n → Odd n → m3 = (n : ℤ) - 3 →
        m0 = 2 * h ∧ m1 = h ∧ m2 = 2 * h ∧ m3 = 2 * h ∧ m4 = h ∧ m5 = 0 := fun _ _ _ => by omega
    refine ⟨hc1, hc2, Or.inl ?_, hc4⟩
    clear hLp3 hobs2a hobs2b hobs2c hobs3 hh_even hh_odd hL hc1 hc2 hc4
    rcases p0124_cases hp0 hp1 hp2 hp4 hobs1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · clear hobs1 hobs1b; omega
    · rcases hobs1b rfl with rfl | rfl <;> (clear hobs1 hobs1b; omega)
    · clear hobs1 hobs1b; omega
    · clear hobs1 hobs1b; omega
    · clear hobs1 hobs1b; omega
  · have hL2 : 2 ≤ n - m3.toNat := by omega
    have hp3_le4 : p3 ≤ 4 := hobs2a hL2
    have hL_eq : (n : ℤ) - m3 ≤ p3 := by
      clear he0 he1 he2 he3 he4 he5 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hh_def hh_even hh_odd
      omega
    have hm3_le : m3 ≤ (n : ℤ) - 2 := by
      clear he0 he1 he2 he3 he4 he5 hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hh_def hh_even hh_odd
      omega
    have hp3_cases : p3 = 2 ∨ p3 = 3 ∨ p3 = 4 := by
      clear he0 he1 he2 he3 he4 he5 hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hh_def hh_even hh_odd hL hL2
      omega
    rcases hp3_cases with rfl | rfl | rfl
    · have hc1 : (n : ℤ) - 3 ≤ m3 := by omega
      have hc2 : 10 ≤ n → Even n → (n : ℤ) - 2 ≤ m3 := fun _ _ => by omega
      have hc4 : 11 ≤ n → Odd n → m3 = (n : ℤ) - 3 →
          m0 = 2 * h ∧ m1 = h ∧ m2 = 2 * h ∧ m3 = 2 * h ∧ m4 = h ∧ m5 = 0 := fun _ _ _ => by omega
      refine ⟨hc1, hc2, Or.inl ?_, hc4⟩
      clear hLp3 hobs2a hobs2b hobs2c hobs3 hh_even hh_odd hL hL2 hc1 hc2 hc4
      rcases p0124_cases hp0 hp1 hp2 hp4 hobs1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · clear hobs1 hobs1b; omega
      · rcases hobs1b rfl with h0 | rfl
        · omega
        · clear hobs1 hobs1b; omega
      · clear hobs1 hobs1b; omega
      · clear hobs1 hobs1b; omega
      · clear hobs1 hobs1b; omega
    · rcases p0124_cases hp0 hp1 hp2 hp4 hobs1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
        have hm3_ge : 2 * h ≤ m3 := by clear he0 he1 he2 he4 he5; omega
        refine ⟨by omega, ?_, Or.inl ⟨by omega, by omega, by omega, hm3_ge, by omega, by omega⟩, ?_⟩
        · intro _ hev; have := hh_even hev; omega
        · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · rcases hobs1b rfl with h0 | rfl
        · omega
        · clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
          have hm3_ge : 2 * h ≤ m3 := by clear he0 he1 he2 he4 he5; omega
          refine ⟨by omega, ?_, Or.inl ⟨by omega, by omega, by omega, hm3_ge, by omega, by omega⟩, ?_⟩
          · intro _ hev; have := hh_even hev; omega
          · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hp5_le : p5 ≤ 1 := hobs3 hL2 rfl (Or.inl rfl)
        clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro _ hev; have := hh_even hev; omega
        · by_cases hm3_eq : m3 = (n : ℤ) - 3
          · by_cases hp5_0 : p5 = 0
            · right; refine ⟨hm3_eq, Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl, hp5_0⟩⟩
            · have hp5_1 : p5 = 1 := by omega
              right; refine ⟨hm3_eq, Or.inr ⟨by omega, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hp5_1⟩⟩⟩
          · left; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hp5_0 : p5 = 0 := hobs2c hL2 rfl rfl
        clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro _ hev; have := hh_even hev; omega
        · by_cases hm3_eq : m3 = (n : ℤ) - 3
          · right; refine ⟨hm3_eq, Or.inr ⟨by omega, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, hp5_0⟩⟩⟩
          · left; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hp5_le : p5 ≤ 1 := hobs3 hL2 rfl (Or.inr rfl)
        clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
        have hm3_ge : 2 * h ≤ m3 := by clear he0 he1 he2 he4 he5; omega
        refine ⟨by omega, ?_, Or.inl ⟨by omega, by omega, by omega, hm3_ge, by omega, by omega⟩, ?_⟩
        · intro _ hev; have := hh_even hev; omega
        · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · have hall0 := hobs2b hL2 rfl
      clear hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3 hL hL2
      have h0 : p0 = 0 := by omega
      have h1 : p1 = 0 := by omega
      have h2 : p2 = 0 := by omega
      have h4 : p4 = 0 := by omega
      have h5 : p5 = 0 := by omega
      subst h0 h1 h2 h4 h5
      refine ⟨by omega, ?_, Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      · intro _ hev; have := hh_even hev; omega
      · intro _ hodd _; have := hh_odd hodd; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cartan_arithmetic_dominance (n : ℕ) (hn : 5 ≤ n) (m : D)
    (hnonneg : ∀ i, 0 ≤ m i ∧ 0 ≤ pos n m i)
    (hLp3 : (L n m : ℤ) ≤ pos n m 3)
    (hobs1 : pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 ≤ 1)
    (hobs1b : pos n m 0 = 1 → pos n m 3 = 0 ∨ pos n m 5 = 0)
    (hobs2a : 2 ≤ L n m → pos n m 3 ≤ 4)
    (hobs2b : 2 ≤ L n m → pos n m 3 = 4 →
      pos n m 0 + pos n m 1 + pos n m 2 + pos n m 4 + pos n m 5 = 0)
    (hobs2c : 2 ≤ L n m → pos n m 3 = 3 → pos n m 2 = 1 → pos n m 5 = 0)
    (hobs3 : 2 ≤ L n m → pos n m 3 = 3 → (pos n m 1 = 1 ∨ pos n m 4 = 1) → pos n m 5 ≤ 1) :
    (n : ℤ) - 3 ≤ m 3 ∧
    (10 ≤ n → Even n → (n : ℤ) - 2 ≤ m 3) ∧
    ((∀ i, bound n i ≤ m i) ∨
      (m 3 = (n : ℤ) - 3 ∧
        ((n = 6 ∧ pos n m = (3 : ℕ) • e 3 + e 1) ∨
         (n = 8 ∧ (pos n m = (3 : ℕ) • e 3 + e 1 + e 5 ∨
                   pos n m = (3 : ℕ) • e 3 + e 2))))) ∧
    (11 ≤ n → Odd n → m 3 = (n : ℤ) - 3 → m = bound n) := by
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ := cartan_inv_formulas n m
  set h : ℤ := (((n - 2) / 2 : ℕ) : ℤ)
  have hh_def : 2 * h ≤ (n : ℤ) - 2 ∧ (n : ℤ) - 3 ≤ 2 * h := by dsimp only [h]; omega
  have hh_even : Even n → 2 * h = (n : ℤ) - 2 := by rintro ⟨t, ht⟩; dsimp only [h]; omega
  have hh_odd : Odd n → 2 * h = (n : ℤ) - 3 := by rintro ⟨t, ht⟩; dsimp only [h]; omega
  have hcore := cartan_arith_core n hn h hh_def hh_even hh_odd
    (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
    (pos n m 0) (pos n m 1) (pos n m 2) (pos n m 3) (pos n m 4) (pos n m 5)
    (hnonneg 0).1 (hnonneg 1).1 (hnonneg 2).1 (hnonneg 3).1 (hnonneg 4).1 (hnonneg 5).1
    (hnonneg 0).2 (hnonneg 1).2 (hnonneg 2).2 (hnonneg 3).2 (hnonneg 4).2 (hnonneg 5).2
    he0 he1 he2 he3 he4 he5 hLp3 hobs1 hobs1b hobs2a hobs2b hobs2c hobs3
  obtain ⟨c1, c2, c3, c4⟩ := hcore
  have hbr : ∀ i : Fin 6, bound n i = ![2 * h, h, 2 * h, 2 * h, h, 0] i := by
    intro i; fin_cases i <;> dsimp only [bound, root, h] <;> norm_num <;> ring
  refine ⟨c1, c2, ?_, ?_⟩
  · rcases c3 with ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨hm3, hex⟩
    · left; intro i; rw [hbr i]
      fin_cases i
      · exact b0
      · exact b1
      · exact b2
      · exact b3
      · exact b4
      · exact b5
    · right; refine ⟨hm3, ?_⟩
      rcases hex with ⟨hn6, p0, p1, p2, p3, p4, p5⟩ | ⟨hn8, ⟨p0, p1, p2, p3, p4, p5⟩ | ⟨p0, p1, p2, p3, p4, p5⟩⟩
      · left; refine ⟨hn6, ?_⟩
        ext i; fin_cases i <;> simp [p0, p1, p2, p3, p4, p5, e]
      · right; refine ⟨hn8, Or.inl ?_⟩
        ext i; fin_cases i <;> simp [p0, p1, p2, p3, p4, p5, e]
      · right; refine ⟨hn8, Or.inr ?_⟩
        ext i; fin_cases i <;> simp [p0, p1, p2, p3, p4, p5, e]
  · intro hn11 hodd hm3
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := c4 hn11 hodd hm3
    ext i; rw [hbr i]
    fin_cases i
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5

-- ============================================================
-- Part 2: Attainment at `bound n` (4-step xBound + Weyl orbit chain!)
-- ============================================================
def vOrbit : D := ![0, 0, 0, -1, 0, 1]

private lemma orbit_step {p q : D} (hp : orbit p) (i : Fin 6)
    (hq : ∀ j, q j = p j - p i * pair (e i) j) : orbit q :=
  Relation.ReflTransGen.tail hp ⟨i, hq⟩

lemma orbit_e3 : orbit (e 3) := Relation.ReflTransGen.refl

lemma orbit_vOrbit : orbit vOrbit := by
  have h1 : orbit ![0, 0, 1, -1, 0, 0] :=
    orbit_step orbit_e3 3 (fun j => by fin_cases j <;> decide)
  have h2 : orbit ![1, 0, -1, 0, 0, 0] :=
    orbit_step h1 2 (fun j => by fin_cases j <;> decide)
  have h3 : orbit ![-1, 1, 0, 0, 1, 0] :=
    orbit_step h2 0 (fun j => by fin_cases j <;> decide)
  have h4 : orbit ![0, -1, 0, 0, 1, 0] :=
    orbit_step h3 1 (fun j => by fin_cases j <;> decide)
  have h5 : orbit ![1, -1, 0, 0, -1, 1] :=
    orbit_step h4 4 (fun j => by fin_cases j <;> decide)
  have h6 : orbit ![-1, 0, 1, 0, 0, 1] :=
    orbit_step h5 0 (fun j => by fin_cases j <;> decide)
  have h7 : orbit ![0, 0, -1, 1, 0, 1] :=
    orbit_step h6 2 (fun j => by fin_cases j <;> decide)
  exact orbit_step h7 3 (fun j => by fin_cases j <;> decide)

lemma pos_bound (n : ℕ) :
    pos n (bound n) = fun i =>
      if i = 3 then (n : ℤ) - 2 * (((n - 2) / 2 : ℕ) : ℤ)
      else if i = 5 then (((n - 2) / 2 : ℕ) : ℤ)
      else 0 := by
  ext i; fin_cases i <;> simp [pos, bound, pair, root, e] <;> ring

def stepsBound (n : ℕ) : Fin n → D :=
  fun i => if i.val < (n - 2) / 2 then vOrbit else e 3

lemma stepsBound_orbit (n : ℕ) (i : Fin n) : orbit (stepsBound n i) := by
  dsimp only [stepsBound]
  split_ifs
  · exact orbit_vOrbit
  · exact orbit_e3

lemma stepsBound_sum (n : ℕ) (hn : 5 ≤ n) :
    ∑ i : Fin n, stepsBound n i = pos n (bound n) := by
  set h := (n - 2) / 2
  have hh : h ≤ n := by omega
  ext j
  rw [Finset.sum_apply, pos_bound n]
  have hsplit : ∑ i : Fin n, stepsBound n i j =
      ∑ i : Fin n, if i.val < h then vOrbit j else e 3 j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [stepsBound]; split_ifs <;> rfl
  rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hcard1 : (Finset.univ.filter (fun i : Fin n => i.val < h)).card = h := by
    have hbij : Finset.univ.filter (fun i : Fin n => i.val < h) =
        (Finset.range h).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hh⟩) := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
      exact ⟨fun hkh => ⟨k, hkh, rfl⟩, fun ⟨a, ha, heq⟩ => heq ▸ ha⟩
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (Fin.mk.inj hab)
  have hcard2 : (Finset.univ.filter (fun i : Fin n => ¬ i.val < h)).card = n - h := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.val < h)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [hcard1, hcard2]
  simp only [nsmul_eq_mul]
  fin_cases j <;> simp [vOrbit, e] <;> omega

noncomputable def xBound {k : Type*} [Field k] (b : k) (c : PowerSeries k) : D → PowerSeries k :=
  let u : PowerSeries k := PowerSeries.C b * PowerSeries.X
  fun r =>
    if r = root 100 then u
    else if r = root 1100 then u ^ 2
    else if r = root 101100 then u ^ 3
    else if r = root 212110 then c * u
    else 0

lemma act_of_zero {k : Type*} [Field k] (x : D → PowerSeries k) (f : rows k) (r : D)
    (hz : x r = 0) : act x f r = f := by
  ext s
  · simp [act, hz]
  · simp [act, hz]

private lemma foldl_act_xBound {k : Type*} [Field k] (b : k) (c : PowerSeries k) :
    roots.foldl (act (xBound b c)) (init c) =
      [root 100, root 1100, root 101100, root 212110].foldl (act (xBound b c)) (init c) := by
  have hskip : ∀ (l : List D) (f : rows k),
      (∀ r ∈ l, r ≠ root 100 ∧ r ≠ root 1100 ∧ r ≠ root 101100 ∧ r ≠ root 212110) →
      l.foldl (act (xBound b c)) f = f := by
    intro l f hl
    induction l generalizing f with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]
      have hr := hl r (by simp)
      rw [act_of_zero _ _ _ (by simp [xBound, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])]
      exact ih f (fun q hq => hl q (by simp [hq]))
  have hroots : roots =
      [root 100, root 1100, root 101100] ++
      ([101110, 111100, 111110, 211110].map root) ++
      [root 212110] ++
      (W ++ X.map flip ++ inner) := by
    simp [roots, X]
  rw [hroots]; simp only [List.foldl_append]
  have hmid : ([101110, 111100, 111110, 211110].map root).foldl (act (xBound b c))
      ([root 100, root 1100, root 101100].foldl (act (xBound b c)) (init c)) =
      [root 100, root 1100, root 101100].foldl (act (xBound b c)) (init c) := by
    apply hskip
    intro r hr
    have hcheck : (([101110, 111100, 111110, 211110].map root).map toR6).all
        (fun t => decide (t ≠ toR6 (root 100) ∧ t ≠ toR6 (root 1100) ∧
          t ≠ toR6 (root 101100) ∧ t ≠ toR6 (root 212110))) = true := by decide
    have h := of_decide_eq_true (List.all_eq_true.mp hcheck _ (List.mem_map_of_mem hr))
    exact ⟨fun he => h.1 (congrArg toR6 he), fun he => h.2.1 (congrArg toR6 he),
      fun he => h.2.2.1 (congrArg toR6 he), fun he => h.2.2.2 (congrArg toR6 he)⟩
  rw [hmid]
  have htail : (W ++ X.map flip ++ inner).foldl (act (xBound b c))
      ([root 212110].foldl (act (xBound b c))
        ([root 100, root 1100, root 101100].foldl (act (xBound b c)) (init c))) =
      [root 212110].foldl (act (xBound b c))
        ([root 100, root 1100, root 101100].foldl (act (xBound b c)) (init c)) := by
    apply hskip
    intro r hr
    have hcheck : ((W ++ X.map flip ++ inner).map toR6).all
        (fun t => decide (t ≠ toR6 (root 100) ∧ t ≠ toR6 (root 1100) ∧
          t ≠ toR6 (root 101100) ∧ t ≠ toR6 (root 212110))) = true := by decide
    have h := of_decide_eq_true (List.all_eq_true.mp hcheck _ (List.mem_map_of_mem hr))
    exact ⟨fun he => h.1 (congrArg toR6 he), fun he => h.2.1 (congrArg toR6 he),
      fun he => h.2.2.1 (congrArg toR6 he), fun he => h.2.2.2 (congrArg toR6 he)⟩
  simp only [List.foldl_append] at htail
  rw [htail]
  rfl

private def xBoundSteps : List (R6 × ℕ) :=
  [((0, 0, 0, 1, 0, 0), 1),
   ((0, 0, 1, 1, 0, 0), 2),
   ((1, 0, 1, 1, 0, 0), 3),
   ((2, 1, 2, 1, 1, 0), 4)]

private def xBoundFinal : State2 := xBoundSteps.foldl actSparse initSparse

private lemma xBoundFinal_check :
    rootsR6.all (fun r =>
      if r.2.2.2.1 == 0 && r.2.2.2.2.2 == 0 then true
      else if r == (0, 0, 0, 1, 0, 0) then lookupPoly xBoundFinal.1 r == [[1, 1], [2]] || lookupPoly xBoundFinal.1 r == [[2], [1, 1]]
      else if r == (0, 0, 1, 1, 0, 0) then lookupPoly xBoundFinal.1 r == [[1, 2], [3]] || lookupPoly xBoundFinal.1 r == [[3], [1, 2]]
      else if r == (2, 1, 1, 1, 1, 0) then lookupPoly xBoundFinal.1 r == [[0, 1], [4]] || lookupPoly xBoundFinal.1 r == [[4], [0, 1]]
      else if r == (1, 0, 1, 1, 0, 0) then lookupPoly xBoundFinal.1 r == [[1, 3]]
      else if r == (2, 1, 2, 1, 1, 0) then lookupPoly xBoundFinal.1 r == [[0, 2]]
      else (lookupPoly xBoundFinal.1 r).isEmpty) = true := by decide

theorem part2_attainment {k : Type*} [Field k] [CharP k 2]
    (n : ℕ) (hn : 5 ≤ n) (c : PowerSeries k)
    (hc0 : PowerSeries.coeff 0 c = 0) (b : k) :
    ∃ (x : D → PowerSeries k) (steps : Fin n → D),
      test n c (bound n) x (PowerSeries.C b * PowerSeries.X) ∧
      (∀ i, orbit (steps i)) ∧ ∑ i, steps i = pos n (bound n) := by
  refine ⟨xBound b c, stepsBound n, ?_, stepsBound_orbit n, stepsBound_sum n hn⟩
  set u : PowerSeries k := PowerSeries.C b * PowerSeries.X
  have hu_dvd : (PowerSeries.X : PowerSeries k) ∣ u := dvd_mul_left _ _
  have hc_dvd : (PowerSeries.X : PowerSeries k) ∣ c := (X_dvd_iff_coeff_zero c).mpr hc0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [pos_bound n]
    fin_cases i <;> simp [bound, root] <;> omega
  · intro r _
    simp only [xBound]
    split_ifs
    · exact hu_dvd
    · rw [sq]; exact dvd_mul_of_dvd_left hu_dvd _
    · rw [pow_succ]; exact dvd_mul_of_dvd_right hu_dvd _
    · exact dvd_mul_of_dvd_right hu_dvd _
    · exact dvd_zero _
  · intro r hr
    rw [foldl_act_xBound b c]
    let env : ℕ → PowerSeries k := fun i =>
      if i = 0 then c
      else if i = 1 then u
      else if i = 2 then u ^ 2
      else if i = 3 then u ^ 3
      else if i = 4 then c * u
      else 0
    have hmap : xBoundSteps.map (fun p => ofR6 p.1) = [root 100, root 1100, root 101100, root 212110] := by
      simp only [xBoundSteps, List.map_cons, List.map_nil]
      refine congrArg₂ List.cons (toR6_inj (by decide))
        (congrArg₂ List.cons (toR6_inj (by decide))
          (congrArg₂ List.cons (toR6_inj (by decide))
            (congrArg₂ List.cons (toR6_inj (by decide)) rfl)))
    have hag := eval_foldl_actSparse env (xBound b c) xBoundSteps (init c) initSparse
      (stateAgrees_init c env rfl)
      (by intro p hp; simp only [xBoundSteps, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [xBoundSteps, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · have h1 : ofR6 (0, 0, 0, 1, 0, 0) = root 100 := toR6_inj (by decide)
            rw [h1]; simp [xBound, env, u]
          · have h1 : ofR6 (0, 0, 1, 1, 0, 0) = root 1100 := toR6_inj (by decide)
            have hne : root 1100 ≠ root 100 := fun h => by have := congrArg toR6 h; revert this; decide
            rw [h1]; simp [xBound, env, u, hne]
          · have h1 : ofR6 (1, 0, 1, 1, 0, 0) = root 101100 := toR6_inj (by decide)
            have hne1 : root 101100 ≠ root 100 := fun h => by have := congrArg toR6 h; revert this; decide
            have hne2 : root 101100 ≠ root 1100 := fun h => by have := congrArg toR6 h; revert this; decide
            rw [h1]; simp [xBound, env, u, hne1, hne2]
          · have h1 : ofR6 (2, 1, 2, 1, 1, 0) = root 212110 := toR6_inj (by decide)
            have hne1 : root 212110 ≠ root 100 := fun h => by have := congrArg toR6 h; revert this; decide
            have hne2 : root 212110 ≠ root 1100 := fun h => by have := congrArg toR6 h; revert this; decide
            have hne3 : root 212110 ≠ root 101100 := fun h => by have := congrArg toR6 h; revert this; decide
            rw [h1]; simp [xBound, env, u, hne1, hne2, hne3])
    rw [hmap] at hag
    have hrt_r : rt r := by
      have hall : rootsR6.all rtR6 = true := by decide
      exact (rt_iff_rtR6 r).mpr (List.all_eq_true.mp hall _ ((mem_roots_iff_toR6 r).mp hr))
    rw [hag.1 r hrt_r]
    have hchk := List.all_eq_true.mp xBoundFinal_check (toR6 r) ((mem_roots_iff_toR6 r).mp hr)
    change (PowerSeries.X : PowerSeries k) ^ (∑ i : Fin 6, r i * pos n (bound n) i).toNat ∣
      evalPoly env (lookupPoly xBoundFinal.1 (toR6 r))
    have hsum : ∑ i : Fin 6, r i * pos n (bound n) i =
        r 3 * ((n : ℤ) - 2 * (((n - 2) / 2 : ℕ) : ℤ)) + r 5 * (((n - 2) / 2 : ℕ) : ℤ) := by
      rw [pos_bound n, Fin.sum_univ_six]; simp
    rw [hsum]
    by_cases h00 : (toR6 r).2.2.2.1 = 0 ∧ (toR6 r).2.2.2.2.2 = 0
    · have hr3 : r 3 = 0 := h00.1
      have hr5 : r 5 = 0 := h00.2
      simp [hr3, hr5]
    · have h00f : ((toR6 r).2.2.2.1 == 0 && (toR6 r).2.2.2.2.2 == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        tauto
      simp only [h00f, Bool.false_eq_true, ↓reduceIte] at hchk
      have : CharP (PowerSeries k) 2 := charP_powerSeries_two
      by_cases h0a : toR6 r = (0, 0, 0, 1, 0, 0)
      · simp only [h0a, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
        have hzero : evalPoly env (lookupPoly xBoundFinal.1 (toR6 r)) = 0 := by
          rw [h0a]
          rcases hchk with h | h <;>
            (rw [h]; simp only [evalPoly, evalMon, env, add_zero, mul_one,
              show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
             have : u * u = u ^ 2 := by ring
             rw [this, add_self_char2])
        rw [hzero]; exact dvd_zero _
      · have h0af : (toR6 r == (0, 0, 0, 1, 0, 0)) = false := beq_false_of_ne h0a
        simp only [h0af, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases h0b : toR6 r = (0, 0, 1, 1, 0, 0)
        · simp only [h0b, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
          have hzero : evalPoly env (lookupPoly xBoundFinal.1 (toR6 r)) = 0 := by
            rw [h0b]
            rcases hchk with h | h <;>
              (rw [h]; simp only [evalPoly, evalMon, env, add_zero, mul_one,
                show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
                show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
               have : u * u ^ 2 = u ^ 3 := by ring
               rw [this, add_self_char2])
          rw [hzero]; exact dvd_zero _
        · have h0bf : (toR6 r == (0, 0, 1, 1, 0, 0)) = false := beq_false_of_ne h0b
          simp only [h0bf, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases h0c : toR6 r = (2, 1, 1, 1, 1, 0)
          · simp only [h0c, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
            have hzero : evalPoly env (lookupPoly xBoundFinal.1 (toR6 r)) = 0 := by
              rw [h0c]
              rcases hchk with h | h <;>
                (rw [h]; simp only [evalPoly, evalMon, env, add_zero, mul_one,
                  show (1 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                  show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
                 exact add_self_char2 (c * u))
            rw [hzero]; exact dvd_zero _
          · have h0cf : (toR6 r == (2, 1, 1, 1, 1, 0)) = false := beq_false_of_ne h0c
            simp only [h0cf, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases h1 : toR6 r = (1, 0, 1, 1, 0, 0)
            · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
              rw [h1, hchk]
              have hr3 : r 3 = 1 := by have := congrArg (fun t : R6 => t.2.2.2.1) h1; exact this
              have hr5 : r 5 = 0 := by have := congrArg (fun t : R6 => t.2.2.2.2.2) h1; exact this
              rw [hr3, hr5]
              have hle : (1 * ((n : ℤ) - 2 * (((n - 2) / 2 : ℕ) : ℤ)) + 0 * (((n - 2) / 2 : ℕ) : ℤ)).toNat ≤ 4 := by omega
              apply X_pow_dvd_mono hle
              simp only [evalPoly, evalMon, env, add_zero, mul_one, show (1 : ℕ) ≠ 0 by omega,
                show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
              have : u * u ^ 3 = u ^ 4 := by ring
              rw [this]; exact pow_dvd_pow_of_dvd hu_dvd 4
            · have h1f : (toR6 r == (1, 0, 1, 1, 0, 0)) = false := beq_false_of_ne h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases h2 : toR6 r = (2, 1, 2, 1, 1, 0)
              · simp only [h2, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hchk
                rw [h2, hchk]
                have hr3 : r 3 = 1 := by have := congrArg (fun t : R6 => t.2.2.2.1) h2; exact this
                have hr5 : r 5 = 0 := by have := congrArg (fun t : R6 => t.2.2.2.2.2) h2; exact this
                rw [hr3, hr5]
                have hle : (1 * ((n : ℤ) - 2 * (((n - 2) / 2 : ℕ) : ℤ)) + 0 * (((n - 2) / 2 : ℕ) : ℤ)).toNat ≤ 3 := by omega
                apply X_pow_dvd_mono hle
                simp only [evalPoly, evalMon, env, add_zero, mul_one, show (2 : ℕ) ≠ 0 by omega,
                  show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
                exact X_pow_dvd_mul_pow (a := 1) (b := 2) (by simpa using hc_dvd) (pow_dvd_pow_of_dvd hu_dvd 2)
              · have h2f : (toR6 r == (2, 1, 2, 1, 1, 0)) = false := beq_false_of_ne h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hchk
                rw [List.isEmpty_iff.mp hchk]; simp [evalPoly]
  · rw [pos_bound n]; simp [L, bound, root]; omega
  · have he3 : e 3 = root 100 := toR6_inj (by decide)
    rw [he3]; simp [xBound, u]

end Conjectures.LanglandsBridges.E6MovingQuadraticDominance
