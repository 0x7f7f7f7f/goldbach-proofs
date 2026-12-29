import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M15
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

-- === StanleyM3.HighCol.Class ===
section
/-! A distinguished class of rows with positive inter-class scales.
The scales may vary among the outside entries. The same argument therefore
applies to a binary indicator and to the least class of a count column. -/
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {T : α → Prop} {scale : α → ℚ} {w : ℕ} {P Q : R}

def form (f : α → R[X]) (scale : α → ℚ) (x y : α) : R :=
  MvPolynomial.C (scale y)⁻¹ * ((f y).coeff 1 - (f x).coeff 1)

def Between (f : α → R[X]) (s : Multiset α) (T : α → Prop) (scale : α → ℚ) (P : R) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, T x ∧ ¬T y ∧ P = form f scale x y

structure Extremal (f : α → R[X]) (s : Multiset α) (T : α → Prop) (scale : α → ℚ) : Prop where
  base : ∀ x ∈ s, ∀ y ∈ s, (f x).coeff 0 = (f y).coeff 0
  pos : ∀ y ∈ s, ¬T y → 0 < scale y
  prime : ∀ P, Between f s T scale P → Prime P
  identify : ∀ P Q, Between f s T scale P → Between f s T scale Q → P ∣ Q → P = Q
  regular : ∀ P, Between f s T scale P → ∀ x ∈ s, ∀ y ∈ s, T x → T y →
    f y ≠ f x → ¬P ∣ (f y-f x).trailingCoeff

theorem form_eq (f : α → R[X]) (x : α) (hp : 0 < scale y) :
    MvPolynomial.C (scale y) * form f scale x y = (f y).coeff 1 - (f x).coeff 1 := by
  rw [form, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp.ne', map_one, one_mul]

theorem Extremal.hit (a : Extremal f s T scale)
    (hx : x ∈ s) (hy : y ∈ s) (_ht : T x) (hn : ¬T y) :
    At (f y-f x) 1 (MvPolynomial.C (scale y) * form f scale x y) := by
  rw [form_eq f x (a.pos y hy hn), ← coeff_sub]
  exact at_one (by rw [coeff_sub, a.base x hx y hy, sub_self])

theorem Extremal.hit_iff (a : Extremal f s T scale) (hP : Between f s T scale P)
    (hx : x ∈ s) (hy : y ∈ s) (ht : T x) (he : f y ≠ f x) :
    P ∣ (f y-f x).trailingCoeff ↔ ¬T y ∧ P = form f scale x y := by
  by_cases hn : T y
  · exact iff_of_false (a.regular P hP x hx y hy ht hn he) (fun h => h.1 hn)
  have hQ : Between f s T scale (form f scale x y) := ⟨x, hx, y, hy, ht, hn, rfl⟩
  have hc := a.pos y hy hn
  rw [(a.hit hx hy ht hn).trail (mul_ne_zero (scalar_unit hc).ne_zero (a.prime _ hQ).ne_zero)]
  constructor
  · intro hd
    exact ⟨hn, a.identify _ _ hP hQ (((a.prime _ hP).dvd_mul.mp hd).resolve_left
      (prime_scalar hc (a.prime _ hP)))⟩
  rintro ⟨_, rfl⟩
  exact dvd_mul_left _ _

theorem Rows.transfer (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hx : x ∈ l) (hz : z ∈ l) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) :
    ∃ u ∈ h, ¬T u ∧ form f scale x y = form f scale z u := by
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inr hy)
  have hz' : z ∈ l+h := Multiset.mem_add.mpr (.inl hz)
  have hP : Between f (l+h) T scale (form f scale x y) := ⟨x, hx', y, hy', h1, hn, rfl⟩
  have hp := a.prime _ hP
  have hd : form f scale x y ∣ (cross f h x).trailingCoeff := by
    exact (prime_cross_iff hp).mpr
      ⟨y, hy, (a.hit_iff hP hx' hy' h1 (q.separate hx hy)).mpr ⟨hn, rfl⟩⟩
  rw [q.common x hx z hz] at hd
  obtain ⟨u, hu, hh⟩ := (prime_cross_iff hp).mp hd
  exact ⟨u, hu, (a.hit_iff hP hz' (Multiset.mem_add.mpr (.inr hu)) h2 (q.separate hz hu)).mp hh⟩

/-- A finite nonempty set cannot have a strict successor for each member. -/
theorem no_successors (S : Multiset α) (R : α → α → Prop) (ht : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (hi : ∀ x, ¬R x x) (hs : ∀ x ∈ S, ∃ y ∈ S, R x y) : S = 0 := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | @cons x S ih =>
    obtain ⟨y, hy, h⟩ := hs x (Multiset.mem_cons_self ..)
    have hy' := (Multiset.mem_cons.mp hy).resolve_left (fun e => hi x (by rwa [e] at h))
    have he : S = 0 := by
      apply ih
      intro z hz
      obtain ⟨u, hu, hu'⟩ := hs z (Multiset.mem_cons_of_mem hz)
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · exact ⟨y, hy', ht hu' h⟩
      exact ⟨u, hu, hu'⟩
    simp [he] at hy'

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Distinct ===
section
/-! Two occurrences in an extremal class would give equal linear parts.
The divided-difference pole test excludes this, even for identical trees.
Only the support of the inter-class linear factors is used. -/
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {l h t : Multiset α} {x y z : α}
variable {T : α → Prop} {scale : α → ℚ} {w : ℕ} {P : R}

theorem Rows.same_linear (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hx : x ∈ l) (hz : z ∈ l) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) :
    (f x).coeff 1 = (f z).coeff 1 := by
  by_contra hne
  let D := (f z).coeff 1 - (f x).coeff 1
  have hD : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let S := h.filter (fun i => ¬T i)
  let rel (i j : α) := ∃ c : ℚ, 0 < c ∧ form f scale x j = form f scale x i + MvPolynomial.C c * D
  have ht : ∀ ⦃i j k⦄, rel i j → rel j k → rel i k := by
    rintro i j k ⟨c, hc, he⟩ ⟨b, hb, he'⟩
    exact ⟨c+b, add_pos hc hb, by rw [he', he, map_add, add_mul, add_assoc]⟩
  have hi : ∀ i, ¬rel i i := by
    rintro i ⟨c, hc, he⟩
    exact mul_ne_zero (scalar_unit hc).ne_zero hD (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hs : ∀ i ∈ S, ∃ j ∈ S, rel i j := by
    intro i hi
    obtain ⟨hi, hni⟩ := Multiset.mem_filter.mp hi
    obtain ⟨j, hj, hnj, he⟩ := q.transfer a hx hz h1 h2 hi hni
    have hp := a.pos j (Multiset.mem_add.mpr (.inr hj)) hnj
    refine ⟨j, Multiset.mem_filter.mpr ⟨hj, hnj⟩, (scale j)⁻¹, inv_pos.mpr hp, ?_⟩
    rw [he, form, form]
    unfold D
    ring
  have hh : y ∈ S := Multiset.mem_filter.mpr ⟨hy, hn⟩
  simp [no_successors S rel ht hi hs] at hh

theorem Rows.no_repeat (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hl : l = x ::ₘ z ::ₘ t) (h1 : T x) (h2 : T z) (hy : y ∈ h) (hn : ¬T y) : False := by
  have hx : x ∈ l := by rw [hl]; simp
  have hz : z ∈ l := by rw [hl]; simp
  have he := q.same_linear a hx hz h1 h2 hy hn
  let P := form f scale x y
  let hit := fun u => ¬T u ∧ P = form f scale x u
  let s := h.filter hit
  let b := h.filter (fun u => ¬hit u)
  have hP : Between f (l+h) T scale P :=
    ⟨x, Multiset.mem_add.mpr (.inl hx), y, Multiset.mem_add.mpr (.inr hy), h1, hn, rfl⟩
  have hp := a.prime _ hP
  have hs : s ≠ 0 := by
    have hm : y ∈ s := Multiset.mem_filter.mpr ⟨hy, hn, rfl⟩
    exact fun e => by simp [e] at hm
  have he' (u : α) : form f scale x u = form f scale z u := by rw [form, form, he]
  apply q.pole hl (show h = s+b from (Multiset.filter_add_not hit h).symm) hp hs
  · intro u hu
    obtain ⟨hu, hnu, e⟩ := Multiset.mem_filter.mp hu
    have hu' : u ∈ l+h := Multiset.mem_add.mpr (.inr hu)
    refine ⟨_, a.pos u hu' hnu, ?_⟩
    rw [e]
    exact a.hit (Multiset.mem_add.mpr (.inl hx)) hu' h1 hnu
  · intro u hu
    obtain ⟨hu, hnu, e⟩ := Multiset.mem_filter.mp hu
    have hu' : u ∈ l+h := Multiset.mem_add.mpr (.inr hu)
    refine ⟨_, a.pos u hu' hnu, ?_⟩
    rw [e, he']
    exact a.hit (Multiset.mem_add.mpr (.inl hz)) hu' h2 hnu
  intro hd
  obtain ⟨u, hu, hdu⟩ := (prime_cross_iff hp).mp hd
  obtain ⟨hu, hu'⟩ := Multiset.mem_filter.mp hu
  apply hu'
  unfold hit
  rw [he']
  exact (a.hit_iff hP (Multiset.mem_add.mpr (.inl hz)) (Multiset.mem_add.mpr (.inr hu))
    h2 (q.separate hz hu)).mp hdu

/-- A distinguished class occurs at most once on the row side provided
some entry on the other side lies outside that class. -/
theorem Rows.single [DecidablePred T] (q : Rows f l h w) (a : Extremal f (l+h) T scale)
    (hy : y ∈ h) (hn : ¬T y) : (l.filter T).card ≤ 1 := by
  by_contra! hcard
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
  rw [ht, Multiset.card_cons] at hcard
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
  obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hz
  have h1 := (Multiset.mem_filter.mp hx).2
  have h2 : T z := (Multiset.mem_filter.mp (show z ∈ l.filter T by
    rw [ht]; exact Multiset.mem_cons_of_mem hz)).2
  have he : l = x ::ₘ z ::ₘ (u + l.filter (fun z => ¬T z)) := by
    calc
      l = l.filter T + l.filter (fun z => ¬T z) := (Multiset.filter_add_not T l).symm
      _ = _ := by rw [ht, hu, Multiset.cons_add, Multiset.cons_add]
  exact q.no_repeat a he h1 h2 hy hn

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.GraphRows ===
section
/-! Transfer the common leading evaluation of a centroid comparison to
both arrays of cross differences. The statement permits a free secondary
mark, so the constant term of a smaller product need only be nonzero. -/
namespace StanleyM3.HighCol
open Polynomial RTree M3

variable {a m s w : ℕ} {l h u v : Multiset RTree} {φ : R →ₐ[ℚ] R[X]} {b : R}

def scaled (φ : R →ₐ[ℚ] R[X]) (x : RTree) : R[X] := φ (tailQ x)

theorem factor_image (φ : R →ₐ[ℚ] R[X]) (ha : ∀ x ∈ l, x.order = a) :
    (mark a (forest l)).map φ.toRingHom = factors (scaled φ) l := by
  induction l using Multiset.induction_on with
  | empty => simp [factors]
  | cons x l ih =>
    rw [forest_cons, map_mul, Polynomial.map_mul, marked_Q (ha _ (by simp)),
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, factors_cons,
      ih (fun y hy => ha _ (Multiset.mem_cons_of_mem hy))]
    rfl

theorem transformed_difference (q : Pair a m s l h u v) (φ : R →ₐ[ℚ] R[X]) :
    transformed a l h u v φ =
      difference (scaled φ) l h (φ (forest u)) (φ (forest v)) := by
  rw [transformed, delta, map_sub, map_mul, map_mul, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul, factor_image φ q.left, factor_image φ q.right,
    mark_low (HFT.forest_low q.smallL), mark_low (HFT.forest_low q.smallR),
    Polynomial.map_C, Polynomial.map_C]
  rfl

theorem small_unit (hφ : Graded φ) (u : Multiset RTree) :
    (φ (forest u)).coeff 0 ≠ 0 := by
  have e := hφ.comm (forest u) 0 0
  rw [(forest_bound u).2, map_one, coeff_one, ite_eq_left rfl] at e
  intro hz
  rw [hz] at e
  simp [layer] at e

theorem transformed_ne (q : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, scaled φ y ≠ scaled φ x) :
    transformed a l h u v φ ≠ 0 := by
  obtain ⟨x, hx⟩ := q.exists_left
  have hn : cross (scaled φ) h x ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro he
    obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp he
    exact hd x hx y hy (sub_eq_zero.mp he)
  intro h0
  have he := congrArg (eval (-scaled φ x)) h0
  rw [transformed_difference q, difference_eval hx, eval_zero] at he
  exact mul_ne_zero hn (neg_ne_zero.mpr (fun e => small_unit hφ v (by rw [e, coeff_zero]))) he

theorem signal_of_pair (q : Pair a m s l h u v) (hφ : Graded φ)
    (hne : transformed a l h u v φ ≠ 0) (hb : layer b 0 ≠ 0) :
    ∃ w, Signal (difference (scaled φ) l h (φ (forest u)) (φ (forest v))) w (-b) := by
  obtain ⟨w, hlow, hh⟩ := q.inject_graded hφ hne
  rw [← transformed_difference q]
  refine ⟨w, (C_dvd_iff_dvd_coeff ..).mpr hlow, ?_⟩
  have hz : layer ((C (-b) : R[X]).coeff 0) 0 ≠ 0 := by
    rw [coeff_C_zero, show layer (-b) 0 = -layer b 0 by simp [layer], neg_ne_zero]
    exact hb
  apply q.eval_nonzero hφ hz (fun i _ hi => X_pow_dvd_iff.mp (hlow i) _ hi)
  by_contra! he
  apply hh
  rw [eval_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [poly_edge (X_pow_dvd_iff.mp (hlow i)), he i, zero_mul]

theorem rows_of_pair (q : Pair a m s l h u v) (hφ : Graded φ)
    (hd : ∀ x ∈ l, ∀ y ∈ h, scaled φ y ≠ scaled φ x)
    (hb : layer b 0 ≠ 0) (hf : ∀ x ∈ l+h, (scaled φ x).coeff 0 = b) :
    ∃ w, Rows (scaled φ) l h w ∧ Rows (scaled φ) h l w := by
  obtain ⟨w, hs⟩ := signal_of_pair q hφ (transformed_ne q hφ hd) hb
  have hs' := hs.neg
  rw [← difference_swap] at hs'
  refine ⟨w, rows_of_signal hs (small_unit hφ v) ?_, rows_of_signal hs' (small_unit hφ u) ?_⟩
  · intro x hx
    rw [coeff_neg, hf x (Multiset.mem_add.mpr (.inl hx))]
  intro x hx
  rw [coeff_neg, hf x (Multiset.mem_add.mpr (.inr hx))]

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Normalized ===
section
/-! Recovering the multiset of normalized inter-class factors. Factors
arising within a class can be discarded because none is divisible by any
of the normalized forms. -/
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ} {P Q : R}

def scaleDiff (b : α → ℕ) (x y : α) : ℚ := (b y : ℚ) - b x

def normalized (f : α → R[X]) (b : α → ℕ) (x y : α) :=
  form f (scaleDiff b x) x y

def FormOf (f : α → R[X]) (s : Multiset α) (b : α → ℕ) (P : R) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, b y ≠ b x ∧ P = normalized f b x y

def family (f : α → R[X]) (b : α → ℕ) (s : Multiset α) (x : α) :=
  (s.filter fun y => b y ≠ b x).map (normalized f b x)

structure Separated (f : α → R[X]) (s : Multiset α) (b : α → ℕ) : Prop where
  base : ∀ x ∈ s, ∀ y ∈ s, (f x).coeff 0 = (f y).coeff 0
  prime : ∀ P, FormOf f s b P → Prime P
  identify : ∀ P Q, FormOf f s b P → FormOf f s b Q → P ∣ Q → P = Q
  regular : ∀ P, FormOf f s b P → ∀ x ∈ s, ∀ y ∈ s, b y = b x →
    f y ≠ f x → ¬P ∣ (f y-f x).trailingCoeff

theorem normalized_symm (f : α → R[X]) (b : α → ℕ) (x y : α) :
    normalized f b y x = normalized f b x y := by
  unfold normalized form scaleDiff
  rw [← neg_sub (b y : ℚ) (b x : ℚ), inv_neg, map_neg, ← neg_sub ((f y).coeff 1)]
  ring

theorem Separated.minimum (a : Separated f s b) {c : ℕ} (hc : ∀ y ∈ s, c ≤ b y) :
    Extremal f s (fun x => b x = c) (fun y => (b y : ℚ) - c) := by
  have hsub (P : R) (h : Between f s (fun x => b x = c) (fun y => (b y : ℚ) - c) P) :
      FormOf f s b P := by
    obtain ⟨x, hx, y, hy, rfl, hn, rfl⟩ := h
    exact ⟨x, hx, y, hy, hn, rfl⟩
  refine ⟨a.base, ?_, fun P hp => a.prime P (hsub P hp),
    fun P Q hp hq => a.identify _ _ (hsub P hp) (hsub Q hq),
    fun P hp x hx y hy h1 h2 => a.regular _ (hsub P hp) x hx y hy (h2.trans h1.symm)⟩
  intro y hy hn
  exact sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_ne (hc y hy) (Ne.symm hn)))

theorem diff_nonzero (h : b y ≠ b x) : scaleDiff b x y ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne h)

theorem diff_unit (h : b y ≠ b x) : IsUnit (MvPolynomial.C (scaleDiff b x y) : R) :=
  (isUnit_iff_ne_zero.mpr (diff_nonzero h)).map _

theorem normalize_eq (f : α → R[X]) (h : b y ≠ b x) :
    MvPolynomial.C (scaleDiff b x y) * normalized f b x y =
      (f y).coeff 1 - (f x).coeff 1 := by
  rw [normalized, form, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (diff_nonzero h), map_one, one_mul]

theorem Separated.trail (a : Separated f s b) (hx : x ∈ s) (hy : y ∈ s)
    (hd : b y ≠ b x) : (f y - f x).trailingCoeff =
      MvPolynomial.C (scaleDiff b x y) * normalized f b x y := by
  have hp := a.prime _ ⟨x, hx, y, hy, hd, rfl⟩
  have he : At (f y-f x) 1 (MvPolynomial.C (scaleDiff b x y) * normalized f b x y) := by
    rw [normalize_eq f hd, ← coeff_sub]
    exact at_one (by rw [coeff_sub, a.base x hx y hy, sub_self])
  exact he.trail (mul_ne_zero (diff_unit hd).ne_zero hp.ne_zero)

theorem Separated.factor (a : Separated f s b) (hx : x ∈ s) (hh : ∀ y ∈ h, y ∈ s)
    (he : ∀ y ∈ h, f y ≠ f x) :
    ∃ Z, (cross f h x).trailingCoeff = (family f b h x).prod * Z ∧
      ∀ P, FormOf f s b P → ¬P ∣ Z := by
  induction h using Multiset.induction_on with
  | empty =>
    refine ⟨1, ?_, fun P hp => (a.prime P hp).not_dvd_one⟩
    simp [family, cross, trailingCoeff_eq_coeff_zero (show (1 : R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    obtain ⟨Z, hZ, hn⟩ := ih (fun y hy => hh _ (Multiset.mem_cons_of_mem hy))
      (fun y hy => he _ (Multiset.mem_cons_of_mem hy))
    have hy := hh y (Multiset.mem_cons_self ..)
    rw [cross_cons, trailingCoeff_mul, hZ]
    by_cases h : b y = b x
    · refine ⟨(f y-f x).trailingCoeff * Z, ?_, ?_⟩
      · simp only [family, Multiset.filter_cons, ne_eq, h, not_true, ↓reduceIte, zero_add]
        ring
      intro P hp hd
      exact hn P hp (((a.prime _ hp).dvd_mul.mp hd).resolve_left
        (a.regular _ hp x hx y hy h (he _ (Multiset.mem_cons_self ..))))
    refine ⟨MvPolynomial.C (scaleDiff b x y) * Z, ?_, ?_⟩
    · simp only [family, Multiset.filter_cons, ne_eq, h, not_false_eq_true, ↓reduceIte,
        Multiset.singleton_add, Multiset.map_cons, Multiset.prod_cons, a.trail hx hy h]
      ring
    intro P hp hd
    exact hn P hp (((a.prime _ hp).dvd_mul.mp hd).resolve_left (fun hc =>
      (a.prime _ hp).not_isUnit (isUnit_of_dvd_unit hc (diff_unit h))))

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Families ===
section
/-! Cancellation of all normalized factors with their multiplicities.
The residual products have no normalized divisor. -/
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {s l h t : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ} {P Q : R} {A B : Multiset R}

theorem prime_in_product (hp : Prime P) (hd : P ∣ A.prod) : ∃ Q ∈ A, P ∣ Q := by
  induction A using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero] at hd; exact (hp.not_dvd_one hd).elim
  | cons Q A ih =>
    rw [Multiset.prod_cons, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · exact ⟨Q, Multiset.mem_cons_self .., hd⟩
    obtain ⟨u, hu, h⟩ := ih hd
    exact ⟨u, Multiset.mem_cons_of_mem hu, h⟩

theorem Separated.recover_le (a : Separated f s b)
    (hA : ∀ Z ∈ A, FormOf f s b Z) (hB : ∀ Z ∈ B, FormOf f s b Z)
    (hn : ∀ Z, FormOf f s b Z → ¬Z ∣ Q) (he : A.prod * P = B.prod * Q) :
    A ≤ B := by
  induction A using Multiset.induction_on generalizing B with
  | empty => exact Multiset.zero_le _
  | @cons U A ih =>
    rw [Multiset.prod_cons, mul_assoc] at he
    have hu := hA U (Multiset.mem_cons_self ..)
    have hp := a.prime U hu
    have hd : U ∣ B.prod * Q := ⟨_, he.symm⟩
    obtain ⟨V, hv, he'⟩ := prime_in_product hp ((hp.dvd_mul.mp hd).resolve_right (hn U hu))
    have heq := a.identify _ _ hu (hB V hv) he'
    subst V
    obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.prod_cons, mul_assoc] at he
    exact Multiset.cons_le_cons U (ih (fun Z hZ => hA _ (Multiset.mem_cons_of_mem hZ))
      (fun Z hZ => hB _ (Multiset.mem_cons_of_mem hZ)) (mul_left_cancel₀ hp.ne_zero he))

theorem family_member (hx : x ∈ l) (hP : P ∈ family f b h x) : FormOf f (l+h) b P := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hP
  obtain ⟨hy, hn⟩ := Multiset.mem_filter.mp hy
  exact ⟨x, Multiset.mem_add.mpr (.inl hx), y, Multiset.mem_add.mpr (.inr hy), hn, rfl⟩

theorem Rows.families (q : Rows f l h w) (a : Separated f (l+h) b) (hx : x ∈ l) (hz : z ∈ l) :
    family f b h x = family f b h z := by
  have hs (i : α) (hi : i ∈ l) := a.factor (Multiset.mem_add.mpr (.inl hi))
    (fun y hy => Multiset.mem_add.mpr (.inr hy)) (fun y hy => q.separate hi hy)
  obtain ⟨P, he, hp⟩ := hs x hx
  obtain ⟨Q, he', hq⟩ := hs z hz
  have hh := q.common x hx z hz
  rw [he, he'] at hh
  have hx' : ∀ Z ∈ family f b h x, FormOf f (l+h) b Z := fun _ => family_member hx
  have hz' : ∀ Z ∈ family f b h z, FormOf f (l+h) b Z := fun _ => family_member hz
  exact le_antisymm (a.recover_le hx' hz' hq hh) (a.recover_le hz' hx' hp hh.symm)

theorem family_card (f : α → R[X]) (b : α → ℕ) (h : Multiset α) (x : α) :
    (family f b h x).card + (h.map b).count (b x) = h.card := by
  have he := congrArg Multiset.card (Multiset.filter_add_not (fun y => b y = b x) h)
  rw [Multiset.card_add] at he
  rw [family, Multiset.card_map, Multiset.count_map, add_comm]
  exact (congrArg (· + _) (congrArg Multiset.card
    (Multiset.filter_congr (fun _ _ => eq_comm)))).trans he

theorem Rows.equal_counts (q : Rows f l h w) (a : Separated f (l+h) b)
    (hx : x ∈ l) (hz : z ∈ l) :
    (h.map b).count (b x) = (h.map b).count (b z) := by
  have h₁ := family_card f b h x
  rw [q.families a hx hz] at h₁
  exact add_left_cancel (h₁.trans (family_card f b h z).symm)

end StanleyM3.HighCol
end

-- === StanleyM3.HighCol.Match ===
section
/-! Once one label is shared, uniform counts on the opposite side give
the same support on both sides. Testing the least class then makes all
labels simple and forces equality of the two multisets. -/
namespace StanleyM3.HighCol
open Polynomial
open scoped Classical
variable {α : Type} {f : α → R[X]} {l h : Multiset α} {x y z : α}
variable {b : α → ℕ} {w : ℕ}

theorem Rows.cover (q : Rows f l h w) (a : Separated f (l+h) b)
    (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y) : l.map b ⊆ h.map b := by
  intro c hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hc
  apply Multiset.count_pos.mp
  rw [q.equal_counts a hz hx, he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

theorem Rows.simple (q : Rows f l h w) (q' : Rows f h l w)
    (a : Separated f (l+h) b) (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y)
    (hv : ¬∀ x ∈ l+h, ∀ y ∈ l+h, b x = b y) :
    (l.map b).Nodup := by
  have a' : Separated f (h+l) b := by rw [add_comm]; exact a
  have hl := q.cover a hx hy he
  have hr := q'.cover a' hy hx he.symm
  have hs : (l+h).toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hx))⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_min_image _ b hs
  have hmin (i : α) (hi : i ∈ l+h) : b u ≤ b i := hm i (Multiset.mem_toFinset.mpr hi)
  have hall (i : α) (hi : i ∈ l+h) : b i ∈ h.map b := by
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact hl (Multiset.mem_map_of_mem _ hi)
    exact Multiset.mem_map_of_mem _ hi
  obtain ⟨v, hvt, hv'⟩ : ∃ v ∈ h, b v ≠ b u := by
    by_contra! hh
    apply hv
    have hy' (i : α) (hi : i ∈ l+h) : b i = b u := by
      obtain ⟨v, hv, e⟩ := Multiset.mem_map.mp (hall i hi)
      exact e.symm.trans (hh v hv)
    exact fun i hi j hj => (hy' i hi).trans (hy' j hj).symm
  have ht := q.single (a.minimum hmin) hvt hv'
  have ht' : (l.map b).count (b u) ≤ 1 := by
    rw [Multiset.count_map]
    exact (congrArg Multiset.card (Multiset.filter_congr (fun _ _ => eq_comm))).trans_le ht
  obtain ⟨u', hu', he'⟩ := Multiset.mem_map.mp (hall _ (Multiset.mem_toFinset.mp hu))
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map b
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp (hl hc)
    rw [q'.equal_counts a' hi hu', he']
    exact ht'
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Rows.matching (q : Rows f l h w) (q' : Rows f h l w)
    (a : Separated f (l+h) b) (hx : x ∈ l) (hy : y ∈ h) (he : b x = b y)
    (hv : ¬∀ x ∈ l+h, ∀ y ∈ l+h, b x = b y) :
    l.map b = h.map b ∧ (l.map b).Nodup := by
  have a' : Separated f (h+l) b := by rw [add_comm]; exact a
  have hv' : ¬∀ x ∈ h+l, ∀ y ∈ h+l, b x = b y := by rw [add_comm]; exact hv
  have hl := q.simple q' a hx hy he hv
  have hr := q'.simple q a' hy hx he.symm hv'
  refine ⟨Multiset.ext.mpr ?_, hl⟩
  intro c
  by_cases hc : c ∈ l.map b
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hr (q.cover a hx hy he hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun h => hc (q'.cover a' hy hx he.symm h))).symm

end StanleyM3.HighCol
end

-- === StanleyM3.M3.Shift ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open HFT (cut)
open MvPolynomial (pderiv)

theorem avoids (hd : pderiv i F = 0) : i ∉ F.vars := by
  intro hh
  obtain ⟨w,hw,hi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hh
  have he : Finsupp.single i 1 ≤ w := by
    intro j
    by_cases e : i = j
    · subst j
      rw [Finsupp.single_eq_same];exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact Nat.zero_le _
  have h := MvPolynomial.coeff_pderiv (i:=i) F (w-Finsupp.single i 1)
  rw [hd,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le he] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (MvPolynomial.mem_support_iff.mp hw)
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne' e

theorem cut_of_deriv (h : cut a F = F) (hd : ∀ i, r < i → pderiv i F = 0) :
    cut r F = F := by
  apply HFT.unchanged
  intro i hi
  have h₀ : i ≠ 0 := by
    rw [← h,cut,MvPolynomial.aeval_eq_bind₁] at hi
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_bind₁ _ _ hi
    split at hj
    · rename_i h
      simp [p] at hj
      omega
    simp at hj
  have h₁ : i ≤ r := le_of_not_gt (fun e => avoids (hd i e) hi)
  simp [h₁,Nat.one_le_iff_ne_zero.mpr h₀]

theorem Prepared.diff (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    cut r (tailQ y-tailQ x) = tailQ y-tailQ x := by
  have ex := q.maximal x hx
  have ey := q.maximal y hy
  rw [tailQ,tailQ,ex,ey,sub_sub_sub_cancel_right]
  apply cut_of_deriv (a:=a)
  · have e (z : RTree) (hz : z.order = a) : cut a z.Q = z.Q := by
      rw [Q_eq,map_add,HFT.cut_P _ hz.le,U,HFT.cut_complete (HFT.cut_P _ hz.le) hz.le]
    rw [map_sub,e y ey,e x ex]
  intro i hi
  rw [map_sub,sub_eq_zero]
  by_cases hu : i ≤ a
  · have hh := hp.marked (a-i) (by omega) y hy x hx
    simpa [Nat.sub_sub_self hu] using hh
  rw [Connected.pderiv_of_degree ((bounds y).1.trans_lt (by omega)),
    Connected.pderiv_of_degree ((bounds x).1.trans_lt (by omega))]

theorem shift_product (hl : ∀ x ∈ l, x.order = a)
    (hs : ∀ x ∈ l, tailQ x = cut r (tailQ x)+A) :
    mark a (forest l) = ((mark a (forest l)).map (cut r).toRingHom).comp (X+C A) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons z l ih =>
    rw [forest_cons,map_mul,marked_Q (hl z (by simp)),Polynomial.map_mul,mul_comp]
    congr 1
    · rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp, add_assoc,← map_add,add_comm A]
      exact congrArg (fun q : R => X + C q) (hs z (by simp))
    exact ih (fun y hy => hl y (by simp [hy])) (fun y hy => hs y (by simp [hy]))

theorem Prepared.shift (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hx : x ∈ l) (_hr : r < a) :
    mark a (delta l h u v) =
      ((mark a (delta l h u v)).map (cut r).toRingHom).comp
        (X + C (tailQ x - cut r (tailQ x))) := by
  have ht (z) (hz : z ∈ l+h) : tailQ z = cut r (tailQ z)+(tailQ x-cut r (tailQ x)) := by
    have e := hp.diff q (Multiset.mem_add.mpr (.inl hx)) hz
    rw [map_sub] at e
    linear_combination -e
  have hu := forest_cut (show ∀ y ∈ u, y.order ≤ r from fun z hz => hp.small _ (by simp [hz]))
  have hv := forest_cut (show ∀ y ∈ v, y.order ≤ r from fun z hz => hp.small _ (by simp [hz]))
  rw [delta,map_sub,map_mul,map_mul,mark_low (HFT.forest_low q.smallL),
    mark_low (HFT.forest_low q.smallR),Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,sub_comp,mul_comp,mul_comp,C_comp,C_comp]
  have hu' : (cut r).toRingHom (forest u) = forest u := hu
  have hv' : (cut r).toRingHom (forest v) = forest v := hv
  rw [hu',hv',← shift_product q.left (fun z hz => ht z (by simp [hz])),
    ← shift_product q.right (fun z hz => ht z (by simp [hz]))]

end StanleyM3.M3
end

-- === StanleyM3.Connected.Translate ===
section
/-! Recover the low-variable rows from the original columns by the inverse
translation. Its constant at ξ = 0 is zero. Thus the translation does not
change any first possible layer when the mark has positive scale. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (constantCoeff)
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {P : R[X]} {A : R}

theorem comp_coeff_sum (hd : P.natDegree ≤ m) (Q : R[X]) (i : ℕ) :
    (P.comp Q).coeff i =
      ∑ j ∈ Finset.range (m+1), P.coeff j * (Q^j).coeff i := by
  rw [comp,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd),finsetSum_coeff]
  simp only [coeff_C_mul]

theorem shift_flat (hd : P.natDegree ≤ m) (he : 0 < e) (ha : constantCoeff A = 0)
    (hf : ∀ j ≤ m, Flat r e k (P.coeff j)) (i : ℕ) :
    Flat r e (k+1) ((P.comp (X-C A)).coeff i - P.coeff i) := by
  conv => arg 4; rhs; rw [← show P.comp X = P from comp_X]
  rw [comp_coeff_sum hd,comp_coeff_sum hd,← Finset.sum_sub_distrib]
  apply Flat.sum
  intro j hj
  rw [← mul_sub]
  apply (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).raise he
  rw [xi_zero,map_sub,← coeff_map,← coeff_map,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_C,ha,map_zero,sub_zero,sub_self,map_zero]

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem row_difference (j : ℕ) :
    Flat r e (rowOrder x h+1) (row r a l h u v j-col a l h u v j) := by
  let A := tailQ x-HFT.cut r (tailQ x)
  let P := M3.mark a (delta l h u v)
  have he : P.comp (X-C A) = P.map (HFT.cut r).toRingHom := by
    have hh : P = (P.map (HFT.cut r).toRingHom).comp (X+C A) :=
      w.prepared.shift w.pair w.member w.sizes.2.1
    conv_lhs => rw [hh,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X]
  have ha : constantCoeff A = 0 := by rw [show A = _ from rfl,map_sub,cut_const,sub_self]
  have hd := shift_flat w.pair.degree w.positive ha (fun _ hj => w.columns hj) j
  change Flat _ _ _ ((P.comp (X-C A)).coeff j - P.coeff j) at hd
  rw [he,coeff_map] at hd
  exact hd

theorem row_flat (j : ℕ) : Flat r e (rowOrder x h) (row r a l h u v j) := by
  by_cases hj : j ≤ m
  · have h := ((w.row_difference j).mono (Nat.le_succ _)).add (w.columns hj)
    rwa [sub_add_cancel] at h
  rw [w.pair.row_over (not_le.mp hj)]
  exact Flat.zero _ _ _

theorem row_value (hb : b ≤ 2) (j : ℕ) :
    (J r e b (row r a l h u v j)).coeff (rowOrder x h) =
      Lmark a r e b (rowOrder x h) l h u v j := by
  have h := (w.row_difference j).coeff_zero hb
  rw [map_sub,coeff_sub,sub_eq_zero] at h
  exact h

end Trial
end StanleyM3.Connected
end

-- === StanleyM3.Connected.StrongWindow ===
section
/-! At positive mark scale a low completion contributes an additional
power of ξ. The recurrence then eliminates all original weights w with
ja+w+r ≤ ma+s from the first possible marked layer. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {F E : R}

theorem Flat.completion (h : Flat r e k F) (he : 0 < e) (i : ℕ) :
    Flat r e (k+1) (lowComplete r i F) := by
  apply Flat.sum
  intro t _
  rw [mul_comm]
  apply (h.layer t).raise he
  rw [xi_zero,cut_const,p,MvPolynomial.constantCoeff_X,map_zero]

theorem earlier_product (hh : ∀ n < i, Flat r e k (layer F n)) (E : R) :
    Flat r e k (layer (E*F) i - layer E 0 * layer F i) := by
  have he : layer (E*F) i =
      ∑ z ∈ Finset.antidiagonal i, layer E z.1 * layer F z.2 := by
    rw [layer,map_mul,coeff_mul]; rfl
  rw [he,← Finset.add_sum_erase _ _ (show (0,i) ∈ Finset.antidiagonal i by simp), add_sub_cancel_left]
  apply Flat.sum
  rintro ⟨c,d⟩ hd
  simp only [Finset.mem_erase,ne_eq,Prod.mk.injEq,Finset.mem_antidiagonal] at hd
  exact (hh d (by omega)).left _

theorem kill_marked (h : Flat r e k F) (he : 0 < e)
    (hh : ∀ n < i, Flat r e (k+1) (layer F n))
    (hE : 0 ≤ MvPolynomial.constantCoeff (layer E 0))
    (hp : Flat r e (k+1) (j • layer (E*F) i + layer F i)) :
    Flat r e (k+1) (layer F i) := by
  let A := (j:R)*layer E 0 + 1
  have ha : (xi A).coeff 0 ≠ 0 := by
    rw [xi_zero,show A = _ from rfl,map_add,map_mul,map_natCast,map_one]
    exact C_ne_zero.mpr (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg j) hE) zero_lt_one).ne'
  apply (h.layer i).cancel he ha
  have ht := hp.sub ((earlier_product hh E).smul j)
  convert ht using 1
  simp only [A,nsmul_eq_mul]
  ring

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem row_strengthen (hi : j*a+i+r ≤ m*a+s) :
    Flat r e (rowOrder x h+1) (layer (row r a l h u v j) i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases low : j*a+i ≤ (m-1)*a+s
    · rw [w.pair.row_low low]
      exact Flat.zero _ _ _
    have hm : m*a = (m-1)*a+a := by
      have := w.pair.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    let b := m*a+s+1-(j*a+i)
    have hr : r < b := by unfold b; omega
    have hb : b ≤ a := by unfold b; omega
    have hh := w.prepared.rec1 w.pair (j := j) (i := i) w.member hr hb
      (by unfold b; omega)
    apply kill_marked (j := j) (w.row_flat _) w.positive
      (fun n hn => ih n hn (by omega)) (nonneg_mark x b r)
    rw [eq_neg_of_add_eq_zero_left hh]
    exact ((((w.row_flat (j+1)).left _).completion w.positive i).smul _).neg

theorem strict_window (hb : b ≤ 2)
    (hn : (Lmark a r e b (rowOrder x h) l h u v j).coeff i ≠ 0) :
    m*a+s < j*a+(i+b*r)+r := by
  by_contra! hi
  have hz := (w.row_strengthen hi).coeff_zero hb
  have ht := J_layer r e b (i+b*r) (rowOrder x h) i (row r a l h u v j)
  rw [hz,coeff_zero,ite_eq_left rfl,w.row_value hb] at ht
  exact hn ht.symm

end Trial
end StanleyM3.Connected
end

-- === StanleyM3.Connected.ColumnChange ===
section
/-! Split off the smaller-branch product. Instead of expanding elementary
symmetric functions, the original weight bound on a coefficient of the
large product yields the exact t-degree bounds after differentiation. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b k i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

def large (a j : ℕ) (l : Multiset RTree) : R := (M3.mark a (forest l)).coeff j

theorem split_column (q : Pair a m s l h u v) (j : ℕ) :
    col a l h u v j = (large a j l-large a j h)*forest u +
      (forest u-forest v)*large a j h := by
  rw [col,delta,map_sub,coeff_sub,marked_product q.smallL,marked_product q.smallR]
  unfold large
  ring

theorem large_bound (q : Pair a m s l h u v) (j : ℕ) :
    (wt (large a j l-large a j h)).natDegree ≤ (m-j)*a := by
  have hb : (wt (forest l-forest h)).natDegree ≤ m*a := by
    rw [map_sub]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (forest_bound l).1.trans_eq (by rw [total_equal q.left,q.lenL])
    exact (forest_bound h).1.trans_eq (by rw [total_equal q.right,q.lenR])
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [large,large,← coeff_sub,← map_sub]
  rw [Nat.sub_mul] at hi
  exact coeff_bound hb (by rw [Nat.mul_comm a j]; omega)

theorem large_next (q : Pair a m s l h u v) :
    large a (m-1) h = (h.map tailQ).sum := by
  rw [large,← q.lenR,marked_second q.right (by rw [q.lenR]; have := q.three; omega)]

theorem xi_large_next (q : Pair a m s l h u v) :
    (xi (large a (m-1) h)).coeff 0 = (m : ℚ[X]) := by
  rw [large_next q,← q.lenR]
  clear q
  induction h using Multiset.induction_on with
  | empty => simp
  | @cons y h ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,coeff_add,xi_tail_zero,ih,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem first_bound (q : Pair a m s l h u v) :
    (wt (large a (m-1) l - large a (m-1) h)).natDegree ≤ a := by
  have hp := q.three
  have hh := large_bound q (m-1)
  rwa [show m-(m-1) = 1 by omega,one_mul] at hh

theorem second_bound (q : Pair a m s l h u v) :
    (wt (large a (m-2) l - large a (m-2) h)).natDegree ≤ 2*a := by
  have hp := q.three
  have hh := large_bound q (m-2)
  rwa [show m-(m-2) = 2 by omega] at hh

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem smaller : Flat r e (rowOrder x h) (forest u-forest v) := by
  rw [← w.pair.col_top]
  exact w.columns le_rfl

theorem larger (hj : j ≤ m) :
    Flat r e (rowOrder x h) (large a j l-large a j h) := by
  have hh := (w.columns hj).sub (w.smaller.mul (large a j h))
  rw [split_column w.pair,add_sub_cancel_right] at hh
  exact hh.cancel_unit w.positive ((xi_forest_zero u).trans_ne one_ne_zero)

theorem row_effect (hj : j ≤ m) (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v j =
    (J r e b (large a j l-large a j h)).coeff (rowOrder x h) +
      Lmark a r e b (rowOrder x h) l h u v m * (xi (large a j h)).coeff 0 := by
  rw [Lmark,Lmark,w.pair.col_top,split_column w.pair j,map_add,coeff_add,
    (w.larger hj).mul_coeff w.positive hb,xi_forest_zero,mul_one,
    w.smaller.mul_coeff w.positive hb]

theorem next_effect (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v (m-1) =
    (J r e b (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) +
      Lmark a r e b (rowOrder x h) l h u v m * (m:ℚ[X]) := by
  rw [w.row_effect (Nat.sub_le m 1) hb,xi_large_next w.pair]

end Trial
end StanleyM3.Connected
end

-- === StanleyM3.Connected.PositiveMark ===
section
/-! The improved intervals force the first two marked derivatives at the
genuine root to vanish. The product estimates then lower the mark scale. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r e b i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

theorem coeff_sign (f : ℚ[X]) (m i : ℕ) :
    (f * (-1)^m).coeff i = f.coeff i * (-1)^m := by
  rw [show (-1:ℚ[X])^m = C ((-1:ℚ)^m) by simp,coeff_mul_C]

namespace Trial
variable (w : Trial a m s r e l h u v x)
include w

theorem next_zero (hb : b ≤ 2) :
    Lmark a r e b (rowOrder x h) l h u v (m-1) = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have hh := w.strict_window hb hn
  have hr := w.sizes
  have hm : m*a = (m-1)*a+a := by
    have := w.pair.three
    exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
  have ht : (Lmark a r e b (rowOrder x h) l h u v m).coeff i = 0 := by
    by_contra ht
    have h := (mark_window w.pair ht).2
    rw [Nat.mul_comm a m] at h
    omega
  rw [w.next_effect hb,coeff_add,J_degree (first_bound w.pair) _ (by omega),
    coeff_mul_natCast,ht,zero_mul,zero_add] at hn
  exact hn rfl

theorem first_top : Lmark a r e 1 (rowOrder x h) l h u v m = 0 := by
  have hm := w.pair.three
  have hr := w.sizes
  have hh := w.first.2
  rw [alternating_top (fun j hj => by
    by_cases he : j = m-1
    · rw [he,w.next_zero (by decide)]
    exact w.first_low (by omega))] at hh
  ext i
  rw [coeff_zero]
  by_cases hi : a-r < i
  · have ht := w.next_effect (b := 1) (by decide)
    rw [w.next_zero (by decide)] at ht
    have he := congrArg (fun f : ℚ[X] => f.coeff i) ht
    rw [coeff_zero,coeff_add,J_degree (first_bound w.pair) _ (by omega),zero_add,
      coeff_mul_natCast] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  have hd : i < (m-1)*(a-r) := by
    have h := Nat.mul_le_mul_right (a-r) (show 2 ≤ m-1 by omega)
    omega
  have ht := congrArg (fun f : ℚ[X] => f.coeff i) hh
  rw [coeff_sign,coeff_neg,X_pow_dvd_iff.mp w.estimates.missingFactor i hd,neg_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem second_top : Lmark a r e 2 (rowOrder x h) l h u v m = 0 := by
  have ht := w.next_effect (b := 2) (by decide)
  rw [w.next_zero (by decide),J_def,
    pd_vanish ((first_bound w.pair).trans_lt w.sizes.2.2.1),map_zero,mul_zero,coeff_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right
    (Nat.cast_ne_zero.mpr (by have := w.pair.three; omega))

theorem second_next : Lmark a r e 2 (rowOrder x h) l h u v (m-2) = 0 := by
  ext i
  rw [coeff_zero]
  by_contra hn
  have hh := w.strict_window (by decide) hn
  have hr := w.sizes
  have hm : m*a = (m-2)*a+2*a := by
    have := w.pair.three
    exact (congrArg (· * a) (show m=m-2+2 by omega)).trans (Nat.add_mul ..)
  rw [w.row_effect (Nat.sub_le m 2) (by decide),w.second_top,zero_mul,add_zero,
    J_degree (second_bound w.pair) _ (by omega)] at hn
  exact hn rfl

theorem variations_zero : ∀ z ∈ h, variation r e x z = 0 := by
  have hm := w.pair.three
  have h1 : rowMark r e 1 x h = 0 := by
    have hh := w.first.2
    rw [alternating_top (fun j hj => by
      by_cases he : j = m-1
      · rw [he,w.next_zero (by decide)]
      exact w.first_low (by omega)),w.first_top,zero_mul,eq_comm,neg_eq_zero] at hh
    exact hh
  have h2 : rowMark r e 2 x h = 0 := by
    have hh := w.second.2
    rw [alternating_top (fun j hj => by
      by_cases h₁ : j = m-1
      · rw [h₁,w.next_zero (by decide)]
      by_cases h₂ : j = m-2
      · rw [h₂,w.second_next]
      exact w.second_low (by omega)),w.second_top,zero_mul,eq_comm,neg_eq_zero] at hh
    exact hh
  apply w.estimates.rigid
  rw [h1,h2,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]

end Trial

theorem Direct.aligned_zero (w : Direct a m s r l h u v) (hx : x ∈ l) :
    Aligned r 0 x h := by
  obtain ⟨e,he⟩ := exists_aligned r x h
  induction e with
  | zero => exact he
  | succ e ih =>
    have t : Trial a m s r (e+1) l h u v x := ⟨w,hx,Nat.succ_pos _,he⟩
    exact ih (he.descend t.variations_zero)

end StanleyM3.Connected
end

-- === StanleyM3.Connected.ZeroMark ===
section
/-! At scale zero every opposite slope has the same constant as the
chosen row. The derivative of the smaller forest counts the direct
branches of size r. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
open MvPolynomial (pderiv)
variable {a m s r k i j : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {P Q : Bi} {f g : ℚ[X]}

def epsilon (r : ℕ) (x : RTree) : ℚ := MvPolynomial.constantCoeff (pderiv r (tailQ x))
def countR (r : ℕ) (u : Multiset RTree) := (u.map order).count r

theorem At.sub (hp : At P k f) (hq : At Q k g) : At (P-Q) k (f-g) :=
  ⟨dvd_sub hp.low hq.low,by rw [coeff_sub,hp.value,hq.value]⟩

theorem coeff_at_zero (P Q : Bi) : (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 :=
  coeff_first_left (by simp) Q

theorem epsilon_value (r : ℕ) (x : RTree) :
    (J r 0 1 (tailQ x)).coeff 0 = C (epsilon r x) := by
  rw [J_one,pow_zero,one_mul,xi_zero]; rfl

theorem forest_count (hs : ∀ y ∈ u, y.order ≤ r) :
    (J r 0 1 (forest u)).coeff 0 = C (countR r u : ℚ) := by
  have hn : r ∉ ((u.bind Centroid.descendants).map order) := by
    intro he
    obtain ⟨z,hz,hzo⟩ := Multiset.mem_map.mp he
    obtain ⟨y,hy,hzy⟩ := Multiset.mem_bind.mp hz
    exact (Centroid.descendant_lt hzy).not_ge ((hs y hy).trans_eq hzo.symm)
  rw [J_one,pow_zero,one_mul,xi_zero,Centroid.single_deriv,← P_node,
    Centroid.coeff_P,Centroid.descendants_node,Multiset.map_add,Multiset.count_add,
    Multiset.count_eq_zero.mpr hn,add_zero,countR]

theorem slope_power (r j : ℕ) (x : RTree) :
    (J r 0 1 ((-tailQ x)^j)).coeff 0 =
      C ((j:ℚ)*epsilon r x) * (-1)^j := by
  induction j with
  | zero => simp [J_one]
  | succ j ih =>
    rw [pow_succ,J_one_mul,coeff_add,coeff_at_zero,coeff_at_zero,ih,xi_root_zero,
      map_neg,coeff_neg,epsilon_value,map_pow,coeff_zero_eq_eval_zero (p := (xi (-tailQ x))^j),
      eval_pow,← coeff_zero_eq_eval_zero,xi_root_zero,Nat.cast_succ,map_mul,map_mul,map_add,
      map_one,pow_succ]
    ring

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem count_pos : 0 < countR r u := by
  obtain ⟨y,hy,hyo⟩ := w.occurs
  exact Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨y,hy,hyo⟩)

theorem eps_eq (hx : x ∈ l) (hy : y ∈ h) : epsilon r y = epsilon r x := by
  have h := X_pow_dvd_iff.mp (w.aligned_zero hx y hy) 0 (cross_positive w.pair hx hy)
  rw [crossVal,map_sub,coeff_sub,epsilon_value,epsilon_value,sub_eq_zero] at h
  exact C_injective h

theorem eps_sum (hx : x ∈ l) :
    (J r 0 1 (large a (m-1) h)).coeff 0 = C ((m:ℚ)*epsilon r x) := by
  rw [large_next w.pair,← w.pair.lenR]
  suffices ∀ t : Multiset RTree, (∀ z ∈ t, z ∈ h) →
      (J r 0 1 (t.map tailQ).sum).coeff 0 = C ((t.card:ℚ)*epsilon r x) from
    this h (fun _ hz => hz)
  intro t ht
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons z t ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add,coeff_add,epsilon_value,
      w.eps_eq hx (ht z (by simp)),ih (fun y hy => ht y (Multiset.mem_cons_of_mem hy)),
      Multiset.card_cons,Nat.cast_succ,add_mul,one_mul,map_add,add_comm]

theorem root_first (hx : x ∈ l) :
    At (J r 0 1 (subst a (-tailQ x) (delta l h u v))) (rowOrder x h)
      (-(rowMark r 0 1 x h + rowProduct x h * C (countR r v : ℚ))) := by
  have ht := (jet_product w hx (w.aligned_zero hx) (b := h) (fun _ hz => hz)).1
  rw [delta_root w.pair hx,map_neg,J_one_mul]
  have h₁ := ht.dot.mul (At.zero (xi (forest v)))
  have h₂ := ht.base.mul (At.zero (J r 0 1 (forest v)))
  rw [xi_forest_zero,mul_one] at h₁
  rw [forest_count (show ∀ y ∈ v, y.order ≤ r from
    fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inr hy)))] at h₂
  exact (h₁.add h₂).neg

end Direct
end StanleyM3.Connected
end

-- === StanleyM3.Connected.LinearMark ===
section
/-! The linear mark at scale zero. The root now moves at first order,
but the unmarked leading term has only its top column, so that the
chain-rule correction is explicit. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r i j : ℕ} {l h u v : Multiset RTree} {x : RTree}

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem unmarked_low (hx : x ∈ l) (hj : j ≤ m) :
    X^(rowOrder x h) ∣ xi (col a l h u v j) := by
  simpa only [J_zero] using (unmarked_first w.pair hx r 0).1 j hj

theorem correction (hx : x ∈ l) :
    At (J r 0 1 (subst a (-tailQ x) (delta l h u v)) -
      along a m r 0 1 l h u v (-tailQ x)) (rowOrder x h)
      (-(rowProduct x h * C ((m:ℚ)*epsilon r x))) := by
  rw [delta_sum w.pair,map_sum,along,← Finset.sum_sub_distrib]
  simp only [J_one_mul,add_sub_cancel_left]
  constructor
  · apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (w.unmarked_low hx
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) _
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_first_left (w.unmarked_low hx le_rfl),w.pair.col_top,slope_power,
      mul_left_comm,← neg_mul,← w.head_sign hx,smallHead]
    ring
  intro j hj hne
  have hj' := Finset.mem_range.mp hj
  rw [coeff_first_left (w.unmarked_low hx (by omega)),w.unmarked_zero hx (by omega),zero_mul]

theorem linear (hx : x ∈ l) :
    RowsLow a m r 0 1 (rowOrder x h) l h u v ∧
    alternating m (Lmark a r 0 1 (rowOrder x h) l h u v) =
      -rowMark r 0 1 x h + rowProduct x h * C ((m:ℚ)*epsilon r x - countR r v) := by
  have hs := (w.root_first hx).sub (w.correction hx)
  rw [sub_sub_cancel] at hs
  obtain ⟨h₀,h₁⟩ := along_first w.pair (xi_root_zero x) hs
  refine ⟨h₀,?_⟩
  rw [h₁,map_sub]
  ring

theorem mark_strict (hx : x ∈ l) :
    Shorter (rowMark r 0 1 x h) (rowDegree x h) :=
  (jet_product w hx (w.aligned_zero hx) (b := h) (fun _ hz => hz)).2.strict

theorem linear_low (hx : x ∈ l) (hj : j+1 < m) :
    Lmark a r 0 1 (rowOrder x h) l h u v j = 0 := by
  apply alternating_low w.pair w.sizes.2.1.le _ hj
  rw [(w.linear hx).2]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_neg]
    exact (w.mark_strict hx).le.trans (w.degree_le hx)
  apply natDegree_mul_le.trans
  rw [row_degree w.pair hx,natDegree_C,add_zero]
  exact w.degree_le hx

theorem marked_small (hx : x ∈ l) :
    X^(rowOrder x h) ∣ J r 0 1 (forest u-forest v) := by
  rw [← w.pair.col_top]
  exact (w.linear hx).1 m le_rfl

/-- Equality of the two direct counts also follows from marked
divisibility, without using a logarithmic derivative. -/
theorem count_eq : countR r u = countR r v := by
  obtain ⟨x,hx⟩ := w.pair.exists_left
  have hz := X_pow_dvd_iff.mp (w.marked_small hx) 0 (row_positive w.pair hx)
  rw [map_sub,coeff_sub,
    forest_count (show ∀ y ∈ u, y.order ≤ r from
      fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inl hy))),
    forest_count (show ∀ y ∈ v, y.order ≤ r from
      fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inr hy))),
    sub_eq_zero,C_inj,Nat.cast_inj] at hz
  exact hz

end Direct
end StanleyM3.Connected
end

-- === StanleyM3.Connected.LinearColumn ===
section
/-! Divide out the common smaller-forest unit to first order. At scale
zero the derivative of that unit contributes the direct count. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r k : ℕ} {l h u v : Multiset RTree} {x : RTree}
variable {D H T B : R}

theorem linear_quotient (hh : (xi H).coeff 0 = 1)
    (h₀ : X^k ∣ xi (D*H + T*B)) (ht : X^k ∣ xi T)
    (h₁ : X^k ∣ J r 0 1 (D*H + T*B)) (ht' : X^k ∣ J r 0 1 T) :
    X^k ∣ xi D ∧ X^k ∣ J r 0 1 D := by
  rw [map_add,map_mul,map_mul] at h₀
  have hd₀ := dvd_sub h₀ (dvd_mul_of_dvd_left ht (xi B))
  rw [add_sub_cancel_right] at hd₀
  have hd := dvd_unit_cancel hd₀ hh
  rw [map_add,J_one_mul,J_one_mul] at h₁
  have he := dvd_sub h₁ (dvd_add (dvd_mul_of_dvd_left ht' (xi B))
    (dvd_mul_of_dvd_left ht (J r 0 1 B)))
  rw [add_sub_cancel_right] at he
  have hg := dvd_sub he (dvd_mul_of_dvd_left hd (J r 0 1 H))
  rw [add_sub_cancel_right] at hg
  exact ⟨hd,dvd_unit_cancel hg hh⟩

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem larger_low (hx : x ∈ l) :
    X^(rowOrder x h) ∣ xi (large a (m-1) l-large a (m-1) h) ∧
    X^(rowOrder x h) ∣ J r 0 1 (large a (m-1) l-large a (m-1) h) := by
  have u₀ := w.unmarked_low hx (Nat.sub_le m 1)
  have u₁ := (w.linear hx).1 _ (Nat.sub_le m 1)
  rw [split_column w.pair] at u₀ u₁
  exact linear_quotient (xi_forest_zero u) u₀ (unmarked_top_low w.pair hx) u₁ (w.marked_small hx)

theorem larger_value (hx : x ∈ l) :
    (xi (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) =
      -(smallHead (rowOrder x h) u v * (m : ℚ[X])) := by
  have hz := w.unmarked_zero hx (Nat.sub_lt (by have := w.pair.three; omega)
    (show 0 < 1 by decide))
  rw [split_column w.pair,map_add,map_mul,map_mul,coeff_add,
    coeff_first_left (w.larger_low hx).1,xi_forest_zero,mul_one,
    coeff_first_left (unmarked_top_low w.pair hx),xi_large_next w.pair] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem linear_next (hx : x ∈ l) :
    Lmark a r 0 1 (rowOrder x h) l h u v (m-1) =
      (J r 0 1 (large a (m-1) l-large a (m-1) h)).coeff (rowOrder x h) +
      Lmark a r 0 1 (rowOrder x h) l h u v m * (m:ℚ[X]) +
      smallHead (rowOrder x h) u v * C ((m:ℚ)*(epsilon r x - countR r u)) := by
  have hu := forest_count (show ∀ y ∈ u, y.order ≤ r from
    fun y hy => w.prepared.small y (Multiset.mem_add.mpr (.inl hy)))
  rw [Lmark,Lmark,w.pair.col_top,split_column w.pair,map_add,J_one_mul,J_one_mul,
    coeff_add,coeff_add,coeff_add,coeff_first_left (w.larger_low hx).2,
    coeff_first_left (w.larger_low hx).1,coeff_first_left (w.marked_small hx),
    coeff_first_left (unmarked_top_low w.pair hx),xi_forest_zero,mul_one,
    w.larger_value hx,hu,xi_large_next w.pair,w.eps_sum hx,smallHead]
  simp only [map_mul (C : ℚ →+* ℚ[X]),map_sub (C : ℚ →+* ℚ[X]),map_natCast]
  ring

theorem linear_top_zero (hx : x ∈ l) :
    (Lmark a r 0 1 (rowOrder x h) l h u v m).coeff (rowDegree x h) = 0 := by
  by_contra hn
  have hh := (mark_window w.pair hn).2
  rw [Nat.mul_comm a m] at hh
  have := w.degree_lower hx
  omega

theorem linear_next_coeff (hx : x ∈ l) :
    (Lmark a r 0 1 (rowOrder x h) l h u v (m-1)).coeff (rowDegree x h) =
      (smallHead (rowOrder x h) u v).coeff (rowDegree x h) *
        ((m:ℚ)*(epsilon r x - countR r u)) := by
  have ht := row_degree_gt w.pair w.prepared hx
  rw [w.linear_next hx,coeff_add,coeff_add,coeff_mul_natCast,w.linear_top_zero hx,
    J_degree (first_bound w.pair) _ (by omega),zero_mul,zero_add,zero_add,coeff_mul_C]

end Direct
end StanleyM3.Connected
end

-- === StanleyM3.Connected.Direct ===
section
/-! §2, Lemma (direct). Compare the top t-degree in the linear marked
coefficient. The two counts differ by the factor m. -/
namespace StanleyM3.Connected
open Polynomial RTree M3
variable {a m s r : ℕ} {l h u v : Multiset RTree} {x y : RTree}

theorem alternating_last {f : ℕ → ℚ[X]} (hm : 1 ≤ m)
    (hl : ∀ j, j+1 < m → f j = 0) :
    alternating m f = f (m-1)*(-1)^(m-1) + f m*(-1)^m := by
  rw [alternating,Finset.sum_range_succ]
  have he : (∑ j ∈ Finset.range m, f j * (-1)^j) = alternating (m-1) f := by
    rw [alternating,Nat.sub_add_cancel hm]
  rw [he,alternating_top (fun j hj => hl j (by omega))]

namespace Direct
variable (w : Direct a m s r l h u v)
include w

theorem leading_sign (hx : x ∈ l) :
    (smallHead (rowOrder x h) u v).coeff (rowDegree x h) * (-1:ℚ)^(m-1) =
      (rowProduct x h).coeff (rowDegree x h) := by
  have hh := congrArg (fun f : ℚ[X] => f.coeff (rowDegree x h)) (w.head_sign hx)
  rw [coeff_sign,coeff_neg] at hh
  have hm := w.pair.three
  have he : (-1:ℚ)^m = (-1)^(m-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he,← mul_assoc,mul_neg_one,neg_inj] at hh
  exact hh

theorem top_comparison (hx : x ∈ l) :
    (rowProduct x h).coeff (rowDegree x h) *
      ((m:ℚ)*(epsilon r x - countR r u)) =
    (rowProduct x h).coeff (rowDegree x h) *
      ((m:ℚ)*epsilon r x - countR r u) := by
  have hm := w.pair.three
  have hh := congrArg (fun f : ℚ[X] => f.coeff (rowDegree x h)) (w.linear hx).2
  rw [alternating_last (by omega) (fun _ hj => w.linear_low hx hj),
    coeff_add,coeff_sign,coeff_sign,w.linear_top_zero hx,zero_mul,add_zero,
    w.linear_next_coeff hx,mul_right_comm,w.leading_sign hx,
    coeff_add,coeff_neg,(w.mark_strict hx).coeff,neg_zero,zero_add,coeff_mul_C,
    ← w.count_eq] at hh
  exact hh

theorem impossible : False := by
  obtain ⟨x,hx⟩ := w.pair.exists_left
  have hn : (rowProduct x h).coeff (rowDegree x h) ≠ 0 := by
    rw [← row_degree w.pair hx]
    exact leadingCoeff_ne_zero.mpr (row_nonzero w.pair hx)
  have he := mul_left_cancel₀ hn (w.top_comparison hx)
  have hzero : ((m:ℚ)-1)*(countR r u : ℚ) = 0 := by linear_combination -he
  have h₁ : (m:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by
    have hm := w.pair.three
    exact_mod_cast (show m ≠ 1 by omega))
  exact mul_ne_zero h₁ (Nat.cast_ne_zero.mpr w.count_pos.ne') hzero

end Direct

/-- A direct smaller branch of order r is impossible at a prepared level.
The conclusion also covers a common smaller forest. -/
theorem direct (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hy : y ∈ u+v) : y.order ≠ r := by
  intro he
  rcases Multiset.mem_add.mp hy with hy|hy
  · exact Direct.impossible ⟨q,hp,y,hy,he⟩
  have hs : Prepared a r h l v u := by
    refine ⟨?_,?_,?_⟩
    · rw [add_comm]; exact hp.small
    · rw [add_comm]; exact hp.layers
    · rw [add_comm]; exact hp.marked
  exact Direct.impossible ⟨q.swap,hs,y,hy,he⟩

theorem small_below (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (y : RTree) (hy : y ∈ u+v) : y.order < r :=
  lt_of_le_of_ne (hp.small y hy) (direct q hp hy)

end StanleyM3.Connected
end

-- === StanleyM3.M3.Mixed ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
open Connected (pderiv_complete pderiv_layer)
variable {t : ℕ}

/-- Mixed partials count ordered, distinct choices of branches at the two marks. -/
def mix (a r j t : ℕ) (F : R) := pd r t (pd a j F)

theorem mix_complete (F : R) (ha : 0 < a) (hr : 0 < r) (hn : n = j*a+t*r+i) :
    mix a r j t (complete n F) = j • layer (mix a r (j-1) t F) i +
      t • layer (mix a r j (t-1) F) i + complete i (mix a r j t F) := by
  have e (A B : R) (u : ℕ) : pd r u (j • A+B) = j • pd r u A + pd r u B := by
    induction u with
    | zero => rfl
    | succ u ih => rw [pd_succ,ih,map_add,map_nsmul,pd_succ,pd_succ]
  unfold mix
  rw [pd_complete F ha (by omega),e,pd_layer,ite_eq_left (by omega),
    pd_complete _ hr (by omega),show n-j*a-t*r = i by omega,add_assoc]

theorem mix_comm (a r j t b : ℕ) (F : R) :
    pderiv b (mix a r j t F) = mix a r j t (pderiv b F) := by
  rw [mix,pd_comm,pd_comm];rfl

theorem mix_succ (a r j t : ℕ) (F : R) :
    mix a r (j+1) t F = pderiv a (mix a r j t F) := by
  rw [mix,mix,pd_succ a,pd_comm (pd a j F)]

theorem mix_sub (a r j t : ℕ) (F G : R) :
    mix a r j t (F-G) = mix a r j t F - mix a r j t G := by
  rw [mix,pd_sub,pd_sub];rfl

theorem mix_relation (hd : pderiv b F = E * pderiv a F) (he : pderiv a E = 0)
    (he' : pderiv r E = 0) (j t : ℕ) :
    pderiv b (mix a r j t F) = E * mix a r (j+1) t F := by
  rw [mix,pd_comm,pd_relation hd he,pd_const_mul he'];rfl

theorem mix_vanish (hz : complete n F = 0) (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hn : n = j*a+t*r+b+i) (hd : pderiv b F = E*pderiv a F)
    (he : pderiv a E = 0) (he' : pderiv r E = 0)
    (hp : mix a r (j+1) t F = 0) (hv : Agree i (mix a r j t F) 0)
    (hw : 0 < t → Agree (i+1) (mix a r (j+1) (t-1) F) 0)
    (hc : 0 ≤ MvPolynomial.constantCoeff (layer E 0)) :
    layer (mix a r j t F) i = 0 := by
  have h := congrArg (pderiv b) (mix_complete F ha hr (show n = j*a+t*r+(b+i) by omega))
  rw [hz,show mix a r j t 0 = 0 by simp [mix],map_zero,
    map_add,map_add,map_nsmul,map_nsmul,pderiv_layer,pderiv_layer,
    ite_eq_left (by omega),ite_eq_left (by omega),pderiv_complete _ hb (by omega),
    show b+i-b=i by omega, mix_relation hd he he',mix_relation hd he he',mix_relation hd he he',
    hp,mul_zero,show complete i 0 = 0 by simp [complete,layer],add_zero] at h
  have ht : t • layer (E*mix a r (j+1) (t-1) F) i = 0 := by
    by_cases hh : t = 0
    · rw [hh,zero_smul]
    rw [layers_agree ((hw (by omega)).vanish_right _) (by omega),smul_zero]
  rw [ht,add_zero] at h
  apply kill_at (j:=j) hv hc
  cases j with
  | zero => simpa only [zero_smul] using h.symm
  | succ j => rwa [Nat.add_sub_cancel,eq_comm] at h

theorem Agree.iter (h : Agree n F G) (a j : ℕ) :
    Agree (n-j*a) (M3.pd a j F) (M3.pd a j G) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Nat.succ_mul,← Nat.sub_sub,pd_succ,pd_succ]; exact ih.pd _

theorem Pair.mix_low (q : Pair a m s l h u v) (hi : j*a+t*r+i ≤ (m-1)*a+s) :
    layer (mix a r j t (delta l h u v)) i = 0 := by
  have h := ((agree_sub.mpr q.interval).iter a j).iter r t
  rw [pd_zero_poly,pd_zero_poly] at h
  exact layers_agree h (by omega)

theorem pd_bound (h : (wt F).natDegree ≤ a) (r : ℕ) :
    (wt (pderiv r F)).natDegree ≤ a-r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := Connected.pderiv_layer F (r+i) r
  rw [ite_eq_left (by omega),show r+i-r=i by omega,show layer F (r+i) = 0 from
    coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega)),map_zero] at e
  exact e.symm


theorem Prepared.mix_prefix (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (high : a < 2*r) (hn : j*a+t*r+r+k ≤ m*a+s+1)
    (hz : mix a r (j+1) t (delta l h u v) = 0)
    (hw : 0 < t → Agree k (mix a r (j+1) (t-1) (delta l h u v)) 0) :
    Agree k (mix a r j t (delta l h u v)) 0 := by
  apply agree_zero.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : j*a+t*r+i ≤ (m-1)*a+s
    · exact q.mix_low h
    let b := m*a+s+1-(j*a+t*r+i)
    have hma : m*a = (m-1)*a+a := by
      have hm := q.three
      exact (congrArg (· * a) (show m=m-1+1 by omega)).trans (Nat.succ_mul ..)
    have hb : r < b := by unfold b;omega
    have hb' : b ≤ a := by unfold b;omega
    obtain ⟨x,hx⟩ := q.exists_left
    have he : pderiv a (pderiv b x.Q) = 0 := by
      rw [pderiv_comm,top_deriv (q.left _ hx),MvPolynomial.pderiv_one]
    have he' : pderiv r (pderiv b x.Q) = 0 :=
      Connected.pderiv_of_degree ((pd_bound ((bounds x).1.trans_eq (q.left x hx)) b).trans_lt
        (by omega))
    refine mix_vanish (zero_delta q) q.pos (by omega) (by omega)
      (show m*a+s+1 = j*a+t*r+b+i by unfold b;omega)
      (hp.relation q hx hb hb') he he' hz
      (agree_zero.mpr fun d hd => ih d hd (by omega)) (fun ht => (hw ht).mono hi) ?_
    rw [Centroid.constant_layer,ite_eq_left rfl,Centroid.single_deriv,Centroid.coeff_Q]
    exact Nat.cast_nonneg _

end StanleyM3.M3
end

-- === StanleyM3.M3.Selections ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_comm)
variable {t : ℕ}

/-- Elementary symmetric functions retain every copy of a repeated child. -/
def sel (f : RTree → R) (l : Multiset RTree) (t : ℕ) :=
  ((l.map fun x => (1:R[X])+X*C (f x)).prod).coeff t

theorem sel_cons (f : RTree → R) (x : RTree) (l : Multiset RTree) (t : ℕ) :
    sel f (x ::ₘ l) (t+1) = sel f l (t+1) + f x * sel f l t := by
  simp only [sel,Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,coeff_add,
    mul_assoc,coeff_X_mul,coeff_C_mul]

theorem sel_zero (f : RTree → R) (l : Multiset RTree) : sel f l 0 = 1 := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one]; norm_num
  | cons x l ih =>
    unfold sel at *
    rw [Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_X_mul_zero, add_zero,ih]

theorem sel_one (f : RTree → R) (l : Multiset RTree) : sel f l 1 = (l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,Multiset.sum_zero]; norm_num
  | cons x l ih =>
    rw [sel_cons f x l 0,sel_zero,ih,mul_one,add_comm,Multiset.map_cons,Multiset.sum_cons]

theorem sel_two (f : RTree → R) (l : Multiset RTree) :
    2*sel f l 2 = (l.map f).sum^2 - (l.map fun x => f x^2).sum := by
  induction l using Multiset.induction_on with
  | empty => simp only [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one,Multiset.sum_zero]; norm_num
  | cons x l ih =>
    rw [sel_cons f x l 1,sel_one,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,
      Multiset.sum_cons,mul_add,ih]
    ring

theorem pd_affine (ha : pderiv a E = 0) (he : pderiv a F = E) (G : R) (j : ℕ) :
    pd a j (F*G) = F*pd a j G + j • (E*pd a (j-1) G) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pd_succ,ih,map_add,map_nsmul,pderiv_mul,pderiv_mul,he,ha,zero_mul,zero_add,
      Nat.add_sub_cancel,pd_succ a j G]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      rw [Nat.add_sub_cancel,pd_succ a j,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ,Nat.cast_succ]
      push_cast; ring

theorem pd_smul (a j k : ℕ) (F : R) : pd a j (k • F) = k • pd a j F := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_nsmul,pd_succ]

theorem pd_add (a j : ℕ) (F G : R) : pd a j (F+G) = pd a j F + pd a j G := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pd_succ,ih,map_add,pd_succ,pd_succ]

def slope (r : ℕ) (x : RTree) := pderiv r x.Q

theorem slope_bound (hx : x.order = a) (r : ℕ) :
    (wt (slope r x)).natDegree ≤ a-r := pd_bound ((bounds _).1.trans_eq hx) r

theorem slope_const (hx : x.order = a) (hr : a < 2*r) : pderiv r (slope r x) = 0 :=
  Connected.pderiv_of_degree ((slope_bound hx _).trans_lt (by omega))

theorem mix_cons (hx : x.order = a) (hr : a < 2*r) (l : Multiset RTree) (j t : ℕ) :
    mix a r j t (forest (x ::ₘ l)) =
      x.Q * mix a r j t (forest l) + t • (slope r x * mix a r j (t-1) (forest l)) +
        j • mix a r (j-1) t (forest l) := by
  unfold mix
  rw [forest_cons,pd_affine MvPolynomial.pderiv_one (top_deriv hx),one_mul,pd_add,
    pd_affine (slope_const hx hr) rfl,pd_smul]

theorem mix_over (hl : ∀ x ∈ l, x.order = a) (hr : a < 2*r) (hj : l.card < j+t) :
    mix a r j t (forest l) = 0 := by
  induction l using Multiset.induction_on generalizing j t with
  | empty =>
    rw [Multiset.card_zero] at hj
    cases j with
    | zero =>
      cases t with
      | zero => omega
      | succ t =>
        rw [forest_zero,mix,pd_zero,pd,Function.iterate_succ_apply,MvPolynomial.pderiv_one]
        exact pd_zero_poly _ _
    | succ j =>
      rw [forest_zero,mix,show pd a (j+1) 1 = pd a j (pderiv a 1) from rfl,MvPolynomial.pderiv_one]
      change pd r t (pd a j 0) = 0
      rw [pd_zero_poly,pd_zero_poly]
  | cons x l ih =>
    rw [Multiset.card_cons] at hj
    have ih' := fun j t => ih (j:=j) (t:=t) (fun y hy => hl y (by simp [hy]))
    rw [mix_cons (hl _ (by simp)) hr,ih' j t (by omega),ih' j (t-1) (by omega),
      ih' (j-1) t (by omega)]
    simp

theorem mix_top (hl : ∀ x ∈ l, x.order = a) (hr : a < 2*r) (hj : j+t = l.card) :
    mix a r j t (forest l) = (j.factorial*t.factorial) • sel (slope r) l t := by
  induction l using Multiset.induction_on generalizing j t with
  | empty =>
    rw [Multiset.card_zero] at hj
    rw [show j=0 by omega, show t=0 by omega,sel_zero,Nat.factorial_zero,mul_one,
      one_smul,forest_zero]; rfl
  | cons x l ih =>
    rw [Multiset.card_cons] at hj
    have h : ∀ z ∈ l, z.order = a := fun z hz => hl z (by simp [hz])
    rw [mix_cons (hl _ (by simp)) hr,mix_over h hr (by omega),mul_zero,zero_add]
    cases t with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        rw [zero_smul,zero_add,Nat.add_sub_cancel,ih h (by omega),smul_smul,sel_zero,
          sel_zero,Nat.factorial_succ,mul_assoc]
    | succ t =>
      rw [Nat.add_sub_cancel,ih h (by omega),sel_cons]
      cases j with
      | zero =>
        have e : sel (slope r) l (t+1) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have haux (s : Multiset RTree) :
              ((s.map fun x => (1:R[X])+X*C (slope r x)).prod).natDegree ≤ s.card := by
            induction s using Multiset.induction_on with
            | empty => simp
            | cons z s hi =>
              rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
              have ht : (1+X*C (slope r z)).natDegree ≤ 1 :=
                natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
              exact natDegree_mul_le.trans ((Nat.add_le_add ht hi).trans (by omega))
          exact (haux l).trans_lt (by omega)
        rw [zero_smul,add_zero,e,zero_add,Nat.factorial_succ]
        simp only [nsmul_eq_mul];push_cast;ring
      | succ j =>
        rw [Nat.add_sub_cancel,ih h (by omega),Nat.factorial_succ,Nat.factorial_succ]
        simp only [nsmul_eq_mul];push_cast;ring

end StanleyM3.M3
end

-- === StanleyM3.M3.FullMarks ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (pderiv_forest)
variable {t : ℕ}

theorem sel_bound {f : RTree → R} (hf : ∀ x ∈ l, (wt (f x)).natDegree ≤ d) (t : ℕ) :
    (wt (sel f l t)).natDegree ≤ t*d := by
  induction l using Multiset.induction_on generalizing t with
  | empty =>
    rw [sel,Multiset.map_zero,Multiset.prod_zero,coeff_one];split <;> simp
  | cons x l ih =>
    cases t with
    | zero => simp [sel_zero]
    | succ t =>
      have h := ih (fun y hy => hf y (by simp [hy]))
      rw [sel_cons,map_add,map_mul]
      apply natDegree_add_le_of_degree_le (h _)
      rw [Nat.succ_mul,add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add (hf _ (by simp)) (h t))

theorem Agree.cancel_smul (hi : i ≠ 0) (h : Agree n (i • F) (i • G)) : Agree n F G := by
  intro j hj
  have e := h j hj
  rw [layer_smul,layer_smul,nsmul_eq_mul,nsmul_eq_mul] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hi) e

theorem mix_forest (hu : ∀ x ∈ u, x.order < r) (hr : r ≤ a) (l : Multiset RTree) (j t : ℕ) :
    mix a r j t (forest l*forest u) = mix a r j t (forest l) * forest u := by
  rw [mul_comm,mix,pd_const_mul (pderiv_forest (show ∀ x ∈ u, x.order < a from
    fun x hx => (hu x hx).trans_le hr)),pd_const_mul (pderiv_forest hu),mul_comm]
  rfl

/-- No branch at the active size r hangs directly from the centroid. -/
def Clear (r : ℕ) (u v : Multiset RTree) := ∀ z ∈ u+v, z.order < r

variable (q : Pair a m s l h u v)
include q

omit q in
theorem Pair.mixed (hr : r ≤ a) (hc : Clear r u v) (j t : ℕ) :
    mix a r j t (delta l h u v) =
      mix a r j t (forest l) * forest u - mix a r j t (forest h) * forest v := by
  rw [delta,mix_sub,mix_forest (fun z hz => hc z (Multiset.mem_add.mpr (.inl hz))) hr,
    mix_forest (fun z hz => hc z (Multiset.mem_add.mpr (.inr hz))) hr]

theorem Pair.mixed_top (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : j+t=m) :
    mix a r j t (delta l h u v) = (j.factorial*t.factorial) •
      (sel (slope r) l t * forest u - sel (slope r) h t * forest v) := by
  rw [Pair.mixed hr hc,mix_top q.left hh (hj.trans q.lenL.symm),
    mix_top q.right hh (hj.trans q.lenR.symm),smul_sub,smul_mul_assoc,smul_mul_assoc]

theorem Pair.mixed_over (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : m < j+t) :
    mix a r j t (delta l h u v) = 0 := by
  rw [Pair.mixed hr hc,mix_over q.left hh (q.lenL.trans_lt hj),
    mix_over q.right hh (q.lenR.trans_lt hj),zero_mul,zero_mul,sub_self]

theorem Pair.sel_of_precision (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r)
    (hj : j+t=m) (he : u ≠ v) (ht : t*(a-r) < gap l h u v)
    (hp : Agree (t*(a-r)+1) (mix a r j t (delta l h u v)) 0) :
    sel (slope r) l t = sel (slope r) h t := by
  rw [q.mixed_top hr hc hh hj,smul_sub,agree_sub] at hp
  have he' := agree_sub.mp (q.gap_small he).2.1
  have h₀ := hp.cancel_smul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have h₁ := (h₀.trans ((Agree.refl _ _).mul (he'.symm.mono ht))).cancel (forest_start _)
  exact h₁.eq_of_bound
    (Nat.lt_succ_of_le (sel_bound (fun x hx => slope_bound (q.left x hx) r) t))
    (Nat.lt_succ_of_le (sel_bound (fun x hx => slope_bound (q.right x hx) r) t))

theorem Pair.mixed_gap (hr : r ≤ a) (hc : Clear r u v) (hh : a < 2*r) (hj : j+t=m)
    (he : u ≠ v) (heq : sel (slope r) l t = sel (slope r) h t) :
    Agree (gap l h u v) (mix a r j t (delta l h u v)) 0 := by
  rw [q.mixed_top hr hc hh hj,heq,← mul_sub,nsmul_eq_mul]
  exact ((q.gap_small he).2.1.vanish_right _).vanish_right _


theorem Prepared.sel_small (hp : Prepared a r l h u v) (hr : r < a) (hs : r ≤ s)
    (hc : Clear r u v) (he : u ≠ v) (ht : t < m) :
    sel (slope r) l t = sel (slope r) h t := by
  obtain ⟨hle,hlt⟩ := q.room hp.layers
  have hh : a < 2*r := by omega
  induction t with
  | zero => rw [sel_zero,sel_zero]
  | succ t ih =>
    let j := m-(t+1)
    have ej : j+(t+1) = m := by unfold j;omega
    have h₀ := (Nat.mul_lt_mul_of_pos_right ht (show 0 < a-r by omega)).trans_le hle
    apply q.sel_of_precision hr.le hc hh ej he h₀
    have e : j*a+(t+1)*r+(t+1)*(a-r) = m*a := by
      rw [add_assoc,← Nat.left_distrib,Nat.add_sub_of_le hr.le,← Nat.add_mul,ej]
    apply hp.mix_prefix q hr hh (by omega) (q.mixed_over hr.le hc hh (by omega))
    intro _
    exact (q.mixed_gap hr.le hc hh (show j+1+t=m by omega) he (ih (by omega))).mono h₀

end StanleyM3.M3
end

-- === StanleyM3.M3.Jets ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)

abbrev truncation (n : ℕ) := Ideal.span ({(X:R[X])^n} : Set R[X])
abbrev Jet (n : ℕ) := R[X] ⧸ truncation n
def jet (n : ℕ) : R →ₐ[ℚ] Jet n := (Ideal.Quotient.mkₐ ℚ _).comp wt

theorem jet_eq : jet n F = jet n G ↔ Agree n F G := by
  change Ideal.Quotient.mk (truncation n) (wt F) = Ideal.Quotient.mk (truncation n) (wt G) ↔ _
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,agree_iff,map_sub]

theorem jet_zero : jet n F = 0 ↔ Agree n F 0 := by rw [← jet_eq,map_zero]

theorem Agree.pow_zero (h : Agree d F 0) (k : ℕ) : Agree (k*d) (F^k) 0 := by
  induction k with
  | zero => intro i hi;omega
  | succ k ih => rw [Nat.succ_mul,pow_succ];exact ih.vanish_mul h

theorem jet_unit (h : layer F 0 = 1) (n : ℕ) : IsUnit (jet n F) := by
  have he : Agree 1 (F-1) 0 := by
    rw [agree_sub];intro i hi
    rw [show i=0 by omega,h];simp [layer]
  have hn : IsNilpotent (jet n F-1) := by
    refine ⟨n,?_⟩
    rw [← map_one (jet n),← map_sub,← map_pow,jet_zero]
    simpa using he.pow_zero n
  simpa using hn.isUnit_one_add

theorem jQ (n : ℕ) (x : RTree) : IsUnit (jet n x.Q) := jet_unit (bounds x).2 n
theorem jforest (n : ℕ) (l : Multiset RTree) : IsUnit (jet n (forest l)) :=
  jet_unit (forest_bound l).2 n

def invQ (n : ℕ) (x : RTree) := Ring.inverse (jet n x.Q)

@[simp] theorem invQ_mul (n : ℕ) (x : RTree) : invQ n x * jet n x.Q = 1 :=
  Ring.inverse_mul_cancel _ (jQ n x)

@[simp] theorem mul_invQ (n : ℕ) (x : RTree) : jet n x.Q * invQ n x = 1 :=
  Ring.mul_inverse_cancel _ (jQ n x)

theorem Layers.qagree (q : Pair a m s l h u v) (hd : d ≤ a) (hp : Layers (l+h) d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) : Agree d x.Q y.Q := by
  have e (w : RTree) (hw : w ∈ l+h) : Agree d w.Q w.P := by
    intro i hi
    rw [layer,wt_Q,coeff_add,coeff_C_mul_X_pow,q.maximal w hw,
      ite_eq_right (show i ≠ a by omega),add_zero];rfl
  exact (e x hx).trans ((show Agree d x.P y.P from fun i hi => hp i hi x hx y hy).trans
    (e y hy).symm)

theorem inv_step (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d) :
    (jet n y.Q * invQ n x - 1)^k = 0 := by
  have e : jet n y.Q * invQ n x - 1 = jet n (y.Q-x.Q) * invQ n x := by
    rw [map_sub,sub_mul (jet n y.Q) (jet n x.Q) (invQ n x),mul_invQ]
  rw [e,mul_pow (jet n (y.Q-x.Q)) (invQ n x) k,← map_pow,jet_zero.mpr (((agree_sub.mpr h.symm).pow_zero k).mono hn),zero_mul (invQ n x^k)]

theorem inv_step_weighted (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d+1)
    (hc : layer F 0 = 0) :
    (jet n y.Q * invQ n x - 1)^k * jet n F = 0 := by
  have e : jet n y.Q * invQ n x - 1 = jet n (y.Q-x.Q) * invQ n x := by
    rw [map_sub,sub_mul (jet n y.Q) (jet n x.Q) (invQ n x),mul_invQ]
  have hf : Agree 1 F 0 := agree_zero.mpr fun i hi => by rw [show i=0 by omega,hc]
  have hh := (((agree_sub.mpr h.symm).pow_zero k).vanish_mul hf).mono hn
  rw [e,mul_pow (jet n (y.Q-x.Q)) (invQ n x) k,mul_right_comm _ (invQ n x ^ k) (jet n F),← map_pow,← map_mul,jet_zero.mpr hh,zero_mul (invQ n x^k)]

end StanleyM3.M3
end

-- === StanleyM3.M3.LogRows ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul)
def L2 (i j : ℕ) (F : R) := pderiv i F * pderiv j F - F*pderiv i (pderiv j F)
def L3 (i j k : ℕ) (F : R) := 2*pderiv i F*L2 j k F - F*pderiv i (L2 j k F)

theorem L2_mul (i j : ℕ) (F G : R) :
    L2 i j (F*G) = L2 i j F*G^2 + L2 i j G*F^2 := by
  simp only [L2,pderiv_mul,map_add];ring

theorem L3_mul (i j k : ℕ) (F G : R) :
    L3 i j k (F*G) = L3 i j k F * G^3 + L3 i j k G * F^3 := by
  simp only [L3,L2_mul,pow_two,pderiv_mul,map_add];ring

def Rule (f : R → R) (d : ℕ) := ∀ F G, f (F*G) = f F*G^d + f G*F^d

theorem deriv_rule (i : ℕ) : Rule (pderiv i) 1 := by
  intro F G;rw [pderiv_mul,pow_one,pow_one,mul_comm F]

variable {f : R → R}
theorem Rule.one (hr : Rule f d) : f 1 = 0 := by
  have e := hr 1 1
  rw [one_pow,mul_one,mul_one,left_eq_add] at e
  exact e

variable {S : Type} [CommRing S] (π : R →+* S)

theorem Rule.unit_sum (hr : Rule f d) (h : ∀ x : RTree, IsUnit (π x.Q)) (l : Multiset RTree) :
    π (f (forest l)) = π (forest l)^d *
      (l.map fun x => π (f x.Q) * Ring.inverse (π x.Q)^d).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [hr.one]
  | cons x l ih =>
    rw [forest_cons,hr _ _,map_add,map_mul,map_mul,map_pow,map_pow,ih,map_mul,mul_pow,
      Multiset.map_cons,Multiset.sum_cons]
    have e := congrArg (fun y => y^d) (Ring.mul_inverse_cancel (π x.Q) (h x))
    rw [mul_pow,one_pow] at e
    conv_lhs => lhs; rw [← mul_one (π (f x.Q) * _),← e]
    ring

theorem Rule.matched (hr : Rule f d) (hu : ∀ x : RTree, IsUnit (π x.Q))
    (hg : IsUnit (π (forest (l+u)))) (hz : f (forest u) = 0) (hz' : f (forest v) = 0)
    (he : π (forest (l+u)) = π (forest (h+v)))
    (he' : π (f (forest (l+u))) = π (f (forest (h+v)))) :
    (l.map fun x => π (f x.Q)*Ring.inverse (π x.Q)^d).sum =
    (h.map fun x => π (f x.Q)*Ring.inverse (π x.Q)^d).sum := by
  have e (t w : Multiset RTree) (hw : f (forest w) = 0) :
      π (f (forest (t+w))) = π (forest (t+w))^d *
        (t.map fun x => π (f x.Q) * Ring.inverse (π x.Q)^d).sum := by
    rw [forest_add,hr _ _,hw,zero_mul,add_zero,map_mul,hr.unit_sum π hu,map_pow,map_mul,mul_pow]
    ring
  rw [e _ _ hz,e _ _ hz',← he] at he'
  exact (hg.pow d).mul_left_cancel he'


theorem Agree.Ltwo (h : Agree n F G) (i j : ℕ) :
    Agree (n-i-j) (L2 i j F) (L2 i j G) := by
  refine Agree.sub (Agree.mul ((h.pd i).mono (by omega)) ((h.pd j).mono (by omega)))
    (Agree.mul (h.mono (by omega)) (((h.pd j).pd i).mono (by omega)))

theorem Agree.Lthree (h : Agree n F G) (i j k : ℕ) :
    Agree (n-i-j-k) (L3 i j k F) (L3 i j k G) := by
  refine Agree.sub (Agree.mul ((Agree.refl _ _).mul ((h.pd i).mono (by omega)))
    ((h.Ltwo j k).mono (by omega)))
    (Agree.mul (h.mono (by omega)) (((h.Ltwo j k).pd i).mono (by omega)))

theorem L2_zero (e : pderiv j F = 0) (i : ℕ) : L2 i j F = 0 := by simp [L2,e]
theorem L3_zero (e : pderiv k F = 0) (i j : ℕ) : L3 i j k F = 0 := by simp [L3,L2_zero e]

theorem L2_linear (h : pderiv i (pderiv j F) = 0) :
    L2 i j F = pderiv i F * pderiv j F := by rw [L2,h,mul_zero,sub_zero]

theorem L3_linear (h : pderiv j (pderiv k F) = 0) (h' : pderiv i (pderiv k F) = 0)
    (h'' : pderiv i (pderiv j F) = 0) :
    L3 i j k F = 2*(pderiv i F * pderiv j F * pderiv k F) := by
  rw [L3,L2_linear h,pderiv_mul,h',h'']
  ring

theorem slope_zeroth (h : x.order = a) (hr : a < 2*r) (hi : r ≤ i) :
    pderiv i (slope r x) = 0 :=
  Connected.pderiv_of_degree ((slope_bound h r).trans_lt (by omega))

theorem Pair.win (q : Pair a m s l h u v) :
    Agree ((m-1)*a+s+1) (forest (l+u)) (forest (h+v)) := by
  rw [forest_add,forest_add];exact q.interval


structure Precision (n : ℕ) (π : R →+* S) : Prop where
  eq : ∀ {F G}, π F = π G ↔ Agree n F G
  unit : ∀ l, IsUnit (π (forest l))
  attach : ∀ x : RTree, IsUnit (π x.Q)

theorem precision (n : ℕ) : Precision (S:=Jet n) n (jet n).toRingHom :=
  ⟨fun {_ _} => jet_eq, jforest n, jQ n⟩

variable {π} (J : Precision n π)
include J
theorem Precision.log_row (q : Pair a m s l h u v) (hr : Rule f k)
    (hz : f (forest u) = 0) (hz' : f (forest v) = 0)
    (hn : n ≤ (m-1)*a+s+1)
    (he : Agree n (f (forest (l+u))) (f (forest (h+v)))) :
    (l.map fun x => π (f x.Q)*Ring.inverse (π x.Q) ^ k).sum =
    (h.map fun x => π (f x.Q)*Ring.inverse (π x.Q) ^ k).sum :=
  hr.matched π J.attach (J.unit _) hz hz' (J.eq.mpr (q.win.mono hn)) (J.eq.mpr he)

end StanleyM3.M3
end

-- === StanleyM3.M3.MatchedSums ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)
open Connected (pderiv_forest)
variable {S : Type} [CommRing S] {π : R →+* S} {f g : RTree → S}

def Match (l h : Multiset RTree) (f : RTree → S) := (l.map f).sum = (h.map f).sum

theorem Match.congr (e : Match l h f) (hh : ∀ x ∈ l+h, f x = g x) : Match l h g := by
  have hl : l.map f = l.map g :=
    Multiset.map_congr rfl fun x hx => hh _ (Multiset.mem_add.mpr (.inl hx))
  have hr : h.map f = h.map g :=
    Multiset.map_congr rfl fun x hx => hh _ (Multiset.mem_add.mpr (.inr hx))
  unfold Match at *
  rwa [← hl,← hr]

theorem Match.plus (e : Match l h f) (e' : Match l h g) :
    Match l h (fun x => f x + g x) := by
  unfold Match at *
  rw [Multiset.sum_map_add,Multiset.sum_map_add,e,e']

theorem Match.minus (e : Match l h f) (e' : Match l h g) :
    Match l h (fun x => f x - g x) := by
  unfold Match at *
  rw [Multiset.sum_map_sub,Multiset.sum_map_sub,e,e']

theorem scalar_sum (b : S) (l : Multiset RTree) (f : RTree → S) :
    (l.map (fun x => b*f x)).sum = b*(l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih => simpa [mul_add] using congrArg (b*f x + ·) ih

theorem Match.scale (e : Match l h f) (b : S) :
    Match l h (fun x => b*f x) := by
  unfold Match at *
  rw [scalar_sum,scalar_sum,e]

theorem Match.cancel {b : S} (hb : IsUnit b) (e : Match l h (fun x => b*f x)) :
    Match l h f := by
  unfold Match at *
  rw [scalar_sum,scalar_sum] at e
  exact hb.mul_left_cancel e

theorem two_unit (π : R →+* S) : IsUnit (2:S) := by
  simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map
    (π.comp (algebraMap ℚ R)))

def revQ (π : R →+* S) (x : RTree) := Ring.inverse (π x.Q)

variable (J : Precision n π) (q : Pair a m s l h u v)
include J q

theorem Precision.m1 (hc : Clear r u v) (hn : n+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x) * revQ π x) := by
  have H := J.log_row q (deriv_rule r)
    (pderiv_forest fun z hz => hc z (by simp [hz]))
    (pderiv_forest fun z hz => hc z (by simp [hz])) (by omega)
    ((q.win.pd r).mono (by omega))
  simpa only [pow_one,Match,slope,revQ] using H

theorem Precision.m2 (hc : Clear r u v) (hi : r ≤ i) (hw : a < 2*r)
    (hn : n+i+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope i x)*π (slope r x)*revQ π x^2) := by
  have hr : Rule (L2 i r) 2 := L2_mul i r
  refine Match.congr (J.log_row q hr
    (L2_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i)
    (L2_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i)
    (by omega) ((q.win.Ltwo i r).mono (by omega))) ?_
  intro z hz
  rw [L2_linear (show pderiv i (pderiv r z.Q) = 0 from slope_zeroth (q.maximal z hz) hw hi),map_mul]
  rfl

theorem Precision.m3 (hc : Clear r u v) (hi : r ≤ i) (hj : r ≤ j) (hw : a < 2*r)
    (hn : n+i+j+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope i x)*π (slope j x)*π (slope r x)*revQ π x^3) := by
  have hr : Rule (L3 i j r) 3 := L3_mul i j r
  apply Match.cancel (two_unit π)
  refine Match.congr (J.log_row q hr
    (L3_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i j)
    (L3_zero (pderiv_forest fun z hz => hc z (by simp [hz])) i j)
    (by omega) ((q.win.Lthree i j r).mono (by omega))) ?_
  intro z hz
  have e (p q' : ℕ) (hp : r ≤ p) (hq : r ≤ q') : pderiv p (pderiv q' z.Q) = 0 :=
    Connected.pderiv_of_degree ((slope_bound (q.maximal z hz) q').trans_lt (by omega))
  rw [L3_linear (e j r hj le_rfl) (e i r hi le_rfl) (e i j hi hj)]
  simp only [map_mul,map_ofNat,slope,revQ]
  ring

end StanleyM3.M3
end

end
