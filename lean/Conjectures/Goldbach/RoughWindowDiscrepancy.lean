import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace RoughParity

def single (q r : ℕ) : ℤ :=
  if r * r < q then 2 else if r * r = q then 1 else 0

def pair (full : Bool) (keep : ℕ → ℕ → Bool) (q r s : ℕ) : ℤ :=
  let d := r * s
  if q < d * s then 0
  else if d * d < q then (if full then -4 else 4)
  else if d * d = q then (if full then -5 else -1)
  else if full || decide (d ^ 5 < q ^ 3) || keep q d then
    if d * s < q then -6 else if r = s then -2 else -3
  else 0

def charges (full : Bool) (keep : ℕ → ℕ → Bool) (q : ℕ) : List ℕ → ℤ
  | [] => 0
  | r :: l => single q r + (l.map (pair full keep q r)).sum + charges full keep q l

def lastMark (q : ℕ) : List ℕ → ℤ
  | a :: b :: c :: _ => if a * b * c * c ≤ q then 24 else 0
  | _ => 0

def upper (keep : ℕ → ℕ → Bool) (q : ℕ) : ℤ :=
  charges false keep q q.primeFactorsList

def recover (q : ℕ) : ℤ :=
  charges true (fun _ _ => false) q q.primeFactorsList + lastMark q q.primeFactorsList

def loss (keep : ℕ → ℕ → Bool) (q : ℕ) : List ℕ → ℤ
  | [a, b, c] =>
    if a * b < c then 8
    else if decide ((a * b) ^ 5 < q ^ 3) || keep q (a * b) then 0 else 6
  | _ => 0

def cutoff (q d : ℕ) : Bool := decide (d ^ 125 ≤ q ^ 76)

lemma single_low {q r : ℕ} (h : r * r < q) : single q r = 2 := by
  simp [single, h]

lemma single_high {q r : ℕ} (h : q < r * r) : single q r = 0 := by
  simp [single, h.not_gt, h.ne']

lemma pair_off (full : Bool) (keep : ℕ → ℕ → Bool) {q r s : ℕ}
    (h : q < r * s * s) : pair full keep q r s = 0 := by
  simp [pair, h]

lemma grow_left {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : b < a * b := by
  simpa using Nat.mul_lt_mul_of_pos_right ha hb

lemma grow_right {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a < a * b := by
  simpa using Nat.mul_lt_mul_of_pos_left hb ha

lemma length_two (full : Bool) (keep : ℕ → ℕ → Bool) {q a b : ℕ}
    (ha : 1 < a) (hab : a ≤ b) (hq : q = a * b) :
    charges full keep q [a,b] = 2 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hp : q < a * b * b := by rw [hq]; exact grow_right (Nat.mul_pos ha0 hb0) (by omega)
  simp only [charges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pair_off full keep hp]
  rcases hab.eq_or_lt with h|h
  · subst b
    simp [single, hq]
  · rw [single_low (hq ▸ Nat.mul_lt_mul_of_pos_left h ha0),
      single_high (hq ▸ Nat.mul_lt_mul_of_pos_right h hb0)]
    norm_num

lemma pair_short {q x y : ℕ} (hq : q = x * y) (hx : 0 < x)
    (h : x ^ 2 < y ^ 3) : x ^ 5 < q ^ 3 := by
  calc
    x ^ 5 = x ^ 3 * x ^ 2 := by ring
    _ < x ^ 3 * y ^ 3 := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = q ^ 3 := by rw [hq, mul_pow]

lemma short_from_min {q a x y : ℕ} (hq : q = x * y) (hx : 0 < x)
    (ha : 0 < a) (hmin : a * a ≤ y) (h5 : q < a ^ 5) : x ^ 5 < q ^ 3 := by
  have hx3 : x < a ^ 3 := by
    apply (Nat.mul_lt_mul_right (show 0 < a * a by positivity)).mp
    calc
      x * (a * a) ≤ x * y := Nat.mul_le_mul_left x hmin
      _ = q := hq.symm
      _ < a ^ 3 * (a * a) := by convert h5 using 1; ring
  apply pair_short hq hx
  calc
    x ^ 2 < (a ^ 3) ^ 2 := Nat.pow_lt_pow_left hx3 (by decide)
    _ = (a * a) ^ 3 := by ring
    _ ≤ y ^ 3 := Nat.pow_le_pow_left hmin 3

lemma complement (full : Bool) (keep : ℕ → ℕ → Bool)
    {q a r s t u : ℕ} (hq : q = r * s * (t * u))
    (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s) (ht : a ≤ t) (hu : a ≤ u)
    (hs' : s < a * a) (hu' : u < a * a) (h5 : q < a ^ 5) :
    pair full keep q r s + pair full keep q t u = if full then -10 else -2 := by
  have hx : 0 < r * s := Nat.mul_pos (by omega) (by omega)
  have hy : 0 < t * u := Nat.mul_pos (by omega) (by omega)
  have hxy : q = t * u * (r * s) := hq.trans (Nat.mul_comm _ _)
  have hminx := Nat.mul_le_mul hr hs
  have hminy := Nat.mul_le_mul ht hu
  have hxq : r * s * s < q := by
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs' hminy) hx
  have hyq : t * u * u < q := by
    rw [hxy]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hu' hminx) hy
  have px := short_from_min hq hx ha hminy h5
  have py := short_from_min hxy hy ha hminx h5
  simp only [pair, hxq.not_gt, hyq.not_gt, hxq, hyq, px, py, decide_true, Bool.or_true,
    Bool.true_or, ite_true, ite_false]
  rcases lt_trichotomy (r * s) (t * u) with h|h|h
  · have h1 : r * s * (r * s) < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left h hx
    have h2 : q < t * u * (t * u) := by rw [hq]; exact Nat.mul_lt_mul_of_pos_right h hy
    cases full <;> norm_num [h1, h2.not_gt, h2.ne']
  · have h1 : r * s * (r * s) = q := by rw [hq, h]
    have h2 : t * u * (t * u) = q := by rw [hq, h]
    cases full <;> norm_num [h1, h2]
  · have h1 : q < r * s * (r * s) := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left h hx
    have h2 : t * u * (t * u) < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_right h hy
    cases full <;> norm_num [h1.not_gt, h1.ne', h2]

end RoughParity

namespace RoughParity

def rowLaw (q : ℕ) (l : List ℕ) : Prop :=
  ∀ (full : Bool) (keep : ℕ → ℕ → Bool),
    charges full keep q l + (if full then lastMark q l else 0) =
      1 + (-1 : ℤ) ^ l.length + (if full then 0 else loss keep q l)

lemma row_one {q a : ℕ} (ha : 1 < a) (hq : q = a) : rowLaw q [a] := by
  intro full keep
  have h : q < a * a := by rw [hq]; exact grow_left ha (by omega)
  simp [charges, single_high h, lastMark, loss]

lemma row_two {q a b : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hq : q = a * b) : rowLaw q [a,b] := by
  intro full keep
  rw [length_two full keep ha hab hq]
  norm_num [lastMark, loss]

lemma row_three {q a b c : ℕ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : Nat.Prime c) (hq : q = a * b * c) : rowLaw q [a,b,c] := by
  intro full keep
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := hc.pos
  have hab0 := Nat.mul_pos ha0 hb0
  have h1 : a * a < q := by
    rw [hq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left a hab) (grow_right hab0 hc.one_lt)
  have h2 : b * b < q := by
    rw [hq, Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left b hbc)
      (grow_left ha (Nat.mul_pos hb0 hc0))
  have hmark : q < a * b * c * c := by
    rw [hq]
    exact grow_right (Nat.mul_pos hab0 hc0) hc.one_lt
  have hne : a * b ≠ c := by
    intro h
    rcases hc.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with h'|h'
    · omega
    · have := grow_right ha0 (show 1 < b by omega)
      omega
  simp only [charges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    lastMark, hmark.not_ge, ite_false, List.length_cons, List.length_nil, single_low h1,
    single_low h2, loss]
  have hskip : b < c → pair full keep q a c = 0 := by
    intro h
    apply pair_off
    rw [hq, Nat.mul_assoc a b c, Nat.mul_assoc a c c]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hc0) ha0
  have hdrop : a < c → pair full keep q b c = 0 := by
    intro h
    apply pair_off
    rw [hq, Nat.mul_assoc, Nat.mul_comm a (b * c)]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hb0 hc0)
  rcases lt_or_gt_of_ne hne with h|h
  · have hbc' : b < c := lt_trans (grow_left ha hb0) h
    have h3 : q < c * c := by rw [hq]; exact Nat.mul_lt_mul_of_pos_right h hc0
    have hd : a * b * (a * b) < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left h hab0
    have hds : a * b * b < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hbc' hab0
    rw [hskip hbc', hdrop (by omega), single_high h3]
    cases full <;> norm_num [pair, h, hd, hds.not_gt]
  · have h3 : c * c < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_right h hc0
    have hd : q < a * b * (a * b) := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left h hab0
    rw [single_low h3]
    rcases hbc.eq_or_lt with he|hlt
    · subst c
      rcases hab.eq_or_lt with he'|hlt'
      · subst b
        cases full <;> norm_num [pair, ← hq, hd.not_gt, hd.ne', h.not_gt]
        split <;> norm_num
      · rw [hdrop hlt']
        cases full <;> norm_num [pair, ← hq, hd.not_gt, hd.ne', hlt'.ne, h.not_gt]
        split <;> norm_num
    · have hds : a * b * b < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left hlt hab0
      rw [hskip hlt, hdrop (by omega)]
      cases full <;> norm_num [pair, hds.not_gt, hd.not_gt, hd.ne', hds, h.not_gt]
      split <;> norm_num

lemma row_four {q a b c d : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hq : q = a * b * c * d) (h5 : q < a ^ 5) :
    rowLaw q [a,b,c,d] := by
  intro full keep
  have ha0 : 0 < a := by omega
  have hmin : a * a * a ≤ a * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul_left a hab) (by omega)
  have hd : d < a * a := by
    apply (Nat.mul_lt_mul_left (show 0 < a * a * a by positivity)).mp
    calc
      a * a * a * d ≤ a * b * c * d := Nat.mul_le_mul_right d hmin
      _ = q := hq.symm
      _ < a * a * a * (a * a) := by convert h5 using 1; ring
  have hmax : d * d < q := by
    rw [hq]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (lt_trans hd (grow_right (by positivity) ha)) hmin
  have hs : ∀ r, r ≤ d → single q r = 2 := fun _ h =>
    single_low (lt_of_le_of_lt (Nat.mul_le_mul h h) hmax)
  have hmark : a * b * c * c ≤ q := by rw [hq]; exact Nat.mul_le_mul_left _ hcd
  have hp := complement full keep (a := a) (q := q) (r := a) (s := b) (t := c) (u := d)
    (by rw [hq]; ring) ha0 le_rfl hab (by omega) (by omega) (by omega) hd h5
  have hq' := complement full keep (a := a) (q := q) (r := a) (s := c) (t := b) (u := d)
    (by rw [hq]; ring) ha0 le_rfl (by omega) hab (by omega) (by omega) hd h5
  have hr := complement full keep (a := a) (q := q) (r := a) (s := d) (t := b) (u := c)
    (by rw [hq]; ring) ha0 le_rfl (by omega) hab (by omega) hd (by omega) h5
  simp only [charges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    lastMark, hmark, ite_true, List.length_cons, List.length_nil, loss,
    hs a (by omega), hs b (by omega), hs c hcd, hs d le_rfl]
  cases full <;> norm_num at hp hq' hr ⊢ <;> omega

end RoughParity

namespace RoughParity

theorem on_rough {F : ℕ → List ℕ → Prop} {q : ℕ} (hq : 1 < q) (h5 : q < q.minFac^5)
    (h₁ : ∀ {q a : ℕ}, 1 < a → q = a → F q [a])
    (h₂ : ∀ {q a b : ℕ}, 1 < a → a ≤ b → q = a*b → F q [a,b])
    (h₃ : ∀ {q a b c : ℕ}, 1 < a → a ≤ b → b ≤ c → c.Prime → q = a*b*c → F q [a,b,c])
    (h₄ : ∀ {q a b c d : ℕ}, 1 < a → a ≤ b → b ≤ c → c ≤ d → q = a*b*c*d →
      q < a^5 → F q [a,b,c,d]) : F q q.primeFactorsList := by
  have hprod := (Nat.prod_primeFactorsList (show q ≠ 0 by omega)).symm
  have hpr : ∀ a ∈ q.primeFactorsList, Nat.Prime a :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  have hmin : ∀ a ∈ q.primeFactorsList, q.minFac ≤ a :=
    fun _ h => Nat.minFac_le_of_dvd (hpr _ h).two_le (Nat.dvd_of_mem_primeFactorsList h)
  have hlen : q.primeFactorsList.length < 5 := by
    by_contra! h
    exact h5.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos q) h).trans
      ((List.pow_length_le_prod _ _ hmin).trans hprod.ge))
  have hs := (Nat.primeFactorsList_sorted q).pairwise
  have hn := (Nat.primeFactorsList_ne_nil q).mpr hq
  cases hl : q.primeFactorsList with
  | nil => contradiction
  | cons a l =>
    have ha := (hpr a (by simp [hl])).one_lt
    have ha5 := h5.trans_le (Nat.pow_le_pow_left (hmin a (by simp [hl])) 5)
    rw [hl] at hprod hs hlen hpr
    cases l with
    | nil => exact h₁ ha (by simpa using hprod)
    | cons b l =>
      have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
      cases l with
      | nil => exact h₂ ha hab (by simpa using hprod)
      | cons c l =>
        have hs' := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ c := (List.pairwise_cons.mp hs').1 c (by simp)
        cases l with
        | nil =>
          exact h₃ ha hab hbc (hpr c (by simp)) (by simpa [Nat.mul_assoc] using hprod)
        | cons d l =>
          have hcd : c ≤ d :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1 d (by simp)
          cases l with
          | nil => exact h₄ ha hab hbc hcd (by simpa [Nat.mul_assoc] using hprod) ha5
          | cons _ _ => simp only [List.length_cons] at hlen; omega

theorem prime_list_law {q : ℕ} (hq : 1 < q) (h5 : q < q.minFac ^ 5) :
    rowLaw q q.primeFactorsList :=
  on_rough hq h5 row_one row_two row_three row_four

theorem exact_value {q : ℕ} (hq : 1 < q) (h5 : q < q.minFac ^ 5) :
    recover q = 1 + ArithmeticFunction.liouville q := by
  rw [ArithmeticFunction.liouville_apply (show q ≠ 0 by omega),
    ArithmeticFunction.cardFactors_apply]
  simpa [recover] using prime_list_law hq h5 true (fun _ _ => false)

theorem upper_value (keep : ℕ → ℕ → Bool) {q : ℕ} (hq : 1 < q) (h5 : q < q.minFac ^ 5) :
    upper keep q = 1 + ArithmeticFunction.liouville q + loss keep q q.primeFactorsList := by
  rw [ArithmeticFunction.liouville_apply (show q ≠ 0 by omega),
    ArithmeticFunction.cardFactors_apply]
  simpa [upper] using prime_list_law hq h5 false keep

theorem loss_nonneg (keep : ℕ → ℕ → Bool) (q : ℕ) (l : List ℕ) : 0 ≤ loss keep q l := by
  unfold loss
  split
  · split
    · norm_num
    · split <;> norm_num
  · exact le_rfl

theorem bound (keep : ℕ → ℕ → Bool) {q : ℕ} (hq : 1 < q) (h5 : q < q.minFac ^ 5) :
    1 + ArithmeticFunction.liouville q ≤ upper keep q := by
  rw [upper_value keep hq h5]
  exact le_add_of_nonneg_right (loss_nonneg _ _ _)

theorem support_upper (q r s : ℕ) (hq : 1 < q) (hp : pair false cutoff q r s ≠ 0) :
    (r * s) ^ 125 ≤ q ^ 76 := by
  by_contra! h
  have hh : q ^ 3 < (r * s) ^ 5 := by
    by_contra! h'
    have h'' := Nat.pow_le_pow_left h' 25
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h''
    exact h.not_ge (h''.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq2 : q < (r * s) ^ 2 := by
    by_contra! he
    have hd : r * s ≤ q := by
      by_cases hg : r * s = 0
      · omega
      exact (Nat.pow_one (r * s)).symm.le.trans
        ((Nat.pow_le_pow_right (by omega) (show 1 ≤ 2 by decide)).trans he)
    apply hh.not_ge
    calc
      (r * s) ^ 5 = ((r * s) ^ 2) ^ 2 * (r * s) := by ring
      _ ≤ q ^ 2 * q := Nat.mul_le_mul (Nat.pow_le_pow_left he 2) hd
      _ = q ^ 3 := by ring
  rw [pow_two] at hq2
  exact hp (by simp [pair, cutoff, hq2.not_gt, hq2.ne', hh.not_gt, h.not_ge])

theorem support_full (q r s : ℕ) (hrs : r ≤ s)
    (hp : pair true (fun _ _ => false) q r s ≠ 0) :
    (r * s) ^ 3 ≤ q ^ 2 := by
  have h : r * s * s ≤ q := by
    by_contra! h
    exact hp (pair_off _ _ h)
  calc
    (r * s) ^ 3 = (r * s) ^ 2 * (r * s) := by ring
    _ ≤ (r * s) ^ 2 * (s * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrs)
    _ = (r * s * s) ^ 2 := by ring
    _ ≤ q ^ 2 := Nat.pow_le_pow_left h 2

theorem support_three {q a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : a * b * c * c ≤ q) : (a * b * c) ^ 4 ≤ q ^ 3 := by
  have h' : a * b * c ≤ c ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hab.trans hbc) hbc)
  calc
    (a * b * c) ^ 4 = (a * b * c) ^ 3 * (a * b * c) := by ring
    _ ≤ (a * b * c) ^ 3 * c ^ 3 := Nat.mul_le_mul_left _ h'
    _ = (a * b * c * c) ^ 3 := by ring
    _ ≤ q ^ 3 := Nat.pow_le_pow_left h 3

def candidates (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
    1 < N-p ∧ N < (N-p).minFac ^ 5)

noncomputable def pairTotal (N : ℕ) : ℝ :=
  ∑ p ∈ candidates N, (upper cutoff (N-p) : ℝ)

noncomputable def missed (N : ℕ) : ℝ :=
  ∑ p ∈ candidates N, (loss cutoff (N-p) (N-p).primeFactorsList : ℝ)

theorem exact_total (N : ℕ) :
    pairTotal N = ((candidates N).card : ℝ) +
      (∑ p ∈ candidates N, (ArithmeticFunction.liouville (N-p) : ℝ)) + missed N := by
  have hsum : ((candidates N).card : ℝ) = ∑ _ ∈ candidates N, (1 : ℝ) := by simp
  unfold pairTotal missed
  rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_, _, _, _, hq, h5⟩ := Finset.mem_filter.mp hp
  rw [upper_value cutoff hq (lt_of_le_of_lt (Nat.sub_le _ _) h5)]
  push_cast
  rfl

theorem total_bound (N : ℕ) :
    ∑ p ∈ candidates N, (ArithmeticFunction.liouville (N-p) : ℝ) ≤
      pairTotal N - ((candidates N).card : ℝ) := by
  have h : 0 ≤ missed N := by
    unfold missed
    apply Finset.sum_nonneg
    intro p _
    exact_mod_cast loss_nonneg cutoff (N-p) (N-p).primeFactorsList
  rw [exact_total]
  linarith

def Needed : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 2/5 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    pairTotal N ≤ (7/5-η) * ((candidates N).card : ℝ)

theorem of_needed (h : Needed) :
    let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧
      3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ∃ η : ℝ, 0 < η ∧ η < 2/5 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (C N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) ≤
        (2/5-η)*((C N).card : ℝ) := by
  obtain ⟨η,hη,hη',N₀,hN⟩ := h
  refine ⟨η,hη,hη',N₀,?_⟩
  intro N h0 he
  apply (total_bound N).trans
  change pairTotal N - ((candidates N).card : ℝ) ≤ (2/5-η)*((candidates N).card : ℝ)
  linarith only [hN N h0 he]

end RoughParity

open Finset
namespace RoughParity.Columns

def price (a b : ℕ) : ℤ := if a = b then 2 else 4

def low (a b c : ℕ) : ℤ :=
  if a = b then (if b = c then 3 else 9) else (if b = c then 6 else 14)

def high (a b c : ℕ) : ℤ :=
  if a = b then (if b = c then 6 else 14) else (if b = c then 14 else 24)

def entry (q : ℕ) : List ℕ → ℤ
  | [] => -1
  | [a] => if a*a ≤ q then 2 else 0
  | [a,b] =>
    let d := a*b
    if q < d*b then 0 else
      -(price a b) - (if d*b < q ∧ q ≤ d*d then 1 else 0)
        - (if d*b < q ∧ q < d*d then 1 else 0)
  | [a,b,c] =>
    if q < a*b*c*c then 0 else if q = a*b*c*c then low a b c else high a b c
  | _ => 0

def parts (l : List ℕ) := l.sublists.toFinset

def total (q : ℕ) (l : List ℕ) := ∑ t ∈ parts l, entry q t

theorem cons_parts (a : ℕ) (l : List ℕ) :
    parts (a::l) = parts l ∪ (parts l).image (a :: ·) := by
  ext u
  simp only [parts,List.mem_toFinset,List.mem_sublists,List.sublist_cons_iff,
    mem_union,mem_image]
  exact or_congr_right ⟨fun ⟨r,h,t⟩ => ⟨r,t,h.symm⟩,fun ⟨r,t,h⟩ => ⟨r,h.symm,t⟩⟩

theorem nil_parts : parts [] = {[]} := by simp [parts]

theorem sum_parts {q : ℕ} (hq : 0 < q) (w : List ℕ → ℤ) :
    ∑ d ∈ q.divisors, w d.primeFactorsList =
      ∑ t ∈ parts q.primeFactorsList, w t := by
  have he : q.divisors.image Nat.primeFactorsList = parts q.primeFactorsList := by
    ext l
    simp only [mem_image, parts,List.mem_toFinset,List.mem_sublists]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact Nat.primeFactorsList_sublist_of_dvd (Nat.mem_divisors.mp hd).1 hq.ne'
    · intro hl
      have hp : ∀ p ∈ l, Nat.Prime p :=
        fun _ h => Nat.prime_of_mem_primeFactorsList (hl.subset h)
      have hperm := Nat.primeFactorsList_unique (n := l.prod) rfl hp
      have hs := (Nat.primeFactorsList_sorted q).pairwise.sublist hl
      have ht := (Nat.primeFactorsList_sorted l.prod).pairwise
      refine ⟨l.prod, Nat.mem_divisors.mpr ⟨?_,hq.ne'⟩,?_⟩
      · exact hl.prod_dvd_prod.trans (dvd_of_eq (Nat.prod_primeFactorsList hq.ne'))
      · exact (List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hs ht hperm).symm
  have hinj : Set.InjOn Nat.primeFactorsList ↑q.divisors := by
    intro i hi j hj hij
    have h₁ : 0 < i := Nat.pos_of_mem_divisors hi
    have h₂ : 0 < j := Nat.pos_of_mem_divisors hj
    calc
      i = i.primeFactorsList.prod := (Nat.prod_primeFactorsList h₁.ne').symm
      _ = j.primeFactorsList.prod := by rw [hij]
      _ = j := Nat.prod_primeFactorsList h₂.ne'
  rw [← he, sum_image hinj]

theorem divisor_table {q : ℕ} (hq : 0 < q) :
    ∑ d ∈ q.divisors, entry q d.primeFactorsList = total q q.primeFactorsList :=
  sum_parts hq (entry q)

theorem one_low {q r : ℕ} (h : r*r ≤ q) : entry q [r] = 2 := by simp [entry,h]
theorem one_high {q r : ℕ} (h : q < r*r) : entry q [r] = 0 := by simp [entry,h.not_ge]
theorem two_off {q r s : ℕ} (h : q < r*s*s) : entry q [r,s] = 0 := by simp [entry,h]
theorem three_off {q r s t : ℕ} (h : q < r*s*t*t) : entry q [r,s,t] = 0 := by simp [entry,h]

theorem paired {q a r s t u : ℕ} (hq : q = r*s*(t*u))
    (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s) (ht : a ≤ t) (hu : a ≤ u)
    (hs' : s < a*a) (hu' : u < a*a) :
    entry q [r,s] + entry q [t,u] = -price r s - price t u - 2 := by
  have hx : 0 < r*s := Nat.mul_pos (by omega) (by omega)
  have hy : 0 < t*u := Nat.mul_pos (by omega) (by omega)
  have hq' := hq.trans (Nat.mul_comm _ _)
  have hp : r*s*s < q := by
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_left (hs'.trans_le (Nat.mul_le_mul ht hu)) hx
  have hv : t*u*u < q := by
    rw [hq']
    exact Nat.mul_lt_mul_of_pos_left (hu'.trans_le (Nat.mul_le_mul hr hs)) hy
  simp only [entry,hp.not_gt,hv.not_gt,hp,hv,ite_false,true_and]
  rcases lt_trichotomy (r*s) (t*u) with h|h|h
  · have h₁ : r*s*(r*s) < q := by rw [hq]; exact Nat.mul_lt_mul_of_pos_left h hx
    have h₂ : q < t*u*(t*u) := by rw [hq]; exact Nat.mul_lt_mul_of_pos_right h hy
    split_ifs <;> omega
  · have h₁ : r*s*(r*s) = q := by rw [hq,h]
    have h₂ : t*u*(t*u) = q := by rw [hq,h]
    split_ifs <;> omega
  · have h₁ : t*u*(t*u) < q := by rw [hq']; exact Nat.mul_lt_mul_of_pos_left h hy
    have h₂ : q < r*s*(r*s) := by rw [hq']; exact Nat.mul_lt_mul_of_pos_right h hx
    split_ifs <;> omega

end RoughParity.Columns

open Finset
namespace RoughParity.Columns

theorem add_column (q : ℕ) (s : Finset (List ℕ)) (l : List ℕ) :
    ∑ x ∈ insert l s, entry q x = (if l ∈ s then 0 else entry q l) +
      ∑ x ∈ s, entry q x := by
  by_cases h : l ∈ s
  · rw [insert_eq_of_mem h,ite_eq_left h,zero_add]
  · rw [sum_insert h,ite_eq_right h]

lemma different (a b : ℕ) (h : a ≠ b) : (a = b) = False := eq_false h

lemma empty_entry (q : ℕ) : entry q [] = -1 := rfl
lemma long_entry (q a b c d : ℕ) : entry q [a,b,c,d] = 0 := rfl

theorem total_one {q a : ℕ} (ha : 1 < a) (hq : q = a) :
    total q [a] = -1 := by
  have h : q < a*a := by rw [hq]; exact grow_left ha (by omega)
  simp [total,cons_parts,nil_parts,entry,h.not_ge]

theorem total_two {q a b : ℕ} (ha : 1 < a) (hab : a ≤ b) (hq : q = a*b) :
    total q [a,b] = 1 := by
  have h₁ : a*a ≤ q := by rw [hq]; exact Nat.mul_le_mul_left _ hab
  have h₂ : q < a*b*b := by
    rw [hq]
    exact grow_right (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h₃ : a < b → q < b*b := by
    intro h
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_right h (by omega)
  rcases hab.eq_or_lt with h|h
  · subst b
    simp [total,cons_parts,nil_parts,entry,h₁,h₂]
  · have h₄ := h₃ h
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq]
    simp [entry,h₁,h₂,h₄.not_ge,h.ne']

theorem total_three {q a b c : ℕ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : Nat.Prime c) (hq : q = a*b*c) : total q [a,b,c] = -1 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := hc.pos
  have hab0 := Nat.mul_pos ha0 hb0
  have h₁ : a*a < q := by
    rw [hq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left a hab) (grow_right hab0 hc.one_lt)
  have h₂ : b*b < q := by
    rw [hq, Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left b hbc)
      (grow_left ha (Nat.mul_pos hb0 hc0))
  have hne : a*b ≠ c := by
    intro h
    rcases hc.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with h'|h'
    · omega
    · have := grow_right ha0 (show 1 < b by omega)
      omega
  have h₃ := three_off (show q < a*b*c*c by
    rw [hq]
    exact grow_right (Nat.mul_pos hab0 hc0) hc.one_lt)
  have hoff₁ (h : b < c) : entry q [a,c] = 0 := by
    apply two_off
    rw [hq, Nat.mul_assoc a b c, Nat.mul_assoc a c c]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hc0) ha0
  have hoff₂ (h : a < c) : entry q [b,c] = 0 := by
    apply two_off
    rw [hq, show b*c*c = c*b*c by ring]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hb0) hc0
  have hpair : entry q [a,b] =
      -price a b - (if b < c ∧ c < a*b then 2 else 0) := by
    have hleft : a*b*b ≤ q := by rw [hq]; exact Nat.mul_le_mul_left _ hbc
    have hlt : a*b*b < q ↔ b < c := by rw [hq, Nat.mul_lt_mul_left hab0]
    have hd : q < a*b*(a*b) ↔ c < a*b := by rw [hq, Nat.mul_lt_mul_left hab0]
    have he : q ≤ a*b*(a*b) ↔ c < a*b := by
      rw [hq,← not_lt,Nat.mul_lt_mul_left hab0]
      omega
    simp only [entry,hleft.not_gt,ite_false,hlt,hd,he]
    split <;> omega
  have hc' : entry q [c] = if c < a*b then 2 else 0 := by
    have h : c*c ≤ q ↔ c < a*b := by rw [hq,← not_lt,Nat.mul_lt_mul_right hc0]; omega
    simp [entry,h]
  have h₄ := one_low h₁.le
  have h₅ := one_low h₂.le
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,empty_entry,h₃,hoff₁,hoff₂,hpair,price,h₄,h₅,hc'] <;>
    split_ifs <;> omega

end RoughParity.Columns

open Finset
namespace RoughParity.Columns

set_option maxHeartbeats 2500000 in
theorem total_four {q a b c d : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hq : q = a*b*c*d) (h5 : q < a^5) :
    total q [a,b,c,d] = 1 := by
  have ha0 : 0 < a := by omega
  have hmin : a*a*a ≤ a*b*c :=
    Nat.mul_le_mul (Nat.mul_le_mul_left a hab) (by omega)
  have hd : d < a*a := by
    apply (Nat.mul_lt_mul_left (show 0 < a*a*a by positivity)).mp
    calc
      a*a*a*d ≤ a*b*c*d := Nat.mul_le_mul_right d hmin
      _ = q := hq.symm
      _ < a*a*a*(a*a) := by convert h5 using 1; ring
  have hmax : d*d < q := by
    rw [hq]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (lt_trans hd (grow_right (by positivity) ha)) hmin
  have hs (r : ℕ) (hr : r ≤ d) : entry q [r] = 2 :=
    one_low ((Nat.mul_le_mul hr hr).trans hmax.le)
  have hx := paired (a := a) (q := q) (r := a) (s := b) (t := c) (u := d)
    (by rw [hq]; ring) ha0 le_rfl hab (by omega) (by omega) (by omega) hd
  have hy := paired (a := a) (q := q) (r := a) (s := c) (t := b) (u := d)
    (by rw [hq]; ring) ha0 le_rfl (by omega) hab (by omega) (by omega) hd
  have hz := paired (a := a) (q := q) (r := a) (s := d) (t := b) (u := c)
    (by rw [hq]; ring) ha0 le_rfl (by omega) hab (by omega) hd (by omega)
  have hab0 : 0 < a*b := Nat.mul_pos ha0 (by omega)
  have h₁ (h : c < d) : entry q [a,b,d] = 0 := by
    apply three_off
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h hab0) (by omega)
  have h₂ (h : b < d) : entry q [a,c,d] = 0 := by
    apply three_off
    rw [hq,show a*b*c*d = a*c*b*d by ring]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos ha0 (by omega))) (by omega)
  have h₃ (h : a < d) : entry q [b,c,d] = 0 := by
    apply three_off
    rw [hq,show a*b*c*d = b*c*a*d by ring]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by omega) (by omega))) (by omega)
  have ht : entry q [a,b,c] = if c = d then low a b c else high a b c := by
    have h₄ : a*b*c*c ≤ q := by rw [hq]; exact Nat.mul_le_mul_left _ hcd
    have h₅ : q = a*b*c*c ↔ c = d := by
      rw [hq, Nat.mul_right_inj (show a*b*c ≠ 0 by exact
        (Nat.mul_pos hab0 (by omega)).ne'),eq_comm]
    simp only [entry,h₄.not_gt,ite_false,h₅]
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    rcases hcd.eq_or_lt with rfl|hcd' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,empty_entry,long_entry,h₁,h₂,h₃,ht,hs,low,high] <;>
    simp (disch := omega) [different,price] at hx hy hz <;> omega

end RoughParity.Columns

open Finset
namespace RoughParity.Columns

theorem total_formula {q : ℕ} (hq : 1 < q) (hf : q < q.minFac^5) :
    total q q.primeFactorsList = (-1:ℤ) ^ q.primeFactorsList.length := by
  apply on_rough (F := fun n l => total n l = (-1:ℤ)^l.length) hq hf
  · intro n a ha hn
    simpa using total_one ha hn
  · intro n a b ha hab hn
    simpa using total_two ha hab hn
  · intro n a b c ha hab hbc hc hn
    simpa using total_three ha hab hbc hc hn
  · intro n a b c d ha hab hbc hcd hn h5
    simpa using total_four ha hab hbc hcd hn h5

theorem recover_once {q : ℕ} (hq : 1 < q) (hf : q < q.minFac^5) :
    ∑ d ∈ q.divisors, entry q d.primeFactorsList = ArithmeticFunction.liouville q := by
  rw [divisor_table (by omega), total_formula hq hf, ArithmeticFunction.liouville_apply
    (by omega),ArithmeticFunction.cardFactors_apply]

theorem small_index {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (hne : entry q d.primeFactorsList ≠ 0) : d^4 ≤ q^3 := by
  have hdq := Nat.le_of_dvd hq hd
  have hp := Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd hq).ne'
  have hs := (Nat.primeFactorsList_sorted d).pairwise
  cases hl : d.primeFactorsList with
  | nil =>
    rw [hl] at hp
    simp only [List.prod_nil] at hp
    rw [← hp,one_pow]
    exact Nat.one_le_pow _ _ hq
  | cons a l =>
    rw [hl] at hp hs hne
    cases l with
    | nil =>
      simp only [List.prod_cons,List.prod_nil,mul_one] at hp
      have hv : a*a ≤ q := by
        by_contra! h
        exact hne (one_high h)
      rw [← hp]
      calc
        a^4 = (a*a)^2 := by ring
        _ ≤ q^2 := Nat.pow_le_pow_left hv 2
        _ ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
    | cons b l =>
      have hab := (List.pairwise_cons.mp hs).1 b (by simp)
      cases l with
      | nil =>
        simp only [List.prod_cons,List.prod_nil,mul_one] at hp
        have hv : a*b*b ≤ q := by
          by_contra! h
          exact hne (two_off h)
        have he : d^3 ≤ q^2 := by
          rw [← hp]
          calc
            (a*b)^3 = (a*b)^2*(a*b) := by ring
            _ ≤ (a*b)^2*(b*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab)
            _ = (a*b*b)^2 := by ring
            _ ≤ q^2 := Nat.pow_le_pow_left hv 2
        rw [pow_succ,pow_succ q]
        exact Nat.mul_le_mul he hdq
      | cons c l =>
        have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
        cases l with
        | nil =>
          simp only [List.prod_cons,List.prod_nil,mul_one,← Nat.mul_assoc] at hp
          have ht : a*b*c*c ≤ q := by
            by_contra! h
            exact hne (three_off h)
          rw [← hp]
          exact support_three hab hbc ht
        | cons e l => exact (hne rfl).elim

def levels (N : ℕ) := (Icc 1 N).filter fun d => d^4 ≤ N^3

theorem to_levels {q N : ℕ} (hq : 1 < q) (hf : q < q.minFac^5) (hn : q ≤ N) :
    ∑ d ∈ levels N, (if d ∣ q then entry q d.primeFactorsList else 0) =
      ArithmeticFunction.liouville q := by
  have h₀ : 0 < q := by omega
  rw [← sum_filter, ← recover_once hq hf]
  apply sum_subset_zero_on_sdiff
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,h₀.ne'⟩
  · intro d hd
    obtain ⟨hdiv,hnot⟩ := mem_sdiff.mp hd
    by_contra hne
    have h := (Nat.mem_divisors.mp hdiv).1
    apply hnot
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hdiv, (Nat.le_of_dvd h₀ h).trans hn⟩,
      (small_index h₀ h hne).trans (Nat.pow_le_pow_left hn 3)⟩,h⟩
  · intro _ _
    rfl

end RoughParity.Columns

open Finset
noncomputable section
namespace RoughParity.Columns

def slice (s : Finset ℕ) (w : ℕ → ℝ) (a b : ℕ) :=
  ∑ q ∈ s, if a ≤ q ∧ q ≤ b then w q else 0

def oneColumn (s : Finset ℕ) (w : ℕ → ℝ) (l : List ℕ) :=
  ∑ q ∈ s, (entry q l:ℝ) * w q

lemma price_bound (a b : ℕ) : |(price a b:ℝ)| ≤ 4 := by
  unfold price
  split <;> norm_num

lemma cap_bound (a b c : ℕ) :
    |(low a b c:ℝ)| + |(high a b c:ℝ) - (low a b c:ℝ)| ≤ 24 := by
  unfold low high
  split_ifs <;> norm_num

theorem two_slices {s : Finset ℕ} {N : ℕ}
    (hs : s ⊆ Icc 1 N) (w : ℕ → ℝ) (a b : ℕ) :
    oneColumn s w [a,b] =
      -(price a b:ℝ)*slice s w (a*b*b) N -
      slice s w (a*b*b+1) (a*b*(a*b)) - slice s w (a*b*b+1) (a*b*(a*b)-1) := by
  unfold oneColumn slice
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
  simp only [entry]
  split_ifs with h h' h'' h''' h'''' <;> first | omega | (push_cast; ring)

theorem three_slices {s : Finset ℕ} {N : ℕ}
    (hs : s ⊆ Icc 1 N) (w : ℕ → ℝ) (a b c : ℕ) :
    oneColumn s w [a,b,c] =
      (low a b c:ℝ)*slice s w (a*b*c*c) N +
      ((high a b c:ℝ)-(low a b c:ℝ))*slice s w (a*b*c*c+1) N := by
  unfold oneColumn slice
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
  simp only [entry]
  split_ifs <;> first | omega | (push_cast; ring)

theorem column_bound {s : Finset ℕ} {N : ℕ} {w : ℕ → ℝ} {V : ℝ}
    (hs : s ⊆ Icc 1 N) (hw : ∀ a b, |slice s w a b| ≤ V) (l : List ℕ) :
    |oneColumn s w l| ≤ 24*V := by
  have hv := (abs_nonneg _).trans (hw 1 N)
  cases l with
  | nil =>
    have he : oneColumn s w [] = -slice s w 1 N := by
      unfold oneColumn slice
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun q hq => by simp [entry,mem_Icc.mp (hs hq)])
    rw [he, abs_neg]
    linarith only [hw 1 N,hv]
  | cons a l =>
    cases l with
    | nil =>
      have he : oneColumn s w [a] = 2*slice s w (a*a) N := by
        unfold oneColumn slice
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        by_cases h : a*a ≤ q <;> simp [entry,h,(mem_Icc.mp (hs hq)).2]
      rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [hw (a*a) N,hv]
    | cons b l =>
      cases l with
      | nil =>
        rw [two_slices hs]
        refine (abs_sub _ _).trans ?_
        have hh := abs_sub (-(price a b:ℝ)*slice s w (a*b*b) N)
          (slice s w (a*b*b+1) (a*b*(a*b)))
        rw [abs_mul, abs_neg] at hh
        have hmul := mul_le_mul (price_bound a b) (hw (a*b*b) N) (abs_nonneg _)
          (show (0:ℝ) ≤ 4 by norm_num)
        linarith only [hh,hmul,hw (a*b*b+1) (a*b*(a*b)),hw (a*b*b+1) (a*b*(a*b)-1),hv]
      | cons c l =>
        cases l with
        | nil =>
          rw [three_slices hs]
          apply (abs_add_le _ _).trans
          rw [abs_mul,abs_mul]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_bound a b c) hv)
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hw _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hw _ _) (abs_nonneg _))
        | cons d l =>
          have he : oneColumn s w (a::b::c::d::l) = 0 := by simp [oneColumn,entry]
          rw [he,abs_zero]
          positivity

def restricted (d : ℕ) (w : ℕ → ℝ) (q : ℕ) := if d ∣ q then w q else 0

def scores (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : Finset ℝ :=
  insert 0 (((range (N+1)) ×ˢ (range (N+1))).image
    (fun ab => |slice s (restricted d w) ab.1 ab.2|))

def radius (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  (scores N s w d).max' ⟨0,mem_insert_self _ _⟩

def discrepancy (N : ℕ) (s : Finset ℕ) (w w' : ℕ → ℝ) :=
  ∑ d ∈ levels N, radius N s (w-w') d

def signedSum (s : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ q ∈ s, (ArithmeticFunction.liouville q:ℝ)*w q

lemma radius_covers {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Icc 1 N)
    (w : ℕ → ℝ) (d a b : ℕ) : |slice s (restricted d w) a b| ≤ radius N s w d := by
  apply le_max'
  by_cases ha : a ≤ N
  · refine mem_insert_of_mem (mem_image.mpr ⟨(a,min b N),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_range.mpr (by simp)⟩,?_⟩)
    congr 1
    apply sum_congr rfl
    intro q hq
    simp [(mem_Icc.mp (hs hq)).2]
  · have he : slice s (restricted d w) a b = 0 := by
      apply sum_eq_zero
      intro q hq
      have h := (mem_Icc.mp (hs hq)).2
      simp [show ¬a ≤ q by omega]
    rw [he,abs_zero]
    exact mem_insert_self _ _

theorem read_sum {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Icc 1 N)
    (hr : ∀ q ∈ s, 1 < q ∧ q < q.minFac^5) (w : ℕ → ℝ) :
    signedSum s w = ∑ d ∈ levels N, oneColumn s (restricted d w) d.primeFactorsList := by
  unfold signedSum oneColumn
  rw [sum_comm (s := levels N)]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h₁,h₂⟩ := hr q hq
  rw [← to_levels h₁ h₂ (mem_Icc.mp (hs hq)).2,Int.cast_sum,sum_mul]
  exact sum_congr rfl (fun d _ => by by_cases h : d ∣ q <;> simp [restricted,h])

theorem stable {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Icc 1 N)
    (hr : ∀ q ∈ s, 1 < q ∧ q < q.minFac^5) (w w' : ℕ → ℝ) :
    |signedSum s w - signedSum s w'| ≤ 24 * discrepancy N s w w' := by
  have hdiff : signedSum s w - signedSum s w' = signedSum s (w-w') := by
    simp only [signedSum,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hdiff,read_sum hs hr]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold discrepancy
  rw [mul_sum]
  exact sum_le_sum fun d _ => column_bound hs (radius_covers hs (w-w') d) _

def roughSet (N : ℕ) := (Icc 1 N).filter fun q =>
  N < 3*q ∧ 3*q < 2*N ∧ 1 < q ∧ N < q.minFac^5

theorem at_three_quarters (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      24 * discrepancy N (roughSet N) w w' := by
  apply stable (filter_subset _ _)
  intro q hq
  obtain ⟨h,_,_,h₁,h₂⟩ := mem_filter.mp hq
  exact ⟨h₁,(mem_Icc.mp h).2.trans_lt h₂⟩

end RoughParity.Columns
end

open Finset
namespace RoughParity.Sharp

structure Cuts (N : ℕ) where
  z : ℕ
  f : ℕ
  g : ℕ
  hz : 2 ≤ z
  hf : 2 ≤ f
  hmin : ∀ r : ℕ, 2 ≤ r → N < r^5 → z ≤ r
  hcap : 16*N ≤ 81*f^4
  hsmall : z ≤ 5 → f ≤ z
  hlow : ∀ r : ℕ, 2 ≤ r → r < f → 81*r^4 < 16*N
  hfg : 5 < z → f ≤ g
  hgg : g ≤ z*z
  hmax : 2*N ≤ 3*z*g^2
  hsep : ∀ r : ℕ, 5 < z → r < g → 6*r^2 ≤ N

theorem cuts_exist (N : ℕ) : Nonempty (Cuts N) := by
  have exz : ∃ z : ℕ, 2 ≤ z ∧ N < z^5 := by
    refine ⟨N+2, by omega, ?_⟩
    have h := Nat.pow_le_pow_right (show 0 < N+2 by omega) (show 1 ≤ 5 by decide)
    rw [pow_one] at h
    omega
  let z := Nat.find exz
  obtain ⟨hz,h₀⟩ := Nat.find_spec exz
  change 2 ≤ z at hz
  change N < z^5 at h₀
  have cut (r : ℕ) (hr : z ≤ r) (h : z ≤ 5 ∨ z*z ≤ r) : 16*N ≤ 81*r^4 := by
    apply le_trans (Nat.mul_le_mul_left 16 h₀.le)
    rcases h with h|h
    · have h' : 16*z ≤ 81 := by omega
      calc
        16*z^5 = (16*z)*z^4 := by ring
        _ ≤ 81*r^4 := Nat.mul_le_mul h' (Nat.pow_le_pow_left hr 4)
    · have h' : z^5 ≤ z^8 := Nat.pow_le_pow_right (by omega) (by decide)
      have hr' := Nat.pow_le_pow_left h 4
      rw [show (z*z)^4=z^8 by ring] at hr'
      omega
  have hf₀ : z ≤ z*z := by simpa using Nat.mul_le_mul_left z (show 1 ≤ z by omega)
  have exf : ∃ f : ℕ, 2 ≤ f ∧ 16*N ≤ 81*f^4 :=
    ⟨z*z,hz.trans hf₀,cut _ hf₀ (Or.inr le_rfl)⟩
  have exg : ∃ g : ℕ, 2*N ≤ 3*z*g^2 := by
    refine ⟨z*z,?_⟩
    rw [show 3*z*(z*z)^2 = 3*z^5 by ring]
    omega
  let f := Nat.find exf
  let g := Nat.find exg
  have hg : 2*N ≤ 3*z*g^2 := Nat.find_spec exg
  refine ⟨⟨z,f,g,hz,(Nat.find_spec exf).1,fun r h k => Nat.find_min' exz ⟨h,k⟩,
    (Nat.find_spec exf).2,fun h => Nat.find_min' exf ⟨hz,cut z le_rfl (Or.inl h)⟩,
    ?_,?_,?_,hg,?_⟩⟩
  · intro r hr h
    exact lt_of_not_ge (fun hu => Nat.find_min exf h ⟨hr,hu⟩)
  · intro h
    have hn : (z-1)^5 ≤ N := le_of_not_gt fun hu =>
      Nat.find_min exz (show z-1 < z by omega) ⟨by omega,hu⟩
    have h₁ : 3*z*z^2 ≤ 2*N := by
      have hy := Nat.pow_le_pow_left (show z ≤ 2*(z-1) by omega) 3
      have h₂ : 12 ≤ (z-1)^2 :=
        (show 12 ≤ 5^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2)
      have h₃ := Nat.mul_le_mul_left ((z-1)^3) h₂
      rw [← pow_add] at h₃
      rw [show 3*z*z^2 = 3*z^3 by ring]
      rw [mul_pow] at hy
      norm_num at hy h₃
      omega
    have hzg : z ≤ g := by
      by_contra! hlt
      exact (h₁.trans hg).not_gt
        (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) (by omega))
    apply Nat.find_min' exf
    refine ⟨hz.trans hzg,?_⟩
    have h₂ : 3*z*g^2 ≤ 3*g^3 := by
      rw [show 3*g^3=3*g*g^2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hzg)
    have h₃ : g^3 ≤ g^4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  · apply Nat.find_min' exg
    rw [show 3*z*(z*z)^2 = 3*z^5 by ring]
    omega
  · intro r h hr
    have hv : 3*z*r^2 < 2*N := lt_of_not_ge (Nat.find_min exg hr)
    have hu := Nat.mul_le_mul_right (r^2) (show 12 ≤ 3*z by omega)
    omega

variable {N q : ℕ}

theorem supported (C : Cuts N) (hq : 3*q < 2*N) {d : ℕ} (h : C.f ≤ q/d) :
    d^4 ≤ N^3 := by
  have ht := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self q d)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*N by omega)
  calc
    16*N*d^4 ≤ 81*C.f^4*d^4 := Nat.mul_le_mul_right _ C.hcap
    _ = 81*(C.f*d)^4 := by ring
    _ ≤ 81*q^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 4)
    _ = (3*q)^4 := by ring
    _ ≤ (2*N)^4 := Nat.pow_le_pow_left hq.le 4
    _ = 16*N*N^3 := by ring

theorem under_f (C : Cuts N) (h : N < 3*q) {r : ℕ}
    (hr : 2 ≤ r) (hl : r < C.f) : r^4 < q := by
  have := C.hlow r hr hl
  omega

theorem under_g (C : Cuts N) (h : N < 3*q) (hz : 5 < C.z) {r : ℕ}
    (hr : r < C.g) : r*r < q := by
  have := C.hsep r hz hr
  rw [sq] at this
  omega

theorem below_second (C : Cuts N) (h : 3*q < 2*N) {a b c : ℕ}
    (ha : C.z ≤ a) (hbc : b ≤ c) (he : a*b*c ≤ q) : b < C.g := by
  by_contra! hb
  have hh : C.z*C.g^2 ≤ q := by
    rw [sq, ← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul ha hb) (hb.trans hbc)).trans he
  have ht := (Nat.mul_le_mul_left 3 hh).trans_lt h
  rw [←mul_assoc] at ht
  exact C.hmax.not_gt ht

theorem all_below_second (C : Cuts N) (h : 3*q < 2*N) {a b c d : ℕ}
    (ha : C.z ≤ a) (hb : C.z ≤ b) (hc : C.z ≤ c) (he : q = a*b*c*d) : d < C.g := by
  by_contra! hd
  have hh : C.z*C.g^2 ≤ q := by
    rw [he,sq, ← mul_assoc,mul_assoc a b c]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha (C.hgg.trans (Nat.mul_le_mul hb hc))) hd
  have ht := (Nat.mul_le_mul_left 3 hh).trans_lt h
  rw [←mul_assoc] at ht
  exact C.hmax.not_gt ht

end RoughParity.Sharp

open Finset
namespace RoughParity.Sharp
variable {N : ℕ}

def single (C : Cuts N) (a r : ℕ) : ℤ :=
  if r < C.f then 0
  else if C.z ≤ 5 then 2 + (if r = a then 2 else 0)
  else if a < C.f then 4
  else if a < C.g then -4
  else if r < C.g then 8 else (if a ≤ r then 4 else 0)

def pair (C : Cuts N) (a b r : ℕ) : ℤ :=
  if r < C.f then 0
  else if C.z ≤ 5 then -2
  else if b < C.f then (if a = b then -4 else -8)
  else if b < C.g then
    if a < C.f then 2 + (if C.g ≤ r then 2 else 0) - (if r = b then 2 else 0) else 4
  else if a < C.f then -4 - (if b ≤ a*r then 4 else 0)
  else if a < C.g then
    (if a*r < b then 2 else 0) - (if r = a then (if b ≤ a*a then 4 else 2) else 0)
  else 0

def triple (C : Cuts N) (a b c r : ℕ) : ℤ :=
  if r < C.f then 0
  else if C.z ≤ 5 then
    if a = c then 2 + (if r = a then 2 else 0)
    else 2 + (if a = b ∧ r = c then 1 else 0) + (if b = c ∧ r = a then 1 else 0)
  else if c < C.f then (if a = b ∨ b = c then 4 else 8)
  else if b < C.f then (if a = b then 0 else -4)
  else if a < C.f then -4
  else if a = c then 2 + (if r = b then 2 else 0)
  else if a = b ∨ b = c then (if r = b then 2 else 0)
  else -1 + (if r = a then 1 else 0) + (if r = b then 1 else 0) +
      (if r = c then 1 else 0)

def ticket (C : Cuts N) (r : ℕ) : List ℕ → ℤ
  | [] => -2
  | [a] => single C a r
  | [a,b] => pair C a b r
  | [a,b,c] => triple C a b c r
  | _ => 0

def entry (C : Cuts N) (q : ℕ) (l : List ℕ) := ticket C (q/l.prod) l

def total (C : Cuts N) (q : ℕ) (l : List ℕ) :=
  ∑ t ∈ Columns.parts l, entry C q t

lemma base (C : Cuts N) (q : ℕ) : entry C q [] = -2 := rfl
lemma long (C : Cuts N) (q a b c d : ℕ) : entry C q [a,b,c,d] = 0 := rfl

lemma off (C : Cuts N) {r : ℕ} (hr : r < C.f) (a : ℕ) (l : List ℕ) :
    ticket C r (a::l) = 0 := by
  rcases l with _|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩ <;> simp [ticket,single,pair,triple,hr]

lemma at_one (C : Cuts N) {q a r : ℕ} (h : q = a*r) (hp : 0 < a) :
    entry C q [a] = single C a r := by
  simp [entry,ticket,h,Nat.mul_div_cancel_left _ hp]

lemma at_two (C : Cuts N) {q a b r : ℕ} (h : q = a*b*r) (hp : 0 < a*b) :
    entry C q [a,b] = pair C a b r := by
  simp [entry,ticket,h,Nat.mul_div_cancel_left _ hp]

lemma at_three (C : Cuts N) {q a b c r : ℕ} (h : q = a*b*c*r) (hp : 0 < a*b*c) :
    entry C q [a,b,c] = triple C a b c r := by
  simp [entry,ticket,h,← Nat.mul_assoc,Nat.mul_div_cancel_left _ hp]

lemma outside (C : Cuts N) {q : ℕ} (h : 0 < q) (a : ℕ) (l : List ℕ)
    (he : q = (a::l).prod) : entry C q (a::l) = 0 := by
  unfold entry
  rw [← he,Nat.div_self h]
  exact off C C.hf a l

lemma add_column (C : Cuts N) (q : ℕ) (s : Finset (List ℕ)) (l : List ℕ) :
    ∑ x ∈ insert l s, entry C q x = (if l ∈ s then 0 else entry C q l) +
      ∑ x ∈ s, entry C q x := by
  by_cases h : l ∈ s
  · rw [insert_eq_of_mem h,ite_eq_left h,zero_add]
  · rw [sum_insert h,ite_eq_right h]

lemma reduced_index (C : Cuts N) {q d : ℕ} (h : 3*q < 2*N)
    (hq : 0 < q) (hd : d ∣ q) (he : entry C q d.primeFactorsList ≠ 0) : d^4 ≤ N^3 := by
  have hp := Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd (by omega)).ne'
  cases hl : d.primeFactorsList with
  | nil =>
    rw [hl] at hp
    simp only [List.prod_nil] at hp
    rw [← hp,one_pow]
    exact Nat.one_le_pow _ _ (by omega)
  | cons a l =>
    apply supported C h
    by_contra! ht
    unfold entry at he
    rw [hp,hl] at he
    exact he (off C ht a l)

end RoughParity.Sharp

open Finset
open scoped Classical
noncomputable section
namespace RoughParity.Sharp

structure Reading where
  s : Finset ℕ
  w : ℕ → ℝ
  d : ℕ
  v : ℝ
  tests : ∀ a b, |Columns.slice s w a b| ≤ v

def Paid (R : Reading) (g : ℕ → ℤ) (k : ℝ) : Prop :=
  |∑ q ∈ R.s, (g (q/R.d):ℝ) * R.w q| ≤ k * R.v

def atom (k : ℤ) (p : ℕ → Prop) [DecidablePred p] (r : ℕ) := if p r then k else 0

variable {R : Reading} {f g : ℕ → ℤ} {k m : ℝ}

lemma Reading.nonneg (R : Reading) : 0 ≤ R.v := (abs_nonneg _).trans (R.tests 0 0)

lemma Paid.add (h : Paid R f k) (h' : Paid R g m) :
    Paid R (f+g) (k+m) := by
  unfold Paid at *
  simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add h h')

lemma Paid.use (h : Paid R f k) (hj : k ≤ m)
    (he : ∀ q ∈ R.s, g (q/R.d) = f (q/R.d)) : Paid R g m := by
  have hh : (∑ q ∈ R.s, (g (q/R.d):ℝ)*R.w q) = ∑ q ∈ R.s, (f (q/R.d):ℝ)*R.w q :=
    sum_congr rfl (fun q hq => by rw [he q hq])
  unfold Paid
  rw [hh]
  exact le_trans h (mul_le_mul_of_nonneg_right hj R.nonneg)

lemma within (R : Reading) (k : ℤ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a b c, a ≤ b → b ≤ c → p a → p c → p b) :
    Paid R (atom k p) |(k:ℝ)| := by
  let T := R.s.filter fun q => p (q/R.d)
  have he : (∑ q ∈ R.s, ((atom k p (q/R.d)):ℝ)*R.w q) = (k:ℝ) * ∑ q ∈ T, R.w q := by
    unfold T atom
    rw [sum_filter,mul_sum]
    exact sum_congr rfl (fun q _ => by split <;> simp)
  unfold Paid
  rw [he, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases ht : T.Nonempty
  · let a := T.min' ht
    let b := T.max' ht
    have ha : a ∈ T := min'_mem _ _
    have hb : b ∈ T := max'_mem _ _
    have hT : T = R.s.filter (fun q => a ≤ q ∧ q ≤ b) := by
      ext q
      constructor
      · intro hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1,min'_le _ _ hq,le_max' _ _ hq⟩
      · intro hq
        obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨h₁,hp _ _ _ (Nat.div_le_div_right h₂) (Nat.div_le_div_right h₃)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩
    rw [hT,sum_filter]
    exact R.tests a b
  · rw [not_nonempty_iff_eq_empty.mp ht,sum_empty,abs_zero]
    exact R.nonneg

lemma flat (R : Reading) (k : ℤ) (a : ℕ) :
    Paid R (atom k (fun r => a ≤ r)) |(k:ℝ)| :=
  within R _ _ (by intros; omega)

lemma dot (R : Reading) (k : ℤ) (a b : ℕ) :
    Paid R (atom k (fun r => a ≤ r ∧ r = b)) |(k:ℝ)| :=
  within R _ _ (by intros; omega)

lemma above (R : Reading) (k : ℤ) (a x y : ℕ) :
    Paid R (atom k (fun r => a ≤ r ∧ y ≤ x*r)) |(k:ℝ)| := by
  apply within
  rintro i j u hij _ ⟨h₁,h₂⟩ _
  exact ⟨h₁.trans hij,h₂.trans (Nat.mul_le_mul_left _ hij)⟩

lemma below (R : Reading) (k : ℤ) (a x y : ℕ) :
    Paid R (atom k (fun r => a ≤ r ∧ x*r < y)) |(k:ℝ)| := by
  apply within
  rintro i j u hij hju ⟨h₁,_⟩ ⟨_,h₂⟩
  exact ⟨h₁.trans hij,(Nat.mul_le_mul_left _ hju).trans_lt h₂⟩

end RoughParity.Sharp
end

open Finset
noncomputable section
namespace RoughParity.Sharp
variable {N : ℕ}

lemma large_divisor (C : Cuts N) (hz : 5 < C.z) {q a : ℕ} (hd : a ∣ q)
    (hl : N < 3*q) (ha : 3*a^2 < 2*N) : C.g ≤ q/a := by
  by_contra! hr
  let r := q/a
  have he : q = a*r := (Nat.mul_div_cancel' hd).symm
  have hh : 6*r^2 ≤ N := C.hsep r hz hr
  have hv : N^2 < N^2 := calc
    _ < (3*q)^2 := Nat.pow_lt_pow_left hl (by decide)
    _ = (3*a^2)*(3*r^2) := by rw [he]; ring
    _ ≤ (2*N)*(3*r^2) := Nat.mul_le_mul_right _ ha.le
    _ = N*(6*r^2) := by ring
    _ ≤ N*N := Nat.mul_le_mul_left _ hh
    _ = N^2 := by ring
  omega

lemma single_paid (C : Cuts N) (R : Reading) (a : ℕ) (hd : R.d = a)
    (hs : ∀ q ∈ R.s, N < 3*q ∧ 3*q < 2*N ∧ R.d ∣ q) :
    Paid R (single C a) 8 := by
  by_cases hz : C.z ≤ 5
  · apply ((flat R 2 C.f).add (dot R 2 C.f a)).use (by norm_num)
    intro q _
    simp only [single,Pi.add_apply,atom,hz,ite_true]
    omega
  by_cases hf : a < C.f
  · apply (flat R 4 C.f).use (by norm_num)
    intro q _
    simp only [single,atom,hf,hz,ite_true,ite_false]
    omega
  by_cases hg : a < C.g
  · apply (flat R (-4) C.f).use (by norm_num)
    intro q _
    simp only [single,atom,hg,hf,hz,ite_true,ite_false]
    omega
  subst a
  by_cases ha : 3*R.d^2 < 2*N
  · apply (flat R 4 R.d).use (by norm_num)
    intro q hq
    obtain ⟨hl,_,h⟩ := hs q hq
    have ht := large_divisor C (by omega) h hl ha
    simp only [single,atom,hg,hf,hz,ite_false]
    omega
  · apply (within R 8 (fun r => C.f ≤ r ∧ r < C.g) (by intros; omega)).use (by norm_num)
    intro q hq
    obtain ⟨_,hu,h⟩ := hs q hq
    have hlt : q/R.d < R.d := by
      by_contra! hd'
      have he := (Nat.mul_le_mul_right R.d hd').trans (Nat.div_mul_le_self q R.d)
      rw [sq] at ha
      omega
    simp only [single,atom,hg,hf,hz,ite_false]
    omega

lemma pair_paid (C : Cuts N) (R : Reading) (a b : ℕ) : Paid R (pair C a b) 8 := by
  by_cases hz : C.z ≤ 5
  · apply (flat R (-2) C.f).use (by norm_num)
    intro q _
    simp only [atom,pair,hz,ite_true]
    omega
  by_cases hf : b < C.f
  · by_cases he : a = b
    · apply (flat R (-4) C.f).use (by norm_num)
      intro q _
      simp only [atom,pair,hz,hf,he,ite_true,ite_false]
      omega
    · apply (flat R (-8) C.f).use (by norm_num)
      intro q _
      simp only [atom,pair,hz,hf,he,ite_true,ite_false]
      omega
  by_cases hg : b < C.g
  · by_cases h : a < C.f
    · apply (((flat R 2 C.f).add (flat R 2 C.g)).add (dot R (-2) C.f b)).use (by norm_num)
      intro q _
      simp only [atom,pair,Pi.add_apply,hz,hf,hg,h,ite_true,ite_false]
      omega
    · apply (flat R 4 C.f).use (by norm_num)
      intro q _
      simp only [atom,pair,hz,hf,hg,h,ite_true,ite_false]
      omega
  by_cases h : a < C.f
  · apply ((flat R (-4) C.f).add (above R (-4) C.f a b)).use (by norm_num)
    intro q _
    simp only [atom,pair,Pi.add_apply,hz,hf,hg,h,ite_true,ite_false]
    omega
  by_cases h' : a < C.g
  · by_cases hy : b ≤ a*a
    · apply ((below R 2 C.f a b).add (dot R (-4) C.f a)).use (by norm_num)
      intro q _
      simp only [atom,pair,Pi.add_apply,hz,hf,hg,h,h',hy,ite_true,ite_false]
      omega
    · apply ((below R 2 C.f a b).add (dot R (-2) C.f a)).use (by norm_num)
      intro q _
      simp only [atom,pair,Pi.add_apply,hz,hf,hg,h,h',hy,ite_true,ite_false]
      omega
  · apply (flat R 0 C.f).use (by norm_num)
    intro q _
    simp [atom,pair,hz,hf,hg,h,h']

lemma triple_paid (C : Cuts N) (R : Reading) (a b c : ℕ) : Paid R (triple C a b c) 8 := by
  by_cases hz : C.z ≤ 5
  · by_cases he : a = c
    · apply ((flat R 2 C.f).add (dot R 2 C.f a)).use (by norm_num)
      intro q _
      simp only [atom,triple,Pi.add_apply,hz,he,ite_true]
      omega
    by_cases hab : a = b
    · apply ((flat R 2 C.f).add (dot R 1 C.f c)).use (by norm_num)
      intro q _
      simp only [atom,triple,Pi.add_apply,hz,ite_true]
      omega
    by_cases hbc : b = c
    · apply ((flat R 2 C.f).add (dot R 1 C.f a)).use (by norm_num)
      intro q _
      simp only [atom,triple,Pi.add_apply,hz,ite_true]
      omega
    · apply (flat R 2 C.f).use (by norm_num)
      intro q _
      simp only [atom,triple,hz,ite_true]
      omega
  by_cases hc : c < C.f
  · by_cases he : a = b ∨ b = c
    · apply (flat R 4 C.f).use (by norm_num)
      intro q _
      simp only [atom,triple,hz,hc,he,ite_true,ite_false]
      omega
    · apply (flat R 8 C.f).use (by norm_num)
      intro q _
      simp only [atom,triple,hz,hc,he,ite_true,ite_false]
      omega
  by_cases hb : b < C.f
  · by_cases he : a = b
    · apply (flat R 0 C.f).use (by norm_num)
      intro q _
      simp only [atom,triple,hz,hc,hb,ite_true,ite_false]
      omega
    · apply (flat R (-4) C.f).use (by norm_num)
      intro q _
      simp only [atom,triple,hz,hc,hb,he,ite_true,ite_false]
      omega
  by_cases ha : a < C.f
  · apply (flat R (-4) C.f).use (by norm_num)
    intro q _
    simp only [atom,triple,hz,hc,hb,ha,ite_true,ite_false]
    omega
  by_cases he : a = c
  · apply ((flat R 2 C.f).add (dot R 2 C.f b)).use (by norm_num)
    intro q _
    simp only [atom,triple,Pi.add_apply,hz,hc,hb,ha,ite_false]
    omega
  by_cases he' : a = b ∨ b = c
  · apply (dot R 2 C.f b).use (by norm_num)
    intro q _
    simp only [atom,triple,hz,hc,hb,ha,he,he',ite_true,ite_false]
    omega
  · apply (((flat R (-1) C.f).add (dot R 1 C.f a)).add
      ((dot R 1 C.f b).add (dot R 1 C.f c))).use (by norm_num)
    intro q _
    simp only [atom,triple,Pi.add_apply,hz,hc,hb,ha,he,he',ite_false]
    omega

end RoughParity.Sharp
end

open Finset
namespace RoughParity.Sharp
open Columns (cons_parts nil_parts different)
variable {N : ℕ}

lemma layout_two (C : Cuts N) {q a b : ℕ} (hab : a ≤ b) (he : entry C q [a,b] = 0) :
    total C q [a,b] = -2 + entry C q [a] + (if a < b then entry C q [b] else 0) := by
  rcases hab.eq_or_lt with rfl|hab' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,base,he]
  omega

lemma layout_three (C : Cuts N) {q a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (he : entry C q [a,b,c] = 0) :
    total C q [a,b,c] = -2 + entry C q [a] + (if a < b then entry C q [b] else 0) +
      (if b < c then entry C q [c] else 0) + entry C q [a,b] +
      (if b < c then entry C q [a,c] else 0) + (if a < b then entry C q [b,c] else 0) := by
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,base,he] <;> omega

set_option maxHeartbeats 1700000 in
lemma layout_four (C : Cuts N) {q a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    total C q [a,b,c,d] = -2 + entry C q [a] + (if a < b then entry C q [b] else 0) +
      (if b < c then entry C q [c] else 0) + (if c < d then entry C q [d] else 0) +
      entry C q [a,b] + (if b < c then entry C q [a,c] else 0) +
      (if c < d then entry C q [a,d] else 0) + (if a < b then entry C q [b,c] else 0) +
      (if a < b ∧ c < d then entry C q [b,d] else 0) + (if b < c then entry C q [c,d] else 0) +
      entry C q [a,b,c] + (if c < d then entry C q [a,b,d] else 0) +
      (if b < c then entry C q [a,c,d] else 0) + (if a < b then entry C q [b,c,d] else 0) := by
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    rcases hcd.eq_or_lt with rfl|hcd' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,base,long] <;> omega

end RoughParity.Sharp

namespace RoughParity.Sharp
variable {N : ℕ}

def fourSingle (C : Cuts N) (a : ℕ) : ℤ :=
  if C.z ≤ 5 then 2 else if a < C.f then 4 else -4

def fourPair (C : Cuts N) (a b : ℕ) : ℤ :=
  if C.z ≤ 5 then -2 else if b < C.f then (if a = b then -4 else -8) else 4

def bill (C : Cuts N) (a b c d : ℕ) : ℤ :=
  -2 + fourSingle C a + (if a < b then fourSingle C b else 0) +
    (if b < c then fourSingle C c else 0) + (if c < d then fourSingle C d else 0) +
    fourPair C a b + (if b < c then fourPair C a c else 0) +
    (if c < d then fourPair C a d else 0) + (if a < b then fourPair C b c else 0) +
    (if a < b ∧ c < d then fourPair C b d else 0) + (if b < c then fourPair C c d else 0) +
    triple C a b c d + (if c < d then triple C a b d c else 0) +
    (if b < c then triple C a c d b else 0) + (if a < b then triple C b c d a else 0)

set_option maxHeartbeats 1800000 in
theorem bill_exact (C : Cuts N) {a b c d : ℕ} (ha : C.z ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : C.f ≤ d) :
    bill C a b c d = 2 := by
  by_cases h : C.z ≤ 5
  · have hfa := (C.hsmall h).trans ha
    simp only [bill,fourSingle,fourPair,triple,h,ite_true]
    grind
  · simp only [bill,fourSingle,fourPair,triple,h,ite_false]
    grind

end RoughParity.Sharp

open Finset
namespace RoughParity.Sharp
variable {N q a b c : ℕ}

lemma one (C : Cuts N) (ha : 1 < a) (hq : q = a) : total C q [a] = -2 := by
  have he := outside C (show 0 < q by omega) a [] (by simpa using hq)
  simp [total,Columns.cons_parts,Columns.nil_parts,base,he]

lemma two (C : Cuts N) (hl : N < 3*q)
    (ha : C.z ≤ a) (hab : a ≤ b) (hq : q = a*b) : total C q [a,b] = 2 := by
  have hz := C.hz
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := by omega
  have he := outside C (show 0 < q by omega) a [b] (by simpa using hq)
  rw [layout_two C hab he,at_one C hq ha₀,at_one C (hq.trans (Nat.mul_comm _ _)) hb₀]
  by_cases ht : C.z ≤ 5
  · have := C.hsmall ht
    simp only [single,ht,ite_true]
    omega
  · have hh : C.g ≤ b := by
      by_contra! h
      exact (under_g C hl (by omega) h).not_ge (hq.le.trans (Nat.mul_le_mul_right _ hab))
    have := C.hfg (by omega)
    simp only [single,ht,ite_false]
    omega

lemma small_two (C : Cuts N) (hl : N < 3*q) (ha : C.z ≤ a) (hab : a ≤ b)
    (hb : b < C.f) (hq : q = a*b*c) : a*b < c := by
  have := C.hz
  have h₁ := under_f C hl (show 2 ≤ b by omega) hb
  by_contra! h
  apply h₁.not_ge
  calc
    q ≤ (a*b)^2 := by rw [hq,sq]; exact Nat.mul_le_mul_left _ h
    _ ≤ (b*b)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hab) _
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
lemma three (C : Cuts N) (hl : N < 3*q) (hu : 5 < C.z → 3*q < 2*N)
    (ha : C.z ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c.Prime) (hq : q = a*b*c) :
    total C q [a,b,c] = -2 := by
  have hz := C.hz
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := by omega
  have hc₀ : 0 < c := by omega
  have he := outside C (show 0 < q by omega) a [b,c] (by simpa [mul_assoc] using hq)
  have hab₀ := Nat.mul_pos ha₀ hb₀
  have hac₀ := Nat.mul_pos ha₀ hc₀
  have hbc₀ := Nat.mul_pos hb₀ hc₀
  have hra : q = a*(b*c) := by rw [hq,mul_assoc]
  have hrb : q = b*(a*c) := by rw [hq]; ac_rfl
  have hrc : q = c*(a*b) := by rw [hq]; ac_rfl
  have hb' : q = a*c*b := by rw [hq]; ac_rfl
  have ha' : q = b*c*a := by rw [hq]; ac_rfl
  rw [layout_three C hab hbc he,at_one C hra ha₀,at_one C hrb hb₀,at_one C hrc hc₀,
    at_two C hq hab₀,at_two C hb' hac₀,at_two C ha' hbc₀]
  have h₁ : a*b ≤ a*c := Nat.mul_le_mul_left a hbc
  have hpos : b < a*b := grow_left (by omega) hb₀
  have h₂ : a*c ≤ b*c := Nat.mul_le_mul_right _ hab
  have h₃ : b < a*c := hbc.trans_lt (grow_left (by omega) hc₀)
  have h₄ : C.g ≤ a*b := C.hgg.trans (Nat.mul_le_mul ha (ha.trans hab))
  have h₅ : a*b ≠ c := by
    intro h
    rcases hc.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with h'|h'
    · omega
    · have := grow_right ha₀ (show 1 < b by omega)
      omega
  by_cases ht : C.z ≤ 5
  · have := C.hsmall ht
    simp only [single,pair,ht,ite_true]
    grind
  have hz' : 5 < C.z := by omega
  have hfg := C.hfg hz'
  have hb := below_second C (hu hz') ha hbc hq.ge
  have hcf : C.f ≤ c := by
    by_contra! h
    have h' := small_two C hl ha hab (by omega) hq
    have hu' := under_g C hl hz' (show c < C.g by omega)
    exact hu'.not_ge (hq.le.trans (Nat.mul_le_mul_right _ h'.le))
  have hcut : b < C.f → a*b < c := fun h => small_two C hl ha hab h hq
  have hlast : c < C.g → c < a*b := by
    intro h
    have hv := under_g C hl hz' h
    rw [hq] at hv
    exact (Nat.mul_lt_mul_right hc₀).mp hv
  have hbb : a = b → a*a = a*b := by intro h; rw [h]
  have hba : a = b → b*b = a*b := by intro h; rw [h]
  have hab' : b*a = a*b := Nat.mul_comm _ _
  simp only [single,pair,ht,ite_false,hab']
  grind

end RoughParity.Sharp

open Finset
namespace RoughParity.Sharp
variable {N q a b c d r : ℕ}

lemma to_single (C : Cuts N) (hq : q = a*r) (ha : 0 < a) (hr : a < r)
    (hf : C.f ≤ r) (hg : 5 < C.z → a < C.g) :
    entry C q [a] = fourSingle C a := by
  rw [at_one C hq ha]
  unfold single fourSingle
  split_ifs <;> omega

lemma to_pair (C : Cuts N) (hq : q = a*b*r) (hp : 0 < a*b)
    (hr : b < r) (hf : C.f ≤ r) (hg : C.g ≤ r) (h : 5 < C.z → b < C.g) :
    entry C q [a,b] = fourPair C a b := by
  rw [at_two C hq hp]
  unfold pair fourPair
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
theorem four (C : Cuts N) (hl : N < 3*q) (hu : 5 < C.z → 3*q < 2*N) (ha : C.z ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hq : q = a*b*c*d) (h5 : q < a^5) :
    total C q [a,b,c,d] = 2 := by
  have hz := C.hz
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := by omega
  have hc₀ : 0 < c := by omega
  have hd₀ : 0 < d := by omega
  have hfg : C.f ≤ d := by
    by_contra! h
    have h₀ := under_f C hl (show 2 ≤ d by omega) h
    apply h₀.not_ge
    rw [hq,show d^4=d*d*d*d by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hcd)
  have hdg (hlg : 5 < C.z) := all_below_second C (hu hlg) ha (ha.trans hab) (ha.trans (hab.trans hbc)) hq
  have hd2 : d < a*a := by
    apply (Nat.mul_lt_mul_left (show 0 < a*a*a by positivity)).mp
    calc
      a*a*a*d ≤ a*b*c*d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul_left a hab) (by omega))
      _ = q := hq.symm
      _ < a*a*a*(a*a) := by convert h5 using 1; ring
  have gg := C.hgg.trans (Nat.mul_le_mul ha ha)
  have xx (x y : ℕ) (hx : a ≤ x) (hy : a ≤ y) : a*a ≤ x*y :=
    Nat.mul_le_mul hx hy
  have xxx (x y z : ℕ) (hx : a ≤ x) (hy : a ≤ y) (hz' : a ≤ z) : a*a ≤ x*y*z := by
    exact (xx x y hx hy).trans (by
      simpa using Nat.mul_le_mul_left (x*y) (show 1 ≤ z by omega))
  rw [layout_four C hab hbc hcd]
  have hsa := xxx b c d (by omega) (by omega) (by omega)
  have hsb := xxx a c d (by omega) (by omega) (by omega)
  have hsc := xxx a b d (by omega) (by omega) (by omega)
  have hsd := xxx a b c (by omega) (by omega) (by omega)
  have hpab := xx c d (by omega) (by omega)
  have hpac := xx b d (by omega) (by omega)
  have hpad := xx b c (by omega) (by omega)
  have hpbc := xx a d (by omega) (by omega)
  have hpbd := xx a c (by omega) (by omega)
  have hpcd := xx a b (by omega) (by omega)
  rw [to_single C (a := a) (r := b*c*d) (by exact hq.trans (by ac_rfl))
      (by omega) (by omega) (by omega) (by omega),
    to_single C (a := b) (r := a*c*d) (by exact hq.trans (by ac_rfl))
      (by omega) (by omega) (by omega) (by omega),
    to_single C (a := c) (r := a*b*d) (by exact hq.trans (by ac_rfl))
      (by omega) (by omega) (by omega) (by omega),
    to_single C (a := d) (r := a*b*c) (by exact hq.trans (by ac_rfl))
      (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := a) (b := b) (r := c*d) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := a) (b := c) (r := b*d) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := a) (b := d) (r := b*c) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := b) (b := c) (r := a*d) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := b) (b := d) (r := a*c) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    to_pair C (a := c) (b := d) (r := a*b) (by exact hq.trans (by ac_rfl))
      (by positivity) (by omega) (by omega) (by omega) (by omega),
    at_three C (a := a) (b := b) (c := c) (r := d)
      (by exact hq.trans (by ac_rfl)) (by positivity),
    at_three C (a := a) (b := b) (c := d) (r := c)
      (by exact hq.trans (by ac_rfl)) (by positivity),
    at_three C (a := a) (b := c) (c := d) (r := b)
      (by exact hq.trans (by ac_rfl)) (by positivity),
    at_three C (a := b) (b := c) (c := d) (r := a)
      (by exact hq.trans (by ac_rfl)) (by positivity)]
  exact bill_exact C ha hab hbc hcd hfg

lemma exact_total (C : Cuts N) (h : q ∈ Columns.roughSet N) :
    total C q q.primeFactorsList = 2 * ArithmeticFunction.liouville q := by
  obtain ⟨hi,hl,hu,hq,hf⟩ := mem_filter.mp h
  have h₀ := (mem_Icc.mp hi).1
  have hle := (mem_Icc.mp hi).2
  have hmin : C.z ≤ q.minFac := C.hmin _ (Nat.minFac_prime (by omega)).two_le hf
  have hpr (a : ℕ) (ha : a ∈ q.primeFactorsList) : C.z ≤ a :=
    hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
      (Nat.dvd_of_mem_primeFactorsList ha))
  rw [ArithmeticFunction.liouville_apply (by omega),ArithmeticFunction.cardFactors_apply]
  refine on_rough (F := fun n l => n = q → (∀ x ∈ l, C.z ≤ x) →
    total C n l = 2 * (-1:ℤ)^l.length) hq (hle.trans_lt hf) ?_ ?_ ?_ ?_ rfl hpr
  · intro n a ha he _ _
    simpa using one C ha he
  · rintro n a b _ hab he rfl hp
    simpa using two C hl (hp a (by simp)) hab he
  · rintro n a b c _ hab hbc hc he rfl hp
    simpa using three C hl (fun _ => hu) (hp a (by simp)) hab hbc hc he
  · rintro n a b c d _ hab hbc hcd he h5 rfl hp
    simpa using four C hl (fun _ => hu) (hp a (by simp)) hab hbc hcd he h5

lemma supported_recovery {M : ℕ} (C : Cuts M) (T : Finset ℕ)
    (hq : 0 < q) (h : total C q q.primeFactorsList = 2 * ArithmeticFunction.liouville q)
    (hs : ∀ d ∈ q.divisors, entry C q d.primeFactorsList ≠ 0 → d ∈ T) :
    ∑ d ∈ T, (if d ∣ q then entry C q d.primeFactorsList else 0) =
      2 * ArithmeticFunction.liouville q := by
  rw [← sum_filter,← h]
  unfold total
  rw [← Columns.sum_parts hq (entry C q)]
  apply sum_subset_zero_on_sdiff
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq.ne'⟩
  · intro d hd
    obtain ⟨hdiv,hnot⟩ := mem_sdiff.mp hd
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hs d hdiv hne,(Nat.mem_divisors.mp hdiv).1⟩)
  · intro _ _
    rfl

theorem full_recovery (C : Cuts N) (h : q ∈ Columns.roughSet N) :
    ∑ d ∈ Columns.levels N, (if d ∣ q then entry C q d.primeFactorsList else 0) =
      2 * ArithmeticFunction.liouville q := by
  obtain ⟨hi,_,hu,_,_⟩ := mem_filter.mp h
  have h₀ := (mem_Icc.mp hi).1
  apply supported_recovery C _ h₀ (exact_total C h)
  intro d hdiv hne
  have hd := (Nat.mem_divisors.mp hdiv).1
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hdiv, (Nat.le_of_dvd h₀ hd).trans (mem_Icc.mp hi).2⟩,
    reduced_index C hu h₀ hd hne⟩

end RoughParity.Sharp

open Finset
noncomputable section
namespace RoughParity.Sharp
open Columns (roughSet levels signedSum discrepancy)
variable {N : ℕ}

lemma ticket_paid (C : Cuts N) (R : Reading)
    (hs : ∀ q ∈ R.s, N < 3*q ∧ 3*q < 2*N ∧ R.d ∣ q)
    (l : List ℕ) (he : R.d = l.prod) :
    Paid R (fun r => ticket C r l) 8 := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩
  · apply (flat R (-2) 0).use (by norm_num)
    intro q _
    simp [ticket,atom]
  · exact single_paid C R a (by simpa using he) hs
  · exact pair_paid C R a b
  · exact triple_paid C R a b c
  · apply (flat R 0 0).use (by norm_num)
    intro q _
    simp [ticket,atom]

def observe (N d : ℕ) (w : ℕ → ℝ) : Reading where
  s := (roughSet N).filter (d ∣ ·)
  w := w
  d := d
  v := Columns.radius N (roughSet N) w d
  tests := by
    intro a b
    have hs : roughSet N ⊆ Icc 1 N := filter_subset _ _
    refine le_trans (le_of_eq ?_) (Columns.radius_covers hs w d a b)
    congr 1
    unfold Columns.slice
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases h : d ∣ q <;> simp [Columns.restricted,h]

lemma evaluate {M : ℕ} (C : Cuts M) (w : ℕ → ℝ) (T : Finset ℕ)
    (h : ∀ q ∈ roughSet N, ∑ d ∈ T, (if d ∣ q then entry C q d.primeFactorsList else 0) =
      2 * ArithmeticFunction.liouville q) :
    2*signedSum (roughSet N) w =
      ∑ d ∈ T, ∑ q ∈ (roughSet N).filter (d ∣ ·), (entry C q d.primeFactorsList:ℝ)*w q := by
  simp only [sum_filter]
  rw [sum_comm (s := T)]
  unfold Columns.signedSum
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  have he : 2*(ArithmeticFunction.liouville q:ℝ) =
      ∑ d ∈ T, (if d ∣ q then (entry C q d.primeFactorsList:ℝ) else 0) := by
    have hu := congrArg (fun z : ℤ => (z:ℝ)) (h q hq).symm
    push_cast at hu
    simpa using hu
  rw [← mul_assoc,he,sum_mul]
  exact sum_congr rfl (fun d _ => by by_cases h : d ∣ q <;> simp [h])

lemma aggregate {M : ℕ} (C : Cuts M) (w : ℕ → ℝ) (T : Finset ℕ) (K : ℝ)
    (ht : ∀ d ∈ T, 0 < d)
    (h : ∀ q ∈ roughSet N, ∑ d ∈ T, (if d ∣ q then entry C q d.primeFactorsList else 0) =
      2 * ArithmeticFunction.liouville q)
    (hc : ∀ d ∈ T, Paid (observe N d w) (fun r => ticket C r d.primeFactorsList) (2*K)) :
    |signedSum (roughSet N) w| ≤ K * ∑ d ∈ T, Columns.radius N (roughSet N) w d := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,evaluate C w T h,
    abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_assoc,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  unfold entry
  rw [Nat.prod_primeFactorsList (ht d hd).ne']
  exact hc d hd

lemma sharp_single_table (C : Cuts N) (w : ℕ → ℝ) :
    |signedSum (roughSet N) w| ≤ 4 * ∑ d ∈ levels N, Columns.radius N (roughSet N) w d := by
  apply aggregate C w (levels N) 4 (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
    (fun _ h => full_recovery C h)
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  let R := observe N d w
  have hs : ∀ q ∈ R.s, N < 3*q ∧ 3*q < 2*N ∧ R.d ∣ q := by
    intro q hq
    obtain ⟨h,hdiv⟩ := mem_filter.mp hq
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp h
    exact ⟨h₁,h₂,hdiv⟩
  rw [show (2:ℝ)*4 = 8 by norm_num]
  exact ticket_paid C R hs d.primeFactorsList (Nat.prod_primeFactorsList hd'.ne').symm

theorem factor_four (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      4 * discrepancy N (roughSet N) w w' := by
  obtain ⟨C⟩ := cuts_exist N
  have he : signedSum (roughSet N) w - signedSum (roughSet N) w' =
      signedSum (roughSet N) (w-w') := by
    simp only [Columns.signedSum,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [he]
  exact sharp_single_table C _

end RoughParity.Sharp
end

open Finset
noncomputable section
namespace RoughParity.Sharp
open Columns (roughSet signedSum radius)
variable {N q : ℕ}

def plain : Cuts 0 where
  z := 2
  f := 2
  g := 2
  hz := by decide
  hf := by decide
  hmin := by intros; omega
  hcap := by decide
  hsmall := by decide
  hlow := by intros; omega
  hfg := by decide
  hgg := by decide
  hmax := by decide
  hsep := by intros; omega

def properLevels (N : ℕ) := (Icc 1 N).filter fun d => d^5 ≤ N^4 ∧ 3*d ≤ N
def fifthLevels (N : ℕ) := (Icc 1 N).filter fun d => d^5 ≤ N^4
def distance (N : ℕ) (T : Finset ℕ) (w w' : ℕ → ℝ) :=
  ∑ d ∈ T, radius N (roughSet N) (w-w') d

lemma plain_formula (hq : 1 < q) (hf : q < q.minFac^5) :
    total plain q q.primeFactorsList = 2 * ArithmeticFunction.liouville q := by
  rw [ArithmeticFunction.liouville_apply (by omega),ArithmeticFunction.cardFactors_apply]
  refine on_rough (F := fun n l => total plain n l = 2 * (-1:ℤ)^l.length) hq hf ?_ ?_ ?_ ?_
  · intro n a ha he
    simpa using one plain ha he
  · intro n a b ha hab he
    have hn : 0 < 3*n := by rw [he]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    simpa using two plain hn ha hab he
  · intro n a b c ha hab hbc hc he
    have hn : 0 < 3*n := by
      rw [he]
      exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    simpa using three plain hn (fun h => False.elim ((by decide : ¬5 < plain.z) h)) ha hab hbc hc he
  · intro n a b c d ha hab hbc hcd he h5
    have hn : 0 < 3*n := by
      rw [he]
      have ha₀ : 0 < a := by omega
      have hb₀ : 0 < b := by omega
      have hc₀ : 0 < c := by omega
      have hd₀ : 0 < d := by omega
      positivity
    simpa using four plain hn (fun h => False.elim ((by decide : ¬5 < plain.z) h)) ha hab hbc hcd he h5

lemma proper_index (h : q ∈ roughSet N) {d : ℕ} (hd : d ∈ q.divisors)
    (he : entry plain q d.primeFactorsList ≠ 0) : d ∈ properLevels N := by
  obtain ⟨hi,hl,hu,hq,hf⟩ := mem_filter.mp h
  have hN : 0 < N := by omega
  have h₀ := Nat.pos_of_mem_divisors hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hdq := Nat.le_of_dvd (show 0 < q by omega) hdiv
  have hneq : d ≠ q := by
    rintro rfl
    have hne := (Nat.primeFactorsList_ne_nil d).mpr hq
    obtain ⟨a,l,heq⟩ := List.exists_cons_of_ne_nil hne
    rw [heq] at he
    exact he (outside plain (by omega) _ _ (by rw [←heq,Nat.prod_primeFactorsList (by omega)]))
  let r := q/d
  have heq : q = d*r := (Nat.mul_div_cancel' hdiv).symm
  have hr : 2 ≤ r := by
    by_contra! h'
    rcases Nat.eq_zero_or_pos r with h₁|h₁
    · rw [h₁,mul_zero] at heq
      omega
    · rw [show r = 1 by omega,mul_one] at heq
      omega
  have hpow : N < r^5 := hf.trans_le
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hr ⟨d,heq.trans (Nat.mul_comm _ _)⟩) 5)
  have hlen := Nat.mul_le_mul_left d hr
  rw [←heq] at hlen
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,hdq.trans (mem_Icc.mp hi).2⟩,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    _ ≤ r^5*d^5 := Nat.mul_le_mul_right _ hpow.le
    _ = q^5 := by rw [heq,mul_pow,Nat.mul_comm]
    _ ≤ N^5 := Nat.pow_le_pow_left (mem_Icc.mp hi).2 _
    _ = N*N^4 := by ring

lemma proper_recovery (h : q ∈ roughSet N) :
    ∑ d ∈ properLevels N, (if d ∣ q then entry plain q d.primeFactorsList else 0) =
      2 * ArithmeticFunction.liouville q := by
  obtain ⟨hi,_,_,hq,hf⟩ := mem_filter.mp h
  exact supported_recovery plain _ (by omega) (plain_formula hq ((mem_Icc.mp hi).2.trans_lt hf))
    (fun _ hd he => proper_index h hd he)

lemma plain_paid (R : Reading) (l : List ℕ) :
    Paid R (fun r => ticket plain r l) 4 := by
  have hz : plain.z ≤ 5 := by decide
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩
  · apply (flat R (-2) 0).use (by norm_num)
    intro q _
    simp [ticket,atom]
  · apply ((flat R 2 plain.f).add (dot R 2 plain.f a)).use (by norm_num)
    intro q _
    simp only [ticket,single,atom,hz,ite_true,Pi.add_apply]
    omega
  · apply (flat R (-2) plain.f).use (by norm_num)
    intro q _
    simp only [ticket,pair,atom,hz,ite_true]
    omega
  · by_cases he : a = c
    · apply ((flat R 2 plain.f).add (dot R 2 plain.f a)).use (by norm_num)
      intro q _
      simp only [ticket,triple,atom,hz,ite_true,Pi.add_apply]
      omega
    by_cases hab : a = b
    · apply ((flat R 2 plain.f).add (dot R 1 plain.f c)).use (by norm_num)
      intro q _
      simp only [ticket,triple,atom,hz,ite_true,Pi.add_apply]
      omega
    by_cases hbc : b = c
    · apply ((flat R 2 plain.f).add (dot R 1 plain.f a)).use (by norm_num)
      intro q _
      simp only [ticket,triple,atom,hz,ite_true,Pi.add_apply]
      omega
    · apply (flat R 2 plain.f).use (by norm_num)
      intro q _
      simp only [ticket,triple,atom,hz,ite_true]
      omega
  · apply (flat R 0 0).use (by norm_num)
    intro q _
    simp [ticket,atom]

lemma distance_le {T U : Finset ℕ} (htu : T ⊆ U) (N : ℕ) (w w' : ℕ → ℝ) :
    distance N T w w' ≤ distance N U w w' := by
  apply sum_le_sum_of_subset_of_nonneg htu
  intro d _ _
  exact (observe N d (w-w')).nonneg

lemma proper_bound (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      2 * distance N (properLevels N) w w' := by
  have he : signedSum (roughSet N) w - signedSum (roughSet N) w' =
      signedSum (roughSet N) (w-w') := by
    simp only [Columns.signedSum,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [he]
  apply aggregate plain (w-w') (properLevels N) 2
    (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1) (fun _ h => proper_recovery h)
  intro d _
  rw [show (2:ℝ)*2 = 4 by norm_num]
  exact plain_paid _ _

theorem factor_two (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      2 * distance N (fifthLevels N) w w' := by
  refine (proper_bound N w w').trans (mul_le_mul_of_nonneg_left
    (distance_le ?_ N w w') (by norm_num))
  intro d hd
  obtain ⟨hi,hh,_⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hi,hh⟩

lemma singleton_bound (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      distance N (roughSet N) w w' := by
  unfold Columns.signedSum distance
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q hq
  have hsub : roughSet N ⊆ Icc 1 N := filter_subset _ _
  have hq' := (mem_Icc.mp (hsub hq)).1
  have he : Columns.slice (roughSet N) (Columns.restricted q (w-w')) q q = w q - w' q := by
    unfold Columns.slice
    rw [sum_eq_single_of_mem q hq]
    · simp [Columns.restricted]
    · intro r _ hr
      simp [show ¬(q ≤ r ∧ r ≤ q) by omega]
  have h := Columns.radius_covers hsub (w-w') q q q
  rw [he] at h
  rw [← mul_sub,abs_mul,ArithmeticFunction.liouville_apply (by omega)]
  simpa [abs_pow] using h

theorem factor_two_thirds (N : ℕ) (w w' : ℕ → ℝ) :
    |signedSum (roughSet N) w - signedSum (roughSet N) w'| ≤
      (2/3) * distance N (Icc 1 N) w w' := by
  have hd : Disjoint (properLevels N) (roughSet N) := by
    apply disjoint_left.mpr
    intro q h h'
    exact (mem_filter.mp h').2.1.not_ge (mem_filter.mp h).2.2
  have hsub : properLevels N ∪ roughSet N ⊆ Icc 1 N :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he : distance N (properLevels N) w w' + distance N (roughSet N) w w' ≤
      distance N (Icc 1 N) w w' := by
    have ht := distance_le hsub N w w'
    unfold distance at *
    rw [sum_union hd] at ht
    exact ht
  linarith only [proper_bound N w w',singleton_bound N w w',he]

end RoughParity.Sharp
end

theorem Conjectures.Goldbach.RoughWindowDiscrepancy :
  (by
  classical
  exact ∀ (N : ℕ) (w v : ℕ → ℝ),
    let S := (Finset.Icc 1 N).filter fun q => N < 3*q ∧ 3*q < 2*N ∧ 1 < q ∧ N < q.minFac^5
    let J := fun h : ℕ → ℝ => ∑ q ∈ S, (ArithmeticFunction.liouville q:ℝ)*h q
    let D := fun d : ℕ =>
      let sc : Finset ℝ := insert 0 (((Finset.range (N+1)).product (Finset.range (N+1))).image
        (fun ab => |∑ q ∈ S, if ab.1 ≤ q ∧ q ≤ ab.2 then (if d ∣ q then (w-v) q else 0) else 0|))
      sc.max' ⟨0,Finset.mem_insert_self _ _⟩
    (|J w - J v| ≤ 4 * ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d^4 ≤ N^3), D d) ∧
    (|J w - J v| ≤ 2 * ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d^5 ≤ N^4), D d) ∧
    (|J w - J v| ≤ (2/3) * ∑ d ∈ Finset.Icc 1 N, D d)) := by
  intro N w v
  exact ⟨RoughParity.Sharp.factor_four N w v, RoughParity.Sharp.factor_two N w v,
    RoughParity.Sharp.factor_two_thirds N w v⟩
