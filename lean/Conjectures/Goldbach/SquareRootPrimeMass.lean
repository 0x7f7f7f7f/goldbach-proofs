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
namespace RoughParity.Half
open Columns (cons_parts nil_parts parts different roughSet slice restricted radius)
variable {q a b c d N : ℕ}

def entry (q : ℕ) : List ℕ → ℤ
  | [] => 1
  | [a] => if a*a ≤ q then -1 else 0
  | [a,b] => if a ≠ b ∧ a*b*(a*b) < q then 1 else 0
  | _ => 0

def total (q : ℕ) (l : List ℕ) := ∑ t ∈ parts l, entry q t

lemma add_column (q : ℕ) (s : Finset (List ℕ)) (l : List ℕ) :
    ∑ x ∈ insert l s, entry q x = (if l ∈ s then 0 else entry q l) +
      ∑ x ∈ s, entry q x := by
  by_cases h : l ∈ s
  · rw [insert_eq_of_mem h,ite_eq_left h,zero_add]
  · rw [sum_insert h,ite_eq_right h]

lemma empty (q : ℕ) : entry q [] = 1 := rfl
lemma triple (q a b c : ℕ) : entry q [a,b,c] = 0 := rfl
lemma long (q a b c d : ℕ) : entry q [a,b,c,d] = 0 := rfl
lemma repeat_pair (q a : ℕ) : entry q [a,a] = 0 := by simp [entry]

lemma opposites (h : q = a*b*(c*d)) :
    entry q [a,b] + entry q [c,d] ≤ 1 := by
  rcases le_total (a*b) (c*d) with h' | h'
  · have hu : q ≤ c*d*(c*d) := by rw [h]; exact Nat.mul_le_mul_right _ h'
    simp only [entry,hu.not_gt,and_false,ite_false]
    split <;> norm_num
  · have hu : q ≤ a*b*(a*b) := by rw [h]; exact Nat.mul_le_mul_left _ h'
    simp only [entry,hu.not_gt,and_false,ite_false]
    split <;> norm_num

lemma pair_range (q a b : ℕ) : 0 ≤ entry q [a,b] ∧ entry q [a,b] ≤ 1 := by
  simp only [entry]
  split <;> norm_num

lemma two (ha : 1 < a) (hab : a ≤ b) (hq : q = a*b) :
    total q [a,b] ≤ 0 := by
  have ha' : a*a ≤ q := by rw [hq]; exact Nat.mul_le_mul_left _ hab
  have ho : q ≤ a*b*(a*b) := by
    rw [hq]
    exact (grow_right (show 0 < a*b from Nat.mul_pos (by omega) (by omega))
      (ha.trans (grow_right (by omega) (by omega)))).le
  rcases hab.eq_or_lt with rfl|h <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,entry] <;> split_ifs <;> omega

lemma three (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) (hq : q = a*b*c) :
    total q [a,b,c] ≤ 0 := by
  have hb : 1 < b := by omega
  have hc : 1 < c := by omega
  have hb' : b*b ≤ q := by
    rw [hq,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left b hbc).trans (grow_left ha (by positivity)).le
  have ha' := (Nat.mul_le_mul hab hab).trans hb'
  have x : q ≤ a*c*(a*c) := by
    rw [hq,show a*b*c = a*c*b by ring]
    exact Nat.mul_le_mul_left _ (hbc.trans (grow_left ha (by omega)).le)
  have y : q ≤ b*c*(b*c) := by
    rw [hq,show a*b*c = b*c*a by ring]
    exact Nat.mul_le_mul_left _ ((hab.trans hbc).trans (grow_left hb (by omega)).le)
  have h₁ : entry q [a] = -1 := by simp [entry,ha']
  have h₂ : entry q [b] = -1 := by simp [entry,hb']
  have h₃ : entry q [c] ≤ 0 := by simp only [entry]; split <;> norm_num
  have h₄ : entry q [a,c] = 0 := by simp [entry,x.not_gt]
  have h₅ : entry q [b,c] = 0 := by simp [entry,y.not_gt]
  have h₆ := (pair_range q a b).2
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,empty,h₁,h₂,h₄,h₅,repeat_pair,triple] <;> omega

set_option maxHeartbeats 2000000 in
lemma four (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hq : q = a*b*c*d) (h5 : q < a^5) : total q [a,b,c,d] ≤ 0 := by
  have ha0 : 0 < a := by omega
  have hmin : a*a*a ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)
  have hd : d < a*a := by
    apply (Nat.mul_lt_mul_left (show 0 < a*a*a by positivity)).mp
    calc
      a*a*a*d ≤ a*b*c*d := Nat.mul_le_mul_right d hmin
      _ = q := hq.symm
      _ < a*a*a*(a*a) := by convert h5 using 1; ring
  have hmax : d*d < q := by
    rw [hq]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact (hd.trans (grow_right (by positivity) ha)).trans_le hmin
  have hs (r : ℕ) (hr : r ≤ d) : entry q [r] = -1 := by
    simp [entry,(Nat.mul_le_mul hr hr).trans hmax.le]
  have hx := opposites (q := q) (a := a) (b := b) (c := c) (d := d) (by rw [hq]; ring)
  have hy := opposites (q := q) (a := a) (b := c) (c := b) (d := d) (by rw [hq]; ring)
  have hz := opposites (q := q) (a := a) (b := d) (c := b) (d := c) (by rw [hq]; ring)
  have hu := (pair_range q a b).2
  have hv := (pair_range q a c).2
  have hw := (pair_range q a d).2
  have ht := (pair_range q b c).2
  have hr := (pair_range q b d).2
  have hp := (pair_range q c d).2
  rcases hab.eq_or_lt with rfl|hab' <;> rcases hbc.eq_or_lt with rfl|hbc' <;>
    rcases hcd.eq_or_lt with rfl|hcd' <;>
    simp only [total,cons_parts,nil_parts,image_insert,image_singleton,insert_union,
      singleton_union,add_column,sum_singleton,mem_insert,mem_singleton,List.cons.injEq] <;>
    simp (disch := omega) [different,empty,hs,repeat_pair,triple,long] <;> omega

theorem row_lower (hq : 1 < q) (hf : q < q.minFac^5) :
    total q q.primeFactorsList ≤ if q.Prime then 1 else 0 := by
  have hp : ∀ r ∈ q.primeFactorsList, Nat.Prime r :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  revert hp
  apply on_rough (F := fun n l => (∀ r ∈ l, Nat.Prime r) →
    total n l ≤ if n.Prime then 1 else 0) hq hf
  · intro n i hi he h
    have hp' : n.Prime := he.symm ▸ h i (by simp)
    have hs : n < i*i := by rw [he]; exact grow_right (by omega) hi
    simp [hp',total,cons_parts,nil_parts,entry,hs.not_ge]
  · intro n i j hi hij he _
    exact (two hi hij he).trans (by split <;> norm_num)
  · intro n i j k hi hij hjk _ he _
    exact (three hi hij hjk he).trans (by split <;> norm_num)
  · intro n i j k l hi hij hjk hkl he h₅ _
    exact (four hi hij hjk hkl he h₅).trans (by split <;> norm_num)

def levels (N : ℕ) := (Icc 1 N).filter fun d => d*d ≤ N

lemma small_index (hq : 0 < q) (hd : d ∣ q)
    (hne : entry q d.primeFactorsList ≠ 0) : d*d ≤ q := by
  have hp := Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd hq).ne'
  rw [← hp]
  rcases hl : d.primeFactorsList with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;>
    rw [hl] at hne <;> simp only [entry,List.prod_cons,List.prod_nil,mul_one] at hne ⊢ <;>
    (try split_ifs at hne) <;> omega

lemma read_levels (hq : 0 < q) (hn : q ≤ N) :
    ∑ d ∈ levels N, (if d ∣ q then entry q d.primeFactorsList else 0) =
      total q q.primeFactorsList := by
  unfold total
  rw [← sum_filter,← Columns.sum_parts hq]
  apply sum_subset_zero_on_sdiff
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq.ne'⟩
  · intro d hd
    obtain ⟨hdiv,hnot⟩ := mem_sdiff.mp hd
    by_contra hne
    have h := (Nat.mem_divisors.mp hdiv).1
    apply hnot
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hdiv,(Nat.le_of_dvd hq h).trans hn⟩,
      (small_index hq h hne).trans hn⟩,h⟩
  · intro _ _
    rfl

noncomputable section
def test (N : ℕ) (w : ℕ → ℝ) :=
  ∑ q ∈ roughSet N, (total q q.primeFactorsList:ℝ) * w q

def primeMass (N : ℕ) (w : ℕ → ℝ) :=
  ∑ q ∈ (roughSet N).filter Nat.Prime, w q

def cost (N : ℕ) (w v : ℕ → ℝ) :=
  ∑ d ∈ levels N, radius N (roughSet N) (w-v) d

def column (N : ℕ) (w : ℕ → ℝ) (d : ℕ) (l : List ℕ) :=
  ∑ q ∈ roughSet N, (entry q l:ℝ) * restricted d w q

theorem lower (N : ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ roughSet N, 0 ≤ w q) :
    test N w ≤ primeMass N w := by
  unfold test primeMass
  rw [sum_filter]
  apply sum_le_sum
  intro q hq
  obtain ⟨h,_,_,h₁,h₂⟩ := mem_filter.mp hq
  have hu := row_lower h₁ ((mem_Icc.mp h).2.trans_lt h₂)
  have ht : (total q q.primeFactorsList:ℝ) ≤ if q.Prime then 1 else 0 := by
    split_ifs at hu ⊢ <;> exact_mod_cast hu
  exact (mul_le_mul_of_nonneg_right ht (hw q hq)).trans_eq (by split <;> simp_all only
    [ite_true,ite_false,one_mul,zero_mul])

theorem read_test (N : ℕ) (w : ℕ → ℝ) :
    test N w = ∑ d ∈ levels N, column N w d d.primeFactorsList := by
  unfold test column
  rw [sum_comm (s := levels N)]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h,_,_,h₁,_⟩ := mem_filter.mp hq
  rw [← read_levels (by omega : 0 < q) (mem_Icc.mp h).2,Int.cast_sum,sum_mul]
  exact sum_congr rfl (fun d _ => by by_cases h' : d ∣ q <;> simp [restricted,h'])

lemma column_bound (N : ℕ) (w : ℕ → ℝ) (d : ℕ) (l : List ℕ) :
    |column N w d l| ≤ radius N (roughSet N) w d := by
  have hs : roughSet N ⊆ Icc 1 N := filter_subset _ _
  have hx := Columns.radius_covers hs w d
  have hv := (abs_nonneg _).trans (hx 1 N)
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · refine le_trans (le_of_eq ?_) (hx 1 N)
    congr 1
    exact sum_congr rfl (fun q hq => by simp [entry,mem_Icc.mp (hs hq)])
  · have h : column N w d [a] = -slice (roughSet N) (restricted d w) (a*a) N := by
      unfold column slice
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro q hq
      by_cases he : a*a ≤ q <;> simp [entry,he,(mem_Icc.mp (hs hq)).2]
    rw [h,abs_neg]
    exact hx _ _
  · by_cases he : a = b
    · simpa [column,entry,he] using hv
    · refine le_trans (le_of_eq ?_) (hx (a*b*(a*b)+1) N)
      congr 1
      apply sum_congr rfl
      intro q hq
      by_cases hu : a*b*(a*b) < q <;>
        simp [entry,he,hu,(mem_Icc.mp (hs hq)).2]
  · simpa [column,entry] using hv

theorem stable (N : ℕ) (w v : ℕ → ℝ) (hw : ∀ q ∈ roughSet N, 0 ≤ w q) :
    test N v - cost N w v ≤ primeMass N w := by
  have he : test N w - test N v = test N (w-v) := by
    simp only [test,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hu : |test N w - test N v| ≤ cost N w v := by
    rw [he,read_test]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => column_bound _ _ _ _)
  linarith only [lower N w hw,(abs_le.mp hu).1]

def trueWeight (N q : ℕ) : ℝ := if (N-q).Prime then 1 else 0

theorem goldbach (N : ℕ) (v : ℕ → ℝ)
    (h : cost N (trueWeight N) v < test N v) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ N = p+q := by
  have hpos : 0 < primeMass N (trueWeight N) :=
    (sub_pos.mpr h).trans_le (stable N _ v (by intro q _; unfold trueWeight; split <;> norm_num))
  by_contra hno
  apply hpos.ne'
  apply sum_eq_zero
  intro q hq
  obtain ⟨hr,hp⟩ := mem_filter.mp hq
  obtain ⟨hi,h₁,h₂,_⟩ := mem_filter.mp hr
  have hqN := (mem_Icc.mp hi).2
  unfold trueWeight
  exact ite_eq_right fun h' => hno ⟨N-q,q,h',hp,by omega,by omega,by omega⟩

end
end RoughParity.Half

theorem Conjectures.Goldbach.SquareRootPrimeMass :
  (by
  classical
  exact ∀ (N : ℕ) (w v : ℕ → ℝ),
    let S := (Finset.Icc 1 N).filter fun q => N < 3*q ∧ 3*q < 2*N ∧ 1 < q ∧ N < q.minFac^5
    let T := (Finset.Icc 1 N).filter fun d => d*d ≤ N
    let C : ℕ → List ℕ → ℤ := fun (q : ℕ) (l : List ℕ) => match l with
      | [] => (1:ℤ)
      | [a] => if a*a ≤ q then -1 else 0
      | [a,b] => if a ≠ b ∧ a*b*(a*b) < q then 1 else 0
      | _ => 0
    let H := ∑ d ∈ T, ∑ q ∈ S, (C q d.primeFactorsList : ℝ) * (if d ∣ q then v q else 0)
    let E := fun u : ℕ → ℝ => ∑ d ∈ T,
      let sc : Finset ℝ := insert 0 (((Finset.range (N+1)).product (Finset.range (N+1))).image
        (fun ab => |∑ q ∈ S, if ab.1 ≤ q ∧ q ≤ ab.2 then (if d ∣ q then (u-v) q else 0) else 0|))
      sc.max' ⟨0,Finset.mem_insert_self _ _⟩
    ((∀ q ∈ S, 0 ≤ w q) → H - E w ≤ ∑ q ∈ S.filter Nat.Prime, w q) ∧
    (E (fun q => if (N-q).Prime then 1 else 0) < H →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ N = p+q)) := by
  intro N w v S T C H E
  have ce : C = RoughParity.Half.entry := by
    funext q l
    match l with
    | [] | [_] | [_,_] | _::_::_::_ => rfl
  have he : H = RoughParity.Half.test N v := by
    rw [RoughParity.Half.read_test]
    unfold H
    rw [ce]
    rfl
  rw [he]
  exact ⟨RoughParity.Half.stable N w v,RoughParity.Half.goldbach N v⟩
