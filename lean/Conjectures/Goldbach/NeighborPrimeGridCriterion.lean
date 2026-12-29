import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

section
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
end

section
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
end

section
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
end

section
open Finset
namespace RoughParity.Patterns

def pair (n x y : ℕ) : Prop :=
  x.Prime ∧ y.Prime ∧ x + y = n ∧ n < 3*x ∧ 3*x < 2*n

def grid (n p q h : ℕ) : Prop :=
  pair (n-3*h) (p-h) (q-2*h) ∧ pair (n-2*h) p (q-2*h) ∧
  pair (n-h) (p+h) (q-2*h) ∧ pair (n+h) (p-h) (q+2*h) ∧
  pair (n+2*h) p (q+2*h) ∧ pair (n+3*h) (p+h) (q+2*h)

theorem grid_iff {n p q h : ℕ} (hs : p+q = n) (hp : h ≤ p) (hq : 2*h ≤ q) :
    grid n p q h ↔
      (p-h).Prime ∧ p.Prime ∧ (p+h).Prime ∧ (q-2*h).Prime ∧ (q+2*h).Prime ∧
      q+4*h < 2*p ∧ p+5*h < 2*q := by
  unfold grid pair
  constructor
  · rintro ⟨⟨a,d,_,_,_⟩,⟨b,_,_,_,_⟩,⟨c,_,_,_,j⟩,⟨_,e,_,i,_⟩,_,_⟩
    exact ⟨a,b,c,d,e,by omega,by omega⟩
  · rintro ⟨a,b,c,d,e,i,j⟩
    repeat' first | apply And.intro | assumption | omega

theorem common_iff {n p q h : ℕ} (hs : p+q = n) (hp : h ≤ p) (hq : 2*h ≤ q)
    (g : grid n p q h) :
    p ∈ candidates n ∧ p-h ∈ candidates (n-h) ∧ p+h ∈ candidates (n+h) ↔
      n+h < q.minFac ^ 5 := by
  obtain ⟨a,b,c,d,_,i,j⟩ := (grid_iff hs hp hq).mp g
  have he := d.one_lt
  have l : n-h-(p-h) = q := by omega
  have r : n+h-(p+h) = q := by omega
  have z : n-p = q := by omega
  simp only [candidates, mem_filter, mem_range, l, r, z]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,u⟩
    exact u
  · intro hu
    repeat' first | apply And.intro | assumption | omega

end RoughParity.Patterns
end

theorem Conjectures.Goldbach.NeighborPrimeGridCriterion :
  (by
  classical
  exact ∀ (n p q h : ℕ), p+q = n → h ≤ p → 2*h ≤ q →
    let pair := fun N x y : ℕ => x.Prime ∧ y.Prime ∧ x+y=N ∧ N < 3*x ∧ 3*x < 2*N
    let keep := fun N : ℕ => (Finset.range N).filter fun x =>
      x.Prime ∧ N < 3*x ∧ 3*x < 2*N ∧ 1 < N-x ∧ N < (N-x).minFac^5
    ((pair (n-3*h) (p-h) (q-2*h) ∧ pair (n-2*h) p (q-2*h) ∧
      pair (n-h) (p+h) (q-2*h) ∧ pair (n+h) (p-h) (q+2*h) ∧
      pair (n+2*h) p (q+2*h) ∧ pair (n+3*h) (p+h) (q+2*h)) ∧
      (p ∈ keep n ∧ p-h ∈ keep (n-h) ∧ p+h ∈ keep (n+h))) ↔
      ((p-h).Prime ∧ p.Prime ∧ (p+h).Prime ∧ (q-2*h).Prime ∧ (q+2*h).Prime ∧
      q+4*h < 2*p ∧ p+5*h < 2*q) ∧ n+h < q.minFac^5) := by
  intro n p q h hs hp hq pair keep
  have e := RoughParity.Patterns.grid_iff hs hp hq
  constructor
  · rintro ⟨g,c⟩
    exact ⟨e.mp g,(RoughParity.Patterns.common_iff hs hp hq g).mp c⟩
  · rintro ⟨r,c⟩
    exact ⟨e.mpr r,(RoughParity.Patterns.common_iff hs hp hq (e.mpr r)).mpr c⟩
