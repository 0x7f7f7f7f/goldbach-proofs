import Conjectures.SampleCompression.QuadraticBound.ActivationPrices
import Conjectures.SampleCompression.QuadraticBound.Contraction

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Hit

open Finset SampleCompression.Score SampleCompression.Contraction
open SampleCompression.ActivationPrices
open scoped Classical

variable {X A U Ω I H : Type*}

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> simp [bit]

section Sampling

variable [DecidableEq X]

def hit (E T : Finset X) : Bool := decide (∃ x ∈ E, x ∈ T)

def unit (v : X → ℝ) : Prop := ∀ x, 0 ≤ v x ∧ v x ≤ 1

def toss (p : ℝ) : Law Bool where
  prob b := if b then clip 0 1 p else 1 - clip 0 1 p
  nonneg b := by
    split
    · exact (clip_bounds zero_le_one p).1
    · exact sub_nonneg.mpr (clip_bounds zero_le_one p).2
  total := by simp

variable [Fintype X]

def draw (v : X → ℝ) : Law (X → Bool) := productLaw (fun x => toss (v x))

def table (F : Finset X) (b : X → Bool) : Finset X := F ∪ univ.filter (fun x => b x)

def chance (v : X → ℝ) (F E : Finset X) : ℝ :=
  avg (draw v) (fun b => bit (hit E (table F b)))

def length (v : X → ℝ) (F : Finset X) : ℝ :=
  avg (draw v) (fun b => ((table F b).card : ℝ))

theorem chance_nonneg (v : X → ℝ) (F E : Finset X) : 0 ≤ chance v F E :=
  le_avg (draw v) fun b => (bit_bounds (hit E (table F b))).1

theorem forced (v : X → ℝ) {F E : Finset X} (hx : ∃ x ∈ E, x ∈ F) :
    chance v F E = 1 := by
  have h (b : X → Bool) : bit (hit E (table F b)) = 1 := by
    obtain ⟨x, he, hf⟩ := hx
    have yes : ∃ y ∈ E, y ∈ table F b := ⟨x, he, mem_union_left _ hf⟩
    simp [bit, hit, yes]
  simp [chance, h]

theorem average_product (v : X → ℝ) (f : X → Bool → ℝ) :
    avg (draw v) (fun b => ∏ x, f x (b x)) =
      ∏ x, avg (toss (v x)) (f x) := by
  simp only [avg, draw, productLaw, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun x b => (toss (v x)).prob b * f x b)).symm

variable {v : X → ℝ}

theorem miss_product (hv : unit v) (E : Finset X) :
    1 - chance v ∅ E = ∏ x ∈ E, (1 - v x) := by
  let f := fun (x : X) (b : Bool) => if x ∈ E then 1 - bit b else (1 : ℝ)
  have avoid (b : X → Bool) :
      1 - bit (hit E (table ∅ b)) = ∏ x, f x (b x) := by
    by_cases h : ∃ x ∈ E, x ∈ table ∅ b
    · rw [hit, decide_eq_true h, show bit true = 1 from rfl, sub_self]
      obtain ⟨x, hx, hb⟩ := h
      have ht : b x = true := by simpa [table] using hb
      exact (prod_eq_zero (mem_univ x) (by simp [f, hx, ht, bit])).symm
    · rw [hit, decide_eq_false h, show bit false = 0 from rfl, sub_zero]
      symm
      apply prod_eq_one
      intro x _
      by_cases hx : x ∈ E
      · have no : b x ≠ true := fun hb => h ⟨x, hx, by simp [table, hb]⟩
        simp [f, hx, bit, no]
      · simp [f, hx]
  have each (x : X) : avg (toss (v x)) (f x) = if x ∈ E then 1 - v x else 1 := by
    have hp : clip 0 1 (v x) = v x :=
      by rw [clip, min_eq_right (hv x).2, max_eq_right (hv x).1]
    by_cases hx : x ∈ E <;> simp [avg, toss, hp, f, bit, hx]
  calc
    _ = avg (draw v) (fun b => 1 - bit (hit E (table ∅ b))) := by
      rw [avg_sub, avg_const, chance]
    _ = ∏ x, avg (toss (v x)) (f x) := by
      simp only [avoid]
      exact average_product v f
    _ = _ := by simp only [each, prod_ite_mem, univ_inter]

omit [Fintype X] in
theorem product_bound (hv : unit v) (E : Finset X) :
    (1 + ∑ x ∈ E, v x) * (∏ x ∈ E, (1 - v x)) ≤ 1 := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    have hp : 0 ≤ ∏ y ∈ E, (1 - v y) :=
      prod_nonneg (fun y _ => sub_nonneg.mpr (hv y).2)
    have hs : 0 ≤ ∑ y ∈ E, v y := sum_nonneg (fun y _ => (hv y).1)
    have h := mul_nonneg (mul_nonneg (hv x).1 (add_nonneg (hv x).1 hs)) hp
    rw [sum_insert hx, prod_insert hx]
    linarith only [ih, h]

theorem chance_lower (hv : unit v) (F E : Finset X) :
    min 1 (∑ x ∈ E, v x) ≤ 2 * chance v F E := by
  have monotone : chance v ∅ E ≤ chance v F E := by
    apply avg_le_avg
    intro b
    by_cases h : ∃ x ∈ E, x ∈ table ∅ b
    · have h' : ∃ x ∈ E, x ∈ table F b := by
        obtain ⟨x, hx, hb⟩ := h
        exact ⟨x, hx, mem_union_right _ (by simpa [table] using hb)⟩
      simp [hit, h, h']
    · rw [hit, decide_eq_false h]
      exact (bit_bounds _).1
  have h := product_bound hv E
  rw [← miss_product hv] at h
  rcases le_total 1 (∑ x ∈ E, v x) with hi | lo
  · rw [min_eq_left hi]
    have upper : chance v ∅ E ≤ 1 := avg_le _ (fun _ => (bit_bounds _).2)
    have h' := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr upper)
    linarith only [h, h', monotone]
  · rw [min_eq_right lo]
    have h' := mul_nonneg (sub_nonneg.mpr lo) (chance_nonneg v ∅ E)
    linarith only [h, h', monotone]

theorem length_le (hv : unit v) (F : Finset X) :
    length v F ≤ (F.card : ℝ) + ∑ x, v x := by
  have one (x : X) : avg (draw v) (fun b => bit (b x)) = v x := by
    have h := miss_product hv {x}
    have e (b : X → Bool) : bit (hit {x} (table ∅ b)) = bit (b x) := by
      simp [hit, table]
    simp only [chance, e, prod_singleton] at h
    linarith only [h]
  have hlen (b : X → Bool) :
      ((table F b).card : ℝ) ≤ (F.card : ℝ) + ∑ x, bit (b x) := by
    simp only [bit, sum_boole]
    exact_mod_cast card_union_le F (univ.filter fun x => b x)
  exact (avg_le_avg (draw v) hlen).trans_eq (by rw [avg_add, avg_const, avg_sum]; simp [one])

end Sampling

section RowPrice

variable [Fintype Ω] [Fintype A] [DecidableEq H]

theorem conditional_load [DecidableEq A] (q : Law Ω)
    {G : A → Finset H} {row : A → H} {index : A → I}
    {active : Ω → A → Bool} {p r : A → ℝ} {mass : H → ℝ}
    (uses : ∀ a b, row a ∈ G b ↔ row a = row b)
    (unique : ∀ a b, row a = row b → index a = index b → a = b)
    (hp : ∀ a, 0 ≤ p a) (hr : ∀ a, 0 < r a)
    (small : ∀ a, p a ≤ r a * mass (row a))
    (rowSum : ∀ a, load G p (row a) ≤ mass (row a))
    (margin : ∀ a, avg q (fun w => bit (active w a)) = r a)
    (pair : ∀ a b, index a ≠ index b →
      avg q (fun w => bit (active w a) * bit (active w b)) = r a * r b)
    (a : A) :
    avg q (fun w => bit (active w a) * load G (quote active p r w) (row a)) ≤
      2 * r a * mass (row a) := by
  have single (b : A) :
      avg q (fun w => bit (active w a) *
        (if row a ∈ G b then quote active p r w b else 0)) ≤
      r a * (if row a ∈ G b then p b else 0) +
        (if a = b then r a * mass (row a) else 0) := by
    by_cases eq : a = b
    · subst b
      have e (w : Ω) : bit (active w a) * quote active p r w a =
          (p a / r a) * bit (active w a) := by
        cases h : active w a <;> simp [quote, bit, h]
      simp only [ite_eq_left ((uses a a).mpr rfl), e, avg_mul, margin,
        div_mul_cancel₀ _ (hr a).ne']
      exact (small a).trans (le_add_of_nonneg_left (mul_nonneg (hr a).le (hp a)))
    by_cases inc : row a ∈ G b
    · have ne : index a ≠ index b := fun he => eq (unique a b ((uses a b).mp inc) he)
      have e (w : Ω) : bit (active w a) * quote active p r w b =
          (p b / r b) * (bit (active w a) * bit (active w b)) := by
        cases h : active w b <;> simp [quote, bit, h, mul_comm]
      simp only [ite_eq_left inc, ite_eq_right eq, e, avg_mul, pair a b ne, add_zero]
      rw [mul_left_comm, div_mul_cancel₀ _ (hr b).ne']
    · simp [inc, eq]
  simp only [load, mul_sum, avg_sum]
  have h := sum_le_sum (s := univ) (fun b _ => single b)
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ a)] at h
  have bound := mul_le_mul_of_nonneg_left (rowSum a) (hr a).le
  unfold load at bound
  linarith only [h, bound]

theorem bad_row (q : Law Ω) {G : A → Finset H} {v : Ω → H → ℝ}
    {c : H → ℝ} {w : Ω → A → ℝ} {on : Ω → Bool} {r m : ℝ}
    (hw : ∀ ω a, 0 ≤ w ω a) (hc : ∀ x, 0 < c x)
    (fix : ∀ ω, PriceFixed G (w ω) c (v ω)) (h : H)
    (hm : 0 < m) (chargeRow : c h = 32768 * m)
    (bound : avg q (fun ω => bit (on ω) * load G (w ω) h) ≤ 2 * r * m) :
    avg q (fun ω => bit (on ω) * v ω h) ≤ r / 16384 := by
  have local_bound (ω : Ω) :
      c h * (bit (on ω) * v ω h) ≤ bit (on ω) * load G (w ω) h := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (bit_bounds _).1
    rcases ((fix ω).range h).1.eq_or_lt with eq | pos
    · rw [← eq, mul_zero]
      exact sum_nonneg fun a _ => by split <;> [exact hw ω a; exact le_rfl]
    · exact (mul_le_of_le_one_right (hc h).le ((fix ω).range h).2).trans
        ((fix ω).original_load (hw ω) hc pos)
  have h' := (avg_le_avg q local_bound).trans bound
  rw [avg_mul, chargeRow] at h'
  apply le_of_mul_le_mul_right _ hm
  linarith only [h']

end RowPrice

def gate (s t : ℝ) : ℝ := s * (1 - t)

def weight (keep : Bool) (p r s t : ℝ) : ℝ :=
  if keep then (p / r) * gate s t else 0

def target (bottom : Bool) (price : ℝ) : ℝ := if bottom then 1 else price

theorem gate_range {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gate s t ∧ gate s t ≤ s :=
  ⟨mul_nonneg hs.1 (sub_nonneg.mpr ht.2), mul_le_of_le_one_right hs.1 (by linarith [ht.1])⟩

section Positive

variable [Fintype Ω]

theorem avg_le_on_support (q : Law Ω) {f g : Ω → ℝ}
    (ok : ∀ w, 0 < q.prob w → f w ≤ g w) : avg q f ≤ avg q g := by
  apply sum_le_sum
  intro w _
  rcases (q.nonneg w).eq_or_lt with eq | pos
  · simp only [← eq, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (ok w pos) pos.le

theorem fresh (q : Law Ω) (on : Ω → Bool) (u : Ω → ℝ) (bottom : Bool)
    {s t : ℝ} (activation : avg q (fun w => bit (on w)) = s)
    (loss : avg q (fun w => bit (on w) * u w) = s * t) :
    avg q (fun w => bit (on w) * (gate s t * target bottom (u w))) =
      s * (gate s t * target bottom t) := by
  cases bottom with
  | true =>
    simp only [target, if_true, mul_one]
    simp only [avg, ← mul_assoc, ← sum_mul]
    exact congrArg (fun x => x * gate s t) activation
  | false =>
    simp only [target, Bool.false_eq_true, if_false, mul_left_comm (bit _) (gate s t)]
    rw [avg_mul, loss]
    ring

variable [Fintype X] [DecidableEq X]

def priced (v : X → ℝ) (E : Finset X) (b : ℝ) : ℝ :=
  min 1 ((∑ x ∈ E, v x) + b)

omit [Fintype Ω] in

theorem positive_point {v : X → ℝ} {F E : Finset X} {b s t : ℝ}
    {on sign bottom : Bool} (hv : unit v) (hb : 0 ≤ b)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (pos : on = true → sign = true)
    (force : bottom = true → on = true → ∃ x ∈ E, x ∈ F) :
    bit on * (gate s t * target bottom (priced v E b)) ≤
      2 * (gate s t * (bit sign * chance v F E)) + bit on * b := by
  have h := gate_range hs ht
  have n := chance_nonneg v F E
  cases ho : on
  · simp only [show bit false = 0 from rfl, zero_mul, add_zero]
    exact mul_nonneg (by norm_num)
      (mul_nonneg h.1 (mul_nonneg (bit_bounds _).1 n))
  rw [pos ho, show bit true = 1 from rfl, one_mul, one_mul, one_mul]
  have htarget : target bottom (priced v E b) ≤ 2 * chance v F E + b := by
    cases he : bottom
    · change min 1 ((∑ x ∈ E, v x) + b) ≤ _
      have lo := chance_lower hv F E
      rcases le_total 1 (∑ x ∈ E, v x) with big | small
      · rw [min_eq_left big] at lo
        exact (min_le_left _ _).trans (by linarith only [lo, hb])
      · rw [min_eq_right small] at lo
        exact (min_le_right _ _).trans (by linarith only [lo])
    · rw [forced v (force he ho)]
      change (1 : ℝ) ≤ _
      linarith only [hb]
  have charge_once := mul_le_of_le_one_left hb (h.2.trans hs.2)
  linarith only [charge_once, mul_le_mul_of_nonneg_left htarget h.1]

theorem positive (q : Law Ω) (E : Finset X) (F : Ω → Finset X) (v : Ω → X → ℝ)
    (hv : ∀ w, unit (v w)) {on sign : Ω → Bool} {bottom : Bool} {p r : ℝ}
    {b s t : Ω → ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hb : ∀ w, 0 ≤ b w) (hs : ∀ w, s w ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ w, t w ∈ Set.Icc (0 : ℝ) 1)
    (pos : ∀ w, 0 < q.prob w → on w = true → sign w = true)
    (force : ∀ w, 0 < q.prob w → bottom = true → on w = true → ∃ x ∈ E, x ∈ F w)
    (good : r / 8192 ≤ avg q (fun w => bit (on w) *
      (gate (s w) (t w) * target bottom (priced (v w) E (b w)))))
    (bad : avg q (fun w => bit (on w) * b w) ≤ r / 16384) :
    p / 32768 ≤ avg q (fun w => weight true p r (s w) (t w) *
        (bit (sign w) * chance (v w) (F w) E)) := by
  have h := good.trans (avg_le_on_support q fun w hw =>
    positive_point (hv w) (hb w) (hs w) (ht w) (pos w hw) (force w hw))
  rw [avg_add, avg_mul] at h
  have hh : r / 32768 ≤ avg q (fun w => gate (s w) (t w) *
      (bit (sign w) * chance (v w) (F w) E)) := by linarith only [h, bad]
  simp only [weight, if_true, mul_assoc (p / r)]
  rw [avg_mul]
  have hc := mul_le_mul_of_nonneg_left hh (div_nonneg hp hr.le)
  exact le_trans (by rw [← mul_div_assoc, div_mul_cancel₀ _ hr.ne']) hc

end Positive

section Negative

variable [Fintype Ω]

theorem erased_factor [Fintype I] [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] (law : ∀ i, Law (V i)) (i : I)
    (s g : (∀ i, V i) → ℝ)
    (own : ∀ u v, u i = v i → s u = s v)
    (erased : ∀ u v, (∀ j, j ≠ i → u j = v j) → g u = g v) :
    avg (productLaw law) (fun u => s u * g u) =
      avg (productLaw law) s * avg (productLaw law) g :=
  independent_masks law (fun j => decide (j = i)) s g
    (fun u v h => own u v (h i (by simp)))
    (fun u v h => erased u v (fun j hj => h j (by simp [Contraction.flip, hj])))

theorem negative (q : Law Ω) (keep : Bool) {p r : ℝ} {s t g : Ω → ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hs : ∀ w, s w ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ w, t w ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ w, 0 ≤ g w)
    (erased : avg q (fun w => s w * g w) = r * avg q g) :
    avg q (fun w => weight keep p r (s w) (t w) * g w) ≤ p * avg q g := by
  have upper (w : Ω) : weight keep p r (s w) (t w) * g w ≤ (p/r) * (s w * g w) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hg w)
    unfold weight
    split
    · exact mul_le_mul_of_nonneg_left (gate_range (hs w) (ht w)).2 (div_nonneg hp hr.le)
    · exact mul_nonneg (div_nonneg hp hr.le) (hs w).1
  apply (avg_le_avg q upper).trans_eq
  rw [avg_mul, erased, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

end Negative

section Length

variable [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype A]

omit [Fintype A] [Fintype X] in
theorem forced_length [Fintype I] (q : Law Ω) (z : I → X) (extra : Ω → I → Bool)
    (π : I → ℝ) (D : ℝ) (total : ∑ i, π i = 1)
    (chance_eq : ∀ i, avg q (fun w => bit (extra w i)) = D * π i) :
    avg q (fun w => (((univ.filter fun i => extra w i).image z).card : ℝ)) ≤ D := by
  have h (w : Ω) : (((univ.filter fun i => extra w i).image z).card : ℝ) ≤
      ∑ i, bit (extra w i) := by
    simp only [bit, sum_boole]
    exact Nat.cast_le.mpr card_image_le
  exact (avg_le_avg q h).trans_eq (by rw [avg_sum]; simp only [chance_eq, ← mul_sum,
    total, mul_one])

theorem column_length [Fintype H] [DecidableEq H] (q : Law Ω)
    {G : A → Finset (X ⊕ H)} {w : Ω → A → ℝ} {v : Ω → (X ⊕ H) → ℝ}
    {c : X ⊕ H → ℝ} {D : ℝ} (hd : 0 < D)
    (hw : ∀ ω a, 0 ≤ w ω a) (hc : ∀ x, 0 < c x) (col : ∀ x, c (.inl x) = 1 / D)
    (price : ∀ ω, PriceFixed G (w ω) c (v ω))
    (total : avg q (fun ω => ∑ a, w ω a) ≤ 1) :
    avg q (fun ω => ∑ x, v ω (.inl x)) ≤ D := by
  have one (ω : Ω) : (∑ x, v ω (.inl x)) ≤ D * ∑ a, w ω a := by
    have h := (price ω).price_bound (hw ω) hc
    rw [Fintype.sum_sum_type] at h
    have row : 0 ≤ ∑ j : H, c (.inr j) * v ω (.inr j) :=
      sum_nonneg (fun j _ => mul_nonneg (hc _).le ((price ω).range _).1)
    simp only [col, ← mul_sum] at h
    have h' : 1 / D * (∑ x, v ω (.inl x)) ≤ ∑ a, w ω a := by linarith only [h, row]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hd] at h'
    exact h'
  apply (avg_le_avg q one).trans
  rw [avg_mul]
  exact mul_le_of_le_one_right hd.le total

omit [Fintype A] in
theorem layer_length (q : Law Ω) {D : ℝ} {v : Ω → X → ℝ} {F : Ω → Finset X}
    (hv : ∀ ω, unit (v ω)) (columns : avg q (fun w => ∑ x, v w x) ≤ D)
    (extras : avg q (fun w => ((F w).card : ℝ)) ≤ D) :
    avg q (fun w => length (v w) (F w)) ≤ 2 * D := by
  have h := avg_le_avg q (fun w => length_le (hv w) (F w))
  rw [avg_add] at h
  linarith only [h, columns, extras]

omit [Fintype Ω] in

theorem hit_load {E : A → Finset X} {p : A → ℝ} {limit : ℝ}
    (hp : ∀ a, 0 ≤ p a) (small : ∀ x, load E p x ≤ limit) (T : Finset X) :
    (∑ a, p a * bit (hit (E a) T)) ≤ limit * (T.card : ℝ) := by
  let f := fun x => if x ∈ T then (1 : ℝ) else 0
  have hn (x : X) : 0 ≤ f x := by unfold f; split <;> norm_num
  have one (a : A) : bit (hit (E a) T) ≤ charge E f a := by
    by_cases h : ∃ x ∈ E a, x ∈ T
    · rw [hit, decide_eq_true h]
      obtain ⟨x, he, ht⟩ := h
      have h' := single_le_sum (f := f) (fun y _ => hn y) he
      rw [show f x = 1 by simp [f, ht]] at h'
      exact h'
    · rw [hit, decide_eq_false h]
      exact sum_nonneg (fun x _ => hn x)
  calc
    _ ≤ ∑ a, p a * charge E f a := sum_le_sum
      (fun a _ => mul_le_mul_of_nonneg_left (one a) (hp a))
    _ = _ := (load_sum E p f).symm
    _ ≤ ∑ x, limit * f x := sum_le_sum
      (fun x _ => mul_le_mul_of_nonneg_right (small x) (hn x))
    _ = _ := by rw [← mul_sum]; simp [f]

omit [Fintype Ω] in
theorem hit_mass {E : A → Finset X} {p : A → ℝ} {limit : ℝ}
    (hp : ∀ a, 0 ≤ p a) (small : ∀ x, load E p x ≤ limit) (v : X → ℝ) (F : Finset X) :
    (∑ a, p a * chance v F (E a)) ≤ limit * length v F := by
  have h := avg_le_avg (draw v) (fun b => hit_load hp small (table F b))
  rw [avg_sum, avg_mul] at h
  simp only [avg_mul] at h
  exact h

end Length

section Sum

variable [Fintype Ω] [Fintype A] [Fintype X] [DecidableEq X]

theorem decompose (q : Law Ω) (E : A → Finset X)
    (F : Ω → Finset X) (v : Ω → X → ℝ) (z : Ω → A → ℝ) (sign : Ω → A → Bool) :
    avg q (fun w => avg (draw (v w)) (fun b =>
      ∑ a, z w a * bitScore (sign w a) (hit (E a) (table (F w) b)))) =
    (∑ a, avg q (fun w => z w a * (bit (sign w a) * chance (v w) (F w) (E a)))) -
    ∑ a, avg q (fun w => z w a * (bit (!sign w a) * chance (v w) (F w) (E a))) := by
  have splitBit (s h : Bool) :
      bitScore s h = bit s * bit h - bit (!s) * bit h := by
    cases s <;> cases h <;> norm_num [bitScore, bit]
  simp only [splitBit, avg_sum, avg_mul, avg_sub, mul_sub, sum_sub_distrib, chance]

theorem aggregate (q : Law Ω) (E : A → Finset X)
    (F : Ω → Finset X) (v : Ω → X → ℝ) (z : Ω → A → ℝ) (sign : Ω → A → Bool)
    {p base : A → ℝ} {D ζ : ℝ} (hd : 0 < D) (hz : 0 ≤ ζ)
    (tiny : ζ ≤ 1 / 2097152) (hp : ∀ a, 0 ≤ p a)
    (enough : 1 / 16 ≤ ∑ a, base a)
    (small : ∀ x, load E p x ≤ ζ / D)
    (short : avg q (fun w => length (v w) (F w)) ≤ 2 * D)
    (plus : ∀ a, base a / 32768 ≤ avg q (fun w => z w a *
      (bit (sign w a) * chance (v w) (F w) (E a))))
    (minus : ∀ a, avg q (fun w => z w a *
      (bit (!sign w a) * chance (v w) (F w) (E a))) ≤
      p a * avg q (fun w => chance (v w) (F w) (E a))) :
    1 / 1048576 ≤ avg q (fun w => avg (draw (v w)) (fun b =>
      ∑ a, z w a * bitScore (sign w a) (hit (E a) (table (F w) b)))) := by
  rw [decompose]
  have positive_sum := sum_le_sum (s := univ) (fun a _ => plus a)
  simp only [div_eq_mul_inv, ← sum_mul] at positive_sum
  rw [← div_eq_mul_inv] at positive_sum
  have neg := avg_le_avg q (fun w => hit_mass hp small (v w) (F w))
  rw [avg_sum, avg_mul] at neg
  simp only [avg_mul] at neg
  have negative_sum := (sum_le_sum (s := univ) (fun a _ => minus a)).trans neg
  have hneg := negative_sum.trans (mul_le_mul_of_nonneg_left short (div_nonneg hz hd.le))
  rw [mul_left_comm, div_mul_cancel₀ _ hd.ne'] at hneg
  linarith only [enough, positive_sum, hneg, tiny]

theorem signed_hit (q : Law Ω) (E : A → Finset X) (F : Ω → Finset X)
    (v : Ω → X → ℝ) (sign on : Ω → A → Bool) (keep bottom : A → Bool)
    (p r : A → ℝ) (s t row : Ω → A → ℝ)
    {D ζ : ℝ} (hd : 0 < D) (hz : 0 ≤ ζ) (tiny : ζ ≤ 1 / 2097152)
    (hp : ∀ a, 0 ≤ p a) (hr : ∀ a, 0 < r a)
    (enough : 1 / 16 ≤ ∑ a, if keep a then p a else 0)
    (small : ∀ x, load E p x ≤ ζ / D)
    (hv : ∀ w, unit (v w))
    (columns : avg q (fun w => ∑ x, v w x) ≤ D)
    (extras : avg q (fun w => ((F w).card : ℝ)) ≤ D)
    (hb : ∀ w a, 0 ≤ row w a)
    (hs : ∀ w a, s w a ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ w a, t w a ∈ Set.Icc (0 : ℝ) 1)
    (pos : ∀ w a, 0 < q.prob w → on w a = true → sign w a = true)
    (force : ∀ w a, 0 < q.prob w → bottom a = true → on w a = true → ∃ x ∈ E a, x ∈ F w)
    (good : ∀ a, keep a = true → r a / 8192 ≤ avg q (fun w => bit (on w a) *
      (gate (s w a) (t w a) * target (bottom a) (priced (v w) (E a) (row w a)))))
    (bad : ∀ a, avg q (fun w => bit (on w a) * row w a) ≤ r a / 16384)
    (erased : ∀ a, avg q (fun w => s w a *
      (bit (!sign w a) * chance (v w) (F w) (E a))) =
      r a * avg q (fun w => bit (!sign w a) * chance (v w) (F w) (E a))) :
    1 / 1048576 ≤ avg q (fun w => avg (draw (v w)) (fun b =>
      ∑ a, weight (keep a) (p a) (r a) (s w a) (t w a) *
        bitScore (sign w a) (hit (E a) (table (F w) b)))) := by
  refine aggregate q E F v _ sign hd hz tiny hp enough small
    (layer_length q hv columns extras) ?_ ?_
  · intro a
    cases eq : keep a with
    | false => simp [weight]
    | true =>
      exact positive q (E a) F v hv (hp a) (hr a) (fun w => hb w a)
        (fun w => hs w a) (fun w => ht w a) (fun w => pos w a)
        (fun w => force w a) (good a eq) (bad a)
  · intro a
    refine le_trans (negative q (keep a) (hp a) (hr a)
      (fun w => hs w a) (fun w => ht w a)
      (fun w => mul_nonneg (bit_bounds _).1 (chance_nonneg _ _ _)) (erased a)) ?_
    exact mul_le_mul_of_nonneg_left (avg_le_avg q fun w =>
      mul_le_of_le_one_left (chance_nonneg _ _ _) (bit_bounds _).2) (hp a)

end Sum

section Combined

variable [Fintype A] [DecidableEq X] [DecidableEq H]

omit [DecidableEq X] [DecidableEq H] in

theorem kept_mass {r p : A → ℝ}
    (total : 1 / 8 ≤ ∑ a, p a)
    (top : (1 / 8) * (∑ a with r a = 1 / 4, p a) ≤
      (1 / 32768) * ∑ a, p a) :
    1 / 16 ≤ ∑ a, if decide (r a ≠ 1 / 4) then p a else 0 := by
  have splitMass :
      (∑ a, if decide (r a ≠ 1 / 4) then p a else 0) +
        (∑ a with r a = 1 / 4, p a) = ∑ a, p a := by
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases eq : r a = 1 / 4 <;> simp [eq, -one_div]
  linarith only [total, top, splitMass]

def uses (E : A → Finset X) (owner : A → H) (a : A) : Finset (X ⊕ H) :=
  insert (.inr (owner a)) ((E a).image Sum.inl)

omit [Fintype A] in
theorem charge_uses (E : A → Finset X) (owner : A → H) (v : X ⊕ H → ℝ) (a : A) :
    rejection (uses E owner) v a =
      priced (fun x => v (.inl x)) (E a) (v (.inr (owner a))) := by
  unfold rejection charge uses priced
  rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => Sum.inl.inj h), add_comm]

variable [Fintype X] [Fintype H] [Fintype Ω] [DecidableEq A]

theorem priced_layer (q : Law Ω) (E : A → Finset X) (owner : A → H)
    (index : A → I) (F : Ω → Finset X) (v : Ω → X ⊕ H → ℝ)
    (sign on : Ω → A → Bool) (keep bottom : A → Bool)
    (p r : A → ℝ) (s t : Ω → A → ℝ) (mass : H → ℝ) (c : X ⊕ H → ℝ)
    {D ζ : ℝ} (hd : 0 < D) (hz : 0 ≤ ζ) (tiny : ζ ≤ 1 / 2097152)
    (hp : ∀ a, 0 ≤ p a) (hr : ∀ a, 0 < r a)
    (total : (∑ a, p a) ≤ 1)
    (enough : 1 / 16 ≤ ∑ a, if keep a then p a else 0)
    (unique : ∀ a b, owner a = owner b → index a = index b → a = b)
    (hm : ∀ a, 0 < mass (owner a)) (individual : ∀ a, p a ≤ r a * mass (owner a))
    (rowSum : ∀ a, load (uses E owner) p (.inr (owner a)) ≤ mass (owner a))
    (colSum : ∀ x, load (uses E owner) p (.inl x) ≤ ζ / D)
    (hc : ∀ x, 0 < c x) (col : ∀ x, c (.inl x) = 1 / D)
    (row : ∀ a, c (.inr (owner a)) = 32768 * mass (owner a))
    (fix : ∀ w, PriceFixed (uses E owner) (quote on p r w) c (v w))
    (margin : ∀ a, avg q (fun w => bit (on w a)) = r a)
    (pair : ∀ a b, index a ≠ index b →
      avg q (fun w => bit (on w a) * bit (on w b)) = r a * r b)
    (extras : avg q (fun w => ((F w).card : ℝ)) ≤ D)
    (hs : ∀ w a, s w a ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ w a, t w a ∈ Set.Icc (0 : ℝ) 1)
    (pos : ∀ w a, 0 < q.prob w → on w a = true → sign w a = true)
    (force : ∀ w a, 0 < q.prob w → bottom a = true → on w a = true →
      ∃ x ∈ E a, x ∈ F w)
    (good : ∀ a, keep a = true → r a / 8192 ≤ avg q (fun w => bit (on w a) *
      (gate (s w a) (t w a) * target (bottom a) (rejection (uses E owner) (v w) a))))
    (erased : ∀ a, avg q (fun w => s w a *
      (bit (!sign w a) * chance (fun x => v w (.inl x)) (F w) (E a))) =
      r a * avg q (fun w => bit (!sign w a) *
        chance (fun x => v w (.inl x)) (F w) (E a))) :
    avg q (fun w => length (fun x => v w (.inl x)) (F w)) ≤ 2 * D ∧
    1 / 1048576 ≤ avg q (fun w => avg (draw (fun x => v w (.inl x))) (fun b =>
      ∑ a, weight (keep a) (p a) (r a) (s w a) (t w a) *
        bitScore (sign w a) (hit (E a) (table (F w) b)))) := by
  have hw (w : Ω) (a : A) : 0 ≤ quote on p r w a := by
    unfold quote
    split
    · exact div_nonneg (hp a) (hr a).le
    · exact le_rfl
  have hmarginal (a : A) : (∑ w, if on w a then q.prob w else 0) = r a := by
    simpa [avg, bit, mul_ite] using margin a
  have ew : avg q (fun w => ∑ a, quote on p r w a) ≤ 1 :=
    (expected_quotes (p := p) hr hmarginal).le.trans total
  have cols := column_length q hd hw hc col fix ew
  have hv (w : Ω) : unit (fun x => v w (.inl x)) :=
    fun x => (fix w).range (.inl x)
  refine ⟨layer_length q hv cols extras, ?_⟩
  have small (x : X) : load E p x ≤ ζ / D := by
    simpa [load, uses] using colSum x
  have good' := good
  simp only [charge_uses] at good'
  refine signed_hit q E F (fun w x => v w (.inl x)) sign on keep bottom p r s t
    (fun w a => v w (.inr (owner a))) hd hz tiny hp hr enough small hv cols extras
    (fun w a => ((fix w).range _).1) hs ht pos force good' ?_ erased
  intro a
  have bound := conditional_load (row := fun a => Sum.inr (owner a))
    (G := uses E owner) (mass := Sum.elim (fun _ => 0) mass)
    (index := index) q (fun i j => by simp [uses])
    (fun i j eq => unique i j (Sum.inr.inj eq)) hp hr individual rowSum margin pair a
  exact bad_row q hw hc fix (.inr (owner a)) (hm a) (row a) bound

end Combined

section Conditional

variable [Fintype U] [Fintype Ω]

def experiment (base : Law U) (k : U → Law Ω) : Law (U × Ω) where
  prob z := base.prob z.1 * (k z.1).prob z.2
  nonneg z := mul_nonneg (base.nonneg _) ((k _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

theorem average_experiment (base : Law U) (k : U → Law Ω) (f : U × Ω → ℝ) :
    avg (experiment base k) f = avg base (fun u => avg (k u) (fun w => f (u,w))) := by
  simp only [avg, experiment, Fintype.sum_prod_type, mul_assoc, mul_sum]

theorem block_gain (base : Law U) (k : U → Law Ω) (on : U × Ω → Bool)
    (cost : U × Ω → ℝ) (bottom : Bool) {s t : U → ℝ} {r : ℝ}
    (activation : ∀ u, avg (k u) (fun w => bit (on (u,w))) = s u)
    (loss : ∀ u, avg (k u) (fun w => bit (on (u,w)) * cost (u,w)) = s u * t u)
    (overlap : r / 8192 ≤ avg base (fun u =>
        s u * (gate (s u) (t u) * target bottom (t u)))) :
    r / 8192 ≤ avg (experiment base k) (fun z =>
      bit (on z) * (gate (s z.1) (t z.1) * target bottom (cost z))) := by
  rw [average_experiment]
  refine overlap.trans_eq (congrArg (avg base) ?_)
  funext u
  exact (fresh (k u) (fun w => on (u,w)) (fun w => cost (u,w))
    bottom (activation u) (loss u)).symm

omit [Fintype U] in

theorem erased_experiment [Fintype I] [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] (law : ∀ i, Law (V i)) (k : (∀ i, V i) → Law Ω)
    (i : I) (s : (∀ i, V i) → ℝ) (g : (∀ i, V i) × Ω → ℝ) {r : ℝ}
    (margin : avg (productLaw law) s = r)
    (own : ∀ u v, u i = v i → s u = s v)
    (erased : ∀ u v, (∀ j, j ≠ i → u j = v j) →
      avg (k u) (fun w => g (u,w)) = avg (k v) (fun w => g (v,w))) :
    avg (experiment (productLaw law) k) (fun z => s z.1 * g z) =
      r * avg (experiment (productLaw law) k) g := by
  rw [average_experiment, average_experiment]
  simp only [avg_mul]
  rw [← margin]
  exact erased_factor law i s (fun u => avg (k u) (fun w => g (u,w))) own erased

variable [Fintype A] [DecidableEq X]

omit [Fintype U] [Fintype A] [DecidableEq X] in
theorem conditional_weight (q : Law Ω) {on : Ω → A → Bool} {E : A → Finset X}
    {p r : A → ℝ} {v : Ω → X → ℝ} {s t : ℝ} (a : A) (keep : Bool)
    (hp : 0 ≤ p a) (hr : 0 < r a) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (activation : avg q (fun w => bit (on w a)) = s)
    (loss : avg q (fun w => bit (on w a) * rejection E (v w) a) = s * t) :
    weight keep (p a) (r a) s t ≤ avg q (fun w =>
      retained E (quote on p r w) (v w) a) := by
  have e (w : Ω) : retained E (quote on p r w) (v w) a =
      (p a / r a) * (bit (on w a) - bit (on w a) * rejection E (v w) a) := by
    cases h : on w a <;> simp [retained, quote, h, bit]
  simp only [e, avg_mul, avg_sub, activation, loss]
  rw [show s - s * t = gate s t by unfold gate; ring]
  unfold weight
  split
  · exact le_rfl
  · exact mul_nonneg (div_nonneg hp hr.le) (gate_range hs ht).1

omit [Fintype U] in

theorem conditional_capacity (q : Law Ω) {on : Ω → A → Bool} {E : A → Finset X}
    {p r s t : A → ℝ} {v : Ω → X → ℝ} {c : X → ℝ} (keep : A → Bool)
    (hp : ∀ a, 0 ≤ p a) (hr : ∀ a, 0 < r a)
    (hs : ∀ a, s a ∈ Set.Icc (0 : ℝ) 1) (ht : ∀ a, t a ∈ Set.Icc (0 : ℝ) 1)
    (activation : ∀ a, avg q (fun w => bit (on w a)) = s a)
    (loss : ∀ a, avg q (fun w => bit (on w a) * rejection E (v w) a) = s a * t a)
    (hc : ∀ x, 0 < c x)
    (fix : ∀ w, PriceFixed E (quote on p r w) c (v w)) (x : X) :
    load E (fun a => weight (keep a) (p a) (r a) (s a) (t a)) x ≤ c x := by
  have h := avg_le q (fun w => (fix w).capacity hc x)
  unfold load at h ⊢
  rw [avg_sum] at h
  refine le_trans (sum_le_sum ?_) h
  intro a _
  by_cases inc : x ∈ E a
  · simp only [ite_eq_left inc]
    exact conditional_weight q a (keep a) (hp a) (hr a) (hs a) (ht a)
      (activation a) (loss a)
  · simp [inc]

end Conditional

end SampleCompression.Hit
end
