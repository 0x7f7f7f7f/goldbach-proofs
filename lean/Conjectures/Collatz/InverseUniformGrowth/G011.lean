import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 



noncomputable section

namespace Ternary.Cover

open Real

 
abbrev Plan := List (ℕ × ℕ)

 
def Legal (ok : ℕ → ℕ → Prop) (H : ℕ) : ℕ → ℕ → Plan → Prop
  | a, b, [] => a ≤ b
  | a, b, (l,r) :: xs =>
    a ≤ l ∧ l < r ∧ H ≤ r - l ∧ ok l r ∧ Legal ok H r b xs

def covered : Plan → ℕ
  | [] => 0
  | (l,r) :: xs => r - l + covered xs

def stop : ℕ → Plan → ℕ
  | a, [] => a
  | _, (_,r) :: xs => stop r xs

 
def price (seg gap : ℕ → ℝ) : ℕ → Plan → ℝ
  | _, [] => 0
  | a, (l,r) :: xs => gap (l-a) + seg (r-l) + price seg gap r xs

 
def gaps : ℕ → ℕ → Plan → Plan
  | a, b, [] => [(a,b)]
  | a, b, (l,r) :: xs => (a,l) :: gaps r b xs

def insertAll (f : ℕ → ℕ → Plan) : ℕ → ℕ → Plan → Plan
  | a, b, [] => f a b
  | a, b, (l,r) :: xs => f a l ++ (l,r) :: insertAll f r b xs

variable {ok : ℕ → ℕ → Prop} {a b c H H' : ℕ} {xs ys : Plan}
  {seg gap : ℕ → ℝ} {ε : ℝ}

theorem legal_bounds (h : Legal ok H a b xs) :
    a ≤ stop a xs ∧ stop a xs ≤ b ∧ covered xs ≤ b - a := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl, h, Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, _, _, ht⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := ih ht
    rw [stop, covered]
    omega

theorem legal_mono (h : Legal ok H' a b xs) (hh : H ≤ H') (hbc : b ≤ c) :
    Legal ok H a c xs := by
  induction xs generalizing a with
  | nil => exact le_trans (show a ≤ b from h) hbc
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := h
    exact ⟨hal, hlr, hh.trans hlen, hok, ih ht⟩

theorem legal_append (hu : Legal ok H a b xs) (hv : Legal ok H b c ys) :
    Legal ok H a c (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    have hab : a ≤ b := hu
    cases ys with
    | nil => exact hab.trans (show b ≤ c from hv)
    | cons y ys =>
      obtain ⟨l,r⟩ := y
      obtain ⟨h, ht⟩ := hv
      exact ⟨hab.trans h, ht⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := hu
    exact ⟨hal, hlr, hlen, hok, ih ht⟩

theorem covered_append (xs ys : Plan) : covered (xs ++ ys) = covered xs + covered ys := by
  induction xs with
  | nil => simp [covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [List.cons_append, covered, ih, add_assoc]

theorem price_append (seg gap : ℕ → ℝ) (a : ℕ) (xs ys : Plan) :
    price seg gap a (xs ++ ys) = price seg gap a xs + price seg gap (stop a xs) ys := by
  induction xs generalizing a with
  | nil => simp [stop, price]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [List.cons_append, price, stop, ih, add_assoc]

theorem gaps_ordered (h : Legal ok H a b xs) : ∀ g ∈ gaps a b xs, g.1 ≤ g.2 := by
  induction xs generalizing a with
  | nil => simpa [gaps] using (show a ≤ b from h)
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, _, _, _, ht⟩ := h
    simpa [gaps] using And.intro hal (ih ht)

 
theorem insertion (hg : Monotone gap) (h : Legal ok H a b xs) (f : ℕ → ℕ → Plan)
    (hf : ∀ g ∈ gaps a b xs, Legal ok H g.1 g.2 (f g.1 g.2)) :
    Legal ok H a b (insertAll f a b xs) ∧
    covered (insertAll f a b xs) =
      covered xs + ((gaps a b xs).map fun g => covered (f g.1 g.2)).sum ∧
    price seg gap a (insertAll f a b xs) ≤ price seg gap a xs +
      ((gaps a b xs).map fun g => price seg gap g.1 (f g.1 g.2)).sum := by
  induction xs generalizing a with
  | nil =>
    have h₀ := hf (a,b) (by simp [gaps])
    simpa [insertAll, covered, price, gaps] using h₀
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨hal, hlr, hlen, hok, ht⟩ := h
    have h₀ : Legal ok H a l (f a l) := hf (a,l) (by simp [gaps])
    obtain ⟨h₁, h₂, h₃⟩ := ih ht (fun g hmem => hf g (List.mem_cons_of_mem _ hmem))
    rw [insertAll]
    refine ⟨legal_append h₀ (show Legal ok H l b ((l,r) :: insertAll f r b xs)
      from ⟨le_rfl, hlr, hlen, hok, h₁⟩), ?_, ?_⟩
    · simp only [covered_append, covered, h₂, gaps, List.map_cons, List.sum_cons]
      omega
    · have hgap := hg (Nat.sub_le_sub_left (legal_bounds h₀).1 l)
      simp only [price_append, price, gaps, List.map_cons, List.sum_cons]
      linarith

def Allowed (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H a b : ℕ) (xs : Plan) :
    Prop := Legal ok H a b xs ∧ price seg gap a xs ≤ ε * covered xs

theorem local_prices (f : ℕ → ℕ → Plan) (gs : Plan)
    (hf : ∀ g ∈ gs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2)) :
    (gs.map fun g => price seg gap g.1 (f g.1 g.2)).sum ≤
      ε * (↑((gs.map fun g => covered (f g.1 g.2)).sum) : ℝ) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (hf g List.mem_cons_self).2 (ih fun z hz => hf z (List.mem_cons_of_mem _ hz))

theorem insertion_budget (hg : Monotone gap) (hh : H ≤ H')
    (h : Allowed ok seg gap ε H' a b xs) (f : ℕ → ℕ → Plan)
    (hf : ∀ g ∈ gaps a b xs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2)) :
    Allowed ok seg gap ε H a b (insertAll f a b xs) ∧
    covered (insertAll f a b xs) =
      covered xs + ((gaps a b xs).map fun g => covered (f g.1 g.2)).sum := by
  obtain ⟨hv, he, hp⟩ := insertion (seg := seg) hg (legal_mono h.1 hh le_rfl) f
    (fun g hs => (hf g hs).1)
  refine ⟨⟨hv, hp.trans ?_⟩, he⟩
  rw [he, Nat.cast_add, mul_add]
  exact add_le_add h.2 (local_prices f _ hf)

 
def best (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H a b : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => ∃ xs, Allowed ok seg gap ε H a b xs ∧ covered xs = n) (b-a)

theorem best_attained (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ) (H : ℕ)
    (hab : a ≤ b) : ∃ xs, Allowed ok seg gap ε H a b xs ∧
      covered xs = best ok seg gap ε H a b := by
  classical
  unfold best
  exact Nat.findGreatest_spec
    (P := fun n => ∃ xs, Allowed ok seg gap ε H a b xs ∧ covered xs = n)
    (Nat.zero_le _) ⟨[], ⟨hab, by simp [price, covered]⟩, rfl⟩

theorem le_best (h : Allowed ok seg gap ε H a b xs) :
    covered xs ≤ best ok seg gap ε H a b := by
  classical
  unfold best
  exact Nat.le_findGreatest (legal_bounds h.1).2.2 ⟨xs, h, rfl⟩

 
theorem best_mono (ok : ℕ → ℕ → Prop) (seg gap : ℕ → ℝ) (ε : ℝ)
    (hh : H ≤ H') (hab : a ≤ b) (hbc : b ≤ c) :
    best ok seg gap ε H' a b ≤ best ok seg gap ε H a c := by
  obtain ⟨xs, h, he⟩ := best_attained ok seg gap ε H' hab
  rw [← he]
  exact le_best ⟨legal_mono h.1 hh hbc, h.2⟩

 
theorem best_insertion (hg : Monotone gap) (hh : H ≤ H')
    (h : Allowed ok seg gap ε H' a b xs) :
    covered xs + ((gaps a b xs).map fun g => best ok seg gap ε H g.1 g.2).sum ≤
      best ok seg gap ε H a b := by
  classical
  let f := fun l r : ℕ => if h : l ≤ r then (best_attained ok seg gap ε H h).choose else []
  have hf : ∀ g ∈ gaps a b xs, Allowed ok seg gap ε H g.1 g.2 (f g.1 g.2) ∧
      covered (f g.1 g.2) = best ok seg gap ε H g.1 g.2 := by
    intro g hmem
    have hle := gaps_ordered h.1 g hmem
    dsimp only [f]
    rw [dite_eq_left hle]
    exact (best_attained ok seg gap ε H hle).choose_spec
  obtain ⟨hv, he⟩ := insertion_budget hg hh h f (fun g hm => (hf g hm).1)
  have heq : ((gaps a b xs).map fun g => covered (f g.1 g.2)) =
      (gaps a b xs).map fun g => best ok seg gap ε H g.1 g.2 :=
    List.map_congr_left fun g hm => (hf g hm).2
  rw [← heq, ← he]
  exact le_best hv

def logGap (g : ℕ) : ℝ := log (1 + (g : ℝ))

def logSegment (B : ℕ) : ℝ := 1 + log (1 + (B : ℝ))

theorem logGap_mono : Monotone logGap := by
  intro x y h
  exact log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr h) 1)

def S (ok : ℕ → ℕ → Prop) (ε : ℝ) (H a b : ℕ) : ℕ := best ok logSegment logGap ε H a b

theorem optimal_insertion (hh : H ≤ H') (h : Allowed ok logSegment logGap ε H' a b xs)
    (he : covered xs = S ok ε H' a b) :
    S ok ε H' a b + ((gaps a b xs).map fun g => S ok ε H g.1 g.2).sum ≤ S ok ε H a b := by
  rw [← he]
  exact best_insertion logGap_mono hh h

 
def high (d : ℕ) (R : ℕ → ℕ) (l r : ℕ) : Prop :=
  d ∣ l ∧ d ∣ r ∧ 13 * (r - l) ≤ 50 * (R r - R l)

 
theorem choose_length {δ σ c₀ : ℝ} (hd : 0 < δ) (hs : 0 < σ) (hc : 0 < c₀) (C : ℝ) :
    ∃ L : ℕ, 0 < L ∧ C + 1 < (c₀ / 2) * σ * (1 + δ) ^ L := by
  have h : 1 < 1 + δ := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((C + 1) / (c₀ / 2 * σ)) h
  have ht := (div_lt_iff₀ (by positivity : 0 < c₀ / 2 * σ)).mp
    (hj.trans_le (pow_le_pow_right₀ h.le (Nat.le_succ j)))
  exact ⟨j+1, Nat.succ_pos j, by rwa [mul_comm]⟩

theorem next_threshold {c₀ : ℝ} (hc : 0 < c₀) (K : ℝ) (H : ℕ) :
    ∃ J : ℕ, H < J ∧ log K / (J : ℝ) ≤ c₀ / 8 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (↑H : ℝ) (log K / (c₀ / 8)))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hJ
  refine ⟨J, Nat.cast_lt.mp h₁, ?_⟩
  have hp : (0 : ℝ) < J := (Nat.cast_nonneg H).trans_lt h₁
  rw [div_le_iff₀ hp, mul_comm]
  exact ((div_lt_iff₀ (by positivity : 0 < c₀ / 8)).mp h₂).le

 
theorem thresholds {c₀ : ℝ} (hc : 0 < c₀) (K : ℕ → ℝ) (H₀ : ℕ) :
    ∃ h : ℕ → ℕ, h 0 = H₀ ∧ StrictMono h ∧
      ∀ i, log (K (h i)) / (h (i+1) : ℝ) ≤ c₀ / 8 := by
  let step := fun H => (next_threshold hc (K H) H).choose
  let h : ℕ → ℕ := Nat.rec H₀ (fun _ H => step H)
  have hstep : ∀ i, h i < h (i+1) ∧ log (K (h i)) / (h (i+1) : ℝ) ≤ c₀ / 8 :=
    fun i => (next_threshold hc (K (h i)) (h i)).choose_spec
  exact ⟨h, rfl, strictMono_nat_of_lt_succ (fun i => (hstep i).1), fun i => (hstep i).2⟩

 
def CloseAt (s : ℕ → ℝ) (δ u : ℝ) (L : ℕ) : Prop :=
  u ≤ s L ∧ ∃ i < L, s i ≤ (1 + δ) * s (i+1)

theorem strict_chain {s : ℕ → ℝ} {d : ℝ} (hd : 0 < d) {L : ℕ} (hL : 0 < L)
    (h : ∀ i < L, d * s (i+1) < s i) : d ^ L * s L < s 0 := by
  induction L with
  | zero => omega
  | succ j ih =>
    have ht := mul_lt_mul_of_pos_left (h j (Nat.lt_succ_self j)) (pow_pos hd j)
    rw [← mul_assoc, ← pow_succ] at ht
    by_cases hj : j = 0
    · subst j
      simpa only [pow_zero, one_mul] using ht
    · exact ht.trans (ih (by omega) (fun i hi => h i (by omega)))

 
theorem complement {s : ℕ → ℝ} {δ u v : ℝ} {L : ℕ} (hd : 0 ≤ δ) (hL : 0 < L)
    (hu : u ≤ v) (hv : v ≤ s L) (hne : ¬ CloseAt s δ u L) :
    (1 + δ) ^ L * v < s 0 := by
  have ht : ∀ i < L, (1 + δ) * s (i+1) < s i := fun i hi =>
    lt_of_not_ge fun h => hne ⟨hu.trans hv, i, hi, h⟩
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1 + δ) ^ L)).trans_lt
    (strict_chain (by positivity) hL ht)


 
theorem event_witness {h : ℕ → ℕ} (hh : Monotone h) (hab : a ≤ b)
    {δ u : ℝ} {L : ℕ}
    (he : CloseAt (fun i => (S ok ε (h i) a b : ℝ)) δ u L) :
    ∃ i < L, ∃ xs : Plan,
      Allowed ok logSegment logGap ε (h (i+1)) a b xs ∧
      covered xs = S ok ε (h (i+1)) a b ∧ u ≤ covered xs ∧
      (↑((gaps a b xs).map fun g => S ok ε (h i) g.1 g.2).sum : ℝ) ≤ δ * covered xs := by
  obtain ⟨hu, i, hi, hs⟩ := he
  obtain ⟨xs, hv, hmax⟩ := best_attained ok logSegment logGap ε (h (i+1)) hab
  have hx : covered xs = S ok ε (h (i+1)) a b := hmax
  refine ⟨i, hi, xs, hv, hx, ?_, ?_⟩
  · rw [hx]
    exact hu.trans (Nat.cast_le.mpr (best_mono ok logSegment logGap ε
      (hh (Nat.succ_le_of_lt hi)) hab le_rfl))
  · have hins := Nat.cast_le (α := ℝ) |>.mpr
      (optimal_insertion (hh (Nat.le_succ i)) hv hx)
    rw [Nat.cast_add] at hins
    rw [hx]
    dsimp only at hs
    linarith

theorem gap_count (xs : Plan) (a b : ℕ) : (gaps a b xs).length = xs.length + 1 := by
  induction xs generalizing a with
  | nil => simp [gaps]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    simp only [gaps, List.length_cons, ih]

theorem length_charge (h : Legal ok H a b xs) : xs.length * H ≤ covered xs := by
  induction xs generalizing a with
  | nil => simp [covered]
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    obtain ⟨_, _, hl, _, ht⟩ := h
    rw [List.length_cons, Nat.succ_mul, covered, add_comm]
    exact Nat.add_le_add hl (ih ht)

 
def gapProduct (a b : ℕ) (xs : Plan) : ℝ :=
  ((gaps a b xs).map fun g => 1 + (↑(g.2 - g.1 : ℕ) : ℝ)).prod

theorem gap_product_le (xs : Plan) (a b : ℕ) :
    gapProduct a b xs ≤ (1 + (b : ℝ)) * exp (price logSegment logGap a xs) := by
  induction xs generalizing a with
  | nil =>
    simp only [gapProduct, gaps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      price, exp_zero, mul_one]
    exact add_le_add_right (Nat.cast_le.mpr (Nat.sub_le _ _)) _
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    have hseg : 1 ≤ exp (logSegment (r-l)) :=
      one_le_exp (add_nonneg zero_le_one (log_nonneg (by simp)))
    let g : ℝ := 1 + (↑(l - a : ℕ) : ℝ)
    have hg : 0 < g := by unfold g; positivity
    change g * gapProduct r b xs ≤ _
    rw [price, exp_add, exp_add, logGap, exp_log hg]
    calc
      _ ≤ g * ((1 + (b : ℝ)) * exp (price logSegment logGap r xs)) :=
        mul_le_mul_of_nonneg_left (ih r) hg.le
      _ ≤ g * ((1 + (b : ℝ)) * exp (price logSegment logGap r xs)) * exp (logSegment (r-l)) :=
        le_mul_of_one_le_right (by positivity) hseg
      _ = _ := by ring

theorem threshold_price {K c₀ : ℝ} (hK : 0 < K) (hc : 0 ≤ c₀)
    (hH : 0 < H) (hr : log K / (H : ℝ) ≤ c₀ / 8) (h : Legal ok H a b xs) :
    K ^ xs.length ≤ exp (c₀ / 8 * covered xs) := by
  have hr' := (div_le_iff₀ (by positivity : (0 : ℝ) < H)).mp hr
  have hq : (xs.length : ℝ) * H ≤ covered xs := by exact_mod_cast length_charge h
  calc
    K ^ xs.length = exp ((xs.length : ℝ) * log K) := by rw [exp_nat_mul, exp_log hK]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) xs.length),
        mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ c₀ / 8)]


 
theorem list_cost {K c₀ : ℝ} (hK : 0 < K) (hc : 0 ≤ c₀) (hH : 0 < H)
    (hr : log K / (H : ℝ) ≤ c₀ / 8) (h : Allowed ok logSegment logGap ε H a b xs) (β : ℝ) :
    exp (β * covered xs) * K ^ (gaps a b xs).length * gapProduct a b xs ≤
      K * (1 + (b : ℝ)) * exp ((β + c₀ / 8 + ε) * covered xs) := by
  rw [gap_count, pow_succ]
  have hp := threshold_price hK hc hH hr h.1
  have ht : gapProduct a b xs ≤ (1 + (b : ℝ)) * exp (ε * covered xs) :=
    (gap_product_le xs a b).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.2) (by positivity))
  calc
    _ ≤ exp (β * covered xs) * (K ^ xs.length * K) *
        ((1 + (b : ℝ)) * exp (ε * covered xs)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ exp (β * covered xs) * (exp (c₀ / 8 * covered xs) * K) *
        ((1 + (b : ℝ)) * exp (ε * covered xs)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp hK.le) (exp_pos _).le) (by positivity)
    _ = _ := by rw [add_mul (β + c₀ / 8), add_mul β, exp_add, exp_add]; ring

end Ternary.Cover
end
end
