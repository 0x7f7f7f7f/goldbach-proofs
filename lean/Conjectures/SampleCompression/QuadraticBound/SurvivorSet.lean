import Conjectures.SampleCompression.QuadraticBound.Survival
import Conjectures.SampleCompression.QuadraticBound.FinalCost
import Conjectures.SampleCompression.QuadraticBound.Return
import Conjectures.SampleCompression.QuadraticBound.FinishSteps

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.SurvivorSet

open Finset Real Survival Potential Prefix Teaching.Prediction

variable {N t : ℕ}

def lower (d : ℝ) := 1 / d ^ 6
def displacement (d : ℝ) := rounded (1 / d ^ 20) (1 / d ^ 50)
def start (N : ℕ) (s : ℝ) : Fin N → ℝ := fun _ => (s / (10000 * N)) ^ 2

def keep (d : ℝ) (r : Fin N → ℝ) : Mask N := fun i => decide (lower d < r i)

def advance (d : ℝ) (r : Fin N → ℝ) (i : Fin N) (b : Bool) : Fin N → ℝ :=
  let x := move (lower d) (displacement d) (r i)
  Function.update r i (if b then r i + x else r i - x)

def excess (s : ℝ) (u : Mask N) : ℝ := if s < (width u : ℝ) then 1 else 0

private def lastBit (d r : ℝ) (k : ℕ) (w : Fin k → Bool) :=
  decide (lower d < finalRate (lower d) (displacement d) k r w)

private def atom (d r : ℝ) (k : ℕ) (v : Bool) :=
  mean (fun w : Fin k → Bool => if v = lastBit d r k w then (1 : ℝ) else 0)

private lemma atom_nonneg (d r : ℝ) (k : ℕ) (v : Bool) : 0 ≤ atom d r k v := by
  unfold atom mean
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

private lemma atom_zero (d r : ℝ) (v : Bool) :
    atom d r 0 v = if v = decide (lower d < r) then 1 else 0 := by
  simp [atom, mean, lastBit, finalRate]
  rfl

private lemma atom_succ (d r : ℝ) (k : ℕ) (v : Bool) :
    let x := move (lower d) (displacement d) r
    atom d r (k + 1) v = (atom d (r + x) k v + atom d (r - x) k v) / 2 := by
  let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.consEquiv fun _ => Bool
  let f := fun w => if v = lastBit d r (k + 1) w then (1 : ℝ) else 0
  have he : ∑ w, f w = ∑ z, f (e z) :=
    (Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl)).symm
  simp only [atom, mean, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [he, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, f, lastBit, finalRate, Fin.cons_zero,
    Fin.cons_succ, if_true, Bool.false_eq_true, if_false]
  rw [← add_div, div_mul_eq_div_div]
  rfl

private def massAt (d : ℝ) (r : Fin N → ℝ) (n : Fin N → ℕ) (u : Mask N) :=
  ∏ i, atom d (r i) (n i) (u i)

private def risk (d s : ℝ) (r : Fin N → ℝ) (n : Fin N → ℕ) :=
  ∑ u : Mask N, massAt d r n u * excess s u

private lemma point_mass (u v : Mask N) :
    (∏ i, if u i = v i then (1 : ℝ) else 0) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma risk_zero (d s : ℝ) (r : Fin N → ℝ) :
    risk d s r (fun _ => 0) = excess s (keep d r) := by
  have hp (u : Mask N) : massAt d r (fun _ => 0) u =
      if u = keep d r then 1 else 0 := by
    simp only [massAt, atom_zero]
    exact point_mass u (keep d r)
  simp [risk, hp]

private lemma risk_nonneg (d s : ℝ) (r : Fin N → ℝ) (n : Fin N → ℕ) :
    0 ≤ risk d s r n :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => atom_nonneg _ _ _ _)
    (by unfold excess; split <;> norm_num)

private lemma risk_start (d s : ℝ) (n : Fin N → ℕ) :
    risk d s (start N s) n = manyAlive d s n := by
  let V := fun i => Fin (n i) → Bool
  let U := fun (ω : ∀ i, V i) (i : Fin N) => lastBit d (start N s i) (n i) (ω i)
  have total (ω : ∀ i, V i) :
      ((width (U ω)) : ℝ) = ∑ i, alive d s N (n i) (ω i) := by
    rw [width_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [U, lastBit, start, lower, displacement, alive, decide_eq_true_eq, ← not_le]
    split_ifs <;> rfl
  have prod (u : Mask N) : massAt d (start N s) n u =
      mean (fun ω : ∀ i, V i => if u = U ω then 1 else 0) := by
    let z := fun (i : Fin N) (x : V i) =>
      if u i = lastBit d (start N s i) (n i) x then (1 : ℝ) else 0
    change (∏ i, mean (z i)) = _
    simp only [mean, Fintype.card_pi, Nat.cast_prod, prod_div_distrib]
    rw [Fintype.prod_sum z]
    apply congrArg (fun x : ℝ => x / _)
    exact sum_congr rfl fun ω _ => point_mass u (U ω)
  have e : manyAlive d s n = mean (fun ω : ∀ i, V i => excess s (U ω)) := by
    simp only [manyAlive, excess, total]
    rfl
  rw [e, risk]
  simp only [prod, mean, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  simp
  exact sum_congr rfl fun _ _ => mul_comm _ _

private lemma visits_cons (i : Fin N) (ω : Fin t → Fin N) (j : Fin N) :
    visits (Fin.cons i ω) j = visits ω j + if i = j then 1 else 0 := by
  rw [visits, Fin.sum_univ_succ, visits, Nat.add_comm]
  simp only [Fin.cons_succ, Fin.cons_zero]

private lemma mass_step (d : ℝ) (r : Fin N → ℝ) (i : Fin N) (ω : Fin t → Fin N)
    (u : Mask N) :
    massAt d r (visits (Fin.cons i ω)) u =
      (massAt d (advance d r i true) (visits ω) u +
       massAt d (advance d r i false) (visits ω) u) / 2 := by
  have other (b : Bool) :
      (∏ j ∈ univ.erase i, atom d (advance d r i b j) (visits ω j) (u j)) =
        ∏ j ∈ univ.erase i, atom d (r j) (visits (Fin.cons i ω) j) (u j) := by
    refine prod_congr rfl fun j hj => ?_
    have h := (mem_erase.mp hj).1
    simp [advance, Function.update_of_ne h, visits_cons, Ne.symm h]
  unfold massAt
  conv_lhs => rw [← prod_erase_mul _ _ (mem_univ i)]
  conv_rhs =>
    lhs
    lhs
    rw [← prod_erase_mul _ _ (mem_univ i), other]
  conv_rhs =>
    lhs
    rhs
    rw [← prod_erase_mul _ _ (mem_univ i), other]
  rw [visits_cons i ω i, ite_eq_left rfl, atom_succ]
  simp only [advance, Function.update_self, if_true, Bool.false_eq_true, if_false]
  ring

private lemma risk_step (d s : ℝ) (r : Fin N → ℝ) (i : Fin N) (ω : Fin t → Fin N) :
    risk d s r (visits (Fin.cons i ω)) =
      (risk d s (advance d r i true) (visits ω) +
       risk d s (advance d r i false) (visits ω)) / 2 := by
  simp only [risk, mass_step, div_eq_mul_inv, ← sum_add_distrib, sum_mul]
  exact sum_congr rfl fun u _ => by ring

def bound (d s : ℝ) (t : ℕ) (r : Fin N → ℝ) :=
  mean (fun ω : Fin t → Fin N => risk d s r (visits ω))

theorem bound_nonneg (d s : ℝ) (t : ℕ) (r : Fin N → ℝ) :
    0 ≤ bound d s t r :=
  div_nonneg (sum_nonneg fun _ _ => risk_nonneg _ _ _ _) (by positivity)

theorem bound_zero (d s : ℝ) (r : Fin N → ℝ) :
    bound d s 0 r = excess s (keep d r) := by
  have hz (ω : Fin 0 → Fin N) : visits ω = fun _ => 0 := by
    funext i
    simp [visits]
  simp [bound, mean, hz, risk_zero]

theorem bound_step (d s : ℝ) (t : ℕ) (r : Fin N → ℝ) :
    bound d s (t + 1) r =
      ∑ i, (N : ℝ)⁻¹ * ((bound d s t (advance d r i true) +
                           bound d s t (advance d r i false)) / 2) := by
  let e : Fin N × (Fin t → Fin N) ≃ (Fin (t + 1) → Fin N) := Fin.consEquiv fun _ => Fin N
  let f := fun ω => risk d s r (visits (M := t + 1) ω)
  have he : ∑ ω, f ω = ∑ z, f (e z) :=
    (Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl)).symm
  simp only [bound, mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [he, Fintype.sum_prod_type, pow_succ]
  simp only [e, f, Fin.consEquiv, Equiv.coe_fn_mk, risk_step, div_eq_mul_inv,
    ← sum_mul, sum_add_distrib]
  rw [← sum_add_distrib, sum_mul, sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_inv]; ring

def tail (d s : ℝ) (N : ℕ) :=
  exp (-(2 * s / 5)) + (N : ℝ) * exp (-(d ^ 40 / 6))

theorem initial_bound {d s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hn : 0 < N)
    (enough : 2 * (N : ℝ) * d ^ 40 ≤ t) :
    bound d s t (start N s) ≤ tail d s N := by
  simp only [bound, risk_start]
  exact full_tail hd hs hn enough

variable {Ω : Type} [Fintype Ω]
open scoped Classical

inductive Generated (d : ℝ) (ok : Ω → Prop) (out : Ω → Fin N → ℝ) :
    ℕ → (Fin N → ℝ) → Law Ω → Prop where
  | failed {t r p} (h : ∀ w, 0 < p.prob w → ¬ok w) : Generated d ok out t r p
  | finished {r p} (h : ∀ w, 0 < p.prob w → ok w → out w = r) : Generated d ok out 0 r p
  | extra {t r p} {A : Type} [Fintype A] (μ : Law A) (child : A → Law Ω)
      (valid : ∀ j, Generated d ok out t r (child j))
      (mix : ∀ w, p.prob w = ∑ j, μ.prob j * (child j).prob w) :
      Generated d ok out t r p
  | visit {t r p} (plus minus : Fin N → Law Ω)
      (up : ∀ i, Generated d ok out t (advance d r i true) (plus i))
      (down : ∀ i, Generated d ok out t (advance d r i false) (minus i))
      (mix : ∀ w, p.prob w = ∑ i, (N : ℝ)⁻¹ * (((plus i).prob w + (minus i).prob w) / 2)) :
      Generated d ok out (t + 1) r p

variable {d s : ℝ} {r : Fin N → ℝ} {ok : Ω → Prop} {out : Ω → Fin N → ℝ} {p : Law Ω}

def oversize (d s : ℝ) (ok : Ω → Prop) (out : Ω → Fin N → ℝ) (p : Law Ω) :=
  ∑ w, p.prob w * (if ok w then excess s (keep d (out w)) else 0)

theorem Generated.domination (T : Generated d ok out t r p) (s : ℝ) :
    oversize d s ok out p ≤ bound d s t r := by
  induction T with
  | @failed t r p fail =>
    apply le_trans _ (bound_nonneg _ _ _ _)
    apply sum_nonpos
    intro w _
    rcases (p.nonneg w).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · rw [ite_eq_right (fail w hp), mul_zero]
  | @finished r p matchRate =>
    rw [bound_zero]
    calc
      _ ≤ ∑ w, p.prob w * excess s (keep d r) := by
        refine sum_le_sum fun w _ => ?_
        rcases (p.nonneg w).eq_or_lt with he | hp
        · rw [← he, zero_mul, zero_mul]
        apply mul_le_mul_of_nonneg_left _ hp.le
        by_cases good : ok w
        · rw [ite_eq_left good, matchRate w hp good]
        rw [ite_eq_right good]
        unfold excess
        split <;> norm_num
      _ = _ := by rw [← sum_mul, p.total, one_mul]
  | @extra t r p A _ μ child _ mix ih =>
    calc
      _ = ∑ j, μ.prob j * oversize d s ok out (child j) := by
        unfold oversize
        simp only [mix, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ ≤ ∑ j, μ.prob j * bound d s t r :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (μ.nonneg j)
      _ = _ := by rw [← sum_mul, μ.total, one_mul]
  | @visit t r p plus minus _ _ mix up down =>
    rw [bound_step]
    calc
      _ = ∑ i, (N : ℝ)⁻¹ * ((oversize d s ok out (plus i) +
                               oversize d s ok out (minus i)) / 2) := by
        unfold oversize
        simp only [mix, div_eq_mul_inv, sum_mul, ← sum_add_distrib, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add (up i) (down i)) (by norm_num)) (by positivity)

theorem Generated.tail_bound (T : Generated d ok out t (start N s) p)
    (hd : 2 ≤ d) (hs : 0 < s) (hn : 0 < N) (enough : 2 * (N : ℝ) * d ^ 40 ≤ t) :
    oversize d s ok out p ≤ tail d s N :=
  (T.domination s).trans (initial_bound hd hs hn enough)

section Segments

open SegmentBudget Drift FinalCost

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
    {C : ℝ} {g : Base N} {v : State H (Mask N)} {m : ℕ}

theorem read_rate {μ : Law (Mask N)} {a : Fin N → ℝ}
    (hm : μ.prob = weight (productCoins a)) : rates μ = a := by
  funext i
  have ht := GibbsBudget.dev_total a (fun _ => 1) i
  simp only [GibbsBudget.diff, sub_self, mul_zero, sum_const_zero] at ht
  have he : rates μ i - a i = ∑ x, GibbsBudget.dev a (fun _ => 1) i x := by
    have h : a i = ∑ x, μ.prob x * a i := by rw [← sum_mul, μ.total, one_mul]
    conv_lhs => rhs; rw [h]
    rw [rates, ← sum_sub_distrib, hm]
    refine sum_congr rfl fun x _ => ?_
    cases hi : x i <;> simp [GibbsBudget.dev, hi]
    ring
  exact sub_eq_zero.mp (he.trans ht)

theorem frame_rates (F : Frame g J C v)
    (hw : ∀ i, F.w i = move (lower d) (displacement d) (F.r i)) (i : Fin N) :
    rates (F.move i).next.μ = advance d (rates v.μ) i true ∧
    rates (F.move i).flip.next.μ = advance d (rates v.μ) i false := by
  have he := (F.step i).new_mask
  have hp : rates (F.move i).next.μ = Function.update F.r i (F.r i + F.w i) :=
    read_rate he.1
  have hn : rates (F.move i).flip.next.μ = Function.update F.r i (F.r i - F.w i) :=
    read_rate he.2
  rw [read_rate F.mask, hp, hn, hw]
  exact ⟨rfl, rfl⟩

theorem Generated.frame (F : Frame g J C v)
    (hw : ∀ i, F.w i = move (lower d) (displacement d) (F.r i))
    (plus minus : Fin N → Law Ω)
    (up : ∀ i, Generated d ok out t (rates (F.move i).next.μ) (plus i))
    (down : ∀ i, Generated d ok out t (rates (F.move i).flip.next.μ) (minus i))
    (mix : ∀ w, p.prob w = ∑ i, F.α.prob i * (((plus i).prob w + (minus i).prob w) / 2)) :
    Generated d ok out (t + 1) (rates v.μ) p := by
  apply Generated.visit plus minus
  · exact fun i => (frame_rates F hw i).1 ▸ up i
  · exact fun i => (frame_rates F hw i).2 ▸ down i
  · simpa only [F.uniform] using mix

inductive Continues (d : ℝ) (ok : Ω → Prop) (out : Ω → Fin N → ℝ) (t : ℕ) :
    {m : ℕ} → {v : State H (Mask N)} → Segment g J H C m v → Law Ω → Prop where
  | failure {m : ℕ} {v : State H (Mask N)} {T : Segment g J H C m v} {p : Law Ω}
      (bad : ∀ w, 0 < p.prob w → ¬ok w) : Continues d ok out t T p
  | restart {m : ℕ} {v : State H (Mask N)} {p : Law Ω}
      (next : Generated d ok out (m+t) (rates v.μ) p) :
      Continues d ok out t (Segment.stop (g := g) (J := J) (H := H) (C := C)
        (m := m) (s := v)) p
  | node {m : ℕ} {v : State H (Mask N)} (F : Frame g J C v)
      {a : ∀ i, Segment g J H C m (F.move i).next}
      {b : ∀ i, Segment g J H C m (F.move i).flip.next}
      {p : Law Ω} (hw : ∀ i, F.w i = move (lower d) (displacement d) (F.r i))
      (plus minus : Fin N → Law Ω)
      (up : ∀ i, Continues d ok out t (a i) (plus i))
      (down : ∀ i, Continues d ok out t (b i) (minus i))
      (mix : ∀ w, p.prob w = ∑ i, F.α.prob i * (((plus i).prob w + (minus i).prob w) / 2)) :
      Continues d ok out t (.node F a b) p

theorem Continues.generated {T : Segment g J H C m v}
    (h : Continues d ok out t T p) : Generated d ok out (m+t) (rates v.μ) p := by
  induction h with
  | failure bad => exact .failed bad
  | restart next => exact next
  | node F hw plus minus _ _ mix up down =>
    rw [Nat.succ_add]
    exact Generated.frame F hw plus minus up down mix

end Segments

theorem outside_keep {N : ℕ} (d : ℝ) (r : Fin N → ℝ) :
    FinalCost.outside r (keep d r) ≤ (N : ℝ) / d ^ 6 := by
  have one (i : Fin N) : (if keep d r i then 0 else r i) ≤ lower d := by
    simp only [keep, decide_eq_true_eq]
    split
    · unfold lower
      exact div_nonneg zero_le_one (by positivity)
    · exact le_of_not_gt ‹_›
  apply (sum_le_sum (s := univ) fun i _ => one i).trans_eq
  simp [lower, div_eq_mul_inv]

theorem cell_recovery {H : Type} [Fintype H] {q q₀ : Law H}
    (hq₀ : ∀ h, 0 < q₀.prob h) (hq : ∀ h, 0 < q.prob h)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (d : ℝ) (Y : H → Mask N) :
    cellPotential q.prob q₀.prob (GibbsBudget.product r hr) (RootEdges.read Y) ≤
      entropy (push q.prob (RootEdges.read Y (keep d r))) + (N : ℝ) / d ^ 6 :=
  (FinalCost.terminal hq₀ hq hr Y _).trans (add_le_add_right (outside_keep _ _) _)

section Scale

variable {C L u R m n : ℝ}
    (h : Finish.Scale C d L u R m N)

include h in
private lemma comparison (hn : n ≤ C * d ^ 2 * R) :
    n ≤ u * m := by
  have hc := h.cp
  have hr := h.rp
  have h1 : C * R ^ 2 ≤ u := by
    calc
      _ ≤ C * (C*L)^2 := by gcongr; exact h.high
      _ = C^3 * L^2 := by ring
      _ ≤ u := by linarith only [h.room_for (i := 3) (j := 2) (by decide) (by decide), h.tp]
  exact (h.ratio hn).trans (mul_le_mul_of_nonneg_right h1 h.mp.le)

include h in

theorem many_survivors (hn : n ≤ C * d ^ 2 * R) (hN : u ^ 1003 ≤ (N : ℝ))
    (hs : 0 < s) (share : (N : ℝ) * m ≤ s * n) : u ≤ s := by
  have he := mul_le_mul_of_nonneg_left (comparison h hn) hs.le
  have hu : u * u ≤ (N : ℝ) := by
    rw [← sq]
    exact (pow_le_pow_right₀ h.tpos (by decide : 2 ≤ 1003)).trans hN
  apply le_of_mul_le_mul_right _ (mul_pos h.tp h.mp)
  linarith only [he, share, mul_le_mul_of_nonneg_right hu h.mp.le]

include h in
theorem aux_upper : (N : ℝ) ≤ d ^ 2 := by
  calc
    _ ≤ C * u ^ 1003 := h.aux
    _ ≤ u * u ^ 1003 := mul_le_mul_of_nonneg_right
      (by linarith only [h.cm,h.cp]) (pow_pos h.tp _).le
    _ ≤ d ^ 2 := by
      rw [← pow_succ', h.root, ← pow_mul]
      exact pow_le_pow_right₀ h.tpos (by decide)

include h in

theorem tail_small (hn : n ≤ C * d ^ 2 * R) (hN : u ^ 1003 ≤ (N : ℝ))
    (hs : 0 < s) (share : (N : ℝ) * m ≤ s * n) : tail d s N ≤ 1 / d ^ 3 := by
  have d2 : 2 ≤ d := by linarith only [h.t6, h.td]
  have hd := h.dp
  have huge := many_survivors h hn hN hs share
  have first : exp (-(2 * s / 5)) ≤ 1 / d ^ 4 := by
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← log_le_iff_le_exp (by positivity), log_pow]
    push_cast
    linarith only [h.log_le, h.lm, huge, h.lp]
  have bigger : d ^ 6 ≤ exp (d ^ 40 / 6) := by
    apply le_trans _ (add_one_le_exp _)
    have big : 6 ≤ d ^ 34 := (by norm_num : (6 : ℝ) ≤ 2 ^ 34).trans
      (pow_le_pow_left₀ (by norm_num) d2 34)
    rw [show 40 = 6 + 34 from rfl, pow_add]
    linarith only [mul_le_mul_of_nonneg_left big (pow_pos hd 6).le]
  have second : (N : ℝ) * exp (-(d ^ 40 / 6)) ≤ 1 / d ^ 4 := by
    rw [exp_neg, ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right (aux_upper h) (exp_pos _).le).trans ?_
    apply le_trans (div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) bigger)
    exact le_of_eq (by field_simp)
  exact (add_le_add first second).trans (by field_simp; linarith only [d2])

end Scale

theorem Generated.finish_bound {C L u R m n : ℝ} {d : ℕ}
    (failed : Ω → Fin (d^3) → Bool)
    (T : Generated (d : ℝ) (fun w => ∀ j, failed w j = false) out
      (2*N*d^40) (start N s) p)
    (h : Finish.Scale C d L u R m N) (hn : n ≤ C * (d:ℝ) ^ 2 * R)
    (hN : u ^ 1003 ≤ (N : ℝ)) (hs : 0 < s) (share : (N : ℝ) * m ≤ s * n) :
    (∑ w, if (∀ j, failed w j = false) ∧ s < (width (keep d (out w)) : ℝ)
      then p.prob w else 0) ≤ 1 / (d : ℝ) ^ 3 := by
  have hd : 2 ≤ (d:ℝ) := by linarith only [h.t6, h.td]
  have hn' : 0 < N := Nat.cast_pos.mp h.np
  have big : 2 * (N : ℝ) * (d : ℝ) ^ 40 ≤ ((2 * N * d ^ 40 : ℕ) : ℝ) := by
    push_cast
    exact le_rfl
  apply le_trans _ ((T.tail_bound hd hs hn' big).trans (tail_small h hn hN hs share))
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  by_cases hw : ∀ j, failed w j = false
  · simp [hw, excess, mul_ite]
  · simp [hw]

section Rounded

variable {n m k M : ℕ} {d : ℕ} {C L u R : ℝ}

theorem total_time (hd : 0 < d) (hn : 0 < N) :
    ((2 * N * d^40 : ℕ) : ℝ) * Finish.tick d N = 2 := by
  push_cast
  unfold Finish.tick
  field_simp

theorem rounded_share (hn : 0 < n) :
    (N : ℝ) * m ≤ (Return.survivors N m n : ℝ) * n :=
  (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (Nat.le_ceil _)

theorem rounded_positive (hN : 0 < N) (hm : 0 < m) (hn : 0 < n) :
    0 < (Return.survivors N m n : ℝ) :=
  Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))

theorem rounded_upper (hm : m ≤ n) (hn : 0 < n) :
    (Return.survivors N m n : ℝ) ≤ N := by
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _))

theorem Generated.hash_bound {out : Ω → Fin (1100*M) → ℝ}
    (failed : Ω → Fin (d^3) → Bool)
    (T : Generated (d : ℝ) (fun w => ∀ j, failed w j = false) out
      (2 * (1100*M) * d^40) (start (1100*M) (Return.survivors (1100*M) m n)) p)
    (h : Finish.Scale C d L u R m ((1100*M : ℕ) : ℝ))
    (hn : (n : ℝ) ≤ C * (d:ℝ) ^ 2 * R) (hn' : 0 < n) (hM : u ^ 1003 ≤ (M : ℝ)) :
    (∑ w, if (∀ j, failed w j = false) ∧
      (Return.survivors (1100*M) m n : ℝ) < (width (keep d (out w)) : ℝ)
      then p.prob w else 0) ≤ 1 / (d : ℝ) ^ 3 := by
  have hN : u ^ 1003 ≤ ((1100*M : ℕ) : ℝ) := by
    push_cast
    linarith only [hM, Nat.cast_nonneg (α := ℝ) M]
  exact T.finish_bound failed h hn hN
    (rounded_positive (Nat.cast_pos.mp h.np) (Nat.cast_pos.mp h.mp) hn') (rounded_share hn')

theorem retained_budget {r : Fin (k*M) → ℝ} (d : ℝ) (hm : 0 < M) (hn : 0 < n)
    (near : n ≤ M * m) (count : (width (keep d r) : ℝ) ≤ Return.survivors (k*M) m n)
    {l : ℕ} (raw : M*l ≤ M*(2*m) + (Return.selected (keep d r)).card * (2*n)) :
    l ≤ (2*k + 4)*m ∧ FinalCost.outside r (keep d r) ≤ ((k*M : ℕ) : ℝ) / d^6 :=
  ⟨Return.bucket_size hm hn near (Nat.cast_le.mp count) raw, outside_keep d r⟩

end Rounded

section Assemble

open Finish

variable {d n m : ℕ} {C L u R H : ℝ} {X : Type}
  (h : Scale C d L u R m N)
  (hN : u^1003 ≤ (N : ℝ)) (hn : 0 < n) (size : (n : ℝ) ≤ C * (d:ℝ)^2 * R)
  (st : Steps Ω (Common d N) (Skeleton d N (windows u (tick d N))) X d C L u m N)
  (run : Generated (d : ℝ) (fun i => ∀ j, st.failed i j = false) out
    (2 * N * d^40) (start N (Return.survivors N m n)) ⟨st.p, st.nonneg, st.total⟩)
  (initial : ∀ i, H - C*d*log (exp 1*((N:ℝ)/Return.survivors N m n)) ≤ st.potential i 0)
  (upper : ∀ i, st.potential i (d^3) ≤ C*d*L)
  (entropy : 0 ≤ H ∧ H ≤ C*d*L)

def experiment (h : Scale C d L u R m N)
    (hN : u^1003 ≤ (N : ℝ)) (hn : 0 < n) (size : (n : ℝ) ≤ C * (d:ℝ)^2 * R)
    (st : Steps Ω (Common d N) (Skeleton d N (windows u (tick d N))) X d C L u m N)
    (run : Generated (d : ℝ) (fun i => ∀ j, st.failed i j = false) out
      (2 * N * d^40) (start N (Return.survivors N m n)) ⟨st.p, st.nonneg, st.total⟩)
    (initial : ∀ i, H - C*d*log (exp 1*((N:ℝ)/Return.survivors N m n)) ≤ st.potential i 0)
    (upper : ∀ i, st.potential i (d^3) ≤ C*d*L)
    (entropy : 0 ≤ H ∧ H ≤ C*d*L) :
    Experiment Ω (Common d N) (Skeleton d N (windows u (tick d N))) X
      d C L u R m N n (Return.survivors N m n) H (st.score (d^3)) :=
  let hs := rounded_positive (Nat.cast_pos.mp h.np) (Nat.cast_pos.mp h.mp) hn
  assemble h st (fun i => width (keep d (out i)))
    (run.finish_bound st.failed h size hN hs (rounded_share hn))
    initial upper entropy size hs (rounded_share hn)

include h hN hn size st run initial upper entropy in

theorem select :
    ∃ i, 0 < st.p i ∧ (∀ j, st.failed i j = false) ∧
      width (keep d (out i)) ≤ Return.survivors N m n ∧
      FinalCost.outside (out i) (keep d (out i)) ≤ (N : ℝ) / (d:ℝ)^6 ∧
      goal C d R H < st.potential i (d^3) ∧
      ∀ x, st.score (d^3) i x ≤ 1/L^2 := by
  let e := experiment h hN hn size st run initial upper entropy
  obtain ⟨i, pos, ⟨good, count⟩, gain, drift⟩ := e.select h
  exact ⟨i, pos, good, Nat.cast_le.mp count, outside_keep d (out i), gain, drift⟩

end Assemble

private theorem speed_square {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 2) :
    (x * ell x)^2 ≤ 36 * x := by
  have hy := sqrt_pos.mpr hx
  have hy' : √x ≤ 1 := (sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
  have he : log (1 / x) = 2 * log (1 / √x) := by
    rw [one_div, one_div, log_inv, log_inv, log_sqrt hx.le]
    ring
  have hm := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by positivity : (0 : ℝ) < 1 / √x)) hy.le
  rw [mul_sub, mul_one_div_cancel hy.ne', mul_one] at hm
  have hl : 0 ≤ log (1 / x) :=
    log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have low : 0 ≤ √x * ell x := mul_nonneg hy.le (by unfold ell; linarith)
  have high : √x * ell x ≤ 6 := by
    rw [ell, he]
    linarith only [hm, hy']
  have sq := pow_le_pow_left₀ low high 2
  rw [mul_pow, sq_sqrt hx.le] at sq
  linarith only [mul_le_mul_of_nonneg_left sq hx.le]

theorem move_bounds (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    let w := move (lower d) (displacement d) x
    0 ≤ w ∧ w ≤ x / 200 ∧ w^2 ≤ 36 * (1 / d^20)^2 * x := by
  have hd' : 0 < d := by linarith
  have hl : 0 < lower d := by unfold lower; positivity
  dsimp only [move]
  split
  · exact ⟨le_rfl, by positivity, by rw [zero_pow (by decide)]; positivity⟩
  next h =>
    have he := not_or.mp h
    have hr := lt_of_not_ge he.1
    have hr' := lt_of_not_ge he.2
    have hp := hl.trans hr
    have hw : 0 ≤ displacement d x := ((walk_valid hd).displacement x hr hr').1
    have hi : displacement d x ≤ (1 / d^20) * x * ell x :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < 1 / d^50)).mp (Int.floor_le _)
    refine ⟨hw, hi.trans ?_, (pow_le_pow_left₀ hw hi 2).trans ?_⟩
    · have hlog := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (by positivity : 0 < 1 / x)) hp.le
      rw [mul_sub, mul_one_div_cancel hp.ne', mul_one] at hlog
      have hspeed : x * ell x ≤ 5 := by unfold ell; linarith only [hr', hlog]
      have hpow : 1000 ≤ d^14 :=
        (by norm_num : (1000 : ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hd 14)
      have h14 : (1 / d^20) * 5 ≤ lower d / 200 := by
        unfold lower
        field_simp
        linarith only [hpow]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hspeed (by positivity : 0 ≤ 1 / d^20)).trans
        (h14.trans (div_le_div_of_nonneg_right hr.le (by norm_num)))
    · rw [mul_assoc, mul_pow]
      linarith only [mul_le_mul_of_nonneg_left (speed_square hp hr') (sq_nonneg (1/d^20))]

section Build

open SegmentBudget Drift

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
    {g : Base N} {v : State H (Mask N)}

private theorem near (hr : ∀ i, |r i - g.a i| ≤ (6/100) * g.a i) (i : Fin N) :
    0 ≤ r i ∧ r i ≤ 106/100 * g.a i := by
  obtain ⟨a,b⟩ := abs_le.mp (hr i)
  constructor <;> linarith only [a,b,(g.rates i).1]

def buildFrame (hd : 2 ≤ d) (hN : 0 < N)
    (hr : ∀ i, |r i - g.a i| ≤ (6/100) * g.a i)
    (mask : v.μ.prob = weight (productCoins r))
    (f : Mask N × H → J) (active : J → Bool) :
    Frame g J (40 * (1 / d^20)^2) v where
  r := r
  w := fun i => move (lower d) (displacement d) (r i)
  close := hr
  small i := by
    obtain ⟨lo, hi⟩ := near hr i
    obtain ⟨nn, cmp, _⟩ := move_bounds hd lo
    rw [abs_of_nonneg nn]
    linarith only [hi, cmp, (g.rates i).1]
  square i := by
    obtain ⟨lo, hi⟩ := near hr i
    apply (move_bounds hd lo).2.2.trans
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (1 / d^20)),
      mul_nonneg (sq_nonneg (1 / d^20)) (g.rates i).1.le]
  mask := mask
  f := f
  active := active
  α := ⟨fun _ => (N : ℝ)⁻¹, fun _ => by positivity, by simp [hN.ne']⟩
  uniform _ := rfl

end Build

theorem Generated.invariant (T : Generated d ok out t r p)
    (P : (Fin N → ℝ) → Prop) (init : P r)
    (step : ∀ a, P a → ∀ i b, P (advance d a i b))
    (w : Ω) (hw : 0 < p.prob w) (good : ok w) : P (out w) := by
  induction T with
  | failed fail => exact (fail w hw good).elim
  | finished matchRate => exact (matchRate w hw good).symm ▸ init
  | @extra t r p A _ μ child _ mix ih =>
    rw [mix] at hw
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
    have h : 0 < (child j).prob w := lt_of_le_of_ne ((child j).nonneg w)
      (Ne.symm (right_ne_zero_of_mul hj))
    exact ih j init h
  | @visit t r p plus minus _ _ mix up down =>
    rw [mix] at hw
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hw.ne'
    rcases ((plus i).nonneg w).eq_or_lt with e | pos
    · apply down i (step r init i false)
      refine lt_of_le_of_ne ((minus i).nonneg w) (fun h => hi ?_)
      simp [← h, ← e]
    · exact up i (step r init i true) pos

structure Grid (d s : ℝ) (r : Fin N → ℝ) : Prop where
  lo : ∀ i, lower d / 2 ≤ r i
  hi : ∀ i, r i ≤ 51 / 100
  translated : ∀ i, ∃ k : ℤ, r i = start N s i + 1 / d^50 * (k : ℝ)

theorem Grid.positive (h : Grid d s r) (hd : 2 ≤ d) (i : Fin N) :
    0 < r i ∧ r i < 1 := by
  have hp : 0 < d := by linarith
  exact ⟨lt_of_lt_of_le (by unfold lower; positivity) (h.lo i), by linarith only [h.hi i]⟩

theorem Grid.step (h : Grid d s r) (hd : 2 ≤ d) (i : Fin N) (b : Bool) :
    Grid d s (advance d r i b) := by
  let w := move (lower d) (displacement d) (r i)
  obtain ⟨hw, he, _⟩ := move_bounds hd (h.positive hd i).1.le
  have low : lower d / 2 ≤ r i - w := by
    unfold w move
    split
    · simpa using h.lo i
    · next active =>
      have hl := lt_of_not_ge (not_or.mp active).1
      rw [move, ite_eq_right active] at he
      linarith only [he,hl,(h.positive hd i).1]
  have high : r i + w ≤ 51 / 100 := by
    unfold w move
    split
    · simpa using h.hi i
    · next active =>
      have hu := lt_of_not_ge (not_or.mp active).2
      rw [move, ite_eq_right active] at he
      linarith only [he,hu]
  have mesh : ∃ k : ℤ, w = 1/d^50 * (k : ℝ) := by
    unfold w move
    split
    · exact ⟨0, by simp⟩
    · unfold displacement rounded
      exact ⟨_, rfl⟩
  constructor
  · intro j
    by_cases eq : j = i
    · subst j
      simp only [advance, Function.update_self]
      change lower d / 2 ≤ (if b then r i + w else r i - w)
      change 0 ≤ w at hw
      split <;> linarith only [low, hw]
    · simpa only [advance, Function.update_of_ne eq] using h.lo j
  · intro j
    by_cases eq : j = i
    · subst j
      simp only [advance, Function.update_self]
      change (if b then r i + w else r i - w) ≤ 51 / 100
      change 0 ≤ w at hw
      split <;> linarith only [high, hw]
    · simpa only [advance, Function.update_of_ne eq] using h.hi j
  · intro j
    by_cases eq : j = i
    · subst j
      obtain ⟨k, ek⟩ := h.translated i
      obtain ⟨l, el⟩ := mesh
      refine ⟨if b then k+l else k-l, ?_⟩
      simp only [advance, Function.update_self]
      change (if b then r i + w else r i - w) = _
      cases b <;> simp [ek, el] <;> ring
    · simpa only [advance, Function.update_of_ne eq] using h.translated j

theorem discarded (d : ℝ) (r : Fin N → ℝ) (i : Fin N) (no : keep d r i = false) :
    r i ≤ 1 / d^6 := by
  simpa [keep, lower] using no

theorem interior_start {C L u R m n : ℝ}
    (h : Finish.Scale C d L u R m N) (hn : n ≤ C * d ^ 2 * R)
    (hs : 0 < s) (small : s ≤ (N : ℝ)) (share : (N : ℝ) * m ≤ s * n) (i : Fin N) :
    lower d < start N s i ∧ start N s i < 1 / 2 := by
  have hd := h.dp
  have hN := h.np
  have big : 10000 < d := by linarith only [h.constant,h.cm,h.td]
  have big' : 10000 < d ^ 2 := big.trans_le (le_self_pow₀ h.d1 (by decide))
  have aux : (N : ℝ) ≤ s*d := by
    apply le_of_mul_le_mul_right _ h.mp
    have he := mul_le_mul_of_nonneg_left
      ((comparison h hn).trans (mul_le_mul_of_nonneg_right h.td h.mp.le)) hs.le
    linarith only [he,share]
  have lo : 1 / d^3 < s / (10000 * (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [aux, mul_lt_mul_of_pos_left big' (mul_pos hs hd)]
  have hi : s / (10000 * (N : ℝ)) ≤ 1/10000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [small])
  constructor
  · have hh := pow_lt_pow_left₀ lo (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [div_pow, one_pow, ← pow_mul] at hh
    exact hh
  · exact (pow_le_pow_left₀ (by positivity) hi 2).trans_lt (by norm_num)

theorem grid_start {C L u R m n : ℝ}
    (h : Finish.Scale C d L u R m N) (hn : n ≤ C * d ^ 2 * R)
    (hs : 0 < s) (small : s ≤ (N : ℝ)) (share : (N : ℝ) * m ≤ s * n) :
    Grid d s (start N s) := by
  have init := interior_start h hn hs small share
  have hl : 0 < lower d := by have := h.dp; unfold lower; positivity
  exact ⟨fun i => by linarith only [(init i).1, hl],
    fun i => by linarith only [(init i).2], fun i => ⟨0, by simp⟩⟩

theorem Generated.grid {C L u R m n : ℝ} (T : Generated d ok out t (start N s) p)
    (h : Finish.Scale C d L u R m N) (hn : n ≤ C * d ^ 2 * R)
    (hs : 0 < s) (small : s ≤ (N : ℝ)) (share : (N : ℝ) * m ≤ s * n)
    (w : Ω) (hw : 0 < p.prob w) (good : ok w) :
    Grid d s (out w) := by
  have hd : 2 ≤ d := by linarith only [h.t6,h.td]
  exact T.invariant (Grid d s) (grid_start h hn hs small share)
    (fun _ ha i b => ha.step hd i b) w hw good

section Records

variable {I : Type} [Fintype I] [DecidableEq I]

def observe (p : Law Ω) (record : Ω → I) : Law I where
  prob := push p.prob record
  nonneg := Prices.push_nonneg p.nonneg _
  total := (mass_push _ _).trans p.total

private lemma observed_pos (record : Ω → I) {i : I}
    (hi : 0 < (observe p record).prob i) :
    ∃ w, record w = i ∧ 0 < p.prob w := by
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero hi.ne'
  change cut p.prob record i w ≠ 0 at hw
  by_cases h : record w = i
  · exact ⟨w, h, lt_of_le_of_ne (p.nonneg w) (Ne.symm (by simpa [cut,h] using hw))⟩
  · exact (hw (by simp [cut,h])).elim

theorem Generated.aggregate {ok : I → Prop} {out : I → Fin N → ℝ} (record : Ω → I)
    (T : Generated d (ok ∘ record) (out ∘ record) t r p) :
    Generated d ok out t r (observe p record) := by
  induction T with
  | failed fail =>
    apply Generated.failed
    intro i hi
    obtain ⟨w, rfl, hw⟩ := observed_pos record hi
    exact fail w hw
  | finished matchRate =>
    apply Generated.finished
    intro i hi good
    obtain ⟨w, rfl, hw⟩ := observed_pos record hi
    exact matchRate w hw good
  | extra μ child _ mix ih =>
    apply Generated.extra μ (fun j => observe (child j) record) ih
    intro i
    simp only [observe, push, mass, cut, mix, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : record w = i <;> simp [h]
  | visit plus minus _ _ mix up down =>
    apply Generated.visit (fun i => observe (plus i) record) (fun i => observe (minus i) record)
      up down
    intro j
    simp only [observe, push, mass, cut, mix, ← sum_add_distrib, div_eq_mul_inv, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : record w = j <;> simp [h]

end Records

section Encoding

variable {d : ℕ}

abbrev Vector (d N : ℕ) (s : ℝ) := {r : Fin N → ℝ // Grid d s r}
abbrev Snapshot (d N : ℕ) (s : ℝ) := Vector d N s × (Fin N → Fin 16)
abbrev Header (d N : ℕ) := Fin (2 * N * d ^ 40 + 1) × Fin 16

def floorCode (hd : 2 ≤ d) (x : Vector d N s) (i : Fin N) : Fin (d^50) :=
  ⟨⌊(d:ℝ)^50 * x.val i⌋₊, by
    obtain ⟨h1, h2⟩ := x.property.positive (by exact_mod_cast hd) i
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [Nat.floor_lt (by positivity), Nat.cast_pow]
    exact mul_lt_of_lt_one_right (by positivity) h2⟩

private theorem floorCode_le (hd : 2 ≤ d) {x y : Vector d N s} (i : Fin N)
    (eq : floorCode hd x i = floorCode hd y i) : x.val i ≤ y.val i := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hy := (y.property.positive (by exact_mod_cast hd) i).1
  have same : ⌊(d:ℝ)^50 * x.val i⌋₊ = ⌊(d:ℝ)^50 * y.val i⌋₊ :=
    congrArg Fin.val eq
  have hxy : (d:ℝ)^50 * x.val i < (d:ℝ)^50 * y.val i + 1 := by
    have h := Nat.lt_floor_add_one ((d:ℝ)^50 * x.val i)
    rw [same] at h
    exact h.trans_le (add_le_add_left (Nat.floor_le (by positivity)) 1)
  obtain ⟨k, hk⟩ := x.property.translated i
  obtain ⟨l, hl⟩ := y.property.translated i
  have shift (z : ℤ) : (d:ℝ)^50 * (start N s i + 1 / (d:ℝ)^50 * z) =
      (d:ℝ)^50 * start N s i + z := by
    rw [mul_add, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  rw [hk, hl, shift, shift] at hxy
  have hkl : k < l + 1 := by
    exact_mod_cast (by linarith only [hxy] : (k : ℝ) < l + 1)
  rw [hk, hl]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (Int.lt_add_one_iff.mp hkl)) (by positivity)) _

private theorem field_size (hd : 2 ≤ d) : d^50 * 16 ≤ d^64 := by
  have h : 16 ≤ d^14 := (by decide : 16 ≤ 2^14).trans (Nat.pow_le_pow_left hd 14)
  exact (Nat.mul_le_mul_left _ h).trans_eq (pow_add d 50 14).symm

def vectorCode (hd : 2 ≤ d) : Snapshot d N s ↪ (Fin N → Fin (d^64)) where
  toFun x i := Fin.castLE (field_size hd) (finProdFinEquiv (floorCode hd x.1 i, x.2 i))
  inj' := by
    intro x y e
    have he (i : Fin N) : floorCode hd x.1 i = floorCode hd y.1 i ∧ x.2 i = y.2 i :=
      Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective (field_size hd)
        (congrFun e i)))
    exact Prod.ext (Subtype.ext (funext fun i => le_antisymm
      (floorCode_le hd i (he i).1) (floorCode_le hd i (he i).1.symm)))
      (funext fun i => (he i).2)

private theorem header_size (hd : 2 ≤ d) (hn : N ≤ d^2) :
    (2 * N * d ^ 40 + 1) * 16 ≤ d^64 := by
  have hp : 0 < d := by omega
  have h42 : N*d^40 ≤ d^42 :=
    (Nat.mul_le_mul_right _ hn).trans_eq (pow_add d 2 40).symm
  have h1 : 1 ≤ d^42 := Nat.pow_pos hp
  have h48 : 48 ≤ d^22 := (by decide : 48 ≤ 2^22).trans (Nat.pow_le_pow_left hd 22)
  calc
    _ ≤ d^42 * 48 := by rw [Nat.mul_assoc 2]; omega
    _ ≤ d^42 * d^22 := Nat.mul_le_mul_left _ h48
    _ = _ := (pow_add d 42 22).symm

def headerCode (hd : 2 ≤ d) (hn : N ≤ d^2) : Header d N ↪ Fin (d^64) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (header_size hd hn))

def commonCode (hd : 2 ≤ d) (hn : N ≤ d^2) :
    Header d N × Snapshot d N s ↪ Finish.Common d N :=
  (headerCode hd hn).prodMap (vectorCode hd)

def skeletonCode (hd : 2 ≤ d) (k : ℕ) :
    (Fin k → Snapshot d N s) ↪ Finish.Skeleton d N k where
  toFun x j := vectorCode hd (x j)
  inj' := fun _ _ he => funext fun j => (vectorCode hd).injective (congrFun he j)

end Encoding

end SampleCompression.SurvivorSet
end
