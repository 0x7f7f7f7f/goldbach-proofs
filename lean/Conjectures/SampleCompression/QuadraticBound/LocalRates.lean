import Conjectures.SampleCompression.QuadraticBound.SurvivorSet
import Conjectures.SampleCompression.QuadraticBound.WalkTail

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.LocalRates

open Finset Real SegmentBudget Drift FinalCost SurvivorSet

variable {N m : ℕ} {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
    {C d L u R M B : ℝ} {g : Base N} {v : State H (Prefix.Mask N)}

def shift (g : Base N) (v : State H (Prefix.Mask N)) (j : Fin N) :=
  (rates v.μ j - g.a j) / g.a j

def jump (d L : ℝ) := 12 * L / d^20

def Scheduled (d : ℝ) :
    {m : ℕ} → {v : State H (Prefix.Mask N)} → Segment g J H B m v → Prop
  | _, _, .stop => True
  | _, _, .node F plus minus =>
    (∀ i, F.w i = 0 ∨ F.w i = Survival.move (lower d) (displacement d) (F.r i)) ∧
      (∀ i, Scheduled d (plus i)) ∧ ∀ i, Scheduled d (minus i)

def exit (j : Fin N) :
    {m : ℕ} → {v : State H (Prefix.Mask N)} → Segment g J H B m v → ℝ
  | _, v, .stop => if 1/20 < |shift g v j| then 1 else 0
  | _, v, .node F plus minus =>
    if 1/20 < |shift g v j| then 1
    else ∑ i, F.α.prob i * ((exit j (plus i) + exit j (minus i)) / 2)

def prob (F : Frame g J B v) (z : Fin N × Bool) := F.α.prob z.1 / 2

def change (F : Frame g J B v) (j : Fin N) (z : Fin N × Bool) :=
  if z.1 = j then (if z.2 then F.w j / g.a j else -(F.w j / g.a j)) else 0

omit [Fintype J] [DecidableEq J] in
lemma fair (F : Frame g J B v) (j : Fin N) {r : ℝ} (h : |F.w j / g.a j| ≤ r) :
    WalkTail.Step (prob F) (change F j) r := by
  refine ⟨fun z => div_nonneg (F.α.nonneg z.1) (by norm_num), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prob, add_halves, F.α.total]
  · rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    by_cases hi : i = j <;> simp [prob, change, hi]
  · rintro ⟨i,b⟩
    have hr := (abs_nonneg _).trans h
    cases b <;> by_cases hi : i = j <;> simp [change, hi, h, hr]

omit [Fintype J] [DecidableEq J] in
lemma variance (F : Frame g J B v) (j : Fin N) :
    WalkTail.var (prob F) (change F j) = (F.w j / g.a j)^2 / N := by
  rw [WalkTail.var, Fintype.sum_prod_type, sum_eq_single j]
  · simp [prob, change, F.uniform]
    ring
  · intro i _ h
    simp [change, h]
  · simp

lemma shifts (F : Frame g J B v) (i j : Fin N) :
    shift g (F.move i).next j = shift g v j + change F j (i,true) ∧
    shift g (F.move i).flip.next j = shift g v j + change F j (i,false) := by
  have he := (F.step i).new_mask
  have hp : rates (F.move i).next.μ = Function.update F.r i (F.r i + F.w i) :=
    read_rate he.1
  have hn : rates (F.move i).flip.next.μ = Function.update F.r i (F.r i - F.w i) :=
    read_rate he.2
  by_cases hi : i = j
  · subst i
    simp only [shift, hp, hn, read_rate F.mask, change, Function.update_self, if_true,
      Bool.false_eq_true, if_false]
    constructor <;> ring
  · simp [shift, hp, hn, read_rate F.mask, change, hi, Ne.symm hi]

omit [Fintype J] [DecidableEq J] in
lemma jump_bound (h : Finish.Scale C d L u R M N)
    (F : Frame g J B v) (j : Fin N)
    (sched : F.w j = 0 ∨ F.w j = Survival.move (lower d) (displacement d) (F.r j)) :
    |F.w j / g.a j| ≤ jump d L := by
  have hd := h.dp
  have hl := h.lp
  have ha := (g.rates j).1
  have hk : 0 < jump d L := by unfold jump; positivity
  rcases sched with hz | hw
  · simpa [hz] using hk.le
  rw [hw, Survival.move]
  split
  · simpa using hk.le
  next moving =>
    have hx := lt_of_not_ge (not_or.mp moving).1
    have hx' := lt_of_not_ge (not_or.mp moving).2
    have hp : 0 < F.r j := (by unfold lower; positivity : 0 < lower d).trans hx
    have hh : F.r j ≤ (106/100) * g.a j := by linarith only [(abs_le.mp (F.close j)).2]
    have hlog : log (1 / F.r j) ≤ 6*L := by
      have hy : 1 / F.r j ≤ d ^ 6 := by
        rw [div_le_iff₀ hp, mul_comm]
        exact (div_le_iff₀ (pow_pos hd 6)).mp hx.le
      have he := log_le_log (by positivity) hy
      rw [log_pow] at he
      push_cast at he
      linarith only [he,h.log_le]
    have speed : Survival.ell (F.r j) ≤ 10 * L := by
      unfold Survival.ell
      linarith only [hlog,h.l1]
    have dh : 2 ≤ d := by linarith only [h.t6,h.td]
    have nn : 0 ≤ displacement d (F.r j) := ((Survival.walk_valid dh).displacement _ hx hx').1
    have bound : displacement d (F.r j) ≤ 1 / d ^ 20 * F.r j * Survival.ell (F.r j) :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < 1 / d^50)).mp (Int.floor_le _)
    rw [abs_of_nonneg (div_nonneg nn ha.le), div_le_iff₀ ha]
    apply bound.trans
    calc
      _ ≤ 1/d^20 * (106/100 * g.a j) * (10*L) :=
        (mul_le_mul_of_nonneg_left speed (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
            (by positivity))
      _ ≤ _ := by unfold jump; field_simp; norm_num

def V (N m : ℕ) (d L : ℝ) := (m : ℝ) * jump d L ^ 2 / N

lemma envelope_mono {v w : ℝ} (t y x : ℝ) (hle : v ≤ w) :
    WalkTail.envelope t y v x ≤ WalkTail.envelope t y w x := by
  have a := mul_le_mul_of_nonneg_left hle (sq_nonneg t)
  unfold WalkTail.envelope
  exact add_le_add (exp_le_exp.mpr (add_le_add_right a _))
    (exp_le_exp.mpr (add_le_add_right a _))

theorem maximal (h : Finish.Scale C d L u R M N)
    {t : ℝ} (ht : 0 ≤ t) (small : |t| * jump d L ≤ 1)
    (T : Segment g J H B m v) (sched : Scheduled d T) (j : Fin N) :
    exit j T ≤ WalkTail.envelope t (1/20) (V N m d L) (shift g v j) := by
  induction T with
  | @stop m v =>
    rw [exit]
    split
    · exact WalkTail.envelope_large ht (by unfold V; positivity) (le_of_lt ‹_›)
    · exact add_nonneg (exp_pos _).le (exp_pos _).le
  | @node m v F plus minus up down =>
    rw [exit]
    split
    · exact WalkTail.envelope_large ht (by unfold V; positivity) (le_of_lt ‹_›)
    obtain ⟨hw, hp, hn⟩ := sched
    have hj := jump_bound h F j (hw j)
    have step := fair F j hj
    have var : V N m d L ≤ V N (m+1) d L - WalkTail.var (prob F) (change F j) := by
      rw [variance, V, V, Nat.cast_succ, ← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hj 2
      rw [sq_abs] at hsq
      linarith only [hsq]
    apply le_trans _ (step.envelope_le small (shift g v j) (V N (m+1) d L) (1/20))
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    have hu := (up i (hp i)).trans (envelope_mono _ _ _ var)
    have hd := (down i (hn i)).trans (envelope_mono _ _ _ var)
    rw [(shifts F i j).1] at hu
    rw [(shifts F i j).2] at hd
    rw [Fintype.sum_bool]
    simp only [prob]
    rw [← mul_add, div_mul_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hu hd)
      (F.α.nonneg i)) (by norm_num)

private lemma room (h : Finish.Scale C d L u R M N) :
    23040000 * L^4 ≤ u := by
  have hc : 23040000 ≤ 1000*C^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h.constant 4]
  exact (mul_le_mul_of_nonneg_right hc (pow_pos h.lp 4).le).trans
    (h.room_for (by decide) (by decide))

theorem scaled_parameters (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880)) :
    |400*L| * jump d L ≤ 1 ∧ (400*L)^2 * V N m d L ≤ 1 := by
  have hd := h.dp
  have hu := h.tp
  have hL := h.lp
  have hn := h.np
  have raw : (m:ℝ) ≤ (1/u^880) / (1/((N:ℝ)*d^40)) :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by unfold Finish.tick; positivity))
  have cap : (m:ℝ)*u^880 ≤ (N:ℝ)*d^40 := by
    field_simp at raw
    exact raw
  constructor
  · rw [abs_of_pos (by positivity : 0 < 400*L), jump]
    have hl : L^2 ≤ L^4 := pow_le_pow_right₀ h.l1 (by decide)
    have hb := (room h).trans (h.td.trans (le_self_pow₀ h.d1 (by decide : 20 ≠ 0)))
    field_simp
    linarith only [hl,hb,sq_nonneg L]
  · have bound := (room h).trans (le_self_pow₀ h.tpos (by decide : 880 ≠ 0))
    have he := (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) m)).trans cap
    unfold V jump
    field_simp
    linarith only [he]

theorem total_exit (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880))
    (T : Segment g J H B m v) (sched : Scheduled d T) (start : rates v.μ = g.a) :
    ∑ j, exit j T ≤ 1/d^8 := by
  have hd := h.dp
  have hl := h.lp
  obtain ⟨small, cost⟩ := scaled_parameters h hm
  have one (j : Fin N) : exit j T ≤ 1/d^10 := by
    apply (maximal h (by positivity : 0 ≤ 400*L) small T sched j).trans
    have zero : shift g v j = 0 := by simp [shift, start]
    have logb : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have comp : 2 * exp (-20 * L + (400 * L)^2 * V N m d L) ≤ 1 / d ^ 10 := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
        (exp_ne_zero _), log_exp, log_div one_ne_zero (by positivity), log_one, log_pow]
      push_cast
      linarith only [cost, h.log_le, h.l1, logb]
    refine le_trans (le_of_eq ?_) comp
    rw [zero, WalkTail.envelope, two_mul]
    congr 2 <;> ring
  apply (sum_le_sum (s := univ) (fun j _ => one j)).trans
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (aux_upper h) (by positivity : 0 ≤ 1/d^10)).trans_eq ?_
  field_simp

open scoped Classical

def outside (g : Base N) (v : State H (Prefix.Mask N)) :=
  ∃ i, 1/20 < |shift g v i|

lemma outside_iff : outside g v ↔
    ∃ i, rates v.μ i < 95/100 * g.a i ∨ 105/100 * g.a i < rates v.μ i := by
  apply exists_congr
  intro i
  rw [shift, abs_div, abs_of_pos (g.rates i).1, lt_div_iff₀ (g.rates i).1, lt_abs]
  constructor
  · rintro (hi | hi)
    · exact Or.inr (by linarith only [hi])
    · exact Or.inl (by linarith only [hi])
  · rintro (hi | hi)
    · exact Or.inr (by linarith only [hi])
    · exact Or.inl (by linarith only [hi])

def escaped : {m : ℕ} → {v : State H (Prefix.Mask N)} → Segment g J H B m v → ℝ
  | _, v, .stop => if outside g v then 1 else 0
  | _, v, .node F plus minus =>
    if outside g v then 1
    else ∑ i, F.α.prob i * ((escaped (plus i) + escaped (minus i)) / 2)

lemma exit_nonneg (j : Fin N) (T : Segment g J H B m v) :
    0 ≤ exit j T := by
  induction T with
  | stop => rw [exit]; split <;> norm_num
  | node F plus minus up down =>
    rw [exit]
    split
    · exact zero_le_one
    · exact sum_nonneg fun i _ => mul_nonneg (F.α.nonneg i)
        (div_nonneg (add_nonneg (up i) (down i)) (by norm_num))

lemma exit_now (T : Segment g J H B m v) (bad : outside g v) :
    1 ≤ ∑ j, exit j T := by
  obtain ⟨i, hi⟩ := bad
  apply le_trans _ (single_le_sum (fun j _ => exit_nonneg j T) (mem_univ i))
  cases T <;> rw [exit, ite_eq_left hi]

theorem union_bound (T : Segment g J H B m v) : escaped T ≤ ∑ j, exit j T := by
  induction T with
  | @stop m v =>
    rw [escaped]
    split
    · exact exit_now _ ‹_›
    · exact sum_nonneg fun j _ => exit_nonneg j _
  | @node m v F plus minus up down =>
    rw [escaped]
    split
    · exact exit_now _ ‹_›
    next no =>
      have small (j : Fin N) : ¬1/20 < |shift g v j| := fun hj => no ⟨j,hj⟩
      simp only [exit, ite_eq_right (small _)]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (F.α.nonneg i)
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (up i) (down i)) (by norm_num)

theorem escaped_bound (h : Finish.Scale C d L u R M N)
    (hm : m ≤ Finish.ticks (Finish.tick d N) (1/u^880))
    (T : Segment g J H B m v) (sched : Scheduled d T) (start : rates v.μ = g.a) :
    escaped T ≤ 1/d^8 :=
  (union_bound T).trans (total_exit h hm T sched start)

def frozen (g : Base N) (a : Fin N → ℝ) (i : Fin N) : Prop :=
  g.a i / 20 < |a i - g.a i|

def localFrame (hd : 2 ≤ d) (hN : 0 < N) {a : Fin N → ℝ}
    (hr : ∀ i, |a i - g.a i| ≤ 6/100 * g.a i)
    (mask : v.μ.prob = Prefix.weight (Prefix.productCoins a))
    (f : Prefix.Mask N × H → J) (active : J → Bool) :
    Frame g J (40 * (1 / d^20)^2) v :=
  let F := buildFrame hd hN hr mask f active
  { F with
    w := fun i => if frozen g a i then 0 else F.w i
    small := by
      intro i
      split
      · rw [abs_zero]
        exact div_nonneg (g.rates i).1.le (by norm_num)
      · exact F.small i
    square := by
      intro i
      split
      · have hp := (g.rates i).1
        rw [zero_pow (by decide)]
        positivity
      · exact F.square i }

def Rule (d : ℝ) (F : Frame g J B v) :=
  ∀ i, F.w i = if frozen g F.r i then 0
    else Survival.move (lower d) (displacement d) (F.r i)

omit [Fintype J] [DecidableEq J] in
lemma Rule.choice {F : Frame g J B v} (e : Rule d F) (i : Fin N) :
    F.w i = 0 ∨ F.w i = Survival.move (lower d) (displacement d) (F.r i) := by
  rw [e i]
  split <;> simp

omit [Fintype J] [DecidableEq J] in
lemma Rule.close {F : Frame g J B v} (e : Rule d F) (i : Fin N) :
    (∀ j, |Function.update F.r i (F.r i + F.w i) j - g.a j| ≤ 6/100 * g.a j) ∧
    (∀ j, |Function.update F.r i (F.r i - F.w i) j - g.a j| ≤ 6/100 * g.a j) := by
  have land : |F.r i + F.w i - g.a i| ≤ 6/100 * g.a i ∧
      |F.r i - F.w i - g.a i| ≤ 6/100 * g.a i := by
    by_cases stop : frozen g F.r i
    · simp only [e i, ite_eq_left stop, add_zero, sub_zero, and_self]
      exact F.close i
    obtain ⟨lo,hi⟩ := abs_le.mp (le_of_not_gt stop)
    obtain ⟨a,b⟩ := abs_le.mp (F.small i)
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [lo,hi,a,b]
  constructor
  · intro j
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact land.1
    · rw [Function.update_of_ne h]; exact F.close j
  · intro j
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact land.2
    · rw [Function.update_of_ne h]; exact F.close j

def Full (d : ℝ) :
    {m : ℕ} → {v : State H (Prefix.Mask N)} → Segment g J H B m v → Prop
  | m, _, .stop => m = 0
  | _, _, .node F plus minus =>
    Rule d F ∧ (∀ i, Full d (plus i)) ∧ ∀ i, Full d (minus i)

theorem Full.scheduled {T : Segment g J H B m v} (e : Full d T) : Scheduled d T := by
  induction T with
  | stop => trivial
  | node F plus minus up down =>
    obtain ⟨rule, p, q⟩ := e
    exact ⟨rule.choice, fun i => up i (p i), fun i => down i (q i)⟩

theorem exists_full (hd : 2 ≤ d) (hN : 0 < N) (m : ℕ)
    (f : ℕ → State H (Prefix.Mask N) → Prefix.Mask N × H → J)
    (active : ℕ → State H (Prefix.Mask N) → J → Bool)
    {a : Fin N → ℝ} (hr : ∀ i, |a i - g.a i| ≤ 6/100 * g.a i)
    (mask : v.μ.prob = Prefix.weight (Prefix.productCoins a)) :
    ∃ T : Segment g J H (40 * (1 / d^20)^2) m v, Full d T := by
  induction m generalizing a v with
  | zero => exact ⟨.stop, rfl⟩
  | succ m ih =>
    let F := localFrame hd hN hr mask (f (m+1) v) (active (m+1) v)
    have rule : Rule d F := fun _ => rfl
    have plus (i : Fin N) : ∃ T : Segment g J H (40 * (1 / d^20)^2) m
        (F.move i).next, Full d T :=
      ih (rule.close i).1 (F.step i).new_mask.1
    have minus (i : Fin N) : ∃ T : Segment g J H (40 * (1 / d^20)^2) m
        (F.move i).flip.next, Full d T :=
      ih (rule.close i).2 (F.step i).new_mask.2
    exact ⟨.node F (fun i => (plus i).choose) (fun i => (minus i).choose), rule,
      fun i => (plus i).choose_spec, fun i => (minus i).choose_spec⟩

end SampleCompression.LocalRates
end
