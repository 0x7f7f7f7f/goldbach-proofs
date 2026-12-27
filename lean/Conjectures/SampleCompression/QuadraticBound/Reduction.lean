import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Reduction

noncomputable section

universe u v w

structure Model (X : Type u) (Law : Type v) (M : Type w) where
  marginal : Finset X → Law → M
  entropy : M → ℝ
  error : Law → X → ℝ
  restrict : ∀ {P T : Finset X} {q Q : Law}, P ⊆ T →
    marginal T q = marginal T Q → marginal P q = marginal P Q
  mono : ∀ (q : Law) {P T : Finset X}, P ⊆ T →
    entropy (marginal P q) ≤ entropy (marginal T q)

structure Scale where
  length : ℕ
  cap : ℝ
  room : ℝ

variable {X : Type u} {Law : Type v} {M : Type w} [DecidableEq X]

namespace Model

variable (E : Model X Law M)

def H (q : Law) (P : Finset X) : ℝ := E.entropy (E.marginal P q)

def condH (q : Law) (P U : Finset X) : ℝ := E.H q (P ∪ U) - E.H q P

def Accurate (q : Law) (a : ℝ) : Prop := ∀ x, E.error q x ≤ a

structure State (s : Scale) (P : Finset X) (q : Law) (a : ℝ) : Prop where
  accuracy : E.Accurate q a
  capacity : ∀ (U : Finset X) (Q : Law), Disjoint P U → U.card ≤ s.length →
    E.marginal P Q = E.marginal P q → E.Accurate Q (a + s.room) →
    E.condH Q P U ≤ s.cap

def Shortens (input output : ℕ) (cap loss drift : ℝ) : Prop :=
  ∀ (P U : Finset X) (Q : Law), Disjoint P U → U.card ≤ input →
    E.condH Q P U ≤ cap →
    ∃ (V : Finset X) (q' : Law), V.card ≤ output ∧
      E.marginal P q' = E.marginal P Q ∧
      (∀ x, |E.error q' x - E.error Q x| ≤ drift) ∧
      E.condH Q P U - loss ≤ E.condH q' P V

structure Result (parent child : Scale) (P : Finset X) (q : Law)
    (a : ℝ) (J : ℕ) (loss u : ℝ) (T : Finset X) (p : Law) (a' : ℝ) : Prop where
  state : E.State child T p a'
  extendsSet : P ⊆ T
  added : (T \ P).card ≤ J
  retained : E.marginal P p = E.marginal P q
  budget : a' + child.room ≤ a + parent.room
  outcome : (T = P ∧ p = q ∧ a' = a) ∨
    (¬ E.State child P q a) ∧ a' = a + (child.room + u) ∧
      child.cap - loss < E.H p T - E.H q P

variable {E : Model X Law M} {P T : Finset X} {q p : Law} {a : ℝ}
  {parent child : Scale}

theorem State.bound_extension (st : E.State parent P q a)
    (incl : P ⊆ T) (size : T.card ≤ P.card + parent.length)
    (same : E.marginal P p = E.marginal P q)
    (acc : E.Accurate p (a + parent.room)) :
    E.H p T - E.H q P ≤ parent.cap := by
  have hlen : (T \ P).card ≤ parent.length := by
    rw [Finset.card_sdiff_of_subset incl]
    omega
  have h := st.capacity (T \ P) p Finset.disjoint_sdiff hlen same acc
  unfold condH H at h
  rw [Finset.union_sdiff_of_subset incl, same] at h
  exact h

theorem witness (acc : E.Accurate q a) (bad : ¬ E.State child P q a) :
    ∃ (U : Finset X) (Q : Law), Disjoint P U ∧ U.card ≤ child.length ∧
      E.marginal P Q = E.marginal P q ∧ E.Accurate Q (a + child.room) ∧
      child.cap < E.condH Q P U := by
  by_contra! h
  exact bad ⟨acc, h⟩

theorem after_failure {J : ℕ} {loss drift u b : ℝ}
    (st : E.State parent P q a)
    (short : E.Shortens child.length J parent.cap loss drift)
    (fits : J + child.length ≤ parent.length) (movement : drift ≤ u)
    (incl : P ⊆ T) (size : T.card ≤ P.card + J)
    (same : E.marginal P p = E.marginal P q) (acc : E.Accurate p b)
    (budget : b + child.room ≤ a + parent.room) (bad : ¬ E.State child T p b) :
    ∃ (V : Finset X) (p' : Law), T ⊆ V ∧ V.card ≤ T.card + J ∧
      E.marginal T p' = E.marginal T p ∧
      E.Accurate p' (b + (child.room + u)) ∧
      child.cap - loss < E.H p' V - E.H p T := by
  obtain ⟨U, Q, dis, len, matchT, qacc, high⟩ := witness acc bad
  have matchP := (E.restrict incl matchT).trans same
  have whole := st.bound_extension (T := T ∪ U)
    (incl.trans Finset.subset_union_left)
    (by have h := Finset.card_union_le T U; omega)
    matchP (fun x => (qacc x).trans budget)
  have smaller : E.condH Q T U ≤ parent.cap := by
    have heq : E.H Q P = E.H q P := congrArg E.entropy matchP
    have hm : E.H Q P ≤ E.H Q T := E.mono Q incl
    unfold condH
    linarith only [whole, heq, hm]
  obtain ⟨W, p', bound, preserve, err, gain⟩ := short T U Q dis len smaller
  have keep := preserve.trans matchT
  refine ⟨T ∪ W, p', Finset.subset_union_left, ?_, keep, ?_, ?_⟩
  · exact (Finset.card_union_le T W).trans (Nat.add_le_add_left bound _)
  · intro x
    have he := (abs_sub_le_iff.mp (err x)).1
    linarith only [he, qacc x, movement]
  · have heq : E.H p' T = E.H p T := congrArg E.entropy keep
    unfold condH at high gain
    linarith only [heq, high, gain]

theorem two_attempts {J : ℕ} {loss drift u : ℝ}
    (st : E.State parent P q a)
    (short : E.Shortens child.length J parent.cap loss drift)
    (fits : J + child.length ≤ parent.length)
    (twiceSize : J + J ≤ parent.length)
    (movement : drift ≤ u) (hu : 0 ≤ u) (hb : 0 ≤ child.room)
    (twiceError : 2 * (child.room + u) ≤ parent.room)
    (twiceGain : parent.cap < 2 * (child.cap - loss)) :
    ∃ (T : Finset X) (p : Law) (b : ℝ),
      E.Result parent child P q a J loss u T p b := by
  by_cases first : E.State child P q a
  · exact ⟨P, q, a, first, Finset.Subset.refl _, by simp, rfl,
      by linarith only [hu, hb, twiceError], Or.inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨T, p, i₁, n₁, e₁, a₁, g₁⟩ := after_failure st short fits movement
    (Finset.Subset.refl _) (Nat.le_add_right _ _) rfl st.accuracy
    (by linarith only [hu, hb, twiceError]) first
  have budget : a + (child.room + u) + child.room ≤ a + parent.room := by
    linarith only [hu, twiceError]
  by_cases second : E.State child T p (a + (child.room + u))
  · refine ⟨T, p, _, second, i₁, ?_, e₁, budget, Or.inr ⟨first, rfl, g₁⟩⟩
    rw [Finset.card_sdiff_of_subset i₁]
    omega
  obtain ⟨V, p', i₂, n₂, e₂, a₂, g₂⟩ := after_failure st short fits movement
    i₁ n₁ e₁ a₁ budget second
  have limit := st.bound_extension (i₁.trans i₂) (by omega)
    ((E.restrict i₁ e₂).trans e₁)
    (fun x => (a₂ x).trans (by linarith only [twiceError]))
  exfalso
  linarith only [limit, g₁, g₂, twiceGain]

end Model

def logD (d : ℕ) := Real.log (Real.exp 2 * d)

def fraction (R : ℝ) : ℝ := R ^ ((-1 : ℝ) / 8)

def nextR (R : ℝ) : ℝ := (1 + 4 * fraction R) * R / 2

def nextCoeff (R c : ℝ) : ℝ := (1 - 10 * fraction R) * c

def slack (d : ℕ) (R c : ℝ) : ℝ := fraction R * c * R / logD d

def slots (C₀ : ℝ) (d : ℕ) (R : ℝ) : ℕ := ⌈C₀ ^ 3 * (d : ℝ) ^ 2 * R⌉₊

def shortSize (C d : ℕ) (R : ℝ) : ℕ :=
  C * ⌈(d : ℝ) ^ 2 / R ^ ((1 : ℝ) / 10)⌉₊

def penalty (C d : ℕ) (R : ℝ) : ℝ := (C : ℝ) * d * Real.log (Real.exp 1 * R)

def scale (C₀ : ℝ) (d : ℕ) (R c : ℝ) : Scale :=
  ⟨slots C₀ d R, d * R, c * R / logD d⟩

def Shortening (E : Model X Law M) (K₀ : ℝ) (C d : ℕ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R ≤ K₀ * Real.log (Real.exp 1 * d) →
    ∀ n : ℕ, (n : ℝ) ≤ K₀ * (d : ℝ) ^ 2 * R →
      E.Shortens n (shortSize C d R) (d * R) (penalty C d R) (1 / (logD d) ^ 2)

section Numbers

variable {d C : ℕ} {C₀ R c : ℝ}

theorem logD_pos (hd : 1 ≤ d) : 0 < logD d := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  unfold logD
  rw [Real.log_mul (Real.exp_ne_zero _) (by linarith : (d : ℝ) ≠ 0), Real.log_exp]
  linarith only [Real.log_nonneg hd']

theorem in_range (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀) (hR : R ≤ C₀ * logD d) :
    R ≤ 4 * C₀ ^ 3 * Real.log (Real.exp 1 * d) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hne : (d : ℝ) ≠ 0 := by linarith
  have hlog := Real.log_nonneg hd'
  have hsize : logD d ≤ 4 * Real.log (Real.exp 1 * d) := by
    unfold logD
    rw [Real.log_mul (Real.exp_ne_zero _) hne, Real.log_mul (Real.exp_ne_zero _) hne,
        Real.log_exp, Real.log_exp]
    linarith only [hlog]
  calc
    R ≤ C₀ * logD d := hR
    _ ≤ C₀ ^ 3 * logD d := mul_le_mul_of_nonneg_right
      (le_self_pow₀ hC₀ (by decide)) (logD_pos hd).le
    _ ≤ C₀ ^ 3 * (4 * Real.log (Real.exp 1 * d)) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by ring

theorem nextR_bounds (hR : 0 < R) (hf : fraction R ≤ 1 / 20) :
    R / 2 ≤ nextR R ∧ nextR R ≤ 3 * R / 5 := by
  have hpos : 0 < fraction R := Real.rpow_pos_of_pos hR _
  have hlo := mul_pos hpos hR
  have hhi := mul_le_mul_of_nonneg_right hf hR.le
  unfold nextR
  constructor <;> linarith only [hlo, hhi]

theorem position_bounds (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀)
    (hR : 20 * ((C : ℝ) + 1) ≤ R) (hf : fraction R ≤ 1 / 20) :
    shortSize C d R + slots C₀ d (nextR R) ≤ slots C₀ d R ∧
    shortSize C d R + shortSize C d R ≤ slots C₀ d R ∧
    (slots C₀ d R : ℝ) ≤ 4 * C₀ ^ 3 * (d : ℝ) ^ 2 * R := by
  have hc : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
  have hr : 1 ≤ R := by linarith only [hR, hc]
  have hr' : 0 < R := by linarith only [hr]
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd2 : 1 ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd'
  have ht : ⌈(d : ℝ) ^ 2 / R ^ ((1 : ℝ) / 10)⌉₊ ≤ d ^ 2 := by
    rw [Nat.ceil_le, Nat.cast_pow]
    exact div_le_self (sq_nonneg _) (Real.one_le_rpow hr (by norm_num))
  have hj : (shortSize C d R : ℝ) ≤ (C : ℝ) * (d : ℝ) ^ 2 := by
    unfold shortSize
    exact_mod_cast Nat.mul_le_mul_left C ht
  have hw : 20 * ((C : ℝ) + 1) * (d : ℝ) ^ 2 ≤ C₀ ^ 3 * (d : ℝ) ^ 2 * R := by
    calc
      _ ≤ R * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hR (sq_nonneg _)
      _ ≤ C₀ ^ 3 * (R * (d : ℝ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC₀)
      _ = _ := by ring
  have hbase : 20 * ((shortSize C d R : ℝ) + 1) ≤ C₀ ^ 3 * (d : ℝ) ^ 2 * R := by
    linarith only [hd2, hj, hw]
  have hnat : 0 ≤ (shortSize C d R : ℝ) := Nat.cast_nonneg _
  have hm : C₀ ^ 3 * (d : ℝ) ^ 2 * R ≤ (slots C₀ d R : ℝ) := Nat.le_ceil _
  have hm' : (slots C₀ d R : ℝ) < C₀ ^ 3 * (d : ℝ) ^ 2 * R + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ C₀ ^ 3 * (d : ℝ) ^ 2 * R)
  obtain ⟨lo, hi⟩ := nextR_bounds hr' hf
  have hn : 0 ≤ nextR R := by linarith only [lo, hr']
  have hchild : (slots C₀ d (nextR R) : ℝ) < C₀ ^ 3 * (d : ℝ) ^ 2 * nextR R + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ C₀ ^ 3 * (d : ℝ) ^ 2 * nextR R)
  have hhi := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ C₀ ^ 3 * (d : ℝ) ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    linarith only [hchild, hhi, hm, hbase, hnat]
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    linarith only [hm, hbase, hnat]
  · linarith only [hm', hbase, hnat]

theorem error_identity (d : ℕ) (R c : ℝ) :
    2 * (nextCoeff R c * nextR R / logD d + slack d R c) =
      (1 - 4 * fraction R - 40 * fraction R ^ 2) * c * R / logD d := by
  unfold nextCoeff nextR slack
  ring

theorem error_bounds (hd : 1 ≤ d) (hR : 0 < R) (hc : 0 ≤ c)
    (hf : fraction R ≤ 1 / 20) :
    0 ≤ slack d R c ∧ 0 ≤ nextCoeff R c * nextR R / logD d ∧
    2 * (nextCoeff R c * nextR R / logD d + slack d R c) ≤ c * R / logD d := by
  have hp : 0 < fraction R := Real.rpow_pos_of_pos hR _
  have hL := logD_pos hd
  have h₁ : 0 ≤ nextCoeff R c := mul_nonneg (by linarith only [hf]) hc
  have h₂ : 0 ≤ nextR R := by linarith only [(nextR_bounds hR hf).1, hR]
  refine ⟨?_, ?_, ?_⟩
  · unfold slack
    positivity
  · positivity
  · rw [error_identity]
    have hcoef : 1 - 4 * fraction R - 40 * fraction R ^ 2 ≤ 1 := by
      linarith only [hp, sq_nonneg (fraction R)]
    apply div_le_div_of_nonneg_right _ hL.le
    apply mul_le_mul_of_nonneg_right _ hR.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hc

theorem entropy_bound (hd : 1 ≤ d) (hR : 0 < R) (hf : fraction R ≤ 1 / 20)
    (hloss : (C : ℝ) * Real.log (Real.exp 1 * R) ≤ 2 * fraction R * nextR R) :
    (d : ℝ) * R < 2 * ((d : ℝ) * nextR R - penalty C d R) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hp : 0 < fraction R := Real.rpow_pos_of_pos hR _
  have hgap : 0 < 2 * fraction R - 8 * fraction R ^ 2 := by
    have h : 0 < fraction R * (2 - 8 * fraction R) :=
      mul_pos hp (by linarith only [hf])
    linarith only [h]
  have h' := mul_pos hgap (mul_pos hd' hR)
  have hcost := mul_le_mul_of_nonneg_left hloss hd'.le
  unfold nextR at hcost ⊢
  unfold penalty
  linarith only [h', hcost]

end Numbers

section Thresholds

variable {d C : ℕ} {C₀ R c : ℝ}

theorem fraction_mul (hR : 0 < R) :
    fraction R * R = R ^ ((7 : ℝ) / 8) := by
  unfold fraction
  conv_lhs => rhs; rw [← Real.rpow_one R]
  rw [← Real.rpow_add hR]
  norm_num

theorem threshold_bounds (hR : (20 * ((C : ℝ) + 1)) ^ 8 ≤ R) :
    20 * ((C : ℝ) + 1) ≤ R ∧ fraction R ≤ 1 / 20 ∧
    (C : ℝ) * Real.log (Real.exp 1 * R) ≤ 2 * fraction R * nextR R := by
  have hc : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
  have h₁ : 1 ≤ 20 * ((C : ℝ) + 1) := by linarith only [hc]
  have hlo := (le_self_pow₀ h₁ (by decide : (8 : ℕ) ≠ 0)).trans hR
  have hr := h₁.trans hlo
  have hr' : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have heighth : 20 * ((C : ℝ) + 1) ≤ R ^ ((1 : ℝ) / 8) := by
    have h := Real.rpow_le_rpow
      (by positivity : 0 ≤ (20 * ((C : ℝ) + 1)) ^ 8) hR
      (by positivity : (0 : ℝ) ≤ ((8 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
    norm_num at h ⊢
    exact h
  have hsmall : fraction R ≤ 1 / 20 := by
    unfold fraction
    rw [neg_div, Real.rpow_neg hr'.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hc, heighth])
  have hpow : 0 < R ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hr' _
  have hlog : Real.log (Real.exp 1 * R) ≤ 8 * R ^ ((1 : ℝ) / 8) := by
    have ht := Real.log_le_sub_one_of_pos hpow
    rw [Real.log_rpow hr'] at ht
    rw [Real.log_mul (Real.exp_ne_zero _) hr'.ne', Real.log_exp]
    linarith only [ht]
  refine ⟨hlo, hsmall, ?_⟩
  calc
    _ ≤ (C : ℝ) * (8 * R ^ ((1 : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left hlog hc
    _ = (8 * (C : ℝ)) * R ^ ((1 : ℝ) / 8) := by ring
    _ ≤ R ^ ((1 : ℝ) / 8) * R ^ ((1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc, heighth]) hpow.le
    _ ≤ R ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hr']
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    _ = fraction R * R := (fraction_mul hr').symm
    _ ≤ 2 * fraction R * nextR R := by
      have h₀ : 0 < fraction R := Real.rpow_pos_of_pos hr' _
      have h := mul_le_mul_of_nonneg_left (nextR_bounds hr' hsmall).1 h₀.le
      linarith only [h]

theorem movement_bound (hC₀ : 1 ≤ C₀) (hL : 256 * C₀ ≤ logD d)
    (hc : 1 / (256 * C₀) ≤ c) (hR : 1 ≤ R) :
    1 / logD d ^ 2 ≤ slack d R c := by
  have hL' : 0 < logD d := by linarith only [hC₀, hL]
  have h : 1 / logD d ≤ c :=
    (one_div_le_one_div_of_le (by positivity) hL).trans hc
  have h₁ : 1 ≤ c * logD d := (div_le_iff₀ hL').mp h
  have h₂ : 1 ≤ fraction R * R := by
    rw [fraction_mul (lt_of_lt_of_le zero_lt_one hR)]
    exact Real.one_le_rpow hR (by norm_num)
  have h₃ := one_le_mul_of_one_le_of_one_le h₂ h₁
  have h₄ := mul_le_mul_of_nonneg_right h₃ hL'.le
  unfold slack
  apply (div_le_div_iff₀ (by positivity) hL').mpr
  linarith only [h₄]

end Thresholds

theorem reduce_one_scale {E : Model X Law M} {P : Finset X} {q : Law}
    {d C : ℕ} {C₀ R c a : ℝ}
    (st : E.State (scale C₀ d R c) P q a)
    (short : Shortening E (4 * C₀ ^ 3) C d)
    (hd : 1 ≤ d) (hC₀ : 1 ≤ C₀)
    (hL : 256 * C₀ ≤ logD d) (hc : 1 / (256 * C₀) ≤ c)
    (hR : (20 * ((C : ℝ) + 1)) ^ 8 ≤ R) (hupper : R ≤ C₀ * logD d) :
    R / 2 ≤ nextR R ∧ nextR R ≤ 3 * R / 5 ∧
    ∃ (T : Finset X) (p : Law) (b : ℝ),
      E.Result (scale C₀ d R c) (scale C₀ d (nextR R) (nextCoeff R c))
        P q a (shortSize C d R) (penalty C d R) (slack d R c) T p b ∧
      (a + c * R / logD d ≤ 1 / 128 →
        b + nextCoeff R c * nextR R / logD d ≤ 1 / 128) := by
  obtain ⟨hsize, hf, hloss⟩ := threshold_bounds hR
  have hr : 1 ≤ R := by linarith only [hsize, Nat.cast_nonneg (α := ℝ) C]
  have hr' := lt_of_lt_of_le zero_lt_one hr
  have hc' : 0 ≤ c := le_trans (by positivity) hc
  obtain ⟨lo, hi⟩ := nextR_bounds hr' hf
  obtain ⟨fits, twiceSize, hslots⟩ := position_bounds hd hC₀ hsize hf
  have within : (slots C₀ d (nextR R) : ℝ) ≤ 4 * C₀ ^ 3 * (d : ℝ) ^ 2 * R := by
    exact le_trans (Nat.cast_le.mpr (by omega : slots C₀ d (nextR R) ≤ slots C₀ d R)) hslots
  have localShort := short R hr (in_range hd hC₀ hupper) _ within
  obtain ⟨hu, hb, twiceError⟩ := error_bounds hd hr' hc' hf
  have twiceGain := entropy_bound hd hr' hf hloss
  obtain ⟨T, p, b, result⟩ := Model.two_attempts
    (child := scale C₀ d (nextR R) (nextCoeff R c)) st localShort
    fits twiceSize (movement_bound hC₀ hL hc hr) hu hb twiceError twiceGain
  exact ⟨lo, hi, T, p, b, result, fun h => result.budget.trans h⟩

theorem gain_if_first_fails {E : Model X Law M} {P T : Finset X} {q p : Law}
    {d C : ℕ} {C₀ R c a b : ℝ}
    (res : E.Result (scale C₀ d R c) (scale C₀ d (nextR R) (nextCoeff R c))
      P q a (shortSize C d R) (penalty C d R) (slack d R c) T p b)
    (hR : (20 * ((C : ℝ) + 1)) ^ 8 ≤ R)
    (fail : ¬ E.State (scale C₀ d (nextR R) (nextCoeff R c)) P q a) :
    b = a + (nextCoeff R c * nextR R / logD d + slack d R c) ∧
    (1 - 2 * fraction R) * d * nextR R < E.H p T - E.H q P := by
  rcases res.outcome with ⟨rfl, rfl, rfl⟩ | ⟨_, eq, gain⟩
  · exact False.elim (fail res.state)
  · refine ⟨eq, ?_⟩
    have cost := mul_le_mul_of_nonneg_left (threshold_bounds hR).2.2
      (Nat.cast_nonneg (α := ℝ) d)
    change (d : ℝ) * nextR R - penalty C d R < E.H p T - E.H q P at gain
    unfold penalty at gain
    linarith only [cost, gain]

end

end SampleCompression.Reduction
