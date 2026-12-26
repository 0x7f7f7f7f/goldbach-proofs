import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_Apex_Lead
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_Apex_Pivot
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Momentum_Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Mathlib.Analysis.Convex.Measure
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Apex_Twist -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical


namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Finset

variable {K I σ : Type} [Fintype I]

namespace Reg

/-- Totals. -/
def grade : ((I × σ) →₀ ℕ) →+ (σ → ℕ) where
  toFun a s := ∑ i, a (i,s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [sum_add_distrib]

lemma grade_unit {s : σ} (i j : I) :
    grade (Finsupp.single (i,s) 1) = grade (Finsupp.single (j,s) 1) := by
  ext t
  by_cases e : s = t <;> simp [grade, Finsupp.single_apply, e]

variable {D : σ → ℕ} [Fintype σ]

@[simp] lemma grade_expo (m : Reg I D) : grade m.expo = D := by
  ext s; simpa [grade] using (m s).total

lemma range_expo {a : (I × σ) →₀ ℕ} (h : grade a = D) :
    ∃ m : Reg I D, m.expo = a := by
  refine ⟨fun s => ⟨fun i => a (i,s), congrFun h s⟩, ?_⟩
  ext ⟨i, s⟩; rw [expo_apply]

variable [CommSemiring K]

/-- Register monomial. -/
def mon (m : Reg I D) : MvPolynomial (I × σ) K :=
  monomial m.expo 1

lemma coeff_mon (m n : Reg I D) :
    (m.mon (K := K)).coeff n.expo = if n = m then 1 else 0 := by
  by_cases h : n = m
  · simp [mon, coeff_monomial, h]
  simp [mon, coeff_monomial, expo_inj.eq_iff, h, Ne.symm h]

lemma mon_prod (m : Reg I D) :
    m.mon (K := K) = ∏ s, ∏ i, X (i,s) ^ (m s i) := by
  rw [mon, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, prod_comm]
  simp

lemma mon_pure (o : I) :
    (pure D o).mon (K := K) = ∏ s, X (o,s) ^ (D s) := by
  rw [mon_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_eq_single_of_mem o (mem_univ _) (fun i _ h => by
    rw [pure, Parts.whole_ne (Ne.symm h), pow_zero]), pure, Parts.whole_self]

end Reg

/-- Compare `induction_add_single_one` in
`OAI.NumberTheory.Transcendence/Shared/MvPolynomial/Hasse` (duplicate lemma; even
proof very similar, apparently independently written). -/

lemma exp_induction {P : (σ →₀ ℕ) → Prop} (a)
    (zero : P 0) (step : ∀ a i, P a → P (a + Finsupp.single i 1)) : P a := by
  induction a using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n a _ h ih =>
    clear h
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

/-- Two integral involutions, each preserving slots. `pos` records whether we
want the second ('expanding') one. -/
structure Tilt (I : Type) where
  o : I
  pos : Bool

namespace Tilt

variable (t : Tilt I) [Field K]


def rule (i : I) (s : σ) : (MvPolynomial (I × σ) K) :=
  if t.pos then
    if i = t.o then ∑ j, X (j,s) else -X (i,s)
  else
    if i = t.o then X (t.o,s) else X (t.o,s) + -X (i,s)

/-- Polynomial substitution. -/
def act : (MvPolynomial (I × σ) K) →ₐ[K] (MvPolynomial (I × σ) K) := MvPolynomial.aeval fun a => t.rule a.1 a.2

lemma var (i : I) (s : σ) : t.act (X (i,s) : (MvPolynomial (I × σ) K)) = t.rule i s := by
  rw [act, MvPolynomial.aeval_X]

/-- Variable maps to signed sum within its slot. -/
lemma closed (P : (MvPolynomial (I × σ) K) → Prop) (add : ∀ x y, P x → P y → P (x + y))
    (neg : ∀ x, P x → P (-x))
    (i : I) (s : σ) (ok : ∀ j, P (X (j,s))) : P (t.act (X (i,s))) := by
  rw [var, rule]
  have z : P 0 := by simpa using add _ _ (ok i) (neg _ (ok i))
  split_ifs
  · exact sum_induction _ _ add z fun j _ => ok j
  · exact neg _ (ok i)
  · exact ok _
  · exact add _ _ (ok _) (neg _ (ok i))

lemma act_act (p : (MvPolynomial (I × σ) K)) : t.act (t.act p) = p := by
  suffices t.act.comp t.act = AlgHom.id K (MvPolynomial (I × σ) K) from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ⟨i,s⟩
  rw [AlgHom.id_apply, AlgHom.comp_apply]
  by_cases h : t.pos ∧ i = t.o
  · rcases h with ⟨hp, rfl⟩
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, map_sum, ← add_sum_erase _ _ (mem_univ t.o)]
    rw [sum_congr rfl (g := fun j => -X (j,s)) (fun j hj => by
      rw [var, rule, ite_eq_left hp, ite_eq_right (mem_erase.mp hj).1])]
    rw [var, rule, ite_eq_left hp, ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ t.o),
      sum_neg_distrib]
    simp
  · by_cases hp : t.pos
    · simp [var, rule, hp, show i ≠ t.o from fun e => h ⟨hp, e⟩]
    by_cases e : i = t.o <;> simp [var, rule, hp, e]

open Reg

/-- Preserves multidegree; matrix elements integral in valuation. -/
lemma coeff_guard (a b : (I × σ) →₀ ℕ) :
    (grade a ≠ grade b → (t.act (monomial a 1 : (MvPolynomial (I × σ) K))).coeff b = 0) ∧
    ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((t.act (monomial a 1)).coeff b) ≤ 1 := by
  induction a using exp_induction generalizing b with
  | zero =>
    rw [show (monomial 0 1 : (MvPolynomial (I × σ) K)) = 1 by rfl, map_one, coeff_one]
    split
    · subst b; simp
    · simp
  | step a k ih =>
    rcases k with ⟨i,s⟩
    rw [show (monomial (a + Finsupp.single (i,s) 1) 1 : (MvPolynomial (I × σ) K)) =
      monomial a 1 * X (i,s) by rw [X, MvPolynomial.monomial_mul_monomial, one_mul], map_mul]
    let p : (MvPolynomial (I × σ) K) := t.act (monomial a 1)
    let G := grade (a + Finsupp.single (i,s) 1)
    refine t.closed (fun q =>
      (G ≠ grade b → (p * q).coeff b = 0) ∧
      ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v ((p * q).coeff b) ≤ 1)
      ?_ ?_ i s ?_
    · intro x y X Y
      simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact ⟨fun ne => by rw [X.1 ne, Y.1 ne, add_zero],
        fun v hv => (hv ..).trans (max_le (X.2 v hv) (Y.2 v hv))⟩
    · intro x X
      rw [mul_neg, coeff_neg]
      exact ⟨fun ne => by rw [X.1 ne, neg_zero],
        fun v hv => by rw [v.map_neg]; exact X.2 v hv⟩
    · intro j
      rw [coeff_mul_X']
      split
      next h =>
        refine ⟨fun ne => (ih _).1 ?_, (ih _).2⟩
        intro e
        apply ne
        rw [show G = grade a + grade (Finsupp.single (i,s) 1) by exact map_add ..,
          e, grade_unit i j, ← map_add, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))]

      · simp

variable [Fintype σ] {D : σ → ℕ}

-- Matrix introduced later; coefficients here.
def entry (m n : Reg I D) : K := (t.act n.mon).coeff m.expo

lemma act_mon (m : Reg I D) :
    t.act m.mon = ∑ n, (t.entry n m : K) • n.mon (K := K) := by
  ext a
  rw [coeff_sum]
  by_cases h : grade a = D
  · obtain ⟨n, rfl⟩ := range_expo h
    simp [coeff_mon, entry]
  rw [Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm h)]
  symm
  refine sum_eq_zero fun n _ => ?_
  rw [coeff_smul, Reg.mon, coeff_monomial, ite_eq_right, smul_zero]
  rintro rfl; exact h (grade_expo n)

lemma square (m n : Reg I D) :
    ∑ l, t.entry m l * t.entry l n = if m = n then (1 : K) else 0 := by
  rw [← coeff_mon, ← t.act_act (n.mon (K := K)), t.act_mon n, map_sum, coeff_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]; rfl

omit [Fintype σ] in
lemma off_axis (o : I) {n : Reg I D} (h : n ≠ Reg.pure D o) :
    ∃ s i, o ≠ i ∧ n s i ≠ 0 := by
  by_contra! hn
  apply h; funext s; apply Parts.ext; funext i
  by_cases hi : o = i
  · subst i
    rw [Reg.pure, Parts.whole_self]
    exact (sum_eq_single_of_mem o (mem_univ _) (fun j _ ne =>
      hn s j (Ne.symm ne))).symm.trans (n s).total
  rw [Reg.pure, Parts.whole_ne hi, hn s i hi]

/-- First tilt: row at pure monomial all ones. -/
lemma ones (h : t.pos = false) (m : Reg I D) :
    (t.entry (Reg.pure D t.o) m : K) = 1 := by
  let f : (MvPolynomial (I × σ) K) →ₐ[K] K := MvPolynomial.aeval fun j => if t.o = j.1 then 1 else 0
  have collapse (s i) : f (t.act (X (i,s))) = 1 := by
    by_cases hi : i = t.o <;> simp [var, rule, h, hi, f, eq_comm]
  have hit : f ((Reg.pure D t.o).mon) = 1 := by simp [mon_pure, f]
  have miss (n : Reg I D) (ne : n ≠ Reg.pure D t.o) : f n.mon = 0 := by
    obtain ⟨s, i, hi, hz⟩ := off_axis _ ne
    rw [mon_prod, map_prod]
    apply prod_eq_zero (mem_univ s)
    rw [map_prod]
    apply prod_eq_zero (mem_univ i)
    simp [f, hi, zero_pow hz]
  have lhs : f (t.act m.mon) = 1 := by simp [mon_prod, collapse]
  rw [t.act_mon, map_sum, sum_eq_single_of_mem (Reg.pure D t.o) (mem_univ _) (fun n _ ne => by
    rw [map_smul, miss n ne, smul_zero]), map_smul, hit, smul_eq_mul, mul_one] at lhs
  exact lhs

private lemma parts_sum {S : Type} [CommSemiring S] (x : I → S) (n : ℕ) :
    (∑ i, x i) ^ n = ∑ p : Parts I n, (Nat.multinomial univ p : S) * ∏ i, x i ^ p i := by
  rw [sum_pow_eq_sum_piAntidiag]
  symm
  exact sum_bij (fun p _ => p.val)
    (fun p _ => mem_piAntidiag.mpr ⟨p.total, by simp⟩)
    (fun _ _ _ _ => Parts.ext)
    (fun f hf => ⟨⟨f,(mem_piAntidiag.mp hf).1⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Second tilt: column at pure monomial has multinomial coefficients. -/
lemma expands (h : t.pos) (m : Reg I D) :
    (t.entry m (Reg.pure D t.o) : K) = m.mult := by
  have action (s : σ) : t.act (X (t.o,s) : (MvPolynomial (I × σ) K)) = ∑ i, X (i,s) := by simp [var, rule, h]
  have whole : t.act ((Reg.pure D t.o).mon) =
      ∑ n : Reg I D, (n.mult : K) • n.mon (K := K) := by
    rw [mon_pure, map_prod]
    simp_rw [map_pow, action, parts_sum]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun n _ => by
      rw [prod_mul_distrib, smul_eq_C_mul, mon_prod, map_natCast, Reg.mult, Nat.cast_prod]
  rw [entry, whole, coeff_sum]
  simp [coeff_mon]

end Tilt
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Rotate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {I σ : Type} [Fintype I] [Fintype σ] {D : σ → ℕ}

namespace Reg

/-- Gives separating additive ordering weight with pure monomial first.
Build lex order one coordinate at a time. -/
private lemma sep (D : σ → ℕ) (o : I) (u : Finset (I × σ)) :
    ∃ w : Weight (I × σ),
      (∀ m : Reg I D, w (pure D o).expo ≤ w m.expo) ∧
      ∀ m n : Reg I D, w m.expo = w n.expo →
        ∀ k ∈ u, m.expo k = n.expo k := by
  have : Nonempty I := ⟨o⟩
  induction u using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => le_rfl, by simp⟩
  | cons k u _ ih =>
    obtain ⟨w, low, inj⟩ := ih
    rcases k with ⟨i,s⟩
    let d : Weight (I × σ) :=
      { toFun := fun a => if o = i then -(a (i,s) : ℤ) else a (i,s)
        map_zero' := by simp
        map_add' := by intros; split <;> simp [add_comm] }
    have dl (m : Reg I D) : d (pure D o).expo ≤ d m.expo := by
      by_cases e : o = i
      · subst i
        have h : m s o ≤ D s := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ o)).trans_eq
          (m s).total
        simpa [d, pure, Parts.whole_self]
      · simp [d, e, pure, Parts.whole_ne e]
    let L := w (pure D o).expo
    let H := univ.sup' univ_nonempty fun m : Reg I D => w m.expo
    let B := H - L + 1
    have hi (m : Reg I D) : w m.expo ≤ H := le_sup' (fun n => w n.expo) (mem_univ m)
    have blo (m n : Reg I D) : w m.expo < B + w n.expo := by
      have h : L ≤ w n.expo := low n
      have := hi m; omega
    have b : 0 ≤ B := by have := blo (pure D o) (pure D o); omega
    let f : Weight (I × σ) :=
      { toFun := fun a => w a + B * d a
        map_zero' := by simp
        map_add' := by intros; rw [map_add, map_add]; ring }
    have strict (m n : Reg I D) (lt : d m.expo < d n.expo) : f m.expo < f n.expo := by
      have := mul_le_mul_of_nonneg_left (show d m.expo + 1 ≤ d n.expo by omega) b
      rw [mul_add, mul_one] at this
      change w m.expo + B * d m.expo < w n.expo + B * d n.expo
      have := blo m n; omega
    refine ⟨f, fun m => add_le_add (low m) (mul_le_mul_of_nonneg_left (dl m) b), ?_⟩
    intro m n h j hj
    have e : d m.expo = d n.expo :=
      le_antisymm (le_of_not_gt fun lt => (strict _ _ lt).ne h.symm)
        (le_of_not_gt fun lt => (strict _ _ lt).ne h)
    rcases mem_cons.mp hj with rfl | mem
    · simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e
      split at e <;> omega
    exact inj m n (by simpa [f, e] using h) _ mem

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

/-- Tilt with a separating weight gives pivot data. -/
private def rotor (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo) :
    Pivot.Spin (ι := Reg I D) v ℤ where
  A := Matrix.of t.entry
  B := Matrix.of t.entry
  inv := by ext m n; rw [Matrix.one_apply]; exact t.square m n
  low _ _ := (t.coeff_guard _ _).2 v hv
  blow _ _ := (t.coeff_guard _ _).2 v hv
  wt m := w m.expo
  inj := inj

/-- Lead position among register elements gives actual lead monomial
as combination only uses the given multidegree. -/
private lemma rotor_lead (t : Tilt I) (w : Weight (I × σ))
    (inj : Function.Injective fun m : Reg I D => w m.expo)
    (i : Reg I D) (x : Reg I D → K)
    (h : Pivot.Leads (rotor v hv t w inj) i x) :
    Lead w (∑ j, x j • t.act (j.mon (K := K))) i.expo := by
  let s := rotor v hv t w inj
  have coeff (k : Reg I D) :
      (∑ j, x j • t.act (j.mon (K := K))).coeff k.expo = s.A.mulVec x k := by
    rw [MvPolynomial.coeff_sum]
    exact sum_congr rfl fun j _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨(coeff i).trans h.1, ?_⟩
  intro a ne le
  by_cases ha : grade a = D
  · obtain ⟨k, rfl⟩ := range_expo ha
    exact (coeff k).trans (h.2 k (le.lt_of_ne (inj.ne (ne_of_apply_ne _ ne))))
  rw [MvPolynomial.coeff_sum]
  exact sum_eq_zero fun j _ => by
    rw [MvPolynomial.coeff_smul, Reg.mon, (t.coeff_guard _ _).1 (by simpa using Ne.symm ha),
      smul_zero]

include hv in
/-- A closed convex set of scores, stable under three operations in
combination (tilting, weighted-bounded combinations, and extracting
leading terms), supplies scores at least the average, up to a loss from multinomial
coefficients. -/
theorem rotate [Nonempty I] (u : Set (Reg I D → ℝ)) (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u)
    (rotate_step : ∀ p ∈ u, ∀ q (t : Tilt I) (x : Reg I D → Reg I D → K)
      (w : Weight (I × σ)),
      (∀ i j, v (x i j) ≤ Real.exp (p j - q i)) →
      (∀ i, Lead w (∑ j, x i j • t.act (j.mon (K := K))) i.expo) →
      q ∈ u)
    {p} (hp : p ∈ u) {e : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K)) :
    ∃ q ∈ u, ∀ i, (∑ j, p j) / Fintype.card (Reg I D) - e ≤ q i := by
  have stable t w inj : Pivot.Stable u (rotor v hv t w inj) := by
    intro p q C step h
    exact rotate_step _ h _ t C.col w step.bound
      (fun i => rotor_lead v hv t w inj _ _ (step.leads i))
  let o : I := Classical.ofNonempty
  obtain ⟨w, lo, h⟩ := sep D o univ
  have inj : Function.Injective fun m : Reg I D => w m.expo :=
    fun _ _ e => expo_inj (Finsupp.ext fun j => h _ _ e j (mem_univ _))
  exact Pivot.two hv cl mid hp _
    (stable ⟨o,false⟩ w inj)
    (stable ⟨o,true⟩ (-w) (fun _ _ e => inj (neg_inj.mp e))) (pure D o) lo
    (Tilt.ones ⟨o,false⟩ rfl) (fun j => neg_le_neg (lo j)) e
    (fun j => (loss j).trans_eq (congrArg v (Tilt.expands ⟨o,true⟩ rfl j).symm))

end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Loss -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Reg

open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData Filter

variable {K : Type} [Field K] [CharZero K]
  (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (k : ℝ) (hk : 0 ≤ k)

private def charge (n : ℕ) := - k * log (v (n : K))

private lemma charge_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    charge v k (m*n) = charge v k m + charge v k n := by
  unfold charge
  rw [Nat.cast_mul, map_mul,
    log_mul (v.pos (Nat.cast_ne_zero.mpr hm.ne')).ne' (v.pos (Nat.cast_ne_zero.mpr hn.ne')).ne',
    mul_add]

private lemma charge_prod {I : Type} (u : Finset I) (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    charge v k (∏ i ∈ u, f i) = ∑ i ∈ u, charge v k (f i) := by
  induction u using Finset.cons_induction with
  | empty => simp [charge]
  | cons i u _ ih =>
    rw [prod_cons, charge_mul _ _ (hf i) (prod_pos (fun _ _ => hf _)), ih, sum_cons]

private lemma small_mul {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∃ δ : ℝ, 0 < δ ∧ C * δ ≤ ε :=
  ⟨ε / (|C|+1), by positivity,
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))⟩

include hv hk

omit [CharZero K] in
private lemma slope {ε : ℝ} (hε : 0 < ε) :
    ∃ a B : ℝ, ∀ n : ℕ, 0 ≤ a*n - charge v k n.factorial ∧
      a*n - charge v k n.factorial ≤ ε*n + B := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ v p < 1
  · obtain ⟨p, hp, low⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    let C := charge v k p
    have c : 0 ≤ C := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk)
      (log_nonpos (v.nonneg _) low.le)
    obtain ⟨δ, pos, le⟩ := small_mul hε C
    refine ⟨C / (p-1), C * (2/δ), fun n => ?_⟩
    rw [show C / (p-1) * n - charge v k n.factorial = C * defect p n by
      unfold defect C charge
      rw [av_natCast hv low n.factorial_ne_zero, log_pow]
      ring]
    refine ⟨mul_nonneg c (defect_nonneg _), (mul_le_mul_of_nonneg_left (defect_le δ pos n) c).trans ?_⟩
    rw [mul_add, ← mul_assoc]
    gcongr

  · push Not at h
    refine ⟨0, 0, fun n => ?_⟩
    have u : v n.factorial = 1 := by
      rw [← Nat.prod_factorization_pow_eq_self n.factorial_ne_zero, Finsupp.prod,
        Nat.support_factorization, Nat.cast_prod, v.map_prod]
      exact prod_eq_one fun p hp => by
        rw [Nat.cast_pow, map_pow,
          le_antisymm (hv.apply_natCast_le_one (by simp) (map_one _)) (h p (Nat.mem_primeFactors.mp hp).1), one_pow]
    simp only [charge, u, log_one, mul_zero, sub_zero, zero_mul, add_zero]
    exact ⟨le_rfl, by positivity⟩

/-- Multinomial valuation: linear main terms cancel, sum defect estimates. -/
private lemma parts_loss {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℝ, ∀ {I : Type} [Fintype I] {n} (p : Parts I n),
      charge v k (Nat.multinomial univ p) ≤ δ*n + Fintype.card I * B := by
  obtain ⟨a, B, h⟩ := slope v hv k hk pos
  refine ⟨B, ?_⟩
  intro I _ n p
  have e := congrArg (charge v k) (Nat.multinomial_spec univ p)
  rw [charge_mul _ _ (prod_pos (fun _ _ => Nat.factorial_pos _)) (Nat.multinomial_pos ..),
    charge_prod _ _ _ _ (fun _ => Nat.factorial_pos _), p.total] at e
  have le := sum_le_sum fun i (_ : i ∈ univ) => (h (p i)).2
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, ← Nat.cast_sum, p.total] at le
  linarith [(h n).1]

/-- Uniformly as temperature increases, for the softened valuation
the loss is little-oh of the number of copies, when each average degree per
copy is O(temperature). -/
lemma eventually_loss {σ : Type} [Fintype σ] (M : σ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ w : AbsoluteValue K ℝ,
      (∀ x, log (w x) = k * log (v x) / t) →
      ∀ {I : Type} [Fintype I] {D : σ → ℕ},
      (∀ s, (D s : ℝ) ≤ M s * t * Fintype.card I) →
      ∀ m : Reg I D, exp (-(ε * Fintype.card I)) ≤ w m.mult := by
  obtain ⟨δ, pos, le⟩ := small_mul (half_pos hε) (∑ s, M s)
  obtain ⟨B, h⟩ := parts_loss v hv k hk pos
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop ((Fintype.card σ * B) / (ε/2))] with t tp ht
  intro w lw I _ D high m
  rw [← le_log_iff_exp_le (w.pos (Nat.cast_ne_zero.mpr m.mult_pos.ne')),
    lw, le_div_iff₀ tp, neg_mul, neg_le, ← neg_mul]
  change charge v k m.mult ≤ _
  rw [Reg.mult, charge_prod _ _ _ _ (fun _ => Nat.multinomial_pos ..)]
  apply (sum_le_sum fun s _ =>
    (h (m s)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (high s) pos.le) _)).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← sum_mul]
  have n := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg tp.le n),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp ht) n]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Survey -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Finset

variable {σ I : Type} [Fintype I]

namespace Parts

theorem add_count {d k : ℕ} (i : I) (h : k ≤ d) :
    Fintype.card (Parts I (d-k)) ≤ #{p : Parts I d | k ≤ p i} := by
  let f (p : Parts I (d-k)) : Parts I d :=
    ⟨fun j => p j + if i=j then k else 0, by simp [sum_add_distrib,p.total,h]⟩
  have hi : Function.Injective f := by
    intro p q e
    apply Parts.ext; funext j
    exact add_right_cancel (congrArg (fun a : Parts I d => a j) e)
  rw [←card_univ, ← card_image_of_injective _ hi]
  apply card_le_card
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  simp [f]

variable [Nonempty I]

theorem ratio_le {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : Fintype.card I * a ≤ d+1) :
    Burke.ratio a * Fintype.card (Parts I (d+1)) ≤ (Fintype.card (Parts I d) : ℝ) := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have e : (d+1)*Fintype.card (Parts I (d+1)) = (N+d)*Fintype.card (Parts I d) := by
    rw [card,card]
    change (d+1)*(N+(d+1)-1).choose _ = _
    have h := Nat.add_one_mul_choose_eq (N+d-1) d
    rw [show N+d-1+1 = N+d by omega] at h
    simpa [←add_assoc,mul_comm,N] using h.symm
  have r : ratio a ≤ (d+1)/(N+d:ℝ) := by 
    rw [ratio,max_eq_left ha, div_le_div_iff₀ (by positivity) (by positivity)]
    unfold N
    linarith only [hd,ha]
  refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact_mod_cast e.le

theorem pow_card {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {d : ℕ}
    (hd : Fintype.card I * a + k ≤ d) :
    ratio a ^ k * Fintype.card (Parts I d) ≤ (Fintype.card (Parts I (d-k)) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt : k < d := by
      suffices (k:ℝ)+1 ≤ d by exact_mod_cast this
      push_cast at hd
      linarith only [hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) ha]
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by push_cast at hd; linarith only [hd])) (ratio_nonneg a)).trans ?_
    rw [show d-k = d-(k+1)+1 by omega]
    exact ratio_le ha (by rw [Nat.cast_sub lt]; push_cast at *; linarith only [hd])

/-- Weak composition coordinate covers geometric upper tail (finite subsum)
if total exceeds length times mean by at least the cutoff. -/
theorem geom_le (i : I) {a : ℝ} {k d : ℕ} (s : Finset ℕ) (ha : 0 ≤ a)
    (hd : Fintype.card I * a + k ≤ d) :
    (∑ n ∈ s with k ≤ n, (geom a).w n) ≤
      ∑ p : Parts I d with k ≤ p i, (Fintype.card (Parts I d) : ℝ)⁻¹ := by
  have h : (∑ n ∈ s with k ≤ n, (geom a).w n) ≤ ratio a ^ k := by
    simpa [sum_filter] using sum_le_hasSum s
      (fun n _ => mul_nonneg ((geom a).nn n)
        (by split <;> norm_num : 0 ≤ if k ≤ n then (1:ℝ) else 0))
      (geom_tail a k)
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  apply h.trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (pow_card ha k hd).trans (Nat.cast_le.mpr (add_count i (by exact_mod_cast (show (k:ℝ) ≤ d by linarith only [hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) ha]))))

end Parts

variable [Fintype σ]

open Filter
open scoped Topology

/-- Uniform-register average covers given strict lower bound on
geometric expectation, once all
register totals exceed the requested means times length by enough. -/
theorem survey {A : σ → ℝ} (nn : ∀ s, 0 ≤ A s) (f : (σ → ℕ) → ℝ)
    (mono : Monotone f) (fn : ∀ z, 0 ≤ f z)
    {a b : ℝ} (h : (iid A).Mean f a) (lt : b < a) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : σ → ℕ),
      (∀ s, Fintype.card J * A s + N ≤ D s) →
      b ≤ (∑ m : Reg J D, f (m.copy i)) / Fintype.card (Reg J D) := by
  have hh : Tendsto (fun t : Finset _ => ∑ z ∈ t, (iid A).w z * f z)
      atTop (𝓝 a) := h
  obtain ⟨t, ht⟩ := (hh.eventually (eventually_gt_nhds lt)).exists
  let N := t.sup fun z => univ.sup z
  refine ⟨N, fun J _ i D hd => ?_⟩
  have : Nonempty J := ⟨i⟩
  have hdraw := Draw.dominate
    (Y := fun s => Parts J (D s))
    (fun _ p => p i) (fun s => (geom (A s)).w) (fun s => (geom (A s)).nn)
    (fun s _ => (Fintype.card (Parts J (D s)):ℝ)⁻¹) (fun _ _ => by positivity)
    f mono fn (fun _ => range (N+1))
    (fun s k hk => Parts.geom_le i _ (nn s) <| by linarith only [hd s, show (k:ℝ) ≤ N by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)])
    (t := t) (fun z hz s => mem_range.mpr <| Nat.lt_succ_of_le <|
      (le_sup (f := z) (mem_univ s)).trans (le_sup (f := fun z => univ.sup z) hz))
  refine (ht.le.trans hdraw).trans ?_
  rw [←mul_sum,div_eq_inv_mul]
  simp [Reg,Fintype.card_pi]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Income -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Die

def Fleet.patch (F : Fleet) (k : F.I) :
    Patch F.Slot (F.c k).l (F.c k).m (F.c k).n where
  x := F.x k
  y i r := F.y k r i
  ix := by simp [Fleet.x,Chunk.x]
  iy := by simp +contextual [Fleet.y,Chunk.y]
  ne := by simp [Fleet.x,Chunk.x,Fleet.y,Chunk.y]

variable {I : Type} [Fintype I] {l m n : ℕ}

/-- Integrability (bounded by total X capacity). -/
theorem Burke.Patch.win_mean (P : Patch I l m n)
    {A : I → ℝ} (nn : ∀ i, 0 ≤ A i) :
    (iid A).Mean (fun z => (P.win z : ℝ)) ((iid A).avg (fun z => (P.win z : ℝ))) := by
  refine (Mean.sum (fun i => iid_first nn (P.x i))).of_le (fun z => Nat.cast_nonneg _) ?_
  intro z
  have h := (Burke.win (fun i j => z (P.x i j)) (fun i k => z (P.y i k))).le
  unfold win
  exact_mod_cast h

/-- Expected marks at least scaled payoff in Wet chunk:
matrix `storm` or scalar `single`. -/
theorem Burke.Patch.win_est (P : Patch I l m n)
    (R : (Chunk.mk l m n).Slot → ℝ) {q : ℝ} (wet : Chunk.Wet R q)
    (t : ℝ) (tp : 0 < t)
    {A : I → ℝ} (high : ∀ i, 1 / q ≤ A i)
    (ax : ∀ i j, A (P.x i j) = t * R ((Chunk.mk l m n).x i j))
    (ay : ∀ i k, A (P.y i k) = t * R ((Chunk.mk l m n).y k i)) :
    t * Chunk.payoff R q ≤ (iid A).avg (fun z => (P.win z : ℝ)) := by
  have qp := wet.q_pos
  have ql := wet.q_le
  have nn i := le_trans (by positivity : 0 ≤ 1/q) (high i)
  have cost : t * Chunk.payoff R q = (1-20*q) * ∑ i, ∑ j, A (P.x i j) := by
    unfold Chunk.payoff
    simp_rw [ax, ←Finset.mul_sum]
    exact mul_left_comm ..
  rw [cost]
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero,mul_zero]
    exact (mean_const _ 0).le (P.win_mean nn) fun z => Nat.cast_nonneg _
  rcases wet.service pos with ⟨hl,hm,reach⟩|⟨a,b,ha,hb,hx,hy,ll,rr⟩
  · change l = 1 at hl
    change m = 1 at hm
    subst l m
    rw [Fin.sum_univ_one]
    refine le_trans ?_ (single nn
      (x := P.x 0) (y := P.y 0 0)
      (fun _ _ e => (P.ix e).2) (fun j => P.ne _ j _ _)
      (f := fun z => (P.win z : ℝ))
      (fun z h => by
        unfold win
        exact_mod_cast bonus_unit (fun i j => z (P.x i j)) (fun i k => z (P.y i k)) h)
      (fun z => Nat.cast_nonneg _) (P.win_mean nn))

    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => nn _)
    have reach' : (∑ j, A (P.x 0 j)) ≤ 4*q*A (P.y 0 0) := by
      simp_rw [ax,ay, ←Finset.mul_sum]
      rw [mul_left_comm (4*q)]
      exact mul_le_mul_of_nonneg_left (reach _ _) tp.le
    have hq := (div_le_iff₀ qp).mp (high (P.y 0 0))
    have hy := nn (P.y 0 0)
    rw [sub_le_sub_iff_left, div_le_iff₀ (by positivity)]
    linarith only [hq,reach',qp]
  · dsimp only at hx hy ll rr
    simp_rw [hx] at ax
    simp_rw [hy] at ay
    have lp : 0 < l := by
      by_contra! h
      have he : l = 0 := by omega
      rw [he,Nat.cast_zero,mul_zero] at ll
      exact (show (0:ℝ) < n by exact_mod_cast pos).not_ge ll
    let s : Sky l m n := {
      a := t*a
      b := t*b
      q := q
      wet := {
        q_pos := qp
        q_le := by linarith only [ql]
        n_pos := pos
        plenty := ll
        high := by rw [←ax ⟨0,lp⟩ ⟨0,pos⟩]; apply high
        b_pos := by positivity
        reach := by
          rw [←mul_add,mul_left_comm (l:ℝ),mul_left_comm (m:ℝ)]
          exact mul_le_mul_of_nonneg_left rr tp.le
      }
    }
    refine le_trans ?_ (P.storm nn s ax ay (P.win_mean nn))
    simp [s,ax,mul_assoc]

namespace Fleet

variable (F : Fleet)

/-- Total packed bonus. -/
def income (h : F.I → ℝ) (z : State F.Slot) : ℝ :=
  ∑ k, h k * (F.patch k).win z

variable {F}

local instance (priority := high) (a b : F.Slot) : Decidable (a=b) := Classical.propDecidable _

/-- Uniform register average of single-copy bonus covers any
strict lower bound on scaled payoff, if totals have enough margin. -/
theorem Wet.survey {R : F.Slot → ℝ} {q : ℝ} (w : F.Wet R q)
    {t : ℝ} (tp : 0 < t) (high : ∀ s, 1/q ≤ t*R s)
    {h : F.I → ℝ} (hn : ∀ k, 0 ≤ h k)
    {b : ℝ} (hb : b < t * F.payoff R q h) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : F.Slot → ℕ),
      (∀ s, Fintype.card J * (t*R s) + N ≤ D s) →
      b ≤ (∑ m : Reg J D, F.income h (m.copy i)) / Fintype.card (Reg J D) := by
  let A s := t * R s
  have nn : ∀ s, 0 ≤ A s := by
    rintro ⟨k,s⟩; exact mul_nonneg tp.le ((w k).rate s).le
  have mean := Mean.sum fun k => ((F.patch k).win_mean nn).scale (h k)
  unfold income
  refine Apex.survey nn _ ?_ ?_ mean (hb.trans_le ?_)
  · exact fun _ _ le => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((F.patch k).win_mono le)) (hn k)
  · exact fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (hn _) (Nat.cast_nonneg _)
  · rw [payoff,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((F.patch k).win_est (A := A) (fun s => R ⟨k,s⟩) (w k) _ tp high
        (fun _ _ => rfl) (fun _ _ => rfl)) (hn k)

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Witness -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke OAI.NumberTheory.EllipticRank.Apex.Flag MvPolynomial

namespace Fleet
variable (F : Fleet)
variable {K : Type} [CommRing K]

/-- Column with given lead monomial, scoring packed bonuses.
Multiply determinants for optimal packing and fill out with variables. -/
theorem witness (f : Fuel (MvPolynomial F.Slot K)) (s : ℝ) (e : F.I → ℝ)
    (var : ∀ i, f.ok s (X i))
    (out : ∀ j, f.ok (2*s+e j.1) (F.quad K j))
    (a : F.Slot →₀ ℕ) :
    ∃ p, Lead F.weight p a ∧
      f.ok (linear (fun _ => s) a + F.income e a) p := by
  have pack k : Packs (fun i j => a (F.x k i j))
      (fun i j => a (F.y k j i)) ((F.patch k).win a) :=
    Burke.win ..
  choose U fin r hx hy goal using pack
  let b := ∑ k, ∑ u, path k (r k u)
  have budget : b ≤ a := by
    rintro ⟨k,t⟩
    simp only [b,Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
      (fun _ _ ne => Finset.sum_eq_zero fun u _ => path_out _ (r _ u) k ne t)]
    rcases t with ⟨i,j⟩|⟨j,i⟩
    · change ∑ u, path k (r k u) (F.x k i j) ≤ _
      simp_rw [path_at_x]
      exact hx k i j
    · change ∑ u, path k (r k u) (F.y k j i) ≤ _
      simp_rw [path_at_y]
      exact hy k i j
  obtain ⟨c,eq⟩ := exists_add_of_le budget
  rw [add_comm] at eq
  refine ⟨monomial c 1 * ∏ k, ∏ u, (mat k (r k u) K).det, ?_, ?_⟩
  · rw [eq]
    exact (Lead.mon _ _).mul (Lead.prod _ fun k _ => Lead.prod _ fun u _ => lead k (r k u) _)
  · nth_rw 1 [eq]
    rw [map_add,add_assoc]
    apply f.mul (f.mon (s := fun _ => s) var _)
    rw [income,show b = ∑ k, ∑ u, path k (r k u) from rfl,
      map_sum,←Finset.sum_add_distrib]
    refine f.prod _ fun k _ => ?_
    rw [map_sum,goal,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact f.prod _ fun u _ => coupon k (r k u) f s e var out

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Radial -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set

/-- Density at radius `a` of the Gaussian rescaled by `rootTau/r`
(`r` positive). -/
def radial (n : ℕ) (a r : ℝ) :=
  ENNReal.ofReal ((r / rootTau)^n * fog n (r / rootTau * a))

theorem radial_unit (n : ℕ) :
    ∫⁻ r in Ioi 0, radial n 1 r = ENNReal.ofReal (normalizer n) := by
  simp only [radial, mul_one, fog, normalizer]
  refine (ENNReal.ofReal_toReal ?_).symm
  have := rootTau_pos
  have I : Integrable
      (fun r : ℝ => (r / rootTau)^n *
        (rootTau⁻¹^n * Real.exp (-((r/rootTau)^2/2)))) volume := by
    apply ((integrable_rpow_mul_exp_neg_mul_sq
      (b := (rootTau^2 * 2)⁻¹) (by positivity) (s := n)
      (by linarith [(Nat.cast_nonneg (α := ℝ) n)])).const_mul
      (rootTau⁻¹^n * rootTau⁻¹^n)).congr
    refine .of_forall fun r => ?_
    dsimp only
    rw [Real.rpow_natCast, show -((rootTau^2 * 2)⁻¹) * r^2 = -((r/rootTau)^2/2) by ring]
    ring
  exact I.restrict.lintegral_lt_top.ne

theorem radial_eq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioi 0, radial n a r = ENNReal.ofReal (normalizer n / a^(n+1)) := by
  have e : (fun r : ℝ => a • r) ⁻¹' (Ioi 0) = Ioi 0 := by
    ext; simp [mul_pos_iff_of_pos_left ha]
  have f (r : ℝ) : radial n a r = ENNReal.ofReal ((a ^ n)⁻¹) * radial n 1 (a • r) := by
    rw [radial, radial, mul_one, ← ENNReal.ofReal_mul (by positivity),
      show a • r/rootTau = r/rootTau * a by simp; ring]
    congr 1
    field_simp

    ring
  have meas : Measurable (radial n 1) := by unfold radial fog; fun_prop
  rw [lintegral_congr f, lintegral_const_mul _ (by fun_prop),
    ← e, ← setLIntegral_map measurableSet_Ioi meas (by fun_prop), Measure.map_addHaar_smul _ ha.ne',
    Measure.restrict_smul, lintegral_smul_measure, radial_unit, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Lower bound from radial interval [1,2]. -/
theorem normalizer_lower (n : ℕ) : (1/10:ℝ)^(n+1) ≤ normalizer n := by
  rw [← ENNReal.ofReal_le_ofReal_iff (normalizer_nonneg n), ← radial_unit]
  have hr : rootTau ∈ Icc (2:ℝ) 3 :=
    ⟨Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]),
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_le_four]⟩)⟩
  have h := rootTau_pos
  calc
    _ = ∫⁻ _ in Ioc (1:ℝ) 2, ENNReal.ofReal ((1/10:ℝ)^(n+1)) := by
      rw [setLIntegral_const, Real.volume_Ioc]
      norm_num
    _ ≤ ∫⁻ r in Ioc 1 2, radial n 1 r := by
      refine setLIntegral_mono' measurableSet_Ioc fun r h' => ?_
      simp only [radial, fog, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have hp : 1/10 ≤ r/rootTau*rootTau⁻¹ := by
        field_simp; nlinarith [h'.1,hr.2]
      have hsq : (r/rootTau)^2 ≤ 1 := by
        field_simp; nlinarith [h'.1, h'.2, hr.1]
      gcongr
      apply le_trans _ (Real.add_one_le_exp _)
      linarith
    _ ≤ _ := lintegral_mono_set fun _ h' => show (0 : ℝ) < _ from zero_lt_one.trans h'.1

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Momentum -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

theorem lambda_blend {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ p, ∫⁻ r in Ioi (0:ℝ), f ((rootTau/r) • mom ι p) ∂volume
          ∂stdGaussian (Space ι) := by
  rw [Λ, ← lintegral_indicator (measurableSet_singleton _).compl,
    show ({0}ᶜ : Set (Space ι)).indicator (fun p => f (mom ι p)) = _ from
      Set.indicator_eq_self.2 (by simpa [Function.support_subset_iff] using h),
    lintegral_map (by fun_prop) (by unfold scaleInv; fun_prop),
    lintegral_prod _ (by unfold scaleInv; fun_prop)]
  simp_rw [map_smul]; rfl

/-- At one Gaussian scale: Lebesgue change of variables. -/
theorem at_scale {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ p, f ((rootTau/r) • mom ι p) ∂stdGaussian (Space ι)
      = ∫⁻ p, radial (dim ι) (radius p) r * f p := by
  have h : 0 < rootTau := rootTau_pos
  let g (p : Mom ι) := ENNReal.ofReal (fog (dim ι) ((r/rootTau)*radius p)) * f p
  have mg : Measurable g := by unfold g; exact ((continuous_fog _).measurable.comp (measurable_const.mul continuous_radius.measurable)).ennreal_ofReal.mul hf
  rw [← lintegral_map (f := fun p => f ((rootTau/r) • p)) (by fun_prop) (by fun_prop),
    gaussian_mom, lintegral_withDensity_eq_lintegral_mul _
      (f := fun p : Mom ι => ENNReal.ofReal (fog (dim ι) (radius p)))
      ((continuous_fog _).measurable.comp continuous_radius.measurable).ennreal_ofReal (by fun_prop)]
  trans ∫⁻ p, g ((rootTau/r) • p)
  · refine lintegral_congr fun p => ?_
    dsimp only [g, Pi.mul_apply]
    rw [radius_smul, abs_of_pos (by positivity), ← mul_assoc, div_mul_div_cancel₀ h.ne',
      div_self hr.ne', one_mul]
  rw [← lintegral_map mg (by fun_prop), Measure.map_addHaar_smul _ (by positivity),
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ mg]
  have e : Module.finrank ℝ (Mom ι) = dim ι := by simp [Mom, dim]
  rw [e, abs_of_pos (by positivity), ← inv_pow, inv_div]
  simp only [g, radial, ENNReal.ofReal_mul (show 0 ≤ (r / rootTau) ^ dim ι by positivity),
    mul_assoc]

set_option maxHeartbeats 400000 in
/-- Momentum density. -/
theorem lambda_density {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : f 0 = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ p, ENNReal.ofReal (dens ι (radius p)) * f p := by
  rw [lambda_blend hf h, lintegral_lintegral_swap (by fun_prop)]
  trans ∫⁻ r in Ioi (0:ℝ), ∫⁻ p, radial (dim ι) (radius p) r * f p
  · exact setLIntegral_congr_fun measurableSet_Ioi (fun r hr => at_scale hf hr)
  rw [lintegral_lintegral_swap (by unfold radial fog; have mr := (continuous_radius (ι := ι)).measurable; fun_prop)]
  refine lintegral_congr fun p => ?_
  rw [lintegral_mul_const _ (by unfold radial fog; have mr := (continuous_radius (ι := ι)).measurable; fun_prop)]
  by_cases hp : p = 0
  · simp [hp, h]
  rw [radial_eq _ (by simpa [radius, norm_pos_iff] using hp)]
  rfl

theorem lambda_set {s : Set (Mom ι)} (hs : MeasurableSet s) (h : 0 ∉ s) :
    Λ (Space ι) (mom ι ⁻¹' s) = ∫⁻ p in s, ENNReal.ofReal (dens ι (radius p)) := by
  have pre := hs.preimage (mom ι).continuous.measurable
  rw [← lintegral_indicator_one pre, ← lintegral_indicator hs]
  change ∫⁻ p, s.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι) = _
  rw [lambda_density (by fun_prop) (by simp [h])]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ s <;> simp [hp]

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Polar -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem measurable_slope : Measurable (slope (ι := ι)) := by
  unfold slope; fun_prop

private abbrev split :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm

private theorem split_pos {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0) :
    ∫⁻ p, f p = ∫⁻ r in Ioi 0, ∫⁻ x, f (split (x,r)) := by
  have e : Measure.map split (volume.prod volume) = (volume : Measure (Mom ι)) :=
    Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => ℝ) (fun _ => volume)
  rw [← e, lintegral_map hf (by fun_prop),
    lintegral_prod_symm _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr)]
    exact (lintegral_congr (fun _ => h _ (not_lt.mp hr))).trans lintegral_zero

private theorem key {r : ℝ} (hr : 0 < r) (x : Slope ι) :
    dens ι (radius (dir x)) * (r^2)⁻¹ =
      dens ι (radius (r • dir x)) * r ^ Fintype.card ι := by
  simp [dens, dim, radius_smul, abs_of_pos hr, mul_pow, pow_succ]
  have : 0 < radius (dir x) := zero_lt_one.trans_le (one_le_radius_dir _)
  field_simp

set_option maxHeartbeats 400000 in
/-- Positive vertical half: momentum is `dr/r²` times angular. -/
theorem lambda_polar {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal ((r^2)⁻¹) * f (r • dir x) ∂angular ι := by
  rw [lambda_density hf (h 0 le_rfl), split_pos
    (f := fun p : Mom ι => ENNReal.ofReal (dens ι (radius p)) * f p)
    (((measurable_dens ι).comp continuous_radius.measurable).ennreal_ofReal.mul hf) (by
    intro p hp
    rw [h p hp, mul_zero])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  let g (x : Slope ι) := ENNReal.ofReal (dens ι (radius (split (x,r)))) * f (split (x,r))
  have mg : Measurable g := by
    have ms : Measurable (fun x : Slope ι => split (x,r)) := by fun_prop
    exact ((measurable_dens ι).comp (continuous_radius.measurable.comp ms)).ennreal_ofReal.mul (hf.comp ms)
  trans ∫⁻ x, ENNReal.ofReal (r ^ Fintype.card ι) * g (r • x)
  · rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map mg
        (show Measurable (fun x : Slope ι => r • x) by fun_prop),
      Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, smul_eq_mul,
      show Module.finrank ℝ (Slope ι) = Fintype.card ι by simp [Slope],
      abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

  · rw [angular, lintegral_withDensity_eq_lintegral_mul _
      (f := fun x => ENNReal.ofReal (dens ι (radius (dir x))))
      (g := fun x => ENNReal.ofReal ((r^2)⁻¹) * f (r • dir x))
      ((measurable_dens ι).comp (continuous_radius.comp continuous_dir).measurable).ennreal_ofReal
      (measurable_const.mul (hf.comp ((continuous_const (y := r)).smul continuous_dir).measurable))]
    refine lintegral_congr fun x => ?_
    have pack : split (r • x, r) = r • dir x := by
      ext (_|i)
      · change r = r • (1:ℝ)
        simp
      · rfl
    simp only [g, pack, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (dens ι (radius (dir x)))),
        ← ENNReal.ofReal_mul (dens_nonneg _ (radius_nonneg _)), key hr,
        mul_comm _ (r ^ Fintype.card ι), ENNReal.ofReal_mul (by positivity)]

/-- Separable vertical and angular. -/
theorem lambda_mul {f : ℝ → ℝ≥0∞} {g : Slope ι → ℝ≥0∞}
    (hf : Measurable f) (h : ∀ r ≤ 0, f r = 0) (hg : Measurable g) :
    (∫⁻ p, f (mom ι p none) * g (slope (mom ι p)) ∂Λ (Space ι)) =
      (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r) * ∫⁻ x, g x ∂angular ι := by
  rw [lambda_polar (f := fun p => f (p none) * g (slope p)) ((hf.comp (measurable_pi_apply none)).mul (hg.comp measurable_slope))
      (fun p hp => by rw [h _ hp, zero_mul]),
    ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
    simp_rw [slope_smul _ hr.ne', slope_dir]
    simp only [Pi.smul_apply, dir_none, smul_eq_mul, mul_one, ← mul_assoc]
    rw [lintegral_const_mul _ hg]
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr), h r (not_lt.mp hr), mul_zero, zero_mul]

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Tilt -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

private theorem vertical :
    ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal ((r^2)⁻¹) = 1 := by
  have e : (fun r : ℝ => (r^2)⁻¹) = fun r => r ^ (-2 : ℝ) := by
    ext x
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
    rw [zpow_neg, zpow_ofNat]
  rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ => by positivity),
    e, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  · norm_num
  · rw [e]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one

/-- Angular is the slope distribution of momentum restricted to the
vertical tail starting at one. -/
theorem tail_one {g : Slope ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, (if 1 < mom ι p none then g (slope (mom ι p)) else 0) ∂Λ (Space ι) =
      ∫⁻ x, g x ∂angular ι := by
  have t := lambda_mul (f := (Ioi 1).indicator fun _ => 1) (measurable_const.indicator measurableSet_Ioi)
    (fun r hr => indicator_of_notMem (show r ∉ Ioi 1 from not_lt.mpr (hr.trans zero_le_one)) _)
    hg
  have e : (∫⁻ r : ℝ, if 1 < r then ENNReal.ofReal (r ^ 2)⁻¹ else 0) = 1 := by
    simpa [← lintegral_indicator measurableSet_Ioi, indicator] using vertical
  simp [indicator, e] at t
  refine (lintegral_congr fun p => ?_).trans t
  by_cases hp : 1 < p.fst <;> simp [hp]

instance : IsProbabilityMeasure (angular ι) where
  measure_univ := by
    let v := dual ι (coord none)
    have u : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [v, OAI.NumberTheory.RankCircuits.Scene.up]
    have h : ∀ p, inner ℝ v p = mom ι p none :=
      fun p => dual_inner _ p
    have e := Λ_halfspace v zero_lt_one
    simp_rw [h, u, div_one, ENNReal.ofReal_one] at e
    rw [← lintegral_indicator_one (measurableSet_lt measurable_const (by fun_prop))] at e
    have t := tail_one (ι := ι) (g := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at t
    rw [← t]
    refine (lintegral_congr fun p => ?_).trans e
    by_cases hp : 1 < p.fst <;> simp [indicator, hp]

/-- Equivalently: take standard Gaussian, tilt by positive part of
vertical coordinate, normalize, push to slope. -/
theorem tilt {g : Slope ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂angular ι =
      ∫⁻ p, ENNReal.ofReal (rootTau * p.fst) * g (slope (mom ι p))
        ∂stdGaussian (Space ι) := by
  rw [← tail_one hg, lambda_blend
    (f := fun p => if 1 < p none then g (slope p) else 0)
    (.ite (measurableSet_lt measurable_const (by fun_prop)) (hg.comp measurable_slope) measurable_const)
    (by simp)]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  trans ∫⁻ r : ℝ, (Ioo 0 (rootTau * p.fst)).indicator (fun _ => g (slope (mom ι p))) r
  · refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · have hs : 0 < rootTau / r := div_pos rootTau_pos hr
      simp [indicator, hr, slope_smul _ hs.ne', div_mul_eq_mul_div, lt_div_iff₀ hr]
    · simp [indicator, hr]
  · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const,
      Real.volume_Ioo, sub_zero, mul_comm]

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Width -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
open MeasureTheory Filter ProbabilityTheory
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι]

def Sector.normals (K : Sector ι) := K.faces.image (dual ι)

@[simp] theorem Sector.zero_notMem_normals (K : Sector ι) : 0 ∉ K.normals := by
  simp [Sector.normals]

/-- Sites corresponding to fixed functionals and steep cone walls. -/
def camp (K : Sector ι) (t : ℝ) (U : Finset (Face ι)) : Finset (Space ι) :=
  K.normals.image (t • ·) ∪ U.image (dual ι)

theorem tilt_homogeneous (K : Sector ι) (H : Mom ι → ℝ) (hH : Continuous H)
    (hn : ∀ p, 0 ≤ H p) (hsm : ∀ p, ∀ r : ℝ, 0 ≤ r → H (r • p) = r * H p) :
    (∫ x in (K : Set (Slope ι)), H (dir x) ∂angular ι) =
      rootTau * ∫ p, K.cone.indicator H (mom ι p) ∂stdGaussian (Space ι) := by
  rw [← integral_indicator (show MeasurableSet (K : Set (Slope ι)) from K.compact.measurableSet),
    ← integral_const_mul, integral_eq_lintegral_of_nonneg_ae,
    integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    rw [tilt]
    · refine lintegral_congr fun p => ?_
      by_cases hp : 0 < mom ι p none
      · by_cases h : mom ι p ∈ K.cone
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem
            (show slope _ ∈ (K : Set (Slope ι)) from (Sector.cone_iff hp).mp h)]
          rw [← ENNReal.ofReal_mul (mul_nonneg rootTau_pos.le (show 0 ≤ p.fst from hp.le)),
            mul_assoc, ← hsm _ _ (show 0 ≤ p.fst from hp.le), ← mom_none, smul_dir_slope hp.ne']
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
            (show slope _ ∉ (K : Set (Slope ι)) from (Sector.cone_iff hp).not.mp h)]
          simp
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos rootTau_pos.le
          (show p.fst ≤ 0 from not_lt.mp hp))]
        by_cases h : mom ι p ∈ K.cone
        · have H0 : H 0 = 0 := by simpa using hsm 0 0 le_rfl
          rw [Set.indicator_of_mem h, Sector.eq_zero h ((not_lt.mp hp).antisymm (Sector.nonneg h))]
          simp [H0]
        · rw [Set.indicator_of_notMem h]
          simp
    · exact ((hH.comp continuous_dir).measurable.indicator K.compact.measurableSet).ennreal_ofReal
  · exact .of_forall fun p => mul_nonneg rootTau_pos.le (Set.indicator_nonneg (fun p _ => hn p) _)
  · exact (measurable_const.mul
      ((hH.measurable.indicator K.cone_closed.measurableSet).comp
        (mom ι).continuous.measurable)).aestronglyMeasurable
  · exact .of_forall (Set.indicator_nonneg (fun p _ => hn _))
  · exact (((hH.comp continuous_dir).measurable).indicator K.compact.measurableSet).aestronglyMeasurable

variable {U V : Finset (Face ι)}

/-- Pointwise maximum of a nonempty collection of functionals. -/
def faceTop (U : Finset (Face ι)) (p : Mom ι) : ℝ := ⨆ f : U, f.val p

theorem faceTop_le (hU : U.Nonempty) (p) (z : ℝ) :
    faceTop U p ≤ z ↔ ∀ f ∈ U, f p ≤ z := by
  have : Nonempty (↥U) := hU.to_subtype
  simp [faceTop, ciSup_le_iff (Finite.bddAbove_range _)]

theorem faceTop_mono (hU : U.Nonempty) (h : U ⊆ V) (p) : faceTop U p ≤ faceTop V p :=
  (faceTop_le hU ..).mpr fun _ hf => (faceTop_le (hU.mono h) ..).mp le_rfl _ (h hf)

theorem faceTop_smul (hU : U.Nonempty) (p) {r : ℝ} (hr : 0 ≤ r) :
    faceTop U (r • p) = r * faceTop U p := by
  have : Nonempty (↥U) := hU.to_subtype
  simp [faceTop, Real.mul_iSup_of_nonneg hr]

theorem faceTop_image (hU : U.Nonempty) (p : Space ι) :
    faceTop U (mom ι p) = support (U.image (dual ι)) p := by
  exact eq_of_forall_ge_iff fun z => by
    simp only [Finset.forall_mem_image, dual_inner, faceTop_le hU, support_le (hU.image (dual ι))]

theorem faceTop_sup (hU : U.Nonempty) (p) : faceTop U p = U.sup' hU (· p) :=
  eq_of_forall_ge_iff fun z => by simp [faceTop_le hU]

theorem continuous_faceTop (hU : U.Nonempty) : Continuous (faceTop U) := by
  simp_rw [show faceTop U = _ from funext (faceTop_sup hU)]
  exact .finset_sup'_apply _ fun _ _ => ContinuousLinearMap.continuous _

variable (K : Sector ι)

theorem camp_nonempty (t U) : (camp K t U).Nonempty :=
  ((K.faces_nonempty.image _).image _).mono Finset.subset_union_left

private theorem max_support {t : ℝ} (ht : 0 ≤ t) (hU : U.Nonempty) (p) :
    support (camp K t U) p = max (t * faceTop K.faces (mom ι p)) (faceTop U (mom ι p)) := by
  rw [← faceTop_smul K.faces_nonempty _ ht]
  refine eq_of_forall_ge_iff fun z => ?_
  rw [support_le (camp_nonempty ..)]
  simp only [camp, Sector.normals, Finset.forall_mem_union, Finset.forall_mem_image,
    real_inner_smul_left, dual_inner, max_le_iff, faceTop_le K.faces_nonempty, faceTop_le hU,
    map_smul, smul_eq_mul]

private theorem away :
    ∀ᵐ p ∂stdGaussian (Space ι), faceTop K.faces (mom ι p) ≠ 0 := by
  have ae : ∀ᵐ p ∂stdGaussian (Space ι), ∀ n ∈ K.normals, ⟪n,p⟫ ≠ 0 :=
    (eventually_all_finset _).mpr fun n hn => projection_ae (by rintro rfl; simp at hn)
  filter_upwards [ae] with p h
  obtain ⟨n,hn,e⟩ := attains (K.faces_nonempty.image (dual ι)) p
  rw [faceTop_image K.faces_nonempty, e]
  exact h _ hn

/-- Horizon width difference: on the cone interior the walls fall to
minus infinity, leaving only the fixed functionals; outside, they
overwhelm the fixed functionals so we see no difference. Boundary
negligible; `tilt_homogeneous` converts Gaussian integral to angular. -/
theorem width_limit (hU : U.Nonempty) (h : U ⊆ V) :
    Tendsto (fun t => gwidth (camp K t V) - gwidth (camp K t U)) atTop
      (𝓝 (∫ x in (K : Set (Slope ι)), faceTop V (dir x) - faceTop U (dir x) ∂angular ι)) := by
  have hV := hU.mono h
  rw [tilt_homogeneous K (fun p => faceTop V p - faceTop U p)
    ((continuous_faceTop hV).sub (continuous_faceTop hU))
    (fun p => sub_nonneg.mpr (faceTop_mono hU h p))
    (fun p r hr => by rw [faceTop_smul hV _ hr, faceTop_smul hU _ hr, mul_sub])]
  simp_rw [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => faceTop V (mom ι p) - faceTop U (mom ι p))
  · exact .of_forall fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    apply Eventually.of_forall
    intro p
    rw [max_support K ht hV, max_support K ht hU, Real.norm_eq_abs]
    have := faceTop_mono hU h (mom ι p)
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl this)), sub_le_iff_le_add,
      max_le_iff]
    exact ⟨(le_max_left ..).trans (le_add_of_nonneg_left (sub_nonneg.mpr this)),
      (sub_add_cancel ..).symm.le.trans (add_le_add le_rfl (le_max_right ..))⟩
  · simp_rw [faceTop_image hV, faceTop_image hU]
    exact (integrable _).sub (integrable _)
  · filter_upwards [away K] with p hp
    apply tendsto_const_nhds.congr'
    have equivalence : mom ι p ∈ K.cone ↔ faceTop K.faces (mom ι p) ≤ 0 := by
      rw [Sector.cone_faces, faceTop_le K.faces_nonempty]
    rcases hp.lt_or_gt with hn|hn
    · rw [Set.indicator_of_mem (equivalence.mpr hn.le)]
      filter_upwards [eventually_ge_atTop 0,
        eventually_ge_atTop (faceTop U (mom ι p) / faceTop K.faces (mom ι p))] with t ht ht'
      have hm := (div_le_iff_of_neg hn).mp ht'
      rw [max_support K ht hV, max_support K ht hU,
        max_eq_right (hm.trans (faceTop_mono hU h _)), max_eq_right hm]
    · rw [Set.indicator_of_notMem (equivalence.not.mpr hn.not_ge)]
      filter_upwards [eventually_ge_atTop 0,
        eventually_ge_atTop (faceTop V (mom ι p) / faceTop K.faces (mom ι p))] with t ht ht'
      have hm := (div_le_iff₀ hn).mp ht'
      rw [max_support K ht hV, max_support K ht hU, max_eq_left hm,
        max_eq_left ((faceTop_mono hU h _).trans hm), sub_self]

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Mist_Flux -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Mist

open Momentum MeasureTheory
open scoped ENNReal

variable (a) (k : Sector ι) (b : Band)


/-- Flux by polar measure. -/
lemma through :
    (frame a).moment ((Frame.slab (frame a) b) ∩ mom ι ⁻¹' k.cone) = b.ell * k.mass := by
  let f := (Ioo b.a b.b).indicator ENNReal.ofReal
  let γ := (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r).toReal
  have slice (U : Set (Slope ι)) (m : MeasurableSet U) :
      (frame a).moment ((Frame.slab (frame a) b) ∩ (Wind.slope ∘ mom ι) ⁻¹' U) =
        γ * (angular ι).real U := by
    let g := U.indicator (fun _ => (1:ℝ≥0∞))
    let V : Set (Space ι) := (Frame.slab (frame a) b) ∩ (Wind.slope ∘ mom ι) ⁻¹' U
    have mV : MeasurableSet V := ((frame a).slab_cell b).isOpen.measurableSet.inter
      (m.preimage (measurable_slope.comp (mom ι).continuous.measurable))
    change (∫ p in V, mom ι p none ∂(Λ (Space ι))) = _
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => mom ι p none) ((ae_restrict_mem mV).mono
      fun p hp => (b.pos.trans hp.1.1).le) (by fun_prop),← lintegral_indicator mV]
    have fun_eq :
        V.indicator (fun p => ENNReal.ofReal (mom ι p none)) =
        fun p => f (mom ι p none) * g (slope (mom ι p)) := by
      ext p
      rw [show V = (fun p => mom ι p none) ⁻¹' Ioo b.a b.b ∩
        (Wind.slope ∘ mom ι) ⁻¹' U by rfl]
      simp only [indicator,mem_inter_iff,mem_preimage,Function.comp_apply,g,f]
      split_ifs with h <;> simp_all only [mul_one,mul_zero] <;> aesop
    rw [fun_eq,lambda_mul (f := f) (g := g) (Measurable.indicator (by fun_prop) measurableSet_Ioo)
      (fun r hr => indicator_of_notMem (fun h : r ∈ Ioo b.a b.b => (b.pos.trans h.1).not_ge hr) _)
      (by unfold g; fun_prop), ENNReal.toReal_mul]
    unfold g
    rw [lintegral_indicator m,setLIntegral_const,one_mul]
    rfl
  have e : b.ell = γ := by
    simpa [Frame.moment_slab] using slice _ MeasurableSet.univ
  have eq : (Frame.slab (frame a) b) ∩ mom ι ⁻¹' k.cone = (Frame.slab (frame a) b) ∩ (Wind.slope ∘ mom ι) ⁻¹' (k : Set (Slope ι)) := by
    ext p
    rw [mem_inter_iff,mem_inter_iff,mem_preimage]
    exact and_congr_right fun hp => Sector.cone_iff (b.pos.trans hp.1)
  rw [eq,e]
  exact slice _ k.compact.measurableSet

/-- Inflated flux by dominated convergence `d → 0+`. -/
lemma through_limit :
    Tendsto (fun d => (frame a).moment ((Frame.slab (frame a) b) ∩ halo k d))
      (𝓝[>] (0:ℝ)) (𝓝 (b.ell*k.mass)) := by
  let f (p : (frame a).M) := mom ι p none
  have mf : Measurable f := by change Measurable (fun p : Space ι => mom ι p none); fun_prop
  have repr (U : Set (frame a).M) (m : MeasurableSet U) :
      (frame a).moment ((Frame.slab (frame a) b) ∩ U) = ∫ p in (Frame.slab (frame a) b), U.indicator f p ∂Λ (frame a).M := by
    rw [integral_indicator m,Measure.restrict_restrict m,inter_comm U]
    rfl
  have mh (d : ℝ) : MeasurableSet (halo k d) :=
    isOpen_interior.measurableSet.preimage
      (measurable_const.add (mom ι).continuous.measurable)
  rw [← through a k b]
  simp_rw [fun d => repr _ (mh d)]
  rw [repr _ (k.cone_closed.measurableSet.preimage (mom ι).continuous.measurable)]
  have top : Λ (frame a).M (Frame.slab (frame a) b) ≠ ⊤ := by
    rw [Frame.measure_slab]; exact ENNReal.ofReal_ne_top
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => b.b)
    (Eventually.of_forall fun d => (mf.indicator (mh d)).aestronglyMeasurable)
    (Eventually.of_forall fun d => ?_)
    (integrableOn_const top)
    (Eventually.of_forall fun p => tendsto_const_nhds.congr'
      ((halo_settles k p).mono fun d e => ?_))
  · refine (ae_restrict_mem ((frame a).slab_cell b).isOpen.measurableSet).mono
      fun p hp => ?_
    rw [Real.norm_eq_abs]
    by_cases hm : p ∈ halo k d
    · rw [Set.indicator_of_mem hm]
      rw [abs_of_pos (show 0 < f p from b.pos.trans hp.1)]
      exact hp.2.le
    · rw [Set.indicator_of_notMem hm, abs_zero]
      exact b.pos'.le
  · simp only [indicator]
    exact if_congr e.symm rfl rfl

end Mist
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Mass -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set
open scoped ENNReal

theorem normalizer_pos (n : ℕ) : 0 < normalizer n :=
  lt_of_lt_of_le (by positivity) (normalizer_lower n)

variable {ι : Type} [Fintype ι]

theorem dens_pos (ι : Type) [Fintype ι] {r : ℝ} (hr : 0 < r) : 0 < dens ι r :=
  div_pos (normalizer_pos _) (pow_pos hr _)

theorem angular_ac : angular ι ≪ volume := withDensity_absolutelyContinuous _ _

theorem angular_lower {s : Set (Slope ι)} (hs : MeasurableSet s) (R : ℝ) (hR : 0 < R)
    (h : ∀ x ∈ s, radius (dir x) ≤ R) :
    dens ι R * volume.real s ≤ (angular ι).real s := by
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,
    ofReal_measureReal (measure_ne_top _ _), angular, withDensity_apply _ hs,
    ENNReal.ofReal_mul (dens_pos _ hR).le]
  calc
    _ ≤ ENNReal.ofReal (dens ι R) * volume s := by
      gcongr
      exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ _ in s, ENNReal.ofReal (dens ι R) := (setLIntegral_const s _).symm
    _ ≤ _ := setLIntegral_mono' hs fun x hx =>
      ENNReal.ofReal_le_ofReal (dens_antitone _
        (zero_lt_one.trans_le (one_le_radius_dir _)) (h x hx))

theorem angular_upper {s : Set (Slope ι)} (hs : MeasurableSet s) (hs' : volume s ≠ ∞)
    (R : ℝ) (hR : 0 < R) (h : ∀ x ∈ s, R ≤ radius (dir x)) :
    (angular ι).real s ≤ dens ι R * volume.real s := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dens_pos _ hR).le measureReal_nonneg),
    ofReal_measureReal (measure_ne_top _ _), angular, withDensity_apply _ hs,
    ENNReal.ofReal_mul (dens_pos _ hR).le, ofReal_measureReal hs', ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (dens_antitone _ hR (h x hx))

theorem Sector.mass_pos (K : Sector ι) : 0 < K.mass := by
  obtain ⟨x,hx,h⟩ := K.compact.exists_isMaxOn K.nonempty
    (continuous_radius.comp continuous_dir).continuousOn
  have r := zero_lt_one.trans_le (one_le_radius_dir x)
  apply lt_of_lt_of_le _ (angular_lower K.compact.measurableSet _ r (fun y hy => h hy))
  refine mul_pos (dens_pos _ r) ?_
  exact ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume K.solid).trans_le
      (measure_mono interior_subset))) K.compact.measure_lt_top.ne

theorem Sector.mass_le (K : Sector ι) : K.mass ≤ 1 := measureReal_le_one

theorem angular_frontier {s : Set (Slope ι)} (hs : Convex ℝ s) :
    angular ι (frontier s) = 0 :=
  angular_ac (hs.addHaar_frontier _)

theorem normalizer_upper (ι : Type) [Fintype ι] :
    normalizer (dim ι) ≤ (dim ι : ℝ) ^ (dim ι + 1) := by
  have hd : (1:ℝ) ≤ dim ι := by simp [dim]
  have h := angular_lower (s := Icc (0 : Slope ι) 1) measurableSet_Icc (dim ι)
    (zero_lt_one.trans_le hd) (by
      intro x hx
      refine le_of_sq_le_sq ?_ (zero_le_one.trans hd)
      rw [radius_sq]
      calc
        _ ≤ ∑ _ : Option ι, (1 : ℝ)^2 := by
          refine Finset.sum_le_sum ?_
          rintro (_|i) _
          · exact le_rfl
          · exact pow_le_pow_left₀ (hx.1 i) (hx.2 i) _
        _ = dim ι := by simp [dim]
        _ ≤ _ := by nlinarith)
  have h' := h.trans measureReal_le_one
  rw [Measure.real, Real.volume_Icc_pi] at h'
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one,
    ENNReal.toReal_one, mul_one, dens] at h'
  exact (div_le_one (pow_pos (zero_lt_one.trans_le hd) _)).mp h'

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hop_Cuff -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop

open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum

variable {K : Sector ι} {v : Mom ι} {q c h : ℝ}

/-- Closed collar on a possibly shifted cone. Inputs will use no shift;
output shift ensures interior coverage. -/
def cuff (K : Sector ι) (v : Mom ι) (c h : ℝ) :=
  {p | p none ∈ Icc (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ K.cone}

lemma cuff_open :
    interior (cuff K v c h) =
      {p | p none ∈ Ioo (c - c*h/2) (c + c*h/2)} ∩ {p | p-v ∈ interior K.cone} := by
  rw [cuff,interior_inter]
  change interior ((fun p : Mom ι => p none) ⁻¹' _) ∩
      interior ((Homeomorph.subRight v) ⁻¹' K.cone) = _
  rw [← (isOpenMap_eval none).preimage_interior_eq_interior_preimage
    (continuous_apply none),interior_Icc,← Homeomorph.preimage_interior]
  rfl

lemma cuff_vert {p} (hp : p ∈ cuff K v c h) : |p none - c| ≤ c*h/2 := by
  rw [abs_le]; constructor <;> linarith only [hp.1.1,hp.1.2]

lemma cuff_cone (hv : v ∈ K.cone) {p} (hp : p ∈ cuff K v c h) :
    p ∈ K.cone := by simpa using Sector.add hp.2 hv

variable {γ : Type} {a : γ}

def spot (K : Sector ι) (v : Mom ι) (c h : ℝ) (a : γ) : Spot ι γ :=
  ⟨cuff K v c h, a,fun _ => 0,fun _ => 0⟩

lemma spot_good (hc : 0 < c) (hh : h ≤ 1) (hv : v ∈ K.cone) :
    (spot K v c h a).Good := by
  refine ⟨(K.cone_slice_compact (c+c*h/2)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply _)).inter
      (K.cone_closed.preimage (continuous_id'.sub continuous_const)))
    (fun p hp => ⟨cuff_cone hv hp,hp.1.2⟩),?_,continuous_const,continuous_const⟩
  have lo : 0 < c-c*h/2 := by linarith only [hc,mul_le_mul_of_nonneg_left hh hc.le]
  change Cell (interior (cuff K v c h))
  rw [cuff_open]
  apply Cell.inside
  · exact (Cell.away lo).cut (coord none) (c+c*h/2)
      (fun (e : c-c*h/2 < 0) => False.elim (lo.asymm e))
  · exact fun hp => False.elim (lo.asymm hp.1)

lemma angular_interior (K : Sector ι) :
    angular ι (interior (K : Set (Slope ι))) = ENNReal.ofReal K.mass := by
  rw [Sector.mass,ofReal_measureReal (measure_ne_top _ _)]
  exact measure_interior_of_null_frontier (angular_frontier K.convex)

/-- Rate available from collar by polar integration. -/
lemma spot_offers {b : ℝ} (hc : 0 < c) (h0 : 0 < h) (hh : h ≤ q)
    (hq : q ≤ 1/10) (hb : b ≤ (1-4*q)*h/c*K.mass) :
    (spot K 0 c h a).Offers b := by
  let L := Ioo (c-c*h/2) (c+c*h/2)
  let D := interior (cuff K 0 c h)
  have mD : MeasurableSet D := isOpen_interior.measurableSet
  have pos {r} (hr : r ∈ L) : 0 < r := by linarith only [hc,hr.1,mul_le_mul_of_nonneg_left (hh.trans hq) hc.le]
  change _ < Λ (Space ι) (mom ι ⁻¹' D)
  rw [← lintegral_indicator_one (mD.preimage (mom ι).continuous.measurable)]
  change _ < ∫⁻ p, D.indicator (fun _ => 1) (mom ι p) ∂Λ (Space ι)
  rw [lambda_polar (by fun_prop) (by
    intro p hp
    exact indicator_of_notMem (fun hD => hp.not_gt
      (pos (by rw [show D = _ from cuff_open] at hD; exact hD.1))) _)]
  let i := ENNReal.ofReal (((c+c*h/2)^2)⁻¹)
  refine lt_of_lt_of_le (b := ∫⁻ _ in L, ∫⁻ _ in interior
    (K : Set (Slope ι)), i ∂angular ι) ?_ ?_
  · rw [setLIntegral_const,setLIntegral_const,angular_interior,
      Real.volume_Ioo,show c+c*h/2-(c-c*h/2) = c*h by ring]
    unfold i
    have := K.mass_pos
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    apply lt_of_le_of_lt hb
    rw [show c+c*h/2 = c * (1+h/2) by ring]
    field_simp
    have hh' : h ≤ 1 := by linarith only [hh,hq]
    have qh := mul_le_mul_of_nonneg_right hh (show 0 ≤ (1+h/2)^2 by positivity)
    nlinarith only [qh,h0,mul_le_mul_of_nonneg_left hh' h0.le, pow_pos h0 3,sq_nonneg h]
  · refine le_trans ?_ (lintegral_mono_set (show L ⊆ Ioi 0 from fun _ => pos))
    refine setLIntegral_mono' measurableSet_Ioo fun r hr =>
      le_trans ?_ (setLIntegral_le_lintegral (interior (K : Set (Slope ι))) _)
    refine setLIntegral_mono' isOpen_interior.measurableSet fun x hx => ?_
    have hx' : r • dir x ∈ D := by
      unfold D
      rw [cuff_open]
      refine ⟨?_,?_⟩
      · simpa [L] using hr
      · simpa using Sector.smul_interior (pos hr) (by simpa using hx :
          dir x ∈ interior K.cone)
    rw [indicator_of_mem hx',mul_one]
    exact ENNReal.ofReal_le_ofReal (by have := pos hr; gcongr; exact hr.2.le)

end Hop
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Rect -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open Set MeasureTheory

variable {ι : Type}

/-- Closed box given center and full widths. -/
def rect (c w : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, |x i - c i| ≤ w i / 2}

theorem rect_Icc (c w : ι → ℝ) :
    rect c w = Icc (fun i => c i - w i/2) (fun i => c i + w i/2) := by
  ext x
  simp only [rect, mem_ofPred_eq, mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun i => by rw [abs_le]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable [Fintype ι]

omit [Fintype ι] in
theorem rect_compact (c w : ι → ℝ) : IsCompact (rect c w) := by
  rw [rect_Icc]; exact isCompact_Icc

theorem rect_interior {x c w : ι → ℝ} :
    x ∈ interior (rect c w) ↔ ∀ i, |x i - c i| < w i / 2 := by
  rw [rect_Icc, ← pi_univ_Icc, interior_pi_set (by simp)]
  simp only [mem_univ_pi, interior_Icc, mem_Ioo, abs_lt]
  exact forall_congr' fun i => by constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem volume_rect (c w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    volume.real (rect c w) = ∏ i, w i := by
  rw [rect_Icc, measureReal_def, Real.volume_Icc_pi_toReal]
  · apply Finset.prod_congr rfl; intros; ring
  · intro i; dsimp; linarith [hw i]

def Sector.ofRect (c w : ι → ℝ) (hw : ∀ i, 0 < w i) : Sector ι where
  carrier := rect c w
  poly := by rw [rect_Icc]; exact .Icc ..
  compact := rect_compact ..
  solid := ⟨c, rect_interior.mpr fun i => by simpa using hw i⟩

@[simp] theorem Sector.coe_ofRect (c w : ι → ℝ) (hw) :
    (Sector.ofRect c w hw : Set (Slope ι)) = rect c w := rfl

theorem Sector.cone_rect {K : Sector ι} {c w : ι → ℝ} (h : (K : Set (Slope ι)) = rect c w)
    {p : Mom ι} :
    p ∈ K.cone ↔ 0 ≤ p none ∧ ∀ i, |p (some i) - p none * c i| ≤ p none * w i / 2 := by
  constructor
  · rintro ⟨r,hr,x,hx,rfl⟩
    have xm : x ∈ rect c w := h ▸ hx
    simp only [Pi.smul_apply, smul_eq_mul, dir_none, dir_some, mul_one]
    exact ⟨hr, fun i => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (xm _) hr⟩
  · rintro ⟨hp,g⟩
    rcases hp.eq_or_lt with hp|hp
    · simp [←hp] at g
      have : p = 0 := by ext (_|i); exact hp.symm; exact g i
      simp [this]
    · rw [Sector.cone_iff hp]
      change slope p ∈ (K : Set (Slope ι))
      rw [h]
      intro i
      rw [← mul_le_mul_iff_right₀ hp, ← abs_of_pos hp, ← abs_mul, mul_sub]
      simpa [slope, mul_div_cancel₀ _ hp.ne', abs_of_pos hp, ← mul_div_assoc] using g i

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Rect -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum
variable {γ : Type} {a : ℝ} {c w : Mom ι} {b : γ} {s t : Mom ι → ℝ}

lemma Spot.rect_good (ha : 0 < a) (h : ∀ p ∈ rect c w, a < p none)
    (cs : Continuous s) (ct : Continuous t) :
    Spot.Good ⟨rect c w,b,s,t⟩ := by
  refine ⟨rect_compact ..,?_,cs,ct⟩
  change Cell (interior (rect c w))
  rw [← inter_eq_self_of_subset_right (s := {p : Mom ι | a < p none})
    (show interior (rect c w) ⊆ _ from fun p hp => h p (interior_subset hp)),
    show interior (rect c w) = ⋂ k, {p | |p k - c k| < w k/2} by
      ext; simp [rect_interior]]
  exact (Cell.away ha).iInter fun k =>
    (Cell.away ha).ribbon (coord k) _ _ (fun hp => ha.asymm hp)

/-- Earn nearly density bound times volume. -/
lemma Spot.rect_money {R q : ℝ}
    (ha : 0 < a) (h : ∀ p ∈ rect c w, a < p none)
    (hw : ∀ k, 0 < w k)
    (hq : 0 < q) (hr : 0 < R) (hrad : ∀ p ∈ rect c w, radius p ≤ R) :
    Spot.Offers ⟨rect c w,b,s,t⟩ ((1-q) * dens ι R * ∏ k, w k) := by
  change _ < Λ (Space ι) (mom ι ⁻¹' interior (rect c w))
  rw [lambda_set isOpen_interior.measurableSet
    (fun hp => ha.asymm (h 0 (interior_subset hp)))]
  have cv : Convex ℝ (rect c w) := by
    rw [rect_Icc]
    exact convex_Icc _ _
  have d := dens_pos ι hr
  have v : 0 < ∏ k, w k := Finset.prod_pos fun _ _ => hw _
  calc
    _ < ENNReal.ofReal (dens ι R * ∏ k, w k) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos d v)).mpr
        (mul_lt_mul_of_pos_right ((mul_lt_iff_lt_one_left d).mpr (by linarith)) v)
    _ = ∫⁻ _ in interior (rect c w), ENNReal.ofReal (dens ι R) := by
      rw [setLIntegral_const, measure_interior_of_null_frontier (cv.addHaar_frontier _),
        ENNReal.ofReal_mul d.le, ← volume_rect c w (fun _ => (hw _).le),
        ofReal_measureReal (rect_compact c w).measure_lt_top.ne]
    _ ≤ _ := setLIntegral_mono' isOpen_interior.measurableSet fun p hp =>
      ENNReal.ofReal_le_ofReal (dens_antitone _
        ((ha.trans (h p (interior_subset hp))).trans_le
          ((le_abs_self _).trans (abs_le_radius p none)))
        (hrad p (interior_subset hp)))

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Mist_Station -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Beacon
open Mist

variable (B : Beacon A a)

/-- Depth for reading literal input bit; makes vertical valuation target
range from two to four beats on assigned band. -/
def depth (i : A.Wire) := (2*beat) / B.T.minima i

namespace Good

variable {B} (g : B.Good)
include g

lemma base_pos (i : A.Wire) : 0 < B.T.minima i := by
  cases i
  · exact zero_lt_one
  · exact g.tint.δ_pos

lemma depth_pos (i : A.Wire) : 0 < B.depth i :=
  div_pos (mul_pos (by norm_num) beat_pos) (g.base_pos i)

def band (i : A.Wire) : Band :=
  ⟨B.T.minima i,2*B.T.minima i,g.base_pos i,by linarith [g.base_pos i]⟩

lemma depth_start (i : A.Wire) : B.depth i * (g.band i).a = 2*beat :=
  div_mul_cancel₀ _ (g.base_pos i).ne'

lemma depth_end (i : A.Wire) : B.depth i * (g.band i).b = 4*beat := by
  change _ * (2*(g.band i).a) = _
  rw [mul_left_comm,g.depth_start]; ring

lemma ell (i : A.Wire) : (g.band i).ell = Real.log 2 := by
  rw [Band.ell,band]
  dsimp
  rw [mul_div_cancel_right₀ _ (g.base_pos i).ne']

/-- Window for spectral tests on this input. -/
def area (d : ℝ) (i : A.Wire) := (frame a).slab (g.band i) ∩ halo (A.color i) d

lemma moment_limit (i : A.Wire) :
    Tendsto (fun d => (frame a).moment (g.area d i)) (𝓝[>] 0)
      (𝓝 (Real.log 2 * (A.color i).mass)) := by
  rw [← g.ell i]
  exact through_limit ..

variable {d : ℝ}

/-- Inputs, windows and base threshold for bank. -/
def desk (hd : 0 < d) : Desk (frame a) A.Wire B.G.Port where
  U := g.area d
  win i := ⟨((frame a).slab_cell (g.band i)).inter (halo_cell _ hd),
    g.band i,inter_subset_left⟩
  tag := B.G.mark
  d := 2*beat

lemma fits (hd : 0 < d) : B.J.Fits (g.desk hd) where
  cover s p hp := by
    obtain ⟨i,e,cone,r⟩ := g.cover s p hp
    exact ⟨i,e,r,halo_cover _ hd cone⟩
  low := g.low
  pos := mul_pos (by norm_num) beat_pos

end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Mist_Routing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

lemma Problem.Range.into {l r : ℝ} (h : A.Range l r)
    {x y z} (e : A.edge x y z)
    {p q : Mom ι} (hx : p ∈ (A.sx x).cone) (hy : q ∈ (A.sy y).cone)
    (hz : p+q ∈ (A.sz z).cone) (pos : 0 < (p+q) none) :
    q none ∈ Icc ((p+q) none * l) ((p+q) none * r) := by
  have t := (inv_pos.mpr pos).le
  have n := h _ _ _ e _ (Sector.smul t hx) _ (Sector.smul t hy)
  rw [← smul_add] at n
  obtain ⟨a,b⟩ := n (Sector.smul t hz) (inv_mul_cancel₀ pos.ne')
  exact ⟨(le_inv_mul_iff₀ pos).mp a, (inv_mul_le_iff₀ pos).mp b⟩

lemma Tint.Good.route (g : T.Good) {d x y : ℝ}
    (hd : d ∈ Ioo 0 (T.q*T.δ))
    (r : x+y ∈ Ioo (1+10*T.q) (2-10*T.q))
    (w : d+y ∈ Icc ((d+x+(d+y))*((1-T.q)*T.δ))
      ((d+x+(d+y))*((1+T.q)*T.δ))) :
    x ∈ Ioo 1 2 ∧ y ∈ Ioo T.δ (2*T.δ) := by
  rw [mem_Ioo,mem_Ioo]
  have t := g.tiny
  have l : 1+T.q ≤ (d+x+(d+y))*(1-T.q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1+10*T.q ≤ d+x+(d+y) by linarith only [r.1,hd.1]) (by linarith only [g.q_le]))
    nlinarith only [g.q_pos,mul_le_mul_of_nonneg_left g.q_le g.q_pos.le]
  have u : (d+x+(d+y))*(1+T.q) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show d+x+(d+y) ≤ 2-8*T.q by linarith only [r.2,hd.2,mul_le_mul_of_nonneg_left (g.δ_le.trans g.q_le) g.q_pos.le,g.q_pos]) (by linarith only [g.q_pos])) ?_
    nlinarith only [g.q_pos,sq_nonneg T.q]
  rw [← mul_assoc, ← mul_assoc _ (1+T.q)] at w
  have m := (mul_le_mul_of_nonneg_right l g.δ_pos.le).trans w.1
  have n := w.2.trans (mul_le_mul_of_nonneg_right u g.δ_pos.le)
  have ylo : T.δ < y := by linarith only [m,hd.2]
  have yhi : y < 2*T.δ := by linarith only [n,hd.1]
  exact ⟨⟨by linarith only [yhi,r.1,g.δ_le,g.δ_pos],
    by linarith only [ylo,r.2,g.δ_le,g.δ_pos]⟩,ylo,yhi⟩

namespace Beacon
open Mist

variable (B : Beacon A a)

/-- Exterior angular partition (outside sectors). -/
structure Coast where
  sea : B.F.Entry → Finset (Sector ι)
  outside : ∀ j, ∀ k ∈ sea j, Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p}

/-- Pairs of wires contributing to probe `j`. -/
def joins (j : B.F.Entry) (i k : A.Wire) :=
  B.J.edge j (B.G.mark i) (B.G.mark k)

variable {B}

/-- Inflation works. From contributing wire halos, can reach probe window
by sums only from the assigned bands on both inputs. Exterior sectors avoid the probe
even upon inflation. -/
structure Good.Ready (g : B.Good) (C : B.Coast) (d : ℝ) : Prop where
  pos : 0 < d
  capture : ∀ j i k, B.joins j i k →
    ∀ p ∈ halo (A.color i) d, ∀ q ∈ halo (A.color k) d,
      p+q ∈ B.J.Z j → p ∈ g.area d i ∧ q ∈ g.area d k
  miss : ∀ j, ∀ k ∈ C.sea j, Disjoint (halo k d) (B.J.Z j)

namespace Good

variable (g : B.Good)
include g

lemma tube (j : B.F.Entry) (f : ℝ → Mom ι) (cf : Continuous f) (z : f 0 = 0) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p ∈ closure (B.J.Z j), B.G.CoverZ (B.point j) (f d + mom ι p) := by
  apply eventually_nhdsWithin_of_eventually_nhds
  apply (g.bank.compact_out j).eventually_forall_of_forall_eventually
  intro p hp
  have lim := ((cf.comp continuous_fst).add
    ((mom ι).continuous.comp continuous_snd)).tendsto (0,p)
  refine lim (mem_interior_iff_mem_nhds.mp (show _ ∈ interior {x | B.G.CoverZ (B.point j) x} from ?_))
  change f 0 + mom ι p ∈ _
  rw [z,zero_add]
  exact (g.margin j p hp).1

/-- Routing for small inflation. After shifting both momenta by tips,
the cone share bound applies by compact containment for probe window, so output
vertical margins suffice to force both inputs inside assigned bands. -/
lemma capture_x (j) (x : A.X) (y : A.Y) (e : B.joins j (.inl x) (.inr y)) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p ∈ halo (A.sx x) d, ∀ q ∈ halo (A.sy y) d,
      p+q ∈ B.J.Z j → p ∈ g.area d (.inl x) ∧ q ∈ g.area d (.inr y) := by
  rw [joins,g.edge] at e
  filter_upwards [g.tube j (fun d => tip (A.sx x) d + tip (A.sy y) d)
      ((tip_continuous _).add (tip_continuous _)) (by simp),
    Ioo_mem_nhdsGT (mul_pos g.tint.q_pos g.tint.δ_pos)] with d cover hd p hp q hq hz
  obtain ⟨z,f,w⟩ := cover (p+q) (subset_closure hz)
  have edge : A.edge x y z := (g.groups x y z).mpr (by rw [f]; exact e)
  have r := (g.margin j _ (subset_closure hz)).2
  rw [map_add, add_add_add_comm] at w
  have inc := g.range.into edge (interior_subset hp) (interior_subset hq) w
  simp only [Pi.add_apply,tip_none,mom_none] at inc
  change p.fst + q.fst ∈ Ioo _ _ at r
  obtain ⟨l,u⟩ := g.tint.route hd r (inc (by linarith only [r.1,hd.1,g.tint.q_pos]))
  exact ⟨⟨⟨l.1,l.2.trans_le (le_of_eq (mul_one _).symm)⟩,hp⟩,u,hq⟩

lemma ready (C : B.Coast) : ∀ᶠ d in 𝓝[>] 0, g.Ready C d := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr fun j => eventually_all.mpr fun x =>
      eventually_all.mpr fun y => eventually_all.mpr (g.capture_x j x y),
    eventually_all.mpr fun j => (eventually_all_finset (C.sea j)).mpr
      fun k _ => g.tube j (tip k) (tip_continuous k) (tip_zero k)]
    with d hd capture miss
  refine ⟨hd,?_,fun j k hk => Set.disjoint_left.mpr fun p hp hz =>
    Set.disjoint_left.mp (C.outside j k hk) hp (miss j k hk p (subset_closure hz))⟩
  rintro j (x|y) (x'|y') e
  any_goals exact capture j x y' e
  all_goals rw [joins,g.edge] at e; exact False.elim e

end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Radar_Surface -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Input bits and exterior bits. -/
structure Cabin (C : B.Coast) (α : Type) where
  wire : A.Wire → α → ZMod 2
  echo : (j : B.F.Entry) → (k : C.sea j) → α → ZMod 2

namespace Cabin

variable (P : Cabin C α)

/-- Literal raw-minus-exterior. -/
def air [Fintype A.Wire] (j : B.F.Entry) :=
  chord (B.joins j) P.wire - ∑ k, P.echo j k

variable {β : Type}

def comp (f : β → α) : Cabin C β where
  wire i := P.wire i ∘ f
  echo j k := P.echo j k ∘ f

lemma air_comp [Fintype A.Wire] (f : β → α) (j) :
    (P.comp f).air j = P.air j ∘ f := by
  ext
  simp [air,chord,comp]

variable (K) [Fintype A.Wire]

def In : Config S K α := ∑ i, Config.record (S.core (B.depth i)) (P.wire i)
def Out : Config S K α := ∑ j, Config.record (S.core beat) (P.air j)

@[simp] lemma good_In : (P.In K).Good := by simp [In]
@[simp] lemma good_Out : (P.Out K).Good := by simp [Out]

variable (f : β → α)
@[simp] lemma pull_In : Config.pull f (P.In K) = (P.comp f).In K := by
  simp [In,comp]
@[simp] lemma pull_Out : Config.pull f (P.Out K) = (P.comp f).Out K := by
  simp [Out,air_comp]

end Cabin

namespace Coast
variable (C)

abbrev Port := A.Wire ⊕ ((j : B.F.Entry) × (C.sea j : Type))

def color : C.Port → Sector ι
  | .inl i => A.color i
  | .inr q => q.2

end Coast

namespace Cabin
variable (P : Cabin C α)

def send : C.Port → α → ZMod 2
  | .inl i => P.wire i
  | .inr q => P.echo q.1 q.2

lemma send_comp {β : Type} (f : β → α) (q) : (P.comp f).send q = P.send q ∘ f := by
  cases q <;> rfl

/-- Taps at zero and along faces to ensure halo confinement. -/
structure Shield (d : ℝ) (c : Config S K α) : Prop where
  held q : c.Holds (S.core 0) (P.send q)
  dry (q) : ∀ f ∈ (C.color q).faces,
    c.Holds (here a (dab (C.color q) d f)) (P.send q)

/-- Extra taps to get approximate propagation via Hoist. -/
def Back (t : A.Wire → ℝ) (c : Config S K α) :=
  ∀ i, c.Holds (S.core (-(t i))) (P.wire i)

variable {P} {d : ℝ} {t : A.Wire → ℝ} {c x : Config S K α}

lemma Shield.add (h : P.Shield d c) : P.Shield d (c+x) :=
  ⟨fun q => (h.held q).add,fun q f m => (h.dry q f m).add⟩

lemma Back.add (h : P.Back t c) : P.Back t (c+x) :=
  fun i => (h i).add

lemma Shield.air [Fintype A.Wire] (h : P.Shield d c) (j) :
    c.Holds (S.core 0) (P.air j) := by
  intro a b e
  have ew (i) : P.wire i a = P.wire i b := h.held (.inl i) e
  have ee (k) : P.echo j k a = P.echo j k b := h.held (.inr ⟨j,k⟩) e
  simp [Cabin.air,chord,ew,ee]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Radar_Spray -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

def val (z : ZMod 2) : Cp two := z.val

lemma unit_val (z) : ‖val z‖ ≤ 1 := by
  rcases show z.val = 0 ∨ z.val = 1 by fin_cases z <;> decide with h|h <;> rw [val,h] <;> simp

namespace Cabin

def pin (P : Cabin C α) (i) := val ∘ P.wire i

lemma unit (P : Cabin C α) (i) (k) : ‖P.pin i k‖ ≤ 1 := unit_val _

lemma sound {M : Model.{1} S (Cp two)} (x : M.Symbol α) (P : Cabin C α) (i) :
    High 0 (x.val (P.pin i)) :=
  .value x fun k => by simpa [High] using P.unit i k

lemma Shield.pin {P : Cabin C α} {d : ℝ} {c : Config S K α}
    (h : P.Shield d c) (i) : c.Holds (S.core 0) (P.pin i) :=
  (h.held (.inl i)).comp val

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}
variable {M : Model.{1} S (Cp two)} {x : M.Symbol α}
variable {c : Config S K α} {ts : Multiset (ATest S (Cp two) α)}


/-- Halo confinement modulo log 2, by successively cutting along faces. -/
lemma Shield.clear (h : P.Shield d c) (hd : 0 < d) (acc : Accepts R c ts x) (ok : Valid c ts)
    (q : C.Port) :
    let y := x.val (val ∘ P.send q)
    High (Real.log 2) (y - (M.act.e (frame a)) (halo (C.color q) d) y) := by
  intro y
  let z (f) : ((frame a)).M := dual ι (dab (C.color q) d f)
  let U (s : Finset (Face ι)) : Set ((frame a)).M := {t | ∀ f ∈ s, ⟪z f,t⟫ < (Real.log 2)}
  have lp : 0 < (Real.log 2) := by positivity
  have aux (s) (sub : s ⊆ (C.color q).faces) : IsCell (U s) ∧ High (Real.log 2) (y - (M.act.e (frame a)) (U s) y) := by
    induction s using Finset.cons_induction with
    | empty =>
      rw [show U ∅ = univ by simp [U],M.act.univ,sub_self]
      exact ⟨.univ,.zero⟩
    | cons f s nf ih =>
      obtain ⟨u,i⟩ := ih fun k hk => sub (Finset.mem_cons.mpr (.inr hk))
      rw [show U (.cons f s nf) = U s ∩ half (z f) (Real.log 2) by ext; simp [U,and_comm]]
      by_cases zero : z f = 0
      · rw [show half (z f) (Real.log 2) = univ by ext; simp [zero,lp],inter_univ]
        exact ⟨u,i⟩
      have cut : IsCut (U s) (z f) (Real.log 2) := ⟨u,zero,fun _ => lp.ne'⟩
      refine ⟨cut.left,?_⟩
      rw [← M.act.cut (frame a) cut,← sub_sub] at i
      refine i.redo (acc.wall ok (fun _ => unit_val _) ((h.held q).comp val) (z f)
        ((h.dry q f (sub (Finset.mem_cons_self ..))).comp val)
        cut.flip.left (fun t ht => ?_))
      exact (neg_lt_neg_iff.mp ((inner_neg_left ..).symm.trans_lt ht.2)).le
  rw [show halo (C.color q) d = U (C.color q).faces by
    ext t; change _ ↔ ∀ f ∈ _, ⟪dual ι _,t⟫ < (Real.log 2); simp only [halo_iff _ hd,dual_inner]]
  exact (aux _ (Finset.Subset.refl _)).2

lemma Shield.focal (h : P.Shield d c) (hd : 0 < d) (acc : Accepts R c ts x) (ok : Valid c ts)
    (i) :
    High (Real.log 2) (x.val (P.pin i) - (M.act.e (frame a)) (halo (A.color i) d) (x.val (P.pin i))) :=
  h.clear hd acc ok (.inl i)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Radar_Mixer -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

lemma cleared {n : ℤ} (h : (n : ZMod 2) = 0) : High (Real.log 2) (n : Cp two) := by
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h
  change n = (two.val:ℤ) * z at hz
  rw [hz,High,Int.cast_mul,Int.cast_natCast,norm_mul,cp_norm_p,cp_norm_int,
    Real.exp_neg,Real.exp_log (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one z)).trans_eq
    (by norm_num [two])

namespace Cabin

variable [Fintype A.Wire]

/-- Binary identity lifts modulo log 2. -/
lemma mixed (P : Cabin C α) {M : Model.{1} S (Cp two)} (x : M.Symbol α) (j) :
    High (Real.log 2) (chord (B.joins j) (x.val ∘ P.pin) -
      (x.val (val ∘ P.air j) + ∑ k, x.val (val ∘ P.echo j k))) := by
  simp only [chord,Function.comp_apply,← map_mul,← map_sum,← map_add,← map_sub]
  refine High.value x (fun i => ?_)
  let z : ℤ := chord (B.joins j) (fun w => ((P.wire w i).val:ℤ)) -
    ((P.air j i).val + ∑ k, ((P.echo j k i).val : ℤ))
  have hz : (z : ZMod 2) = 0 := by
    unfold z chord
    push_cast
    simp [air,chord]
  convert cleared hz using 1
  simp [z,chord,pin,val]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Radar_API -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}

variable [Fintype A.Wire]

def toll (B : Beacon A a) := ∑ i, B.depth i * (Real.log 2 * (A.color i).mass)

/-- Comparison: reading `air` bits (`Out`) gives credit relative to a
baseline (cost to read `In`, i.e. further read inputs, minus toll).
For base configurations including suitable taps; with arbitrary positive error. -/
def Radar (H : Config.Costs S K) (v : FinEmb K two) (C : B.Coast) :=
  ∀ p, B.J.credit - B.toll > p →
  ∃ (d : ℝ) (t : A.Wire → ℝ), 0 < d ∧ (∀ i, 0 ≤ t i) ∧
  ∀ {α : Type} [Finite α] [Nonempty α] (P : Cabin C α) (c : Config S K α), c.Valid →
    P.Shield d c → P.Back t c →
    H.cost (.fin ⟨two,v⟩) (c + P.In K) + p ≤ H.cost (.fin ⟨two,v⟩) (c + P.Out K)

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_ACT_Hop -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Hop
open Wind

variable {ι : Type} [Fintype ι]

/-- Diagonal edge matches with Y reuse subject to a mass bound; `K`
picks the activated sub-sector on X in each match. -/
structure Cert (A : Problem ι) where
  q : ℝ
  δ : ℝ
  I : Type
  [finite : Finite I]
  x : I → A.X
  y : I → A.Y
  z : I → A.Z
  K : I → Sector ι

instance {A : Problem ι} (x : Cert A) : Finite x.I := x.finite

variable {A : Problem ι}

def Cert.claim (C : Cert A) : ℝ :=
  (1 - 10^4 * C.q) * Real.log 2 * ∑ᶠ i, (C.K i).mass

structure Cert.Valid (C : Cert A) (M : ℝ) : Prop where
  δ_pos : 0 < C.δ
  δ_le : C.δ ≤ C.q
  q_le : C.q ≤ 1 / 10^6
  range : A.Range ((1-C.q)*C.δ) ((1+C.q)*C.δ)
  match_edge (i) : A.edge (C.x i) (C.y i) (C.z i)
  diagonal (i j y) : A.edge (C.x i) y (C.z j) → i = j ∧ C.y i = y
  subset (i) : C.K i ≤ A.sx (C.x i)
  mix (i) : ∀ u ∈ C.K i, ∀ v ∈ A.sy (C.y i),
    (1-C.δ) • u + C.δ • v ∈ interior (A.sz (C.z i) : Set (Slope ι))
  load (y) : M * (∑ᶠ i : {i // C.y i = y}, (C.K i.1).mass) ≤ C.q * (A.sy y).mass / C.δ

/-- Scalar activation certificate (units and multiplicity as for ACT). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ C : Cert A, C.Valid M ∧ claim ≤ C.claim

end Hop
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hop_Mix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

open Filter Topology

def shift (i : C.I) (h : ℝ) :=
  h • dir (A.sz (C.z i)).solid.choose

lemma shift_in (i : C.I) {h} (hh : 0 < h) :
    C.shift i h ∈ interior (A.sz (C.z i)).cone :=
  Sector.smul_interior hh ((Sector.dir_mem_interior_cone _).mpr
    (A.sz (C.z i)).solid.choose_spec)

structure Works (h : ℝ) : Prop where
  cert : C.Valid 1
  pos : 0 < h
  le : h ≤ C.q
  mix : ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
    p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h

variable {C}

/-- Matching sums still land for small relative collar width and
small output shift, by compactness. -/
lemma Valid.works (g : C.Valid 1) : ∃ h, C.Works h := by
  refine Eventually.exists (f := 𝓝[>] 0) ?_
  have q := g.δ_pos.trans_le g.δ_le
  suffices ∀ᶠ h in 𝓝[>] 0,
      ∀ i, ∀ p ∈ cuff (C.K i) 0 (1-C.δ) h, ∀ r ∈ cuff (A.sy (C.y i)) 0 C.δ h,
        p + r ∈ cuff (A.sz (C.z i)) (C.shift i h) 1 h by
    filter_upwards [Ioc_mem_nhdsGT q,this] with h hh e
    exact ⟨g,hh.1,hh.2,e⟩
  refine eventually_all.mpr fun i => ?_
  let X := (C.K i : Set (Slope ι))
  let Y := (A.sy (C.y i) : Set (Slope ι))
  let U := interior (A.sz (C.z i)).cone
  have tube : ∀ᶠ s : ℝ × ℝ × ℝ in 𝓝 (0,1-C.δ,C.δ), ∀ w ∈ X ×ˢ Y,
      s.2.1 • dir w.1 + s.2.2 • dir w.2 - C.shift i s.1 ∈ U := by
    refine ((C.K i).compact.prod (A.sy (C.y i)).compact)
      |>.eventually_forall_of_forall_eventually fun w hw =>
        (isOpen_interior.preimage (by unfold shift; have hd := continuous_dir (ι := ι); fun_prop)).mem_nhds ?_
    rw [mem_preimage]
    simp only [shift,zero_smul,sub_zero]
    rw [← dir_mix (by ring),Sector.dir_mem_interior_cone]
    exact g.mix i _ hw.1 _ hw.2
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp tube
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh
  intro p hp r hr
  have a := cuff_vert hp
  have b := cuff_vert hr
  constructor
  · simp
    rw [abs_le] at a b
    constructor <;> linarith only [a,b]
  obtain ⟨x,_,u,hu,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hp
  obtain ⟨y,_,v,hv,rfl⟩ := cuff_cone (Sector.zero_mem_cone _) hr
  have d : dist (h,x,y) ((0:ℝ),1-C.δ,C.δ) < ε := by
    simp at a b
    simp only [Prod.dist_eq]
    simp only [max_lt_iff, Real.dist_eq]
    have dh := mul_pos g.δ_pos hh.1
    have dh' := mul_le_mul_of_nonneg_right (g.δ_le.trans g.q_le) hh.1.le
    refine ⟨?_, ?_, ?_⟩
    · simpa [abs_of_pos hh.1] using hh.2
    · convert (show |x - (1-C.δ)| < ε by linarith only [a,dh,hh.1,hh.2]) using 1
    · linarith only [b,dh',hh.1,hh.2]
  rw [mem_ofPred_eq]
  exact interior_subset (H d (u,v) ⟨hu,hv⟩)

end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_ACT_Cloning -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

variable (R W : Type) [Finite R] [Finite W]

/-- `R` shards of `W` horizontal repeats. Within each shard all repeats
share the Y inputs. -/
def Problem.repeatOn (A : Problem ι) : Problem ι where
  X := R × W × A.X
  Y := R × A.Y
  Z := R × W × A.Z
  sx x := A.sx x.2.2
  sy y := A.sy y.2
  sz z := A.sz z.2.2
  edge x y z := x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.1 ∧ A.edge x.2.2 y.2 z.2.2

lemma Problem.Range.repeatOn {a b : ℝ} (h : A.Range a b) :
    (A.repeatOn R W).Range a b :=
  fun _ _ _ he => h _ _ _ he.2.2.2

def Grouping.repeatOn (G : Grouping A) : Grouping (A.repeatOn R W) where
  X := R × W × G.X
  Y := R × G.Y
  Z := R × W × G.Z
  gx x := (x.1,x.2.1,G.gx x.2.2)
  gy y := (y.1,G.gy y.2)
  gz z := (z.1,z.2.1,G.gz z.2.2)
  E x y z := x.1 = z.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.1 ∧ G.E x.2.2 y.2 z.2.2

lemma Grouping.Valid.repeatOn {G : Grouping A} (h : G.Valid) :
    (G.repeatOn R W).Valid :=
  fun _ _ _ => and_congr_right' (and_congr_right' (and_congr_right' (h _ _ _)))

lemma finsum_copied {X Y : Type} [Finite X] [Finite Y] (f : Y → ℝ) :
    (∑ᶠ p : X × Y, f p.2) = Nat.card X * ∑ᶠ y, f y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Nat.card_eq_fintype_card]

namespace Hop

/-- Repetition for Hop. Multiplicity cap was charged in the load inequality. -/
theorem Activates.repeatOn {M claim : ℝ} (count : Nat.card W ≤ M)
    (h : Activates A M claim) :
    Activates (A.repeatOn R W) 1 (Nat.card R * Nat.card W * claim) := by
  obtain ⟨C,g,h⟩ := h
  let D : Cert (A.repeatOn R W) :=
    { q := C.q, δ := C.δ, I := R × W × C.I
      x := fun i => (i.1,i.2.1,C.x i.2.2)
      y := fun i => (i.1,C.y i.2.2)
      z := fun i => (i.1,i.2.1,C.z i.2.2)
      K := fun i => C.K i.2.2 }
  refine ⟨D,⟨g.δ_pos,g.δ_le,g.q_le,g.range.repeatOn R W,
    fun _ => ⟨rfl,rfl,rfl,g.match_edge _⟩,?_,fun _ => g.subset _,fun _ => g.mix _,?_⟩,?_⟩
  · rintro i j y ⟨e,f,e',m⟩
    obtain ⟨r,t⟩ := g.diagonal _ _ _ m
    exact ⟨Prod.ext e (Prod.ext e' r), Prod.ext (e.trans f.symm) t⟩
  · intro y
    let e : W × {i // C.y i = y.2} ≃ {i // D.y i = y} := {
      toFun w := ⟨(y.1,w.1,w.2.1),Prod.ext rfl w.2.2⟩
      invFun i := (i.1.2.1,⟨i.1.2.2, congrArg Prod.snd i.2⟩)
      left_inv _ := rfl
      right_inv i := Subtype.ext (Prod.ext (congrArg (Prod.fst (β := A.Y)) i.2.symm) rfl)
    }
    erw [one_mul, ← finsum_comp_equiv e,
      finsum_copied (X := W) (fun i : {i // C.y i = y.2} => (C.K i.1).mass)]
    exact (mul_le_mul_of_nonneg_right count
      (finsum_nonneg (fun _ => MeasureTheory.measureReal_nonneg))).trans (g.load _)
  · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    dsimp [Cert.claim,D]
    rw [finsum_copied (fun i : W × C.I => (C.K i.2).mass),
      finsum_copied (fun i => (C.K i).mass)]
    exact le_of_eq (by ring)

end Hop

namespace ACT
variable {G : Grouping A} {s : Spec ι} {M : ℝ}

/-- Horizontally repeat the matrix by expanding its lane index. -/
def Block.repeatOn (B : Block G) (a : R) : Block (G.repeatOn R W) where
  I := B.I
  R := B.R
  J := W × B.J
  x i j := (a,j.1,B.x i j.2)
  y r i := (a,B.y r i)
  z r j := (a,j.1,B.z r j.2)
  C j := B.C j.2
  t := B.t
  D := B.D
  w := B.w
  Rx := B.Rx
  Ry := B.Ry
  χ := B.χ
  fx i j := B.fx i j.2
  fy := B.fy
  fz r j := B.fz r j.2

lemma Block.Valid.repeatOn {B : Block G} (count : Nat.card W ≤ M)
    (g : B.Valid s M) (a : R) :
    (B.repeatOn R W a).Valid s 1 := by
  refine ⟨fun _ _ _ => ⟨rfl,rfl,rfl,g.match_edge ..⟩,g.t_pos,g.t_le,g.w_pos,
    fun _ => g.C_none _,g.D_none,g.w_none,g.Rx_pos,g.Ry_pos,fun _ => g.radius_x _,
    g.radius_y,g.χ_y,g.vert_y,?_,?_,?_,?_,?_,
    fun _ _ => g.fx_cont ..,g.fy_cont,fun _ _ => g.fz_cont ..,
    fun i r j => g.score_eq i r j.2⟩
  · intro i j p hp
    obtain ⟨x,e,h⟩ := g.cover_x i j.2 p hp
    exact ⟨(a,j.1,x),Prod.ext rfl (Prod.ext rfl e),h⟩
  · intro r i p hp
    obtain ⟨y,e,h⟩ := g.cover_y r i p hp
    exact ⟨(a,y),Prod.ext rfl e,h⟩
  · intro r j p hp
    obtain ⟨z,e,h⟩ := g.cover_z r j.2 p hp
    exact ⟨(a,j.1,z),Prod.ext rfl (Prod.ext rfl e),h⟩
  · dsimp [Block.repeatOn]
    rw [Nat.card_prod,Nat.cast_mul,mul_comm (Nat.card W : ℝ),mul_one,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left count (by positivity)).trans g.cols
  · exact fun ⟨j⟩ => g.rows ⟨j.2⟩

lemma Block.claim_repeatOn (B : Block G) (a : R) :
    (B.repeatOn R W a).claim = Nat.card W * B.claim := by
  simp [claim,repeatOn,Nat.card_prod]
  ring

/-- Repetition for ACT. Multiplicity cap was charged in the column requirement. -/
theorem Activates.repeatOn {claim : ℝ} (count : Nat.card W ≤ M)
    (h : Activates A M claim) :
    Activates (A.repeatOn R W) 1 (Nat.card R * Nat.card W * claim) := by
  obtain ⟨C,g,h⟩ := h
  let D : Cert (A.repeatOn R W) :=
    { G := C.G.repeatOn R W
      s := C.s, Key := R × C.Key
      B := fun k => (C.B k.2).repeatOn R W k.1 }
  refine ⟨D,⟨g.range.repeatOn R W,g.spec,g.grouping.repeatOn R W,
    fun k => (g.block _).repeatOn R W count k.1,?_,?_⟩,?_⟩
  · intro a b c i j r i' r' j' he
    exact g.chi a.2 b.2 c.2 i j.2 r i' r' j'.2 he.2.2.2
  · intro a b c i j r i' r' j' he p hp q hq hsum hle
    obtain ⟨ha,hb,hi,hr,hj⟩ := g.select a.2 b.2 c.2 i j.2 r i' r' j'.2
      he.2.2.2 p hp q hq hsum hle
    have : a = c := Prod.ext he.1 ha
    subst a
    exact ⟨rfl,Prod.ext he.2.1 hb,hi,hr,
      heq_of_eq (Prod.ext he.2.2.1 (eq_of_heq hj))⟩
  · apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    dsimp [Cert.claim,D]
    simp_rw [Block.claim_repeatOn]
    rw [← mul_finsum, finsum_copied (fun k => (C.B k).claim)]
    exact le_of_eq (by ring)

end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_RankCircuits_Sharp_Tripods -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Axes for the gates. -/
abbrev Axis := Fin 7

/-- Ray data: line apartments for each ray pair and compatibility
between any choices on *distinct* axes. -/
structure Tripods (S : Scene) where
  ray : Axis → Fin 3 → S.Y
  line : ∀ (i : Axis) (r s : Fin 3), r ≠ s →
    ∃ a : S.Apt ℝ, a.y 1 = ray i r ∧ a.y (-1) = ray i s
  pair : ∀ (i j : Axis), i ≠ j → ∀ (r s r' s' : Fin 3), r ≠ s → r' ≠ s' →
    ∃ (G : Frame S) (x y : G.E), x ≠ 0 ∧ y ≠ 0 ∧
      G.apt.y x = ray i r ∧ G.apt.y (-x) = ray i s ∧
      G.apt.y y = ray j r' ∧ G.apt.y (-y) = ray j s'

end OAI.NumberTheory.RankCircuits.Sharp
end
end
end

/- OAI_NumberTheory_EllipticRank_Star_Spec -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits

/-- Goal of Star construction. -/
def Goal : Prop := scene.ModularPrices

def tip (i : ℕ) (r : Ray) : Grove := Finsupp.single i (Hub.ray r 1)

@[simp] theorem branch_one (i : ℕ) (r s : Ray) : branch i r s 1 = tip i r := by
  norm_num [branch, Hub.line, tip]

@[simp] theorem branch_neg_one (i : ℕ) (r s : Ray) : branch i r s (-1) = tip i s := by
  norm_num [branch, Hub.line, tip]

@[simp] theorem branch_zero (i : ℕ) (r s : Ray) : branch i r s 0 = 0 := by simp [branch]

def tripodsOn (e : Sharp.Axis ↪ ℕ) : Sharp.Tripods scene where
  ray i := tip (e i)
  line i r s h := ⟨⟨_, flat_branch (e i) h⟩, branch_one _ _ _, branch_neg_one _ _ _⟩
  pair i j hij r s r' s' h h' := by
    have p := (flat_branch (e i) h).prod (flat_branch (e j) h')
      (on_branch _ _ _) (on_branch _ _ _)
      (Set.disjoint_singleton.mpr (e.injective.ne hij))
    let E := WithLp 2 (ℝ × ℝ)
    let a : scene.Apt E := ⟨_, p⟩
    let x : E := WithLp.toLp _ (1,0)
    let y : E := WithLp.toLp _ (0,1)
    have hx : x ≠ 0 := fun g => one_ne_zero (congrArg WithLp.fst g : (1:ℝ) = 0)
    have hy : y ≠ 0 := fun g => one_ne_zero (congrArg WithLp.snd g : (1:ℝ) = 0)
    refine ⟨Spectrum.Frame.ofApt a, x, y, hx, hy, ?_⟩
    change a.y x = tip (e i) r ∧ a.y (-x) = tip (e i) s ∧
      a.y y = tip (e j) r' ∧ a.y (-y) = tip (e j) s'
    simp [a, x, y, E, zero_overlay, overlay_zero]

def tripods : Sharp.Tripods scene := tripodsOn ⟨Fin.val, Fin.val_injective⟩

end OAI.NumberTheory.EllipticRank.Star
end
end
end
