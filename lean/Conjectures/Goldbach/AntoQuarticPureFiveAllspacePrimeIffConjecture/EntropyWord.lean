import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Finite Shannon entropy for nonnegative masses, including tables of total mass zero. -/

noncomputable section
open Real Finset

namespace Quartic5.Rank

variable {A B : Type} [Fintype A] [Fintype B]

def table (p : A → ℝ) : ℝ := ∑ a, negMulLog (p a)

lemma table_mul (m : ℝ) (p : A → ℝ) :
    table (fun a => m * p a) = (∑ a, p a) * negMulLog m + m * table p := by
  simp only [table, negMulLog_mul, sum_add_distrib, sum_mul, mul_sum]

lemma table_sum_one {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (a : A) :
    p a ≤ 1 := by
  rw [← hm]
  exact single_le_sum (fun i _ => hp i) (mem_univ a)

lemma table_nonneg {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) :
    0 ≤ table p := by
  exact sum_nonneg fun a _ => negMulLog_nonneg (hp a) (table_sum_one hp hm a)

lemma negMulLog_cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < x → 0 < y) :
    negMulLog x ≤ -x * log y + (y - x) := by
  rcases hx.eq_or_lt with he | he
  · simpa [← he] using hy
  have h := log_le_sub_one_of_pos (div_pos (hz he) he)
  rw [log_div (hz he).ne' he.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h he.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at h'
  unfold negMulLog
  linarith

lemma table_cross {p q : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hz : ∀ a, 0 < p a → 0 < q a) (hm : ∑ a, p a = ∑ a, q a) :
    table p ≤ ∑ a, -p a * log (q a) := by
  have h := sum_le_sum (s := univ) fun a _ => negMulLog_cross (hp a) (hq a) (hz a)
  rwa [sum_add_distrib, sum_sub_distrib, hm, sub_self, add_zero] at h

lemma table_log_card {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) :
    table p ≤ log (Fintype.card A) := by
  have ha : Nonempty A := by
    obtain ⟨a, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hm ▸ one_ne_zero : ∑ a, p a ≠ 0)
    exact ⟨a⟩
  have hpos : 0 < (Fintype.card A : ℝ) := by positivity
  have h := table_cross (q := fun _ : A => (Fintype.card A : ℝ)⁻¹) hp
    (fun _ => (inv_pos.mpr hpos).le) (fun _ _ => inv_pos.mpr hpos)
    (by simp [hm, hpos.ne'])
  simpa only [log_inv, neg_mul_neg, ← sum_mul, hm, one_mul] using h

lemma table_error {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1)
    (a : A) (ha : ∀ b, p b ≤ p a) :
    1 - p a ≤ table p := by
  have hx (b : A) : p b * (1 - p a) ≤ negMulLog (p b) := by
    rcases (hp b).eq_or_lt with he | he
    · simp [← he]
    have hl : 1 - p a ≤ -log (p b) := by
      linarith [log_le_sub_one_of_pos he, ha b]
    unfold negMulLog
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hl he.le
  simpa only [← sum_mul, hm, one_mul, table] using sum_le_sum (s := univ) (fun b _ => hx b)

lemma table_normalize {p : A → ℝ} {m : ℝ} (hm : ∑ a, p a = m) (h : 0 < m) :
    table p = negMulLog m + m * table (fun a => p a / m) := by
  have h' := table_mul m (fun a => p a / m)
  simpa only [mul_div_cancel₀ _ h.ne', ← sum_div, hm, div_self h.ne', one_mul] using h'

lemma table_zero {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 0) :
    p = 0 := by
  funext a
  exact (single_le_sum (s := univ) (f := p) (fun i _ => hp i) (mem_univ a)).trans_eq hm
    |>.antisymm (hp a)

lemma negMulLog_le_table {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    negMulLog (∑ a, p a) ≤ table p := by
  rcases (sum_nonneg (s := univ) (fun a _ => hp a)).eq_or_lt with hm | hm
  · rw [table_zero hp hm.symm]
    simp [table]
  rw [table_normalize rfl hm]
  exact le_add_of_nonneg_right (mul_nonneg hm.le (table_nonneg
    (fun a => div_nonneg (hp a) hm.le) (by rw [← sum_div, div_self hm.ne'])))

lemma table_log_card_add {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    table p ≤ negMulLog (∑ a, p a) + (∑ a, p a) * log (Fintype.card A) := by
  rcases (sum_nonneg (s := univ) (fun a _ => hp a)).eq_or_lt with hm | hm
  · rw [table_zero hp hm.symm]
    simp [table]
  rw [table_normalize rfl hm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (table_log_card
    (fun a => div_nonneg (hp a) hm.le) (by rw [← sum_div, div_self hm.ne'])) hm.le) _

lemma table_error_add {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (a : A) (ha : ∀ b, p b ≤ p a) :
    (∑ b, p b) - p a ≤ table p - negMulLog (∑ b, p b) := by
  rcases (sum_nonneg (s := univ) (fun b _ => hp b)).eq_or_lt with hm | hm
  · rw [table_zero hp hm.symm]
    simp [table]
  rw [table_normalize rfl hm, add_sub_cancel_left]
  have h := table_error (fun b => div_nonneg (hp b) hm.le)
    (by rw [← sum_div, div_self hm.ne']) a (fun b => div_le_div_of_nonneg_right (ha b) hm.le)
  have h' := mul_le_mul_of_nonneg_left h hm.le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hm.ne'] at h'

lemma table_joint {p : A → B → ℝ} (hp : ∀ a b, 0 ≤ p a b)
    (hm : ∑ a, ∑ b, p a b = 1) :
    (∑ a, table (p a)) ≤ table (fun a => ∑ b, p a b) + table (fun b => ∑ a, p a b) := by
  let r := fun a => ∑ b, p a b
  let s := fun b => ∑ a, p a b
  have hr (a) : 0 ≤ r a := sum_nonneg fun b _ => hp a b
  have hs (b) : 0 ≤ s b := sum_nonneg fun a _ => hp a b
  have hm' : ∑ b, s b = 1 := (sum_comm.trans hm)
  have hl (a b) (h : 0 < p a b) : 0 < r a ∧ 0 < s b := by
    exact ⟨h.trans_le (single_le_sum (fun i _ => hp a i) (mem_univ b)),
      h.trans_le (single_le_sum (fun i _ => hp i b) (mem_univ a))⟩
  have ht := table_cross (p := fun t : A × B => p t.1 t.2)
    (q := fun t => r t.1 * s t.2) (fun t => hp _ _) (fun t => mul_nonneg (hr _) (hs _))
    (fun t h => mul_pos (hl _ _ h).1 (hl _ _ h).2)
    (by rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_mul_sum, hm', mul_one])
  have htt (a b) : -p a b * log (r a * s b) =
      -p a b * log (r a) + -p a b * log (s b) := by
    rcases (hp a b).eq_or_lt with he | he
    · simp [← he]
    rw [log_mul (hl _ _ he).1.ne' (hl _ _ he).2.ne', mul_add]
  rw [table, Fintype.sum_prod_type, Fintype.sum_prod_type] at ht
  refine ht.trans_eq ?_
  simp only [htt, sum_add_distrib]
  congr 1
  · simp only [← sum_mul, ← sum_neg_distrib, table, negMulLog_def, r]
  · rw [sum_comm]
    simp only [← sum_mul, ← sum_neg_distrib, table, negMulLog_def, s]

lemma table_joint_add {p : A → B → ℝ} (hp : ∀ a b, 0 ≤ p a b) :
    (∑ a, table (p a)) + negMulLog (∑ a, ∑ b, p a b) ≤
      table (fun a => ∑ b, p a b) + table (fun b => ∑ a, p a b) := by
  let m := ∑ a, ∑ b, p a b
  have hm : 0 ≤ m := sum_nonneg fun a _ => sum_nonneg fun b _ => hp a b
  rcases hm.eq_or_lt with he | he
  · have hp' : p = 0 := by
      have h := table_zero (fun a => sum_nonneg (s := univ) fun b _ => hp a b) he.symm
      exact funext fun a => table_zero (hp a) (congrFun h a)
    simp [hp', table]
  have hs : ∑ b, ∑ a, p a b = m := sum_comm
  have hj := table_joint (fun a b => div_nonneg (hp a b) he.le)
    (by simp only [← sum_div]; exact div_self he.ne')
  simp only [← sum_div] at hj
  have hleft : (∑ a, table (p a)) = negMulLog m +
      m * ∑ a, table (fun b => p a b / m) := by
    have h := table_normalize (p := fun t : A × B => p t.1 t.2)
      (Fintype.sum_prod_type _) he
    simpa only [table, Fintype.sum_prod_type] using h
  rw [hleft, table_normalize (p := fun a => ∑ b, p a b) rfl he,
      table_normalize (p := fun b => ∑ a, p a b) hs he]
  have h := mul_le_mul_of_nonneg_left hj he.le
  rw [mul_add] at h
  change _ + negMulLog m ≤ _
  linarith

section Labels

open MeasureTheory

variable {X Y C D : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype C] [Fintype D]

/-- Measurability of every fibre. The range is given no additional structure. -/
def Label {S : Type} (P : X → S) : Prop := ∀ a, MeasurableSet {x | P x = a}

def pair {S T : Type} (P : X → S) (Q : X → T) : X → S × T := fun x => (P x, Q x)

/-- The first observation determines the second one. -/
def Reads {S T : Type} (P : X → S) (Q : X → T) : Prop :=
  ∀ ⦃x y⦄, P x = P y → Q x = Q y

def mass (μ : Measure X) (P : X → A) (a : A) : ℝ := μ.real {x | P x = a}

def entropy (μ : Measure X) (P : X → A) : ℝ := table (mass μ P)

def given (μ : Measure X) (P : X → A) (R : X → B) : ℝ :=
  entropy μ (pair R P) - entropy μ R

variable {P : X → A} {Q : X → B} {R : X → C} {S : X → D}
  {μ : Measure X} {ν : Measure Y}

section
omit [Fintype A] [Fintype B]

lemma label_of_measurable [MeasurableSpace A] [MeasurableSingletonClass A]
    (hP : Measurable P) : Label P :=
  fun a => hP (measurableSet_singleton a)

lemma Label.pre (hP : Label P) {g : Y → X} (hg : Measurable g) :
    Label (P ∘ g) := fun a => hg (hP a)

lemma Label.pair (hP : Label P) (hQ : Label Q) : Label (pair P Q) := by
  rintro ⟨a,b⟩
  simpa only [Rank.pair, Prod.mk.injEq, Set.ofPred_and] using (hP a).inter (hQ b)

end

lemma Label.event (hP : Label P) (s : Set A) : MeasurableSet (P ⁻¹' s) := by
  have he : P ⁻¹' s = ⋃ a ∈ s, {x | P x = a} := by ext x; simp
  rw [he]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun a _ => hP a

lemma Label.post (hP : Label P) {T : Type} (g : A → T) : Label (g ∘ P) :=
  fun t => hP.event {a | g a = t}

lemma Label.measurable [MeasurableSpace A] (hP : Label P) : Measurable P :=
  fun s _ => hP.event s

section
omit [Fintype A] [Fintype B]

lemma label_const (a : A) : Label (fun _ : X => a) := by
  intro b
  by_cases h : a = b <;> simp [h]

section
omit [MeasurableSpace X] [Fintype C]
lemma Reads.refl (P : X → A) : Reads P P := fun _ _ h => h

lemma Reads.trans (h : Reads P Q) (h' : Reads Q R) : Reads P R :=
  fun _ _ hx => h' (h hx)

lemma Reads.pair (h : Reads P Q) (h' : Reads P R) : Reads P (pair Q R) :=
  fun _ _ hx => Prod.ext (h hx) (h' hx)

lemma reads_fst (P : X → A) (Q : X → B) : Reads (pair P Q) P :=
  fun _ _ hx => congrArg Prod.fst hx

lemma reads_snd (P : X → A) (Q : X → B) : Reads (pair P Q) Q :=
  fun _ _ hx => congrArg Prod.snd hx

lemma reads_post (P : X → A) (g : A → B) : Reads P (g ∘ P) :=
  fun _ _ hx => congrArg g hx

lemma Reads.decoder [Nonempty B] (h : Reads P Q) : ∃ g : A → B, Q = g ∘ P := by
  classical
  let g : A → B := fun a =>
    if e : ∃ x, P x = a then Q e.choose else Classical.arbitrary B
  refine ⟨g, funext fun x => ?_⟩
  have hx : ∃ y, P y = P x := ⟨x,rfl⟩
  simp only [Function.comp_apply, g, dite_eq_left hx]
  exact h hx.choose_spec.symm

end

lemma mass_nonneg (μ : Measure X) (P : X → A) (a : A) : 0 ≤ mass μ P a :=
  measureReal_nonneg

lemma mass_pre {g : Y → X} (hg : MeasurePreserving g ν μ) (hP : Label P) (a : A) :
    mass ν (P ∘ g) a = mass μ P a :=
  hg.measureReal_preimage (hP a).nullMeasurableSet

end

lemma entropy_pre {g : Y → X} (hg : MeasurePreserving g ν μ) (hP : Label P) :
    entropy ν (P ∘ g) = entropy μ P := by
  unfold entropy
  rw [funext (mass_pre hg hP)]

lemma entropy_pair (μ : Measure X) (P : X → A) (Q : X → B) :
    entropy μ (pair P Q) = ∑ a, table (fun b => mass μ (pair P Q) (a,b)) := by
  unfold entropy table
  rw [Fintype.sum_prod_type]

lemma entropy_swap (μ : Measure X) (P : X → A) (Q : X → B) :
    entropy μ (pair P Q) = entropy μ (pair Q P) := by
  unfold entropy table
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨a,b⟩
  simp [mass, pair, and_comm]

lemma entropy_assoc (μ : Measure X) (P : X → A) (Q : X → B) (R : X → C) :
    entropy μ (pair (pair P Q) R) = entropy μ (pair P (pair Q R)) := by
  unfold entropy table
  refine Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ ?_
  rintro ⟨⟨a,b⟩,c⟩
  simp [mass, pair, and_assoc]

lemma entropy_ae {Q' : X → A} (h : P =ᵐ[μ] Q') : entropy μ P = entropy μ Q' := by
  have he : ∀ a, mass μ P a = mass μ Q' a := by
    intro a
    unfold mass Measure.real
    congr 1
    exact measure_congr (by filter_upwards [h] with x hx; simp [hx])
  unfold entropy
  rw [funext he]

lemma entropy_pair_of_reads (μ : Measure X) (h : Reads P Q) :
    entropy μ (pair P Q) = entropy μ P := by
  classical
  rw [entropy_pair]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : ∃ x, P x = a
  · obtain ⟨x,rfl⟩ := he
    unfold table
    rw [sum_eq_single (Q x)]
    · have he : {y | pair P Q y = (P x, Q x)} = {y | P y = P x} := by
        ext y
        simp only [Set.mem_ofPred, pair, Prod.mk.injEq]
        exact ⟨And.left, fun e => ⟨e,h e⟩⟩
      simp only [mass, he]
    · intro b _ hb
      have he : {y | pair P Q y = (P x, b)} = ∅ := by
        ext y
        simp only [Set.mem_ofPred, pair, Prod.mk.injEq, Set.notMem_empty, iff_false]
        exact fun e => hb (e.2.symm.trans (h e.1))
      simp [mass, he]
    · simp
  · have he' : ∀ x, P x ≠ a := not_exists.mp he
    simp [table, mass, pair, he']

variable [IsFiniteMeasure μ]

lemma sum_fiber (μ : Measure X) [IsFiniteMeasure μ] (hP : Label P)
    {s : Set X} (hs : MeasurableSet s) :
    ∑ a, μ.real {x | x ∈ s ∧ P x = a} = μ.real s := by
  let f (a : A) := {x | x ∈ s ∧ P x = a}
  have hd : (↑(univ : Finset A) : Set A).PairwiseDisjoint f := by
    intro a _ b _ h
    exact Set.disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)
  have hm (a : A) (_ : a ∈ univ) : MeasurableSet (f a) := hs.inter (hP a)
  have he : (⋃ a ∈ univ, f a) = s := by ext x; simp [f]
  exact (measureReal_biUnion_finset hd hm).symm.trans (congrArg μ.real he)

omit [Fintype A] in
lemma mass_row (μ : Measure X) [IsFiniteMeasure μ] (hP : Label P) (hQ : Label Q) (a : A) :
    ∑ b, mass μ (pair P Q) (a,b) = mass μ P a := by
  simpa only [mass, pair, Prod.mk.injEq, Set.mem_ofPred] using sum_fiber μ hQ (hP a)

lemma entropy_pair_ge (hP : Label P) (hQ : Label Q) :
    entropy μ P ≤ entropy μ (pair P Q) := by
  rw [entropy_pair]
  refine sum_le_sum (fun a _ => ?_)
  rw [← mass_row μ hP hQ a]
  exact negMulLog_le_table fun _ => mass_nonneg _ _ _

lemma entropy_le_of_reads (hP : Label P) (hQ : Label Q) (h : Reads P Q) :
    entropy μ Q ≤ entropy μ P := by
  rw [← entropy_pair_of_reads μ h, entropy_swap]
  exact entropy_pair_ge hQ hP

lemma entropy_equiv (hP : Label P) (hQ : Label Q) (h : Reads P Q) (h' : Reads Q P) :
    entropy μ P = entropy μ Q :=
  (entropy_le_of_reads hQ hP h').antisymm (entropy_le_of_reads hP hQ h)

lemma given_nonneg (hP : Label P) (hQ : Label Q) :
    0 ≤ given μ P Q := sub_nonneg.mpr (entropy_pair_ge hQ hP)

lemma given_of_reads (μ : Measure X) (h : Reads Q P) : given μ P Q = 0 := by
  rw [given, entropy_pair_of_reads μ h, sub_self]

lemma given_chain (μ : Measure X) (P : X → A) (Q : X → B) (R : X → C) :
    given μ (pair P Q) R = given μ P R + given μ Q (pair R P) := by
  unfold given
  rw [entropy_assoc]
  ring

omit [IsFiniteMeasure μ] in
lemma given_pre {g : Y → X} (hg : MeasurePreserving g ν μ) (hP : Label P) (hQ : Label Q) :
    given ν (P ∘ g) (Q ∘ g) = given μ P Q := by
  change entropy ν (pair Q P ∘ g) - entropy ν (Q ∘ g) = _
  rw [entropy_pre hg (hQ.pair hP), entropy_pre hg hQ]
  rfl

lemma entropy_pair_subadd (hP : Label P) (hQ : Label Q) :
    entropy μ (pair P Q) + negMulLog (μ.real Set.univ) ≤ entropy μ P + entropy μ Q := by
  have h := table_joint_add (p := fun a b => mass μ (pair P Q) (a,b))
    (fun _ _ => mass_nonneg _ _ _)
  have hcol (b : B) : ∑ a, mass μ (pair P Q) (a,b) = mass μ Q b := by
    simpa only [mass, pair, Prod.mk.injEq, and_comm] using mass_row μ hQ hP b
  have hs : ∑ a, mass μ P a = μ.real Set.univ := by
    simpa [mass] using sum_fiber μ hP MeasurableSet.univ
  rw [entropy_pair]
  simpa only [mass_row μ hP hQ, hcol, hs, entropy] using h

lemma given_pair_le (hP : Label P) (hQ : Label Q) (hR : Label R) :
    given μ P (pair R Q) ≤ given μ P R := by
  have h (r : C) :
      table (fun t => mass μ (pair R (pair Q P)) (r,t)) + negMulLog (mass μ R r) ≤
        table (fun b => mass μ (pair R Q) (r,b)) + table (fun a => mass μ (pair R P) (r,a)) := by
    let p : B → A → ℝ := fun b a => mass μ (pair R (pair Q P)) (r,b,a)
    have hr (b : B) : ∑ a, p b a = mass μ (pair R Q) (r,b) := by
      simpa only [p, mass, pair, Prod.mk.injEq, and_assoc] using
        mass_row μ (hR.pair hQ) hP (r,b)
    have hc (a : A) : ∑ b, p b a = mass μ (pair R P) (r,a) := by
      simpa only [p, mass, pair, Prod.mk.injEq, and_assoc, and_comm, and_left_comm] using
        mass_row μ (hR.pair hP) hQ (r,a)
    have ht := table_joint_add (p := p) (fun _ _ => mass_nonneg _ _ _)
    simp only [hr, hc, mass_row μ hR hQ] at ht
    unfold table
    rw [Fintype.sum_prod_type]
    exact ht
  have hh := sum_le_sum (s := univ) (fun r _ => h r)
  rw [sum_add_distrib, sum_add_distrib, ← entropy_pair, ← entropy_pair, ← entropy_pair] at hh
  change _ + entropy μ R ≤ _ at hh
  unfold given
  rw [entropy_assoc]
  linarith

lemma given_mono (hP : Label P) (hQ : Label Q) (hR : Label R) (h : Reads Q R) :
    given μ P Q ≤ given μ P R := by
  have h1 : Reads (pair Q P) (pair (pair R Q) P) :=
    (((reads_fst Q P).trans h).pair (reads_fst Q P)).pair (reads_snd Q P)
  have h2 : Reads (pair (pair R Q) P) (pair Q P) :=
    ((reads_fst _ _).trans (reads_snd _ _)).pair (reads_snd _ _)
  have h3 : Reads Q (pair R Q) := h.pair (Reads.refl Q)
  refine le_trans ?_ (given_pair_le hP hQ hR)
  exact le_of_eq (congrArg₂ (· - ·)
    (entropy_equiv (hQ.pair hP) ((hR.pair hQ).pair hP) h1 h2)
    (entropy_equiv hQ (hR.pair hQ) h3 (reads_snd _ _)))

lemma given_subadd (hP : Label P) (hQ : Label Q) (hR : Label R) :
    given μ (pair P Q) R ≤ given μ P R + given μ Q R := by
  rw [given_chain]
  exact add_le_add_right (given_pair_le hQ hP hR) _

lemma mass_total (μ : Measure X) [IsFiniteMeasure μ] (hP : Label P) :
    ∑ a, mass μ P a = μ.real Set.univ := by
  simpa [mass] using sum_fiber μ hP MeasurableSet.univ

lemma entropy_card_add (hP : Label P) :
    entropy μ P ≤ negMulLog (μ.real Set.univ) + μ.real Set.univ * log (Fintype.card A) := by
  simpa only [mass_total μ hP, entropy] using table_log_card_add (mass_nonneg μ P)

lemma given_card (hP : Label P) (hQ : Label Q) :
    given μ P Q ≤ μ.real Set.univ * log (Fintype.card A) := by
  unfold given
  linarith [entropy_pair_subadd (μ := μ) hQ hP, entropy_card_add (μ := μ) hP]

lemma given_le_given_add (hP : Label P) (hQ : Label Q) (hR : Label R) :
    given μ P R ≤ given μ Q R + given μ P (pair R Q) := by
  rw [← given_chain]
  unfold given
  exact sub_le_sub
    (entropy_le_of_reads (hR.pair (hQ.pair hP)) (hR.pair hP)
      ((reads_fst _ _).pair ((reads_snd _ _).trans (reads_snd _ _)))) le_rfl

lemma given_triangle (hP : Label P) (hQ : Label Q) (hR : Label R) :
    given μ P R ≤ given μ Q R + given μ P Q := by
  exact (given_le_given_add hP hQ hR).trans
    (add_le_add_right (given_mono hP (hR.pair hQ) hQ (reads_snd _ _)) _)

lemma entropy_le_add_given (hP : Label P) (hQ : Label Q) :
    entropy μ P ≤ entropy μ Q + given μ P Q := by
  rw [given, add_sub_cancel, entropy_swap]
  exact entropy_pair_ge hP hQ

lemma entropy_restrict (μ : Measure X) [IsFiniteMeasure μ] (hP : Label P) (Q : X → B) :
    entropy μ (pair Q P) = ∑ b, entropy (μ.restrict {x | Q x = b}) P := by
  rw [entropy_pair]
  refine sum_congr rfl fun b _ => ?_
  unfold entropy table
  refine sum_congr rfl fun a _ => ?_
  unfold mass
  rw [measureReal_restrict_apply (hP a), Set.inter_comm]
  simp only [pair, Prod.mk.injEq, Set.ofPred_and]

lemma given_restrict (μ : Measure X) [IsFiniteMeasure μ]
    (hP : Label P) (hQ : Label Q) (R : X → C) :
    given μ P (pair R Q) = ∑ c, given (μ.restrict {x | R x = c}) P Q := by
  unfold given
  rw [entropy_assoc, entropy_restrict μ (hQ.pair hP), entropy_restrict μ hQ,
    sum_sub_distrib]

omit [IsFiniteMeasure μ] in
lemma given_ae {Q' : X → B} (h : Q =ᵐ[μ] Q') :
    given μ P Q = given μ P Q' := by
  have h' : pair Q P =ᵐ[μ] pair Q' P := by
    filter_upwards [h] with x hx
    simp only [pair, hx]
  rw [given, given, entropy_ae h, entropy_ae h']

lemma label_ne {P' : X → A} (hP : Label P) (hP' : Label P') :
    MeasurableSet {x | P x ≠ P' x} :=
  (hP.pair hP').event {p | p.1 ≠ p.2}

lemma exists_decoder [Nonempty A] (hP : Label P) (hQ : Label Q) :
    ∃ g : B → A, μ.real {x | P x ≠ g (Q x)} ≤ given μ P Q := by
  classical
  let p (b : B) (a : A) := mass μ (pair Q P) (b,a)
  choose g _ hg using fun b => exists_max_image univ (p b) univ_nonempty
  have h (b : B) :
      μ.real {x | P x ≠ g (Q x) ∧ Q x = b} ≤ table (p b) - negMulLog (mass μ Q b) := by
    have ht := table_error_add (p := p b) (fun _ => mass_nonneg _ _ _)
      (g b) (fun a => hg b a (mem_univ a))
    have hm : ∑ a, p b a = mass μ Q b := mass_row μ hQ hP b
    rw [hm] at ht
    refine le_trans (le_of_eq ?_) ht
    have hs : {x | P x ≠ g (Q x) ∧ Q x = b} =
        {x | Q x = b} \ {x | pair Q P x = (b,g b)} := by
      ext x
      simp only [pair, Prod.mk.injEq, Set.mem_sdiff, Set.mem_ofPred]
      by_cases hx : Q x = b <;> simp [hx]
    rw [hs]
    exact measureReal_sdiff (fun _ e => (Prod.mk.inj e).1) ((hQ.pair hP) _)
  refine ⟨g, ?_⟩
  have hl := sum_le_sum (s := univ) fun b _ => h b
  rw [sum_sub_distrib] at hl
  rw [given, entropy_pair]
  exact (sum_fiber μ hQ (label_ne hP (hQ.post g))).symm.trans_le hl

end Labels

section Probability

open MeasureTheory

variable {X C : Type} [MeasurableSpace X] [Fintype C]
  {μ : Measure X} [IsProbabilityMeasure μ] {P : X → A} {Q : X → B}

lemma entropy_nonneg (hP : Label P) : 0 ≤ entropy μ P := by
  exact table_nonneg (mass_nonneg _ _) ((mass_total μ hP).trans probReal_univ)

lemma entropy_log_card (hP : Label P) :
    entropy μ P ≤ log (Fintype.card A) :=
  table_log_card (mass_nonneg _ _) ((mass_total μ hP).trans probReal_univ)

lemma entropy_subadd (hP : Label P) (hQ : Label Q) :
    entropy μ (pair P Q) ≤ entropy μ P + entropy μ Q := by
  simpa only [probReal_univ, negMulLog_one, add_zero] using
    entropy_pair_subadd (μ := μ) hP hQ

lemma given_le_entropy (hP : Label P) (hQ : Label Q) :
    given μ P Q ≤ entropy μ P := by
  unfold given
  linarith [entropy_subadd (μ := μ) hQ hP]

lemma entropy_unit (μ : Measure X) [IsProbabilityMeasure μ] :
    entropy μ (fun _ : X => ()) = 0 := by
  simpa using (entropy_log_card (μ := μ) (label_const (X := X) ())).antisymm
    (by simpa using entropy_nonneg (μ := μ) (label_const (X := X) ()))

def errCost (A : Type) [Fintype A] (d : ℝ) : ℝ :=
  negMulLog d + negMulLog (1-d) + d * log (Fintype.card A)

lemma errCost_continuous (A : Type) [Fintype A] : Continuous (errCost A) := by
  unfold errCost
  fun_prop

@[simp] lemma errCost_zero (A : Type) [Fintype A] : errCost A 0 = 0 := by
  simp [errCost]

lemma entropy_event {E : X → Bool} (hE : Label E) :
    entropy μ E = negMulLog (mass μ E true) + negMulLog (1 - mass μ E true) := by
  have hs := mass_total μ hE
  rw [Fintype.sum_bool, probReal_univ] at hs
  have he : 1 - mass μ E true = mass μ E false := by linarith
  simp [entropy, table, he]

lemma given_discrepancy {Q' : X → B} (hP : Label P) (hQ : Label Q) (hQ' : Label Q') :
    given μ P Q' ≤ given μ P Q + errCost A (μ.real {x | Q x ≠ Q' x}) := by
  classical
  let E : X → Bool := fun x => decide (Q x ≠ Q' x)
  have hE : Label E := (hQ.pair hQ').post (fun t => decide (t.1 ≠ t.2))
  let m (b : Bool) := μ.restrict {x | E x = b}
  have hgood : Q =ᵐ[m false] Q' := by
    filter_upwards [ae_restrict_mem (hE false)] with x hx
    simpa [E] using hx
  have hsplit (R : X → B) (hR : Label R) :
      given μ P (pair E R) = given (m true) P R + given (m false) P R := by
    rw [given_restrict μ hP hR, Fintype.sum_bool]
  have h1 : given μ P Q' ≤ entropy μ E + given μ P (pair E Q') := by
    have h := given_le_given_add (μ := μ) hP hE hQ'
    have h' := given_mono (μ := μ) hP (hE.pair hQ') (hQ'.pair hE)
      ((reads_snd _ _).pair (reads_fst _ _))
    have h'' := given_mono (μ := μ) hP (hQ'.pair hE) (hE.pair hQ')
      ((reads_snd _ _).pair (reads_fst _ _))
    linarith [given_le_entropy (μ := μ) hE hQ']
  have h2 : given (m false) P Q' ≤ given μ P Q := by
    rw [← given_ae hgood]
    have h := given_mono (μ := μ) hP (hE.pair hQ) hQ (reads_snd _ _)
    rw [hsplit Q hQ] at h
    exact le_trans (le_add_of_nonneg_left (given_nonneg hP hQ)) h
  have h3 : given (m true) P Q' ≤ mass μ E true * log (Fintype.card A) := by
    simpa only [m, measureReal_restrict_apply_univ, mass] using
      given_card (μ := m true) hP hQ'
  have hm : μ.real {x | Q x ≠ Q' x} = mass μ E true := by simp [mass, E]
  rw [hsplit Q' hQ', entropy_event hE] at h1
  rw [hm, errCost]
  linarith

lemma given_fano {P' : X → A} (hP : Label P) (hP' : Label P') :
    given μ P P' ≤ errCost A (μ.real {x | P x ≠ P' x}) := by
  simpa only [given_of_reads μ (Reads.refl P), zero_add] using
    given_discrepancy (μ := μ) hP hP hP'

lemma entropy_decode {P' : X → A} (hP : Label P) (hP' : Label P') :
    entropy μ P ≤ entropy μ P' + errCost A (μ.real {x | P x ≠ P' x}) :=
  (entropy_le_add_given hP hP').trans (add_le_add_right (given_fano hP hP') _)

end Probability

end Quartic5.Rank

end
end

section

/-! Block labels and finite-observation rates. The logarithm in entropy is natural.
The rate is the infimum of the length-n entropy divided by n over all positive n.
The limit theorem requires a probability measure, a measure-preserving map and a
finite label with measurable fibres. No generating or invertibility hypothesis is used. -/

noncomputable section
open Real Finset MeasureTheory Filter
open scoped Topology

namespace Quartic5.Rank

variable {A B C X : Type}

def block (P : ℕ → X → A) (n : ℕ) : X → Fin n → A :=
  fun x i => P i.val x

def word (S : X → X) (P : X → A) (n : ℕ) : X → Fin n → A :=
  block (fun i => P ∘ S^[i]) n

lemma reads_block {P : ℕ → X → A} {Q : X → B} {n : ℕ}
    (h : ∀ i < n, Reads Q (P i)) : Reads Q (block P n) :=
  fun _ _ he => funext fun i => h i.val i.isLt he

lemma block_reads (P : ℕ → X → A) {i n : ℕ} (hi : i < n) : Reads (block P n) (P i) :=
  fun _ _ h => congrFun h ⟨i,hi⟩

lemma word_reads (S : X → X) (P : X → A) {i n : ℕ} (hi : i < n) :
    Reads (word S P n) (P ∘ S^[i]) :=
  block_reads (fun i => P ∘ S^[i]) hi

lemma block_reads_block (P : ℕ → X → A) {m n : ℕ} (h : m ≤ n) :
    Reads (block P n) (block P m) :=
  reads_block fun _ hi => block_reads P (lt_of_lt_of_le hi h)

lemma word_reads_word (S : X → X) (P : X → A) {m n : ℕ} (h : m ≤ n) :
    Reads (word S P n) (word S P m) :=
  block_reads_block (fun i => P ∘ S^[i]) h

lemma Reads.pre {P : X → A} {Q : X → B} (h : Reads P Q) {Y : Type} (g : Y → X) :
    Reads (P ∘ g) (Q ∘ g) := fun _ _ e => h e

lemma Reads.words {P : X → A} {Q : X → B} (h : Reads P Q) (S : X → X) (n : ℕ) :
    Reads (word S P n) (word S Q n) :=
  reads_block fun _ hi => (word_reads S P hi).trans (h.pre _)

lemma reads_shift (S : X → X) (P : X → A) {k m n : ℕ} (h : m + n ≤ k) :
    Reads (word S P k) (word S P n ∘ S^[m]) := by
  intro x y he
  ext i
  have hh := word_reads S P (show i.val + m < k by omega) he
  simpa only [word, block, Function.comp_apply, Function.iterate_add_apply] using hh

lemma word_one_reads (S : X → X) (P : X → A) : Reads (word S P 1) P :=
  fun _ _ h => congrFun h 0

lemma reads_word_one (S : X → X) (P : X → A) : Reads P (word S P 1) := by
  intro x y h
  ext i
  have hi : i.val = 0 := by omega
  simpa only [word, block, hi, Function.iterate_zero, Function.comp_apply, id_eq] using h

variable [MeasurableSpace X]

lemma label_block {P : ℕ → X → A} {n : ℕ} (hP : ∀ i < n, Label (P i)) :
    Label (block P n) := by
  intro a
  have he : {x | block P n x = a} = ⋂ i : Fin n, {x | P i.val x = a i} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter, block, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => hP i.val i.isLt (a i)

lemma Label.word {S : X → X} {P : X → A} (hP : Label P) (hS : Measurable S) (n : ℕ) :
    Label (word S P n) :=
  label_block fun i _ => hP.pre (hS.iterate i)

variable [Fintype A] [Fintype B] [Fintype C]

/-- The positive-length infimum. Its equality to the limit is proved in rate_tendsto. -/
def rate (μ : Measure X) (S : X → X) (P : X → A) : ℝ :=
  sInf ((fun n : ℕ => entropy μ (word S P n) / n) '' Set.Ici 1)

variable {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X}

lemma entropy_block_zero (μ : Measure X) [IsProbabilityMeasure μ] (P : ℕ → X → A) :
    entropy μ (block P 0) = 0 := by
  have hP : Label (block P 0) := label_block fun _ hi => (Nat.not_lt_zero _ hi).elim
  rw [← entropy_unit μ]
  exact entropy_equiv hP (label_const _) (fun _ _ _ => rfl)
    (fun _ _ _ => funext fun i => Fin.elim0 i)

lemma entropy_word_zero (μ : Measure X) [IsProbabilityMeasure μ] (S : X → X) (P : X → A) :
    entropy μ (word S P 0) = 0 := entropy_block_zero μ _

lemma entropy_word_one {P : X → A} (hS : Measurable S) (hP : Label P) :
    entropy μ (word S P 1) = entropy μ P :=
  entropy_equiv (hP.word hS 1) hP (word_one_reads _ _) (reads_word_one _ _)

omit [MeasurableSpace X] [Fintype A] in
lemma block_succ_equiv (P : ℕ → X → A) (n : ℕ) :
    Reads (block P (n+1)) (pair (block P n) (P n)) ∧
    Reads (pair (block P n) (P n)) (block P (n+1)) := by
  refine ⟨(block_reads_block P n.le_succ).pair (block_reads P n.lt_succ_self), ?_⟩
  refine reads_block fun i hi => ?_
  by_cases he : i = n
  · subst i
    exact reads_snd _ _
  exact (reads_fst _ _).trans (block_reads P (show i < n by omega))

lemma entropy_block_succ {P : ℕ → X → A} {n : ℕ} (hP : ∀ i < n+1, Label (P i)) :
    entropy μ (block P (n+1)) = entropy μ (pair (block P n) (P n)) :=
  entropy_equiv (label_block hP)
    ((label_block (n := n) fun i hi => hP i (Nat.lt_succ_of_lt hi)).pair (hP n n.lt_succ_self))
    (block_succ_equiv P n).1 (block_succ_equiv P n).2

lemma entropy_word_succ {P : X → A} (hS : Measurable S) (hP : Label P) (n : ℕ) :
    entropy μ (word S P (n+1)) =
      entropy μ (word S P n) + given μ (P ∘ S^[n]) (word S P n) := by
  rw [given, add_sub_cancel]
  exact entropy_block_succ fun i _ => hP.pre (hS.iterate i)

lemma given_block_succ {P : ℕ → X → A} {Q : X → B} {n : ℕ}
    (hP : ∀ i < n+1, Label (P i)) (hQ : Label Q) :
    given μ (block P (n+1)) Q = given μ (pair (block P n) (P n)) Q := by
  have hs := block_succ_equiv P n
  have hl : Label (pair (block P n) (P n)) :=
    (label_block fun i hi => hP i (Nat.lt_succ_of_lt hi)).pair (hP n n.lt_succ_self)
  unfold given
  refine congrArg (· - entropy μ Q) ?_
  exact entropy_equiv (hQ.pair (label_block hP)) (hQ.pair hl)
    ((reads_fst _ _).pair ((reads_snd _ _).trans hs.1))
    ((reads_fst _ _).pair ((reads_snd _ _).trans hs.2))

lemma given_block_le {P : ℕ → X → A} {Q : X → B} {n : ℕ}
    (hP : ∀ i < n, Label (P i)) (hQ : Label Q) :
    given μ (block P n) Q ≤ ∑ i ∈ range n, given μ (P i) Q := by
  induction n with
  | zero =>
    rw [given_of_reads μ (show Reads Q (block P 0) from
      fun _ _ _ => funext fun i => Fin.elim0 i)]
    simp
  | succ n ih =>
    have hP' : ∀ i < n, Label (P i) := fun i hi => hP i (Nat.lt_succ_of_lt hi)
    rw [given_block_succ hP hQ, sum_range_succ]
    exact (given_subadd (label_block hP') (hP n n.lt_succ_self) hQ).trans
      (add_le_add_left (ih hP') _)

lemma entropy_block_le {P : ℕ → X → A} {n : ℕ} (hP : ∀ i < n, Label (P i)) :
    entropy μ (block P n) ≤ ∑ i ∈ range n, entropy μ (P i) := by
  induction n with
  | zero => simp [entropy_block_zero]
  | succ n ih =>
    have hP' : ∀ i < n, Label (P i) := fun i hi => hP i (Nat.lt_succ_of_lt hi)
    rw [entropy_block_succ hP, sum_range_succ]
    exact (entropy_subadd (label_block hP') (hP n n.lt_succ_self)).trans
      (add_le_add_left (ih hP') _)

lemma entropy_word_add {P : X → A} (hS : Measurable S) (hP : Label P) (m n : ℕ) :
    entropy μ (word S P (m+n)) =
      entropy μ (pair (word S P m) (word S P n ∘ S^[m])) := by
  refine entropy_equiv (hP.word hS _) ((hP.word hS _).pair ((hP.word hS _).pre (hS.iterate _)))
    ((word_reads_word _ _ (Nat.le_add_right _ _)).pair (reads_shift _ _ le_rfl)) ?_
  refine reads_block fun i hi => ?_
  by_cases he : i < m
  · exact (reads_fst _ _).trans (word_reads S P he)
  intro x y hx
  have hh := congrFun (congrArg Prod.snd hx : (word S P n ∘ S^[m]) x =
    (word S P n ∘ S^[m]) y) ⟨i-m, by omega⟩
  have hi' : i - m + m = i := by omega
  simpa only [pair, word, block, Function.comp_apply, ← Function.iterate_add_apply, hi'] using hh

lemma entropy_word_subadd {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) :
    Subadditive (fun n => entropy μ (word S P n)) := by
  intro m n
  dsimp only
  rw [entropy_word_add hS.measurable hP]
  have h := entropy_subadd (μ := μ) (hP.word hS.measurable m)
    ((hP.word hS.measurable n).pre (hS.iterate m).measurable)
  rwa [entropy_pre (hS.iterate m) (hP.word hS.measurable n)] at h

lemma entropy_word_bdd {P : X → A} (hS : Measurable S) (hP : Label P) :
    BddBelow (Set.range fun n => entropy μ (word S P n) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (entropy_nonneg (hP.word hS n)) (Nat.cast_nonneg n)

lemma rate_tendsto {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) :
    Tendsto (fun n : ℕ => entropy μ (word S P n) / n) atTop (𝓝 (rate μ S P)) := by
  have h := (entropy_word_subadd hS hP).tendsto_lim (entropy_word_bdd hS.measurable hP)
  rwa [Subadditive.lim] at h

lemma rate_le_div {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    {n : ℕ} (hn : n ≠ 0) : rate μ S P ≤ entropy μ (word S P n) / n := by
  have h := (entropy_word_subadd hS hP).lim_le_div (entropy_word_bdd hS.measurable hP) hn
  rwa [Subadditive.lim] at h

lemma rate_nonneg {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) :
    0 ≤ rate μ S P :=
  ge_of_tendsto (rate_tendsto hS hP) (Eventually.of_forall
    (fun n => div_nonneg (entropy_nonneg (hP.word hS.measurable n)) (Nat.cast_nonneg n)))

lemma rate_le_entropy {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) :
    rate μ S P ≤ entropy μ P := by
  simpa only [entropy_word_one hS.measurable hP, Nat.cast_one, div_one] using
    rate_le_div hS hP (n := 1) one_ne_zero

lemma rate_mul_le {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) (n : ℕ) :
    n * rate μ S P ≤ entropy μ (word S P n) := by
  by_cases h : n = 0
  · subst n
    rw [Nat.cast_zero, zero_mul, entropy_word_zero]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp (rate_le_div hS hP h)

lemma rate_le_of_linear {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    {u v : ℝ} (h : ∀ n : ℕ, entropy μ (word S P n) ≤ u + n * v) : rate μ S P ≤ v := by
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (u / (rate μ S P - v))
  have hh := (div_lt_iff₀ (sub_pos.mpr he)).mp hn
  linarith [rate_mul_le hS hP n, h n]

lemma given_word_step_le {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    {m n : ℕ} (h : m ≤ n) :
    given μ (P ∘ S^[n]) (word S P n) ≤ given μ (P ∘ S^[m]) (word S P m) := by
  have hr := reads_shift S P (k := n) (m := n-m) (n := m) (by omega)
  have hm := hS.iterate (n-m)
  have he : P ∘ S^[n] = (P ∘ S^[m]) ∘ S^[n-m] := by
    rw [Function.comp_assoc, ← Function.iterate_add, Nat.add_sub_of_le h]
  rw [he, ← given_pre hm (hP.pre (hS.iterate m).measurable) (hP.word hS.measurable m)]
  exact given_mono ((hP.pre (hS.iterate m).measurable).pre hm.measurable)
    (hP.word hS.measurable n) ((hP.word hS.measurable m).pre hm.measurable) hr

lemma entropy_word_step_bound {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    (m n : ℕ) :
    entropy μ (word S P (m+n)) ≤
      entropy μ (word S P m) + n * given μ (P ∘ S^[m]) (word S P m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, entropy_word_succ hS.measurable hP, Nat.cast_succ, add_mul, one_mul,
      ← add_assoc]
    exact add_le_add ih (given_word_step_le hS hP (Nat.le_add_right m n))

lemma rate_le_word_step {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P) (m : ℕ) :
    rate μ S P ≤ given μ (P ∘ S^[m]) (word S P m) := by
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (entropy μ (word S P m) /
    (rate μ S P - given μ (P ∘ S^[m]) (word S P m)))
  have hh := (div_lt_iff₀ (sub_pos.mpr he)).mp hn
  have h0 := rate_mul_le hS hP (m+n)
  rw [Nat.cast_add, add_mul] at h0
  linarith [entropy_word_step_bound hS hP m n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (rate_nonneg hS hP)]

lemma entropy_word_step_lower {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    (m n : ℕ) :
    entropy μ (word S P m) + n * rate μ S P ≤ entropy μ (word S P (m+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, entropy_word_succ hS.measurable hP, Nat.cast_succ, add_mul, one_mul,
      ← add_assoc]
    exact add_le_add ih (rate_le_word_step hS hP _)

lemma given_word_step_lower {P : X → A} (hS : MeasurePreserving S μ μ) (hP : Label P)
    (m n : ℕ) : n * rate μ S P ≤ given μ (word S P n ∘ S^[m]) (word S P m) := by
  rw [given, ← entropy_word_add hS.measurable hP, le_sub_iff_add_le, add_comm]
  exact entropy_word_step_lower hS hP m n

lemma entropy_word_pair {P : X → A} {Q : X → B}
    (hS : Measurable S) (hP : Label P) (hQ : Label Q) (n : ℕ) :
    entropy μ (word S (pair P Q) n) = entropy μ (pair (word S P n) (word S Q n)) := by
  refine entropy_equiv ((hP.pair hQ).word hS _) ((hP.word hS _).pair (hQ.word hS _))
    (((reads_fst P Q).words S n).pair ((reads_snd P Q).words S n)) ?_
  refine reads_block fun i hi => ?_
  exact ((reads_fst _ _).trans (word_reads S P hi)).pair
    ((reads_snd _ _).trans (word_reads S Q hi))

lemma rate_pair_le {P : X → A} {Q : X → B}
    (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q) :
    rate μ S (pair P Q) ≤ rate μ S P + rate μ S Q := by
  refine le_of_tendsto_of_tendsto (rate_tendsto hS (hP.pair hQ))
    ((rate_tendsto hS hP).add (rate_tendsto hS hQ)) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [entropy_word_pair hS.measurable hP hQ, ← add_div]
  exact div_le_div_of_nonneg_right (entropy_subadd (hP.word hS.measurable n)
    (hQ.word hS.measurable n)) (Nat.cast_nonneg n)

lemma rate_mono {P : X → A} {Q : X → B} (hS : MeasurePreserving S μ μ)
    (hP : Label P) (hQ : Label Q) (h : Reads P Q) : rate μ S Q ≤ rate μ S P := by
  refine le_of_tendsto_of_tendsto (rate_tendsto hS hQ) (rate_tendsto hS hP)
    (Eventually.of_forall fun n => ?_)
  exact div_le_div_of_nonneg_right
    (entropy_le_of_reads (hP.word hS.measurable n) (hQ.word hS.measurable n) (h.words S n))
    (Nat.cast_nonneg n)

lemma rate_iterate {P : X → A} (hS : MeasurePreserving S μ μ)
    (hP : Label P) {k : ℕ} (hk : 0 < k) : rate μ S^[k] P ≤ k * rate μ S P := by
  have hh : Tendsto (fun n : ℕ => n*k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
  have ht := (rate_tendsto hS hP).comp hh
  refine le_of_tendsto_of_tendsto (rate_tendsto (hS.iterate k) hP)
    (ht.const_mul (k : ℝ)) (Eventually.of_forall fun n => ?_)
  change entropy μ (word S^[k] P n) / n ≤
    (k : ℝ) * (entropy μ (word S P (n*k)) / (↑(n*k) : ℝ))
  rw [Nat.cast_mul, ← div_div, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
  refine div_le_div_of_nonneg_right (entropy_le_of_reads
    (hP.word hS.measurable _) (hP.word (hS.iterate k).measurable _) ?_) (Nat.cast_nonneg n)
  refine reads_block fun i hi => ?_
  rw [← Function.iterate_mul, Nat.mul_comm]
  exact word_reads S P (Nat.mul_lt_mul_of_pos_left hi hk)

omit [IsProbabilityMeasure μ] in
lemma rate_pre_commute {T : X → X} {P : X → A} (hT : MeasurePreserving T μ μ)
    (hS : Measurable S) (hP : Label P) (h : Function.Commute T S) :
    rate μ S (P ∘ T) = rate μ S P := by
  have he (n : ℕ) : word S (P ∘ T) n = word S P n ∘ T := by
    funext x i
    exact congrArg P (h.iterate_right i.val x)
  unfold rate
  simp only [he, entropy_pre hT (hP.word hS _)]

lemma entropy_past_transfer {P : X → A} {Q : X → B}
    (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q) (m n : ℕ) :
    entropy μ (word S P n) + n * rate μ S Q ≤
      entropy μ (word S (pair P Q) n) + given μ (word S P n ∘ S^[m]) (word S Q m) := by
  have hm := hS.iterate m
  have hp := hP.word hS.measurable n
  have hq := hQ.word hS.measurable n
  have h := (given_word_step_lower hS hQ m n).trans
    (given_triangle (hq.pre hm.measurable) (hp.pre hm.measurable) (hQ.word hS.measurable m))
  rw [given_pre hm hq hp] at h
  change _ ≤ _ + (entropy μ (pair (word S P n) (word S Q n)) - entropy μ (word S P n)) at h
  rw [entropy_word_pair hS.measurable hP hQ]
  linarith

lemma entropy_past_upper {P : X → A} {Q : X → B}
    (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q) (m n : ℕ) :
    entropy μ (word S (pair P Q) n) ≤
      entropy μ (word S Q (m+n)) + n * given μ (P ∘ S^[m]) (word S Q m) := by
  let U : ℕ → X → A := fun i => (P ∘ S^[i]) ∘ S^[m]
  let B' := word S Q (m+n)
  have hB : Label B' := hQ.word hS.measurable _
  have hU (i) : Label (U i) :=
    (hP.pre (hS.iterate i).measurable).pre (hS.iterate m).measurable
  have hu : Label (block U n) := label_block fun i _ => hU i
  have he : entropy μ (word S (pair P Q) n) ≤ entropy μ (pair B' (block U n)) := by
    rw [entropy_word_pair hS.measurable hP hQ, ← entropy_pre (hS.iterate m)
      ((hP.word hS.measurable n).pair (hQ.word hS.measurable n))]
    refine entropy_le_of_reads (hB.pair hu)
      (((hP.word hS.measurable n).pair (hQ.word hS.measurable n)).pre
        (hS.iterate m).measurable) ?_
    exact (reads_snd _ _).pair ((reads_fst _ _).trans (reads_shift _ _ le_rfl))
  have hi (i : ℕ) (hi : i < n) :
      given μ (U i) B' ≤ given μ (P ∘ S^[m]) (word S Q m) := by
    have he' : U i = (P ∘ S^[m]) ∘ S^[i] := by
      unfold U
      rw [Function.comp_assoc, Function.comp_assoc, ← Function.iterate_add,
        ← Function.iterate_add, Nat.add_comm]
    refine le_trans (given_mono (hU i) hB
      ((hQ.word hS.measurable m).pre (hS.iterate i).measurable)
      (reads_shift S Q (show i + m ≤ m+n by omega))) ?_
    rw [he', given_pre (hS.iterate i) (hP.pre (hS.iterate m).measurable)
      (hQ.word hS.measurable m)]
  have h := (given_block_le (μ := μ) (n := n) (fun i _ => hU i) hB).trans
    (sum_le_sum fun i h => hi i (mem_range.mp h))
  rw [sum_const, card_range, nsmul_eq_mul, given] at h
  change _ ≤ entropy μ B' + _
  linarith

/-- Recovery of every finite observation from increasingly remote finite pasts. -/
lemma rate_zero_of_past {P : X → A} {Q : X → B}
    (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q)
    (h : ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ m : ℕ, given μ (word S P n ∘ S^[m]) (word S Q m) < δ) :
    rate μ S P = 0 := by
  have hlo (n : ℕ) : entropy μ (word S P n) + n * rate μ S Q ≤
      entropy μ (word S (pair P Q) n) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨m,hm⟩ := h n δ hδ
    exact (entropy_past_transfer hS hP hQ m n).trans (add_le_add_right hm.le _)
  refine le_antisymm ?_ (rate_nonneg hS hP)
  by_contra! he
  obtain ⟨m,hm⟩ := h 1 _ (half_pos he)
  have hm' : given μ (P ∘ S^[m]) (word S Q m) < rate μ S P / 2 := by
    have h2 : given μ (P ∘ S^[m]) (word S Q m) ≤
        given μ (word S P 1 ∘ S^[m]) (word S Q m) := by
      unfold given
      exact sub_le_sub (entropy_le_of_reads
        ((hQ.word hS.measurable m).pair ((hP.word hS.measurable 1).pre
          (hS.iterate m).measurable))
        ((hQ.word hS.measurable m).pair (hP.pre (hS.iterate m).measurable))
        ((reads_fst _ _).pair ((reads_snd _ _).trans ((word_one_reads S P).pre _)))) le_rfl
    exact h2.trans_lt hm
  have hrate : rate μ S P + rate μ S Q ≤ rate μ S (pair P Q) := by
    refine le_of_tendsto_of_tendsto ((rate_tendsto hS hP).add tendsto_const_nhds)
      (rate_tendsto hS (hP.pair hQ)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h' := div_le_div_of_nonneg_right (hlo n) (Nat.cast_nonneg (α := ℝ) n)
    rwa [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)] at h'
  have hup (n : ℕ) : entropy μ (word S (pair P Q) n) ≤
      entropy μ (word S Q m) + n * (rate μ S Q + rate μ S P / 2) +
        (entropy μ (word S Q n) - n * rate μ S Q) := by
    have hu := entropy_past_upper hS hP hQ m n
    have hs := entropy_word_subadd hS hQ m n
    dsimp only at hs
    linarith [mul_le_mul_of_nonneg_left hm'.le (Nat.cast_nonneg (α := ℝ) n)]
  have hh : rate μ S (pair P Q) ≤ rate μ S Q + rate μ S P / 2 := by
    have ht := (tendsto_const_nhds (x := entropy μ (word S Q m))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hb := (ht.add (rate_tendsto hS hQ)).add (tendsto_const_nhds (x := rate μ S P / 2))
    rw [zero_add] at hb
    refine le_of_tendsto_of_tendsto (rate_tendsto hS (hP.pair hQ)) hb ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h' := div_le_div_of_nonneg_right (hup n) (Nat.cast_nonneg (α := ℝ) n)
    rw [add_div, add_div, sub_div,
      mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)] at h'
    linarith
  linarith

end Quartic5.Rank

end
end

section

/-! Finite information chains and recovery in probability. The conditioning labels
used in all inequalities are finite. No disintegration theorem occurs here. -/

noncomputable section
open Real Finset MeasureTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank

variable {X Y A B C D : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X}
  {P : X → A} {Q : X → B} {R : X → C} {U : X → D}

lemma given_le_of_reads (hP : Label P) (hQ : Label Q) (hR : Label R) (h : Reads P Q) :
    given μ Q R ≤ given μ P R := by
  unfold given
  exact sub_le_sub (entropy_le_of_reads (hR.pair hP) (hR.pair hQ)
    ((reads_fst _ _).pair ((reads_snd _ _).trans h))) le_rfl

lemma given_reads_chain (hP : Label P) (hQ : Label Q) (hR : Label R) (h : Reads P Q) :
    given μ P R = given μ Q R + given μ P (pair R Q) := by
  rw [← given_chain]
  exact (given_le_of_reads (hQ.pair hP) hP hR (reads_snd _ _)).antisymm
    (given_le_of_reads hP (hQ.pair hP) hR (h.pair (Reads.refl P)))

lemma info_transfer (hP : Label P) (hQ : Label Q) (hR : Label R) (hU : Label U)
    (hpq : Reads P Q) (hur : Reads U R) :
    given μ Q R - given μ Q U ≤ given μ P R - given μ P U := by
  rw [given_reads_chain hP hQ hR hpq, given_reads_chain hP hQ hU hpq]
  have h := given_mono (μ := μ) hP (hU.pair hQ) (hR.pair hQ)
    (((reads_fst _ _).trans hur).pair (reads_snd _ _))
  linarith

lemma info_word_bound (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q)
    (n : ℕ) :
    ∑ i ∈ range n, (given μ (P ∘ S^[i]) (word S Q (i+1)) -
      given μ (P ∘ S^[i]) (word S Q (i+2))) ≤ entropy μ (word S P n) := by
  let G (i : ℕ) := given μ (word S P n) (word S Q (i+1))
  have hl (i : ℕ) (hi : i ∈ range n) :
      given μ (P ∘ S^[i]) (word S Q (i+1)) - given μ (P ∘ S^[i]) (word S Q (i+2))
        ≤ G i - G (i+1) :=
    info_transfer (hP.word hS.measurable n) (hP.pre (hS.iterate i).measurable)
      (hQ.word hS.measurable _) (hQ.word hS.measurable _) (word_reads S P (mem_range.mp hi))
      (word_reads_word S Q (Nat.le_succ _))
  refine (sum_le_sum hl).trans ?_
  rw [sum_range_sub' G]
  exact (sub_le_self _ (given_nonneg (hP.word hS.measurable _) (hQ.word hS.measurable _))).trans
    (given_le_entropy (hP.word hS.measurable _) (hQ.word hS.measurable _))

lemma exists_low_step (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, given μ (P ∘ S^[n]) (word S Q (n+1)) <
      rate μ S P + given μ P (Q ∘ S) + δ := by
  have h2 (i : ℕ) :
      given μ (P ∘ S^[i]) (word S Q (i+2)) ≤ given μ P (Q ∘ S) := by
    have hr : Reads (word S Q (i+2)) ((Q ∘ S) ∘ S^[i]) := by
      simpa only [Function.comp_assoc, ← Function.iterate_succ'] using
        word_reads S Q (show i+1 < i+2 by omega)
    have hm := hS.iterate i
    rw [← given_pre hm hP (hQ.pre hS.measurable)]
    exact given_mono (hP.pre hm.measurable) (hQ.word hS.measurable _)
      ((hQ.pre hS.measurable).pre hm.measurable) hr
  by_contra! he
  have hh (n : ℕ) : n * (rate μ S P + δ) ≤ entropy μ (word S P n) := by
    refine le_trans ?_ (info_word_bound hS hP hQ n)
    have hh' : (n : ℝ) * (rate μ S P + δ) = ∑ _ ∈ range n, (rate μ S P + δ) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [hh']
    exact sum_le_sum fun i _ => by linarith [he i, h2 i]
  have h : rate μ S P + δ ≤ rate μ S P := by
    refine ge_of_tendsto (rate_tendsto hS hP) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr ((mul_comm _ _).trans_le (hh n))
  linarith

omit [Fintype A] in
def Decodes (μ : Measure X) (P : X → A) (Z : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : Y → A, Label D ∧ μ.real {x | P x ≠ D (Z x)} < ε

omit [Fintype A] in
lemma Decodes.full {Z : X → Y} (h : Decodes μ P Z) :
    ∃ E : Set X, E ∈ ae μ ∧ ∀ ⦃x y⦄, x ∈ E → y ∈ E → Z x = Z y → P x = P y := by
  choose D _ hD using fun n : ℕ => h ((1/2 : ℝ)^n) (by positivity)
  let bad (n : ℕ) := {x | P x ≠ D n (Z x)}
  have hb (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := by
    have hd : μ.real (bad n) < (1/2 : ℝ)^n := hD n
    rw [← ENNReal.ofReal_toReal (show μ (bad n) ≠ ⊤ by finiteness)]
    exact ENNReal.ofReal_le_ofReal hd.le
  have hs : (∑' n, μ (bad n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (show (fun n => μ (bad n)) ≤
      (fun n => ENNReal.ofReal ((1/2 : ℝ)^n)) from hb))
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1))).symm ▸
      ENNReal.ofReal_ne_top
  refine ⟨{x | ∀ᶠ n in atTop, x ∉ bad n}, ae_eventually_notMem hs, ?_⟩
  intro x y hx hy he
  obtain ⟨n,hn,hm⟩ := (Filter.Eventually.and hx hy).exists
  have h1 : P x = D n (Z x) := not_not.mp hn
  have h2 : P y = D n (Z y) := not_not.mp hm
  rw [h1, h2, he]

lemma errCost_small (A : Type) [Fintype A] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, 0 ≤ d → d < δ → errCost A d < ε := by
  have hc := (errCost_continuous A).continuousAt (x := 0)
  have ht := (hc.eventually (gt_mem_nhds (show errCost A 0 < ε by simpa using he)))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨δ,hδ,fun d hd hl => hh (by simpa [Real.dist_eq, abs_of_nonneg hd] using hl)⟩

lemma decoder_step [Nonempty A] {Z : X → Y}
    (hS : MeasurePreserving S μ μ) (hP : Label P) (hZ : Measurable Z)
    {D : Y → A} (hD : Label D) {ε : ℝ} (he : 0 < ε)
    (hr : rate μ S P < ε) (hf : errCost A (μ.real {x | P x ≠ D (Z (S x))}) < ε)
    (hb : ∀ n : ℕ, ∃ V : Y → Fin (n+1) → A, Label V ∧
      μ.real {x | word S (D ∘ Z) (n+1) x ≠ V (Z (S^[n] x))} < ε) :
    ∃ W : Y → A, Label W ∧ μ.real {x | P x ≠ W (Z x)} < 4*ε := by
  have hQ := hD.pre hZ
  obtain ⟨n,hn⟩ := exists_low_step hS hP hQ he
  have hf' : given μ P ((D ∘ Z) ∘ S) < ε :=
    (given_fano hP (hQ.pre hS.measurable)).trans_lt hf
  let B' := word S (D ∘ Z) (n+1)
  have hB : Label B' := hQ.word hS.measurable _
  obtain ⟨g,hg⟩ := exists_decoder (μ := μ) (hP.pre (hS.iterate n).measurable) hB
  obtain ⟨V,hV,hv⟩ := hb n
  let W := g ∘ V
  have hW : Label W := hV.post g
  refine ⟨W,hW,?_⟩
  change μ.real {x | P x ≠ (W ∘ Z) x} < 4*ε
  rw [← (hS.iterate n).measureReal_preimage (label_ne hP (hW.pre hZ)).nullMeasurableSet]
  have he' : S^[n] ⁻¹' {x | P x ≠ (W ∘ Z) x} ⊆
      {x | (P ∘ S^[n]) x ≠ g (B' x)} ∪ {x | B' x ≠ V (Z (S^[n] x))} := by
    intro x hx
    by_cases h : B' x = V (Z (S^[n] x))
    · left
      change P (S^[n] x) ≠ g (B' x)
      rw [h]
      exact hx
    exact Or.inr h
  have hs := (measureReal_mono (μ := μ) he').trans (measureReal_union_le _ _)
  refine hs.trans_lt ?_
  change given μ (P ∘ S^[n]) B' < _ at hn
  change μ.real {x | B' x ≠ V (Z (S^[n] x))} < ε at hv
  linarith

lemma decodes_of_rate [Nonempty A] {Z : X → Y} {T : ℕ → X → X}
    (hT : ∀ j, MeasurePreserving (T j) μ μ) (hP : Label P) (hZ : Measurable Z)
    (hr : Tendsto (fun j => rate μ (T j) P) atTop (𝓝 0))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ D : Y → A, Label D ∧
      μ.real {x | P x ≠ D (Z (T j x))} < ε)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ D : Y → A, Label D →
      ∀ n : ℕ, ∃ V : Y → Fin (n+1) → A, Label V ∧
        μ.real {x | word (T j) (D ∘ Z) (n+1) x ≠ V (Z ((T j)^[n] x))} < ε) :
    Decodes μ P Z := by
  intro ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,hd⟩ := errCost_small A he'
  obtain ⟨j,hj,⟨D,hD,hf'⟩,hb'⟩ :=
    ((hr.eventually (gt_mem_nhds he')).and ((hf δ hδ).and (hb _ he'))).exists
  obtain ⟨W,hW,hw⟩ := decoder_step (hT j) hP hZ hD he' hj
    (hd _ measureReal_nonneg hf') (hb' D hD)
  exact ⟨W,hW,by linarith⟩

/-- One-step disagreement already bounds the entire entropy rate. -/
lemma rate_le_error (hS : MeasurePreserving S μ μ) (hP : Label P) :
    rate μ S P ≤ errCost A (μ.real {x | P (S x) ≠ P x}) := by
  have h := rate_le_word_step hS hP 1
  rw [Function.iterate_one] at h
  exact h.trans ((given_mono (hP.pre hS.measurable) (hP.word hS.measurable 1) hP
    (word_one_reads S P)).trans (given_fano (hP.pre hS.measurable) hP))

lemma rate_tendsto_zero_of_near {T : ℕ → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hP : Label P)
    (h : Tendsto (fun j => μ.real {x | P (T j x) ≠ P x}) atTop (𝓝 0)) :
    Tendsto (fun j => rate μ (T j) P) atTop (𝓝 0) := by
  have hh := ((errCost_continuous A).tendsto 0).comp h
  rw [errCost_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun j => rate_nonneg (hT j) hP) (fun j => rate_le_error (hT j) hP)

lemma given_past_anti (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q) :
    Antitone (fun m : ℕ => given μ (P ∘ S^[m]) (word S Q m)) := by
  intro m n h
  dsimp only
  have hm := hS.iterate (n-m)
  have he : P ∘ S^[n] = (P ∘ S^[m]) ∘ S^[n-m] := by
    rw [Function.comp_assoc, ← Function.iterate_add, Nat.add_sub_of_le h]
  rw [he, ← given_pre hm (hP.pre (hS.iterate m).measurable) (hQ.word hS.measurable m)]
  exact given_mono ((hP.pre (hS.iterate m).measurable).pre hm.measurable)
    (hQ.word hS.measurable n) ((hQ.word hS.measurable m).pre hm.measurable)
    (reads_shift S Q (by omega))

/-- A finite approximation from a word that ends strictly before the observation. -/
def FromPast (μ : Measure X) (S : X → X) (Q : X → B) (P : X → A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (g : (Fin m → B) → A),
    μ.real {x | P (S^[m] x) ≠ g (word S Q m x)} < ε

lemma FromPast.given_zero (h : FromPast μ S Q P) (hS : MeasurePreserving S μ μ)
    (hP : Label P) (hQ : Label Q) :
    Tendsto (fun m : ℕ => given μ (P ∘ S^[m]) (word S Q m)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun m => ?_, fun b hb => ?_⟩
  · exact ha.trans_le (given_nonneg (hP.pre (hS.iterate m).measurable)
      (hQ.word hS.measurable m))
  obtain ⟨δ, hδ, hd⟩ := errCost_small A hb
  obtain ⟨m, g, hg⟩ := h _ hδ
  have hm := hP.pre (hS.iterate m).measurable
  have hu := hQ.word hS.measurable m
  have hz := given_mono (μ := μ) hm hu (hu.post g) (reads_post _ _)
  have hz' : given μ (P ∘ S^[m]) (word S Q m) < b :=
    (hz.trans (given_fano hm (hu.post g))).trans_lt (hd _ measureReal_nonneg hg)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (given_past_anti hS hP hQ hn).trans_lt hz'

lemma rate_zero_from_past (hS : MeasurePreserving S μ μ) (hP : Label P) (hQ : Label Q)
    (h : ∀ i : ℕ, FromPast μ S Q (P ∘ S^[i])) :
    rate μ S P = 0 := by
  refine rate_zero_of_past hS hP hQ ?_
  intro n ε he
  let U (i m : ℕ) := given μ ((P ∘ S^[i]) ∘ S^[m]) (word S Q m)
  have ht : Tendsto (fun m => ∑ i ∈ range n, U i m) atTop (𝓝 0) := by
    rw [← sum_const_zero (s := range n)]
    apply tendsto_finsetSum
    exact fun i _ => (h i).given_zero hS (hP.pre (hS.iterate i).measurable) hQ
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨m, lt_of_le_of_lt ?_ hm⟩
  exact given_block_le (P := fun i => (P ∘ S^[i]) ∘ S^[m]) (n := n)
    (fun i _ => (hP.pre (hS.iterate i).measurable).pre (hS.iterate m).measurable)
    (hQ.word hS.measurable m)

omit [Fintype B] in
lemma FromPast.comp_approx {Z : X → Y} (hS : MeasurePreserving S μ μ)
    (hP : Label P) (hZ : Measurable Z) (hd : Decodes μ (P ∘ S) Z)
    (hr : ∀ D : Y → A, Label D → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (g : (Fin (m+1) → B) → A),
        μ.real {x | D (Z (S^[m] x)) ≠ g (word S Q (m+1) x)} < ε) :
    FromPast μ S Q P := by
  intro ε he
  obtain ⟨D,hD,hε⟩ := hd _ (half_pos he)
  obtain ⟨m,g,hg⟩ := hr D hD _ (half_pos he)
  refine ⟨m+1,g,?_⟩
  let E := {x | (P ∘ S) x ≠ (D ∘ Z) x}
  let F := {x | D (Z (S^[m] x)) ≠ g (word S Q (m+1) x)}
  have hE : MeasurableSet E := label_ne (hP.pre hS.measurable) (hD.pre hZ)
  have hsub : {x | P (S^[m+1] x) ≠ g (word S Q (m+1) x)} ⊆ S^[m] ⁻¹' E ∪ F := by
    intro x hx
    by_cases hh : D (Z (S^[m] x)) = g (word S Q (m+1) x)
    · left
      change P (S (S^[m] x)) ≠ D (Z (S^[m] x))
      rw [hh, ← Function.iterate_succ_apply' S m x]
      exact hx
    exact Or.inr hh
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt ?_
  rw [(hS.iterate m).measureReal_preimage hE.nullMeasurableSet]
  exact (add_lt_add hε hg).trans_eq (add_halves ε)

lemma rate_zero_of_leaf {Z : X → Y} (hS : MeasurePreserving S μ μ)
    (hP : Label P) (hQ : Label Q) (hZ : Measurable Z)
    (hd : ∀ i : ℕ, Decodes μ (P ∘ S^[i]) Z)
    (hr : ∀ D : Y → A, Label D → ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (g : (Fin (m+1) → B) → A),
        μ.real {x | D (Z (S^[m] x)) ≠ g (word S Q (m+1) x)} < ε) :
    rate μ S P = 0 := by
  refine rate_zero_from_past hS hP hQ fun i => ?_
  have hi : Decodes μ ((P ∘ S^[i]) ∘ S) Z := by
    rw [Function.comp_assoc, ← Function.iterate_succ]
    exact hd (i+1)
  exact FromPast.comp_approx hS (hP.pre (hS.iterate i).measurable) hZ hi hr

lemma word_bound_by_approximants (hS : MeasurePreserving S μ μ) (hP : Label P)
    (hQ : Label Q) {n : ℕ} {ε : ℝ}
    (h : ∀ i < n, ∃ V : X → A, Label V ∧ Reads Q V ∧
      errCost A (μ.real {x | P (S^[i] x) ≠ V x}) ≤ ε) :
    entropy μ (word S P n) ≤ entropy μ Q + n * ε := by
  have hh (i : ℕ) (hi : i < n) : given μ (P ∘ S^[i]) Q ≤ ε := by
    obtain ⟨V,hV,hr,he⟩ := h i hi
    have hp := hP.pre (hS.iterate i).measurable
    exact ((given_mono hp hQ hV hr).trans (given_fano hp hV)).trans he
  have hl := (given_block_le (μ := μ) (n := n) (P := fun i => P ∘ S^[i])
    (fun i _ => hP.pre (hS.iterate i).measurable) hQ).trans
    (sum_le_sum fun i hi => hh i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hl
  exact (entropy_le_add_given (hP.word hS.measurable n) hQ).trans (add_le_add_right hl _)

end Quartic5.Rank

end
end
