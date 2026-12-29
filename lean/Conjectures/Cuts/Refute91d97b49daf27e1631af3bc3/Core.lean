import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Cardinality

/-
SPDX-License-Identifier: Apache-2.0

A compact parameter for a perfect surjection. The comparison relation
splits rational points and is single-valued over the irrationals.
Each threshold is continuous and injective on the parameter space,
and for each parameter the thresholds form a dense set.

The countable test argument below was inspired by Yoshito Ishiki,
Topology by Example, TBE-OP-1844, CompactOpenFunctions/Nagami.lean.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

abbrev K := ℕ → Bool

def rat : ℕ → ℚ := Classical.choose (exists_surjective_nat ℚ)

theorem rat_onto : Function.Surjective rat :=
  Classical.choose_spec (exists_surjective_nat ℚ)

private theorem big : Uncountable {x : ℝ // Irrational x} := by
  rw [uncountable_iff_not_countable]
  intro h
  have ct : {x | Irrational x}.Countable := countable_coe_iff.mp h
  apply (not_countable_univ (α := ℝ))
  exact ((countable_range (Rat.cast : ℚ → ℝ)).union ct).mono fun x _ => by
    by_cases hx : x ∈ range (Rat.cast : ℚ → ℝ)
    · exact Or.inl hx
    · exact Or.inr hx

private theorem exists_code :
    ∃ D : K → ℝ, Continuous D ∧ Function.Injective D ∧ ∀ g, Irrational (D g) := by
  let : Uncountable {x : ℝ // Irrational x} := big
  let : PolishSpace {x : ℝ // Irrational x} := IsGδ.setOfPred_irrational.polishSpace
  obtain ⟨f, -, cf, inj⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (not_countable_univ (α := {x : ℝ // Irrational x}))
  exact ⟨fun g => (f g).val, continuous_subtype_val.comp cf,
    fun _ _ h => inj (Subtype.ext h), fun g => (f g).property⟩

def code : K → ℝ := Classical.choose exists_code

theorem code_prop : Continuous code ∧ Function.Injective code ∧ ∀ g, Irrational (code g) :=
  Classical.choose_spec exists_code

def cut (n : ℕ) (g : K) : ℝ := code g + rat n

theorem cut_cont (n : ℕ) : Continuous (cut n) :=
  code_prop.1.add continuous_const

theorem cut_inj (n : ℕ) : Function.Injective (cut n) :=
  fun _ _ e => code_prop.2.1 (add_right_cancel e)

theorem cut_irr (n : ℕ) (g : K) : Irrational (cut n g) :=
  (code_prop.2.2 g).add_ratCast _

theorem cut_between (g : K) {a b : ℝ} (ab : a < b) :
    ∃ n, a < cut n g ∧ cut n g < b := by
  obtain ⟨q, aq, qb⟩ := exists_rat_btwn (sub_lt_sub_right ab (code g))
  obtain ⟨n, rfl⟩ := rat_onto q
  exact ⟨n, by unfold cut; linarith, by unfold cut; linarith⟩

def Rel (z : ℝ) (g : K) : Prop :=
  ∀ n, (g n = false ∧ z ≤ (rat n : ℝ)) ∨ (g n = true ∧ (rat n : ℝ) ≤ z)

theorem rel_ex (z : ℝ) : ∃ g, Rel z g := by
  refine ⟨fun n => decide ((rat n : ℝ) ≤ z), fun n => ?_⟩
  rcases lt_or_ge z (rat n : ℝ) with h | h
  · exact Or.inl ⟨decide_eq_false h.not_ge, h.le⟩
  · exact Or.inr ⟨decide_eq_true h, h⟩

theorem rel_uniq {z : ℝ} (irr : Irrational z) {g k : K} (a : Rel z g) (b : Rel z k) :
    g = k := by
  funext n
  rcases a n with h | h <;> rcases b n with u | u
  · exact h.1.trans u.1.symm
  · exact (irr.ne_rat _ (h.2.antisymm u.2)).elim
  · exact (irr.ne_rat _ (u.2.antisymm h.2)).elim
  · exact h.1.trans u.1.symm

theorem rel_unique_z {s t : ℝ} {g : K} (a : Rel s g) (b : Rel t g) : s = t := by
  have h : ∀ {x y : ℝ}, Rel x g → Rel y g → ¬ x < y := by
    intro x y hx hy xy
    obtain ⟨q, xq, qy⟩ := exists_rat_btwn xy
    obtain ⟨n, rfl⟩ := rat_onto q
    rcases hx n with h | h
    · rcases hy n with u | u
      · exact qy.not_ge u.2
      · exact Bool.false_ne_true (h.1.symm.trans u.1)
    · exact xq.not_ge h.2
  exact le_antisymm (le_of_not_gt (h b a)) (le_of_not_gt (h a b))

theorem rel_closed : IsClosed {w : ℝ × K | Rel w.1 w.2} := by
  simp only [Rel, ofPred_forall]
  apply isClosed_iInter
  intro n
  have e : Continuous (fun w : ℝ × K => w.2 n) := (continuous_apply n).comp continuous_snd
  exact ((isClosed_eq e continuous_const).inter (isClosed_le continuous_fst continuous_const)).union
    ((isClosed_eq e continuous_const).inter (isClosed_le continuous_const continuous_fst))

def Safe (n : ℕ) (a b z : ℝ) : Prop :=
  ∀ g, Rel z g → cut n g ∉ Icc a b

theorem safe_open (n : ℕ) (a b : ℝ) : IsOpen {z | Safe n a b z} := by
  have cl := isClosedMap_fst_of_compactSpace _
    (rel_closed.inter (isClosed_Icc (a := a) (b := b) |>.preimage
      ((cut_cont n).comp continuous_snd)))
  convert cl.isOpen_compl using 1
  ext z
  simp [Safe, mem_image, Prod.exists]

end SplitGraph
