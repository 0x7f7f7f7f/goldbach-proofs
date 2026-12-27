import Conjectures.SampleCompression.QuadraticBound.MarketLayer
import Conjectures.SampleCompression.QuadraticBound.ActionDesign
import Conjectures.SampleCompression.QuadraticBound.Resample

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Endgame

open Finset Compactness Separation ActionMarket ActionMarket.Data
open ActivationPrices ModeBlock Contraction
open scoped Classical

variable {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ} {inj : Set.InjOn rank H}
    {P : Finset ↥S} {q : Potential.Law ↥H} {n D : ℕ}
    {m : Data inj P q n (D : ℝ) Terminal.ζ} {z : m.Solution}

def costAt (m : Data inj P q n (D : ℝ) Terminal.ζ) (z : m.Solution)
    (a : m.Action) (w : Finset m.Action) := rejection m.uses (z.2 w) a

theorem rates (sel : m.Selected z) (a : m.Action) : z.1 a ∈ Set.Icc (0 : ℝ) (1/2) :=
  ⟨(sel.positive_rate a).le,(sel.rate a).2.1.trans (by norm_num)⟩

theorem cost_range (sel : m.Selected z) (a : m.Action) (w : Finset m.Action) :
    costAt m z a w ∈ Set.Icc (0 : ℝ) 1 :=
  (sel.price w).rejection_range a

def weightAt (m : Data inj P q n (D : ℝ) Terminal.ζ) (z : m.Solution)
    {k : ℕ} (u : Table S n → Block.Slot k) (a : m.Action) :=
  Hit.weight (m.keepFlag z a) (m.weight a) (z.1 a)
    (s m.index z.1 a u) (t m.index z.1 a (costAt m z a) u)

set_option maxHeartbeats 1200000 in
theorem weights_feasible (sel : m.Selected z) {k : ℕ} (u : Table S n → Block.Slot k) :
    m.Feasible (weightAt m z u) :=
  sel.weights (kernel m.index z.1 u) Prod.snd (m.keepFlag z)
    (fun a => s m.index z.1 a u) (fun a => t m.index z.1 a (costAt m z a) u)
    (fun a => activation _ _ _ _ (rates sel a))
    (fun a => ModeBlock.loss _ _ _ _ _ (rates sel) (cost_range sel a))

def extraSet (m : Data inj P q n (D : ℝ) Terminal.ζ) (z : m.Solution) :=
  Forced.F m.index z.1 (fun i => (D : ℝ) * m.π.prob i) m.test

theorem extra_bound (sel : m.Selected z) (k : ℕ) :
    avg (full k m.index z.1) (fun w => ((extraSet m z w.2.2).card : ℝ)) ≤ D := by
  rw [Resample.collapse k m.index z.1 (rates sel)
    (fun w => ((extraSet m z w).card : ℝ))]
  refine (Forced.expected_card m.index z.1 (fun i => (D : ℝ) * m.π.prob i)
    m.test (rates sel) (fun i => mul_nonneg m.pos.le (m.π.nonneg i))).trans ?_
  rw [← mul_sum,m.π.total,mul_one]

theorem extra_hits (a : m.Action) (w : Finset m.Action) (bot : m.bottomFlag z a = true)
    (on : Modes.active w a = true) : ∃ x ∈ m.changed a, x ∈ extraSet m z w :=
  Forced.force m.index z.1 (fun i => (D : ℝ) * m.π.prob i) m.test
    (fun j => (m.spec j).2.2.1) (of_decide_eq_true bot) on

theorem depth (sel : m.Selected z) :
    ∃ k : ℕ, ∀ a, Block.radius (2 * k) < 2 * z.1 a := by
  haveI : Nonempty m.Action := by
    by_contra e
    letI : IsEmpty m.Action := not_nonempty_iff.mp e
    have lower := m.total.1
    simp at lower
    norm_num at lower
  obtain ⟨k, h⟩ := Block.common_depth z.1 sel.positive_rate
  exact ⟨k, fun a => by linarith only [h a, sel.positive_rate a]⟩

theorem selected : Terminal.SelectedWitness := by
  intro X _ H _ S rank inj P q n D hD large m z sel
  obtain ⟨k, deep⟩ := depth sel
  have hr := rates sel
  obtain ⟨size, score⟩ := sel.layer (full k m.index z.1)
    (fun w => w.2.2) (extraSet m z) (fun w => w.2.1)
    (fun w a => s m.index z.1 a w.1)
    (fun w a => t m.index z.1 a (costAt m z a) w.1)
    (fun a => (Resample.collapse k m.index z.1 hr
      (fun w => Hit.bit (Modes.active w a))).trans (Forced.margin _ _ hr a))
    (fun a b ne => (Resample.collapse k m.index z.1 hr
      (fun w => Hit.bit (Modes.active w a) * Hit.bit (Modes.active w b))).trans
        (Forced.pair _ _ hr a b ne))
    (extra_bound sel k)
    (fun w a => s_range _ _ _ _)
    (fun w a => t_range _ _ _ _ (cost_range sel a) _)
    (fun w a hw ha => Resample.positive_bit k a (hr a) w hw ha)
    (fun w a _ hb ha => extra_hits a w.2.2 hb ha)
    (fun a keep => ModeBlock.fixed_gain m.index m.positive m.width sel.fixed
       a (of_decide_eq_true keep) (deep a))
    (fun a => Resample.negative (g := m.index) k a hr (fun w =>
      Hit.chance (fun x => z.2 w (.inl x)) (extraSet m z w) (m.changed a)))
  exact ActionDesign.apply_layer m hD large (base (Table S n) k)
    (fresh m.index z.1) (fun w x => z.2 w.2.2 (.inl x))
    (fun w => extraSet m z w.2.2) (weightAt m z) (weights_feasible sel) size score

theorem terminal : Conditional.TerminalEstimate :=
  Terminal.terminal_estimate selected

theorem with_shortening (short : Conditional.ShorteningEstimate) : Pinned.quadratic6541 :=
  Conditional.from_estimates short terminal

example : True := by
  fail_if_success have : Pinned.quadratic6541 := @with_shortening
  trivial

end SampleCompression.Endgame
end
