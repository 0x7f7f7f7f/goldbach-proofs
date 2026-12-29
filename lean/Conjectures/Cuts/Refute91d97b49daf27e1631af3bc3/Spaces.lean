import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Core
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Clopen
import Mathlib.Topology.Separation.Regular

/-
SPDX-License-Identifier: Apache-2.0

The image is a space of pairs with the pointwise topology.
The source remembers one comparison sequence for the real parameter.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

def Layered (W : Type) [TopologicalSpace W] : Prop :=
  T2Space W ∧ ParacompactSpace W ∧
    ∃ F : ℕ → Set W, (⋃ k, F k) = univ ∧ ∀ k, IsClosed (F k) ∧ MetrizableSpace (F k)

def Mu (A : Type) [TopologicalSpace A] : Prop :=
  ∃ (Z : ℕ → Type) (_ : ∀ n, TopologicalSpace (Z n)), (∀ n, Layered (Z n)) ∧
    ∃ f : A → ∀ n, Z n, IsEmbedding f

def admissible (w : ℝ × (K → ℝ)) : Prop :=
  Continuous w.2 ∧ ∀ p n g, Rel w.1 g → w.2 p ≠ cut n g

abbrev Y := {w : ℝ × (K → ℝ) // admissible w}
abbrev X := {w : Y × K // Rel w.1.val.1 w.2}

def pos (y : Y) : ℝ := y.val.1
def read (y : Y) : K → ℝ := y.val.2
def proj (x : X) : Y := x.val.1
def key (x : X) : K := x.val.2

theorem pos_cont : Continuous pos :=
  continuous_fst.comp continuous_subtype_val

theorem read_cont (p : K) : Continuous (fun y => read y p) :=
  (continuous_apply p).comp (continuous_snd.comp continuous_subtype_val)

theorem key_cont : Continuous key :=
  continuous_snd.comp continuous_subtype_val

theorem proj_proper : IsProperMap proj := by
  have cl : IsClosed {w : Y × K | Rel w.1.val.1 w.2} :=
    rel_closed.preimage ((pos_cont.comp continuous_fst).prodMk continuous_snd)
  exact isProperMap_fst_of_compactSpace.comp cl.isClosedEmbedding_subtypeVal.isProperMap

theorem proj_cont : Continuous proj := proj_proper.continuous

theorem proj_onto : Function.Surjective proj := by
  intro y
  obtain ⟨g,h⟩ := rel_ex (pos y)
  exact ⟨⟨(y,g),h⟩,rfl⟩

def Step := {u : K → ℝ // Continuous u ∧ ∀ p, ∃ r : ℚ, u p = (r : ℝ)}

def Step.eval (u : Step) (p : K) : ℝ := u.val p

def Step.atPos (u : Step) (z : ℝ) : Y :=
  ⟨(z,u.val), u.property.1, by
    intro p n g _
    obtain ⟨r,h⟩ := u.property.2 p
    exact h ▸ (cut_irr n g).ne_rat r |>.symm⟩

theorem Step.cont (u : Step) : Continuous u.atPos :=
  (continuous_id.prodMk continuous_const).subtype_mk _

def zero : Step := ⟨fun _ => 0, continuous_const, fun _ => ⟨0, by simp⟩⟩

end SplitGraph
