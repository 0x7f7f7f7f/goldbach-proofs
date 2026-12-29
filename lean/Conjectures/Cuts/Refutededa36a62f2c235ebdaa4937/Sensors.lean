import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Topology

/-
SPDX-License-Identifier: Apache-2.0
A basic neighborhood will consist of finitely many interval tests on the
time coordinate and on images of compact sets in Baire space.
-/

namespace SepDims359
open Set

structure Sensor (D : Coloring) where
  read : D.space → Set ℝ
  opened : ∀ U, IsOpen U → IsOpen {x | read x ⊆ U}
  closed : ∀ C, IsClosed C → IsClosed {x | read x ⊆ C}
  support : Set Pt
  compact : IsCompact support
  source : ∀ x t, t ∈ read x → t = x.val.1 ∨ ∃ p ∈ support, t = x.val.2 p

variable (D : Coloring)

def clock : Sensor D where
  read x := {x.val.1}
  opened U h := by
    simp only [singleton_subset_iff]
    exact h.preimage (continuous_fst.comp continuous_subtype_val)
  closed C h := by
    simp only [singleton_subset_iff]
    exact h.preimage (continuous_fst.comp continuous_subtype_val)
  support := ∅
  compact := isCompact_empty
  source _ _ h := Or.inl h

def window (K : Set Pt) (c : IsCompact K) : Sensor D where
  read x := x.val.2 '' K
  opened U h := by
    simp only [image_subset_iff]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo c h).preimage
      (continuous_snd.comp continuous_subtype_val)
  closed C h := by
    have e : {x : D.space | x.val.2 '' K ⊆ C} =
        ⋂ p ∈ K, {x : D.space | x.val.2 p ∈ C} := by
      ext x
      simp [Set.subset_def]
    rw [e]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      h.preimage ((continuous_eval_const p).comp (continuous_snd.comp continuous_subtype_val))
  support := K
  compact := c
  source x t h := by
    obtain ⟨p,hp,eq⟩ := h
    exact Or.inr ⟨p,hp,eq.symm⟩

structure Band (D : Coloring) extends Sensor D where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d

namespace Band
variable {D} (h : Band D)

def inner : Set D.space := {x | h.read x ⊆ Ioo h.b h.c}
def outer : Set D.space := {x | h.read x ⊆ Ioo h.a h.d}

def core (J : Finset (Band D)) : Set D.space := ⋂ j ∈ J, j.inner
def hull (J : Finset (Band D)) : Set D.space := ⋂ j ∈ J, j.outer

theorem core_open (J : Finset (Band D)) : IsOpen (core J) :=
  isOpen_biInter_finset fun j _ => j.opened _ isOpen_Ioo

end Band
end SepDims359
