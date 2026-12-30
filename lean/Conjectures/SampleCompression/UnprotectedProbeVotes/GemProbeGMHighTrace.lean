import Mathlib
import Conjectures.SampleCompression.UnprotectedProbeVotes.GemProbeGMPaletteDefs

namespace GemProbe.High

open GV

open Finset
variable {I : Type} {k n m : ℕ} {P : Type} [LinearOrder P]

/-- Restrict an ordered table to a smaller set of positions. -/
def pull (q : Trace I k n) (f : Fin m ↪o Fin n) : Trace I k m :=
  fun c i => q (c.1, ⟨c.2.val.image f, card_image_le.trans c.2.property⟩) (f i)

/-- A message sees the responses of the input tables on every small submessage. -/
def view (D : I → Finset P → P → Bool) (e : Fin n ↪o P) : Trace I k n :=
  fun c i => D c.1 (c.2.val.image e) (e i)

lemma view_comp (D : I → Finset P → P → Bool)
    (e : Fin n ↪o P) (f : Fin m ↪o Fin n) :
    pull (k := k) (view D e) f = view D (f.trans e) := by
  funext c i
  change D c.1 ((c.2.val.image f).image e) (e (f i)) =
    D c.1 (c.2.val.image (e ∘ f)) (e (f i))
  rw [image_image]

noncomputable def options [Fintype I] (x : Event I k) : Finset (Trace I k (len k)) := by
  classical
  exact univ.filter fun a => ∃ f : Fin (len k) ↪o Fin (big k),
    x.2.1.2.val.image f = x.2.2.val ∧ pull x.1 f = a

lemma mem_options [Fintype I] (x : Event I k) (a : Trace I k (len k)) :
    a ∈ options x ↔ ∃ f : Fin (len k) ↪o Fin (big k),
      x.2.1.2.val.image f = x.2.2.val ∧ pull x.1 f = a := by
  classical
  simp [options]

def readKey (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (f : Fin (len k) ↪o P) : I × Finset P :=
  let a := c (view D f)
  (a.1, a.2.val.image f)

noncomputable def pick [Nonempty I] (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (U : Finset P) : I × Finset P :=
  if hu : U.card = len k then readKey D c (U.orderEmbOfFin hu) else (Classical.arbitrary I, ∅)

lemma pick_eq [Nonempty I] (D : I → Finset P → P → Bool)
    (c : Trace I k (len k) → Col I k (len k)) (f : Fin (len k) ↪o P) :
    pick D c (univ.image f) = readKey D c f := by
  have h : (univ.image f).card = len k := by
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
  simp only [pick, h, ↓reduceDIte]
  have hf : f = (univ.image f).orderEmbOfFin h := by
    have hz := orderEmbOfFin_unique h (f := f)
      (fun i => mem_image_of_mem _ (mem_univ i)) f.strictMono
    ext i
    exact congrFun hz i
  exact congrArg _ hf.symm

end GemProbe.High
