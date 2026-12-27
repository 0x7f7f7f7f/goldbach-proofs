import Conjectures.SampleCompression.QuadraticBound.WindowClock
import Conjectures.SampleCompression.QuadraticBound.PhysicalMachine

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.WindowReference

open Finset Potential SegmentBudget LeafMove LeafAncestry SharedSegment
  GlobalStep WindowClock PhysicalMachine UniformDriving CoordinateWalk
open FinalCost (rates)
open PublicTree (elapsed elapsed_le)
open WalkHistory (land)
open RateMachine (Rates interrupt)
open scoped Classical

variable {n m d : ℕ} {Z J : Type} {H : Z → Type} [∀ c, Fintype (H c)]
    {g : Z → Base n} {s : States n H} {C σ : ℝ}

theorem land_interrupt [Fintype J] [DecidableEq J]
    (T : Walk g J H C m s) (p : Word n m) (t : ℕ) :
    land (interrupt T t) p = level T p t := by
  induction T generalizing t with
  | stop => rfl
  | node F a b up down =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [interrupt,land,level]
      split
      · exact up _ _ _
      · exact down _ _ _

variable [NeZero m] (b : Clock m)

def before (x : Rates d n σ) (u : RateLetter.Record d n σ b.cuts) (i : b.I) :
    Rates d n σ :=
  if h : b.left i = 0 then x else u ⟨b.left i,(b.left_mem i).resolve_left h⟩

def refMass [Fintype Z] (g : Z → Base n) (w : Law Z) (K : Kernels n H)
    (x : Rates d n σ) (u : RateLetter.Record d n σ b.cuts) (i : b.I) (z : Space n H) :=
  w.prob z.1 * ref (g z.1) (K z.1) (before b x u i).val z.2

theorem normalized [Fintype Z] (w : Law Z) (K : Kernels n H)
    (x : Rates d n σ) (u : RateLetter.Record d n σ b.cuts) (i : b.I) :
    ∑ z, refMass b g w K x u i z = 1 := by
  rw [Fintype.sum_sigma]
  apply Eq.trans _ w.total
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [refMass,ref,← mul_sum,Prefix.reference_normalized,mul_one]

section RatesAt

variable [Fintype J] [DecidableEq J]
    (hd : 2 ≤ d) (hn : 0 < n) (x : Rates d n σ)
    (c : Z) (T : Walk g J H C m s) (hf : follows d c T)
    (base : (g c).a = x.val) (init : rates (s c).μ = x.val)
    (p : Word n m) (i : b.I)

include hf base init

omit [NeZero m] in
theorem at_cut (j : ↥b.cuts) (live : j.val ≤ elapsed T p) :
    (RateMachine.trace hd hn x b.cuts p j).val = rates (level T p j.val c).μ := by
  rw [RateMachine.at_boundary hd hn x c T hf base init p b.cuts j live,land_interrupt]

omit [NeZero m] in
theorem at_right (live : b.right i ≤ elapsed T p) :
    (RateMachine.trace hd hn x b.cuts p ⟨b.right i,b.recorded i⟩).val =
      rates (level T p (b.right i) c).μ :=
  at_cut b hd hn x c T hf base init p _ live

theorem at_left (live : b.left i ≤ elapsed T p) :
    (before b x (RateMachine.trace hd hn x b.cuts p) i).val =
      rates (level T p (b.left i) c).μ := by
  rw [before]
  split
  · rename_i zero
    rw [zero,level_zero,init]
  · exact at_cut b hd hn x c T hf base init p _ live

end RatesAt

section Compare

variable [Fintype Z] [Fintype J] [DecidableEq J]
    {w : Law Z} {K : Kernels n H}

theorem compare (T : Walk g J H C m s)
    (hf : ∀ c, follows d c T) (hd : 2 ≤ d) (hn : 0 < n)
    (x : Rates d n σ) (base : ∀ c, (g c).a = x.val)
    (init : ∀ c, rates (s c).μ = x.val)
    (hr : ∀ c y, ref (g c) (K c) (g c).a y = atoms (s c) y)
    (p : Word n m) (i : b.I) (z : Space n H)
    (live : b.left i ≤ elapsed T p)
    (check : b.left i ≠ 0 →
      ¬crosses (atoms (level T p (b.left i) z.1) z.2)
        (ref (g z.1) (K z.1) (rates (level T p (b.left i) z.1).μ) z.2)) :
    (mix w (level T p (b.left i))).prob z ≤
        2 * refMass b g w K x (RateMachine.trace hd hn x b.cuts p) i z ∧
      refMass b g w K x (RateMachine.trace hd hn x b.cuts p) i z ≤
        2 * (mix w (level T p (b.left i))).prob z := by
  have he := at_left b hd hn x z.1 T (hf _) (base _) (init _) p i live
  simp only [mix,refMass,he]
  rw [mul_left_comm 2,mul_left_comm 2]
  have hc : ¬ crosses (atoms (level T p (b.left i) z.1) z.2)
      (ref (g z.1) (K z.1) (rates (level T p (b.left i) z.1).μ) z.2) := by
    by_cases zero : b.left i = 0
    · rw [zero,level_zero,init,← base z.1,hr]
      have hs := atoms_nonneg (s z.1) z.2
      unfold crosses
      push Not
      constructor <;> linarith only [hs]
    · exact check zero
  exact ⟨mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hc (.inl h))) (w.nonneg _),
    mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hc (.inr h))) (w.nonneg _)⟩

end Compare

end SampleCompression.WindowReference
end
