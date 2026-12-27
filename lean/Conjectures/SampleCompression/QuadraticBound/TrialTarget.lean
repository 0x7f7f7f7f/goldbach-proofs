import Conjectures.SampleCompression.QuadraticBound.RawDraw
import Conjectures.SampleCompression.QuadraticBound.QueryScale

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Finish Potential Prefix Compactness Reduction RootEdges
open Return (Rows)
open scoped Classical

def TrialTarget : Prop :=
  ∀ (C : ℝ), 2000000000 ≤ C →
  ∀ (d n m N : ℕ), 0 < d → 0 < n → 0 < m → 0 < N →
  (m:ℝ) ≤ 2*(d:ℝ)^2 →
  ∀ (X : Type) (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X),
  Menu.VCAtMost H d →
  ∀ (q : Law ↥H) (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
    (x : LiveState S q z d n m N C), x.ok → 0 < x.rem →
  ∀ (t R : ℝ) (sc : Scale C d (logD d) t R m N)
    (hm : m ≤ n) (hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
    (Y : Rows q → Mask N), VC Y (8800*d) →
    Nonempty ((LiveState.chart S q z sc hm hn).Draw Y t x)

def ReportTarget : Prop :=
  ∀ (C : ℝ), 2000000000 ≤ C →
  ∀ (d n m N : ℕ), 0 < d → 0 < n → 0 < m → 0 < N →
  (m:ℝ) ≤ 2*(d:ℝ)^2 →
  ∀ (X : Type) (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X),
  Menu.VCAtMost H d →
  ∀ (q : Law ↥H) (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
    (x : LiveState S q z d n m N C), x.ok → 0 < x.rem →
  ∀ (t R : ℝ) (sc : Scale C d (logD d) t R m N)
    (_hm : m ≤ n) (_hn : (n:ℝ) ≤ C*(d:ℝ)^2*R)
    (Y : Rows q → Mask N), VC Y (8800*d) →
    ∃ (W : Type) (_ : Fintype W) (p : Law W) (e : Report x t p), e.Estimates Y sc

theorem trial_of_report (run : ReportTarget) : TrialTarget := by
  intro C hC d n m N hd hnp hmp hN width X H _ S hv q Z _ _ z x live left
    t R sc hm hn Y vc
  obtain ⟨W,_,p,e,he⟩ := run C hC d n m N hd hnp hmp hN width X H S hv q Z z x
    live left t R sc hm hn Y vc
  exact e.draw live left sc hm hn hv he

theorem single_of_trial (run : TrialTarget) : SingleTrial := by
  intro K _
  let C := max K 2000000000
  have hC : 2000000000 ≤ C := le_max_right _ _
  refine ⟨C,1,by linarith only [hC],le_max_left _ _,?_⟩
  intro X _ H _ d _ hd _ hv S _ _ R hl _ n _ m t M _ hmp _ _ _ sc
    q Z _ _ z Y vc _ _ hm hn p x live left
  have width : (m:ℝ) ≤ 2*(d:ℝ)^2 := QueryScale.rounded d hd hl
  exact run C hC d n m (1100*M) hd (hmp.trans_le hm) hmp (Nat.cast_pos.mp sc.np)
    width X H S hv q Z z x live left t R sc hm hn Y vc

theorem with_trial_target (run : TrialTarget) : Pinned.quadratic6541 :=
  with_single_trial (single_of_trial run)

end SampleCompression.PublicTree
end
