import Conjectures.SampleCompression.QuadraticBound.ReturnHistory
import Conjectures.SampleCompression.QuadraticBound.Parameters

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return

open Real SampleCompression.MenuSeed SampleCompression.Compactness
open SampleCompression.Reduction SampleCompression.Potential
open SampleCompression.Prefix SampleCompression.RootEdges
open SampleCompression.Teaching SampleCompression.Teaching.Prediction
open scoped Classical

def Walk (histories : Bool) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ (C : ℝ) (d₀ : ℕ), 4096 ≤ C ∧ K ≤ C ∧
    ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H] (d : ℕ),
      d₀ ≤ d → 1 ≤ d → H.Nonempty → Menu.VCAtMost H d →
      ∀ S : Sample X, Realizable H S → S.Nonempty →
      ∀ R : ℝ, 1 ≤ R → R ≤ K * log (exp 1 * d) →
      ∀ n : ℕ, (n : ℝ) ≤ K * (d:ℝ)^2 * R →
      let m := ⌈(d:ℝ)^2 / R^((1:ℝ)/10)⌉₊
      let t := (d:ℝ)^((1:ℝ)/1000)
      let M := ⌈t^1003⌉₊
      m < n → 0 < m → 0 < M → 2*M ≤ n → n ≤ M*m →
      Finish.Scale C d (logD d) t R m ((1100*M : ℕ):ℝ) →
      ∀ (q : Law ↥H) (Z : Type) [Fintype Z] [DecidableEq Z] (z : Rows q → Z)
        (Y : Rows q → Mask (1100*M)), VC Y (8800*d) →
        (∀ i, width (Y i) ≤ 8800*d) →
        TraceEntropy.cond (source q) z Y ≤ d*R →
        if histories then Nonempty (Histories S q z Y d n m C R t)
        else Outcome S q z Y d n m C R

abbrev SparseWalk := Walk false
abbrev RecordedWalk := Walk true

theorem select_walk (run : RecordedWalk) : SparseWalk := by
  intro K hK
  obtain ⟨C,d₀,hC,hKC,step⟩ := run K hK
  refine ⟨C,d₀,hC,hKC,?_⟩
  intro X _ H _ d large hd ne hv S hr hn R hl hu n bound m t M long hm hM fit near scale
    q Z _ _ z Y vc sparse info
  obtain ⟨hist⟩ : Nonempty (Histories S q z Y d n m C R t) :=
    step X H d large hd ne hv S hr hn R hl hu n bound long hm hM fit near scale
      q Z z Y vc sparse info
  exact hist.outcome scale

theorem shortening (walk : SparseWalk) : Conditional.ShorteningEstimate := by
  intro K hK
  obtain ⟨C,d₁,hC,hKC,step⟩ := walk K hK
  obtain ⟨d₂,cal⟩ := Parameters.calibration K C hK hC hKC
  have hc := zero_le_one.trans (hK.trans hKC)
  refine ⟨coefficient C,max d₁ d₂,?_⟩
  intro X _ H _ d large hd ne hv S hr hn R hl hu P U q _ bound cap
  obtain ⟨ha,hb⟩ := max_le_iff.mp large
  let m := ⌈(d:ℝ)^2 / R^((1:ℝ)/10)⌉₊
  let t := (d:ℝ)^((1:ℝ)/1000)
  let M := ⌈t^1003⌉₊
  rcases le_or_gt U.card m with small | long
  · have fit : U.card ≤ coefficient C * m := small.trans
      (Nat.le_mul_of_pos_left _ (coefficient_one hc))
    have hz := zero_le_one.trans (log_one hl)
    exact short_self (q := q) (P := P) fit
      (by unfold penalty; positivity) (by positivity)
  obtain ⟨scale,hm,hM,fit,near,hash,cost⟩ := cal d hb hd R hl hu U.card bound long
  have scale' : Finish.Scale C d (logD d) t R m ((1100*M : ℕ):ℝ) := by
    push_cast
    exact scale
  have aux := step X H d ha hd ne hv S hr hn R hl hu U.card bound long hm hM fit near scale' q
  exact reduce_table hv hd hl hc cap hm long.le hM fit near hash cost aux

theorem from_histories (run : RecordedWalk) : Conditional.ShorteningEstimate :=
  shortening (select_walk run)

end SampleCompression.Return
end
