import Mathlib
import Conjectures.Bsd.ClosureLowerWaveDV1
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.SheetRectangles
import Conjectures.Bsd.ClosureExportRadcomC04Full3


noncomputable section

namespace Conjectures.Bsd.BookModel

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet

private def zeroCharge (G : Sheet) : G.Charge where
  eval _ := 0
  zero := rfl
  val _ _ := rfl
  map := by
    intro f U h
    exact zero_add (0 : ℝ)

def trivialCoh (G : Sheet) [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
    [G.StrictZero] [G.Tag] [G.Length] [G.Complete] [G.ProductLength] : Coh :=
  Coh.Over.coh (G := G)
    { C := G
      η := G.idMap
      charge := zeroCharge G
      Bundle := fun _ => True
      bundle_iff := by
        intro A
        exact ⟨fun _ _ _ h => h, fun _ => trivial⟩
      pos := by
        intro A hr hne
        change A.rk = 0 at hr
        exact (hne (Ob.rk_eq_zero.mp hr)).elim
      torsion := fun _ => ⟨⊥, bot_le, rfl, trivial⟩
      cover := fun A => ⟨A.id, rfl, trivial, Ob.epi_id A⟩
      one := trivial
      mul := by
        intro A B hA hB
        trivial
      flat := by
        intro A hA
        exact Biexact.flat A
      d_mul := by
        intro A hA B
        change (0 : ℝ) = A.rk * 0 + 0 * B.rk
        rw [mul_zero, zero_mul, add_zero] }

variable (G : Sheet) [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle]
  [G.StrictZero] [G.Tag] [G.Length] [G.Complete] [G.ProductLength]

private theorem reg_iff (A : G.Ob) (X : G.Cut) :
    (trivialCoh G).Reg A X ↔ X ≤ A.full := by
  constructor
  · exact fun h => h.le
  · intro h
    exact ⟨⟨trivial, h⟩, X, h, rfl⟩

instance trivialCohMetric : (trivialCoh G).Metric where
  complete := inferInstanceAs G.Complete
  closed := by
    intro A hA
    change G.Ob at A
    change IsClosed {p : G.Cut × ℝ | (trivialCoh G).Reg A p.1 ∧ p.2 ≤ 0}
    simp only [reg_iff G A]
    have h₁ : IsClosed (Set.Iic A.full) := isClosed_Iic
    have h₂ : IsClosed (Set.Iic (0 : ℝ)) := isClosed_Iic
    exact h₁.prod h₂
  bdd := by
    intro A hA
    exact ⟨0, fun _ _ => le_rfl⟩

instance trivialCohStrict : (trivialCoh G).Strict where
  tag := inferInstanceAs G.Tag
  zero := inferInstanceAs G.StrictZero
  strict := inferInstanceAs G.idMap.Strict
  roof := fun A => A.id
  roof_tgt := fun _ => rfl
  roof_src := fun _ => trivial
  roof_epi := fun A => Ob.epi_id A
  roof_id := by
    intro A hA
    rfl
  rename := by
    intro p i hp hb hi hs
    exact ⟨i, hs, hi, rfl, fun h => (h trivial).elim⟩
  compare := by
    intro f hf he hr
    exact he
  roof_mul := by
    intro A B h
    exact (h trivial).elim
  roof_plus := fun A B => (Arr.id_plus_id A B).symm
  roof_tag := by
    intro A r
    change G.Ob at A
    refine ⟨rfl, ?_⟩
    change Arr.comp (A.tag r).id (A.enter r) = Arr.comp (A.enter r) A.id
    exact (Arr.id_comp (Ob.tgt_enter A r)).trans (Arr.comp_id (Ob.src_enter A r)).symm
  roof_quot := by
    intro A U hU h
    exact (h trivial).elim
  roof_sub := by
    intro A U hU h
    exact (h trivial).elim

theorem neutral_all (A : G.Ob) : (trivialCoh G).Neutral A := by
  apply Coh.neutral_iff.mpr
  exact ⟨trivial, rfl, fun _ _ => le_rfl⟩

open HeckeWeil.AR MeasureTheory

private theorem zero_degree_call (A : G.Ob) (t : ℝ) :
    ((trivialCoh G).D A).H t = A.rk * max (-t) 0 := by
  let f (X : G.Cut) := (0 : ℝ) - t * len X
  change sSup (f '' {X : G.Cut | (trivialCoh G).Reg A X}) = _
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total t 0 with ht | ht
    · refine ⟨A.full, (reg_iff G A _).mpr le_rfl, ?_⟩
      rw [max_eq_left (neg_nonneg.mpr ht)]
      dsimp [f]
      ring
    · refine ⟨⊥, (reg_iff G A _).mpr bot_le, ?_⟩
      rw [max_eq_right (neg_nonpos.mpr ht)]
      simp [f]
  · rintro y ⟨X, hX, rfl⟩
    have hlen : len X ≤ A.rk := len_mono ((reg_iff G A X).mp hX)
    calc
      f X = len X * (-t) := by unfold f; ring
      _ ≤ len X * max (-t) 0 := mul_le_mul_of_nonneg_left (le_max_left ..) X.len_nonneg
      _ ≤ A.rk * max (-t) 0 := mul_le_mul_of_nonneg_right hlen (le_max_right ..)

private theorem trivial_slope (A : G.Ob) :
    (trivialCoh G).slope A = (1 : SLaw).scale A.rk := by
  let D := (trivialCoh G).D A
  have h : ((1 : SLaw).scale A.rk).call = D.H := by
    funext t
    have h1 : (1 : SLaw).call t = max (-t) 0 := by simp [SLaw.call]
    have hs : ((1 : SLaw).scale A.rk).call t =
        (A.rk.toNNReal : ℝ) * (1 : SLaw).call t :=
      integral_smul_nnreal_measure _ _
    rw [hs, Real.coe_toNNReal _ A.rk_nonneg, h1]
    exact (zero_degree_call G A t).symm
  have hc : D.slope.call = D.H :=
    Classical.epsilon_spec (p := fun σ : SLaw => σ.call = D.H) ⟨_, h⟩
  exact SLaw.ext (Strike.ext D.slope.integrable ((1 : SLaw).scale A.rk).integrable
    (congrFun (hc.trans h.symm)))

instance trivialCohTensorCompat : (trivialCoh G).TensorCompat where
  mul := by
    intro A B hA hB
    change G.Ob at A B
    change (trivialCoh G).slope (A * B) = _
    rw [trivial_slope G (A * B), trivial_slope G A, trivial_slope G B, Ob.rk_mul]
    unfold SLaw.scale
    rw [Real.toNNReal_mul A.rk_nonneg, mul_smul, smul_mul_assoc, one_mul]

theorem bookClear_all (A : G.Ob) (x : A.Flag) : (trivialCoh G).BookClear A x := by
  intro t
  exact ⟨(reg_iff G A _).mpr (ShaFiniteness.F.atCut_le (U := A.full) x t), rfl⟩

end Conjectures.Bsd.BookModel

end
