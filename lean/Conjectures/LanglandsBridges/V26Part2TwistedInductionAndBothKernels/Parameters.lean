import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Columns
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Character

/-! The first n-1 parameters are unchanged. The last parameter is obtained
from the determinant square class on the extra isotropic line. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)


def parameters (i : Fin n) : ℂ :=
  if h : i.val < n-1 then D.α ⟨i.val,h⟩ else D.s

theorem parameters_early (i : Fin (n-1)) : D.parameters (early i) = D.α i := by
  rw [parameters,dite_eq_left (show (early i).val < n-1 from i.isLt)]
  rfl

theorem parameters_end : D.parameters (endIx D.hn) = D.s := by
  rw [parameters,dite_eq_right (show ¬ (endIx D.hn).val < n-1 from lt_irrefl _)]

theorem parameters_ne (i : Fin n) : D.parameters i ≠ 0 := by
  rcases fin_cases_last D.hn i with rfl|⟨j,rfl⟩
  · rw [D.parameters_end]
    rcases D.sign with h | h <;> rw [h] <;> norm_num
  rw [D.parameters_early]
  exact D.αne _

theorem prod_end (hn : 2 ≤ n) (v : Fin n → ℂ) :
    ∏ i, v i = (∏ i : Fin (n-1), v (early i)) * v (endIx hn) := by
  cases n with
  | zero => omega
  | succ m => exact Fin.prod_univ_castSucc v

variable {D} {x : P k n} {gH : ↥D.H →* LiuSplit.Mat k n}

theorem Line.output (hx : D.Line x) (hg : D.Aligned x gH) (a : ↥D.H)
    (ha : LiuSplit.B gH a) :
    D.out a = LiuSplit.chi gH D.q D.ord D.parameters a := by
  obtain ⟨hb,hd,he⟩ := hg.1 a ha
  have hv := Spin.value_eigen hx.restrict_ne ((Spin.Q_block D.hn x hx.off).trans hx.iso)
    he D.ord D.ord_mul D.s D.sign (D.spin_spec (D.spin_upper a.property hb).exists)
  rw [Setup.out,hv,mul_comm,LiuSplit.chi,prod_end D.hn,D.parameters_end,
    show n-1-(endIx D.hn).val = 0 from Nat.sub_self _,pow_zero,div_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D.parameters_early,hd]
  rfl

theorem Line.induced (hx : D.Line x) (hg : D.Aligned x gH)
    {v : ↥D.H → ℂ} (hv : D.dst v) :
    LiuSplit.PS gH D.q D.ord D.parameters v := by
  refine ⟨fun a ha h => ?_,?_⟩
  · rw [hv.1 a (hg.1 a ha).1,hx.output hg a ha]
  obtain ⟨ε,hε,h⟩ := hv.2
  obtain ⟨δ,hδ,hd⟩ := hg.2 ε hε
  exact ⟨δ,hδ,fun a ha => h a (hd a ha)⟩

end Setup
end TJ
