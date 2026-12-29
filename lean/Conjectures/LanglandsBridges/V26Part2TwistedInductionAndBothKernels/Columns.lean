import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Chart

/-! Read the diagonal entries and the action on the terminal line from
the columns of an upper triangular element in the split basis. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

open IW
open LiuSplit (Idx Mat)

def Aligned (x : P k n) (gH : ↥D.H →* Mat k n) : Prop :=
  (∀ a : ↥D.H, LiuSplit.B gH a →
    Flag.upper D.g a ∧
    (∀ i : Fin (n-1), gH a (LiuSplit.e (early i)) (LiuSplit.e (early i)) = D.diag a i) ∧
      (Spin.block D.hn (D.g a)).mulVec (x ∘ Spin.idx D.hn) =
        gH a (LiuSplit.e (endIx D.hn)) (LiuSplit.e (endIx D.hn)) • (x ∘ Spin.idx D.hn)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ↥D.H,
    (∀ i j, ‖(gH h - 1) i j‖ < δ) → D.near h ε

variable {D} {x : P k n}

theorem initial_support (D : Setup k G n) (i : Fin (n-1)) (u : Fin n → k)
    (hu : ∀ j, u j ≠ 0 → j ≤ early i) (l : I n) (h : D.initial x u l ≠ 0) :
    ∃ r : Fin (n-1), r ≤ i ∧ l = e (Inert.tail r) := by
  have he : u (endIx D.hn) = 0 := by
    by_contra hn
    exact i.isLt.not_ge (hu _ hn)
  rw [initial_apply,he,zero_smul,add_zero,front,Fintype.linearCombination_apply,Finset.sum_apply] at h
  by_contra hn
  apply h
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hz : u (early j) = 0
  · simp [hz]
  have hne : l ≠ e (lead D.hn j) := fun e => hn ⟨j,hu _ hz,e⟩
  rw [Pi.smul_apply,Pi.single_eq_of_ne hne,smul_zero]

theorem Line.aligned (hx : D.Line x) :
    ∃ gH : ↥D.H →* Mat k n, LiuSplit.model gH ∧ D.Aligned x gH := by
  obtain ⟨A,hA⟩ := hx.complete
  obtain ⟨gH,hm,hg,hn⟩ := D.restricted_model A hA.1 hA.2.1 hA.2.2.1
  refine ⟨gH,hm,?_,hn⟩
  intro a ha
  let col (i j : Fin n) := gH a (LiuSplit.e j) (LiuSplit.e i)
  have hc (i j) (h : col i j ≠ 0) : j ≤ i := by
    obtain ⟨l,hl,he⟩ := ha i (LiuSplit.e j) h
    exact (Sum.inl.inj he).symm ▸ hl
  have him (i : Fin n) :
      (D.g a).mulVec (D.initial x (Pi.single i 1)) = D.initial x (col i) := by
    have he := hg a (Pi.single (LiuSplit.e i) 1)
    rw [Matrix.mulVec_single_one,hA.single,hA.2.2.2] at he
    · exact he.symm
    intro j
    by_contra h
    obtain ⟨_,_,he'⟩ := ha i (LiuSplit.f j) h
    cases he'
  have he (i : Fin (n-1)) (l : I n) :
      D.g a l (e (Inert.tail i)) = D.initial x (col (early i)) l := by
    have h := him (early i)
    rw [D.initial_single_early] at h
    exact (mul_std (D.g a) l (e (Inert.tail i))).symm.trans (congrFun h l)
  refine ⟨?_,?_,?_⟩
  · intro i l h
    rw [he] at h
    exact D.initial_support i _ (hc _) l h
  · intro i
    rw [diag,he,hx.initial_e]
  have h := him (endIx D.hn)
  rw [D.initial_single_last] at h
  rw [Spin.block_mulVec D.hn (D.g a) x hx.out,h,D.initial_idx]

end Setup
end TJ
