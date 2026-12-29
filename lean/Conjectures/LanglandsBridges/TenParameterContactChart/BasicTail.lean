import Conjectures.LanglandsBridges.TenParameterContactChart.Basic
import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedChange

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

def tail (j : Fin 55) : I := .inr (Fin.natAdd 2 j)

theorem tail_injective : Function.Injective tail := by
  intro i j h
  apply Fin.ext
  have hs := congrArg Fin.val (Sum.inr.inj h)
  change 2 + i.val = 2 + j.val at hs
  omega

def xi : I := .inr 0
def yi : I := .inr 1

theorem split_indices (i : I) : (∃ k, i = Sum.inl k) ∨ i = xi ∨ i = yi ∨ i ∈ Set.range tail := by
  rcases i with i | i
  · exact .inl ⟨i,rfl⟩
  right
  induction i using Fin.addCases (m := 2) (n := 55)
  all_goals rename_i i
  · fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨i,rfl⟩)

theorem xi_free : xi ∉ Set.range tail := by
  rintro ⟨j,h⟩
  have hj := congrArg Fin.val (Sum.inr.inj h)
  change 2 + j.val = 0 at hj
  omega

theorem yi_free : yi ∉ Set.range tail := by
  rintro ⟨j,h⟩
  have hj := congrArg Fin.val (Sum.inr.inj h)
  change 2 + j.val = 1 at hj
  omega

theorem base_free (i : Fin 128) : Sum.inl i ∉ Set.range tail := by
  rintro ⟨j,h⟩
  cases h

end TC
