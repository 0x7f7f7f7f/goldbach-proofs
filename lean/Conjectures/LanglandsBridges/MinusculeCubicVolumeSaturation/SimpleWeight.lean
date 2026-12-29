import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Geo

noncomputable section
open scoped Classical
namespace MCV
namespace Geo

def refl : J → I → I :=
  ![![0,1,3,2,4,5,8,7,6,10,9,11,12,13,14,17,16,15,20,19,18,21,22,24,23,25,26],
    ![0,1,2,4,3,6,5,9,8,7,10,11,12,13,14,15,16,19,18,17,21,20,23,22,24,25,26],
    ![0,1,2,5,6,3,4,7,8,9,12,11,10,15,14,13,18,17,16,19,20,21,22,23,25,24,26],
    ![0,1,2,3,4,7,9,5,10,6,8,13,12,11,16,15,14,17,18,19,20,21,22,23,24,26,25],
    ![0,2,1,3,4,5,6,7,11,9,13,8,15,10,14,12,16,17,18,19,22,23,20,21,24,25,26],
    ![1,0,2,3,4,5,6,7,8,9,10,14,12,16,11,18,13,20,15,21,17,19,22,23,24,25,26]]

theorem wt_cases (t : I) (i : J) : wt t i = 1 ∨ wt t i = -1 ∨ wt t i = 0 := by
  revert t i
  decide +kernel

theorem wt_injective : Function.Injective wt := by
  have h : ∀ (r t : I), (∀ j, wt r j = wt t j) → r = t := by decide +kernel
  exact fun _ _ he => h _ _ (congrFun he)

set_option maxHeartbeats 1000000 in
theorem refl_wt (i : J) (t : I) (j : J) :
    wt (refl i t) j = wt t j - wt t i * Ctn i j := by
  revert i t j
  decide +kernel

theorem refl_wt_self (i : J) (t : I) : wt (refl i t) i = -wt t i := by
  rw [refl_wt, show Ctn i i = 2 by simp [Ctn]]
  ring

theorem refl_invol (i : J) (t : I) : refl i (refl i t) = t := by
  apply wt_injective
  funext j
  rw [refl_wt, refl_wt_self, refl_wt]
  ring

theorem refl_fixed (i : J) (t : I) (h : wt t i = 0) : refl i t = t := by
  apply wt_injective
  funext j
  rw [refl_wt, h, zero_mul, sub_zero]

def reflEquiv (i : J) : Equiv.Perm I :=
  ⟨refl i, refl i, refl_invol i, refl_invol i⟩

end Geo
end MCV
