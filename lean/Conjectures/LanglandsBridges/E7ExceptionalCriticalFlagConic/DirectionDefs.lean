import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Data

noncomputable section
open scoped Classical
namespace EFC

def dir (K : Type) [Field K] : Space K := rv K slope - rv K side

def lin {K : Type} [Field K] (n : Space K) : Space K :=
  ad (dir K) (start K) + ad n (ad (dir K) (start K))

theorem top_dir (K : Type) [Field K] : top (dir K) := by
  refine ⟨by simp [dir, rv], ?_⟩
  intro a ha
  by_cases hr : Rt a
  · have hs : a ≠ slope := by
      rintro rfl
      exact ha ⟨hr, rfl⟩
    have ht : a ≠ side := by
      rintro rfl
      exact ha ⟨hr, rfl⟩
    rw [dir, coord_sub, coord_rv K slope hr, coord_rv K side hr, ite_eq_right hs,
      ite_eq_right ht, sub_self]
  · exact coord_not _ hr

end EFC
