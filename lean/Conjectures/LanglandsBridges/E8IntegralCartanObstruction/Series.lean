import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Operators

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

def jet (n : ℕ) (v : Space (PowerSeries K)) : Space K :=
  (fun i => PowerSeries.coeff n (v.1 i), fun b => PowerSeries.coeff n (v.2 b))

def start (c : PowerSeries K) : Space (PowerSeries K) :=
  xi (PowerSeries K) + c • rv (PowerSeries K) beta

def run (v : Space (PowerSeries K)) (word : List (L × PowerSeries K)) : Space (PowerSeries K) :=
  word.foldl (fun w p => x p.1 p.2 w) v

@[simp] theorem jet_add (n : ℕ) (u v : Space (PowerSeries K)) : jet n (u+v) = jet n u + jet n v := by
  ext <;> simp [jet]

theorem coord_jet (n : ℕ) (v : Space (PowerSeries K)) (a : L) :
    coord (jet n v) a = PowerSeries.coeff n (coord v a) := by
  by_cases ha : Rt a
  · rw [coord_rt _ ha, coord_rt _ ha]
    rfl
  · rw [coord_not _ ha, coord_not _ ha, map_zero]

end EIC
