import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.JetData

noncomputable section
open scoped Classical
namespace EIC

def exits (b : L) : List (L × ℤ) :=
  (List.finRange 8).filterMap fun i =>
    if xiCoeff b i = 0 then none else some (b + e i, xiCoeff b i)

theorem sum_xiCoeff {K : Type} [Field K] (X : Space K) (b : L) :
    (∑ i : I, (xiCoeff b i : K) * coord X (b + e i)) =
      ((exits b).map (fun p => (p.2 : K) * coord X p.1)).sum := by
  unfold exits
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  generalize List.finRange 8 = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : xiCoeff b i = 0 <;> simp [h, ih]

end EIC
