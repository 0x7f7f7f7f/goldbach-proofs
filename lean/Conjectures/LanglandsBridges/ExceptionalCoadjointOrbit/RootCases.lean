import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Criteria
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GRank
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GTop
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GLaws
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ERank
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightLaws
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.TopPaths
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.TopReduce
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ArcLift

noncomputable section
open scoped Classical
namespace ECO

theorem criterionG {a : Fin 6 → Vec 2} (ha : Good 2 a)
    (k : Type) [Field k] [CharP k 2] : Criterion a 2 k := by
  let q := gEquiv ha 3
  have hq : wt a q = 2+1 := by rw [show q = gEquiv ha 3 from rfl, g_wt ha]; decide +kernel
  refine ⟨g_wt_lt ha, regularG ha k, raiseG ha (Polynomial k), topG ha k, q,
    (fun i => if i = q then (1 : k) else 0), rankG ha k, hq, ?_, by simp, ?_⟩
  · intro i hi
    exact ite_eq_right (by rintro rfl; exact hi hq)
  · have M : combo a 2 (fun i => if i = q then (1 : k) else 0) = gen a k 2 q := by
      simp [combo, ite_smul]
    rw [M]
    exact kernelG ha k

theorem criterion8 {a : Fin 120 → Vec 8} (ha : Good 5 a)
    (k : Type) [Field k] [CharP k 5] : Criterion a 5 k := by
  have h2 : IsUnit (2 : k) := by
    rw [isUnit_iff_ne_zero, Ne, ← Nat.cast_ofNat, CharP.cast_eq_zero_iff k 5]
    decide
  have hu : IsUnit (2 : Polynomial k) := by
    simpa only [map_ofNat] using h2.map (algebraMap k (Polynomial k))
  refine ⟨e_wt_lt ha, regular8 ha k, raise8 ha hu, ?_, eq8 a, ek a k, rank8 ha k,
    eq8_wt ha, ek_supp ha k, ek_q ha k, ?_⟩
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hz : IsUnit (2 : ZMod (5 * 5)) :=
      ⟨⟨2,13,by decide +kernel,by decide +kernel⟩,rfl⟩
    have ht : IsUnit (2 : Polynomial (ZMod (5 * 5))) := by
      simpa only [map_ofNat] using hz.map (algebraMap _ (Polynomial (ZMod (5 * 5))))
    refine top_of_arc (j := ej8 a) ha (arc_lift_mod ha (e_wt_lt ha) (regular8 ha _)
      (raise8 ha ht) (ek_supp ha _) (ek_xi ha _) ?_)
    rw [show (5:ℕ) - 1 = 4 by decide, ew8_pow ha]
    decide +kernel
  · rw [ek_xi ha]
    have hz : (5 : k) = 0 := by simpa using CharP.cast_eq_zero k 5
    rw [hz, zero_smul]

end ECO
