import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Lattice

noncomputable section
open scoped Classical
namespace EFC

theorem root_eq_of_mod_three {K : Type} [CommRing K] [CharP K 3]
    {a b : L} (ha : Rt a) (hb : Rt b) (h : ∀ i : I, (a i : K) = b i) : a = b := by
  have hd (i : I) : ∃ x : ℤ, a i - b i = 3 * x :=
    (CharP.intCast_eq_zero_iff K 3 (a i - b i)).mp (by rw [Int.cast_sub, h i, sub_self])
  choose d hd using hd
  have he : a - b = (3 : ℤ) • d := funext hd
  have hp : 0 ≤ D (a + b) (a + b) := by
    by_cases hz : a + b = 0
    · rw [hz, D_zero_left]
    · exact (norm_pos _ hz).le
  have heq : D (a + b) (a + b) + D (a - b) (a - b) = 4 := by
    simp only [D_add_left, D_add_right, D_sub_left, D_sub_right]
    unfold Rt at ha hb
    omega
  rw [he, D_smul_left, D_smul_right] at heq
  have hz : d = 0 := by
    by_contra hn
    have := norm_pos d hn
    omega
  exact sub_eq_zero.mp (he.trans (by rw [hz, smul_zero]))

theorem finite_roots : Finite Root := by
  apply Finite.of_injective (fun a : Root => fun i : I => (a.val i : ZMod 3))
  intro a b h
  exact Subtype.ext (root_eq_of_mod_three (K := ZMod 3) a.property b.property (congrFun h))

instance rootFinite : Finite Root := finite_roots

end EFC
