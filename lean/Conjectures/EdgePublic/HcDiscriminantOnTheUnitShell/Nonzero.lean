import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace UnitDisc
open Filter Topology

theorem nonzero {L K : Type} [Field L] [Field K] [Algebra L K]
    (p:ℕ) [Fact p.Prime] [CharP K p] (hp:5≤p) (a:K) (ha:IsIntegral L a)
    (hd:(minpoly L a).natDegree=p) (v:Fin (p-1) → L) (hv:v≠0) :
    (∑ i : Fin (p-1), ((p-1-i.val : ℕ):K)*(algebraMap L K (v i))*a^(p-2-i.val)) ≠ 0 := by
  -- The degree alone suffices for linear independence of these powers.
  have _ := ha
  intro h
  apply hv
  let e : Fin (p-1) → Fin (minpoly L a).natDegree :=
    fun i => ⟨p-2-i.val, by omega⟩
  have he : Function.Injective e := by
    intro i j hij
    have hij' : p-2-i.val = p-2-j.val := congrArg Fin.val hij
    apply Fin.ext
    omega
  have hlin : LinearIndependent L (fun i : Fin (p-1) => a^(p-2-i.val)) :=
    (linearIndependent_pow (K := L) a).comp e he
  let c : Fin (p-1) → L := fun i => ((p-1-i.val : ℕ) : L) * v i
  have hc : ∑ i, c i • a^(p-2-i.val) = 0 := by
    simpa only [c, Algebra.smul_def, map_mul, map_natCast] using h
  funext i
  have hz := congrArg (algebraMap L K) (Fintype.linearIndependent_iff.mp hlin c hc i)
  simp only [c, map_mul, map_natCast, map_zero] at hz
  have hn : ((p-1-i.val : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hdv => (show p-1-i.val < p by omega).not_ge (Nat.le_of_dvd (by omega) hdv)
  exact (algebraMap L K).injective ((mul_eq_zero.mp hz).resolve_left hn |>.trans (map_zero _).symm)

end UnitDisc
