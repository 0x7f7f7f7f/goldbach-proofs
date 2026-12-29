import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Radical
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Bounds

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {k : Type} [Field k] (l : Lab) {lam τ u : L} {p q N : Mat (F k)}

def scaled (z : ℤ) (d : L) : Mat (F k) := diagonal fun i => mono (3 * (z + ip (l.root i) d))

theorem scaled_T (z : ℤ) (d : L) :
    l.scaled (k:=k) z d = (mono (3*z) : F k) • (l.T d : Mat (F k)) := by
  apply Matrix.ext
  intro i j
  simp only [scaled,T,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  split
  · rw [mono_mul,mul_add]
  · rw [mul_zero]

theorem scale_eq (e : l.T u * N = p * l.T lam * q) :
    l.scaled (lam 7) u * N = p * l.scaled (lam 7) lam * q := by
  rw [l.scaled_T,l.scaled_T,Matrix.smul_mul,e,Matrix.mul_smul,Matrix.smul_mul]

theorem scaled_over (h : Bounded τ lam) : Over (reg k) (l.scaled (lam 7) lam) := by
  intro i j
  rw [scaled,diagonal_apply]
  split
  · exact (mono_reg _).mpr (by have := (l.top h i).1; omega)
  · exact (reg k).zero_mem

theorem scaled_pole (h : Bounded τ lam) (hp : l.Arc p) (hq : l.Arc q)
    (e : l.T u * N = p * l.T lam * q) (i j : J) :
    mono (3 * (lam 7 + ip (l.root i) u)) * N i j ∈ reg k := by
  have hm := ((arc_over hp).mul (l.scaled_over h)).mul (arc_over hq)
  rw [← l.scale_eq e] at hm
  have h' := hm i j
  rw [scaled,diagonal_mul] at h'
  exact h'

theorem scaled_entry (h : Bounded τ lam) (hm : 0 < m lam 7) (i j : J) :
    initial (l.scaled (lam 7) lam : Mat (F k)) i j =
      (if i = l.j (-θ) then if j = l.j (-θ) then 1 else 0 else 0) := by
  simp only [initial,of_apply,scaled,diagonal_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i = l.j (-θ)
    · rw [ite_eq_left hi,ite_eq_left hi,hi,l.root_j (rt_neg θ_rt),ip_neg_left,θ_ip,add_neg_cancel,
        mul_zero,mono_zero]
      simp
    have hz : lam 7 + ip (l.root i) lam ≠ 0 :=
      fun hz => hi ((l.eq_j_iff (rt_neg θ_rt) _).mpr ((l.top h i).2 hz hm))
    rw [ite_eq_right hi,mono,HahnSeries.coeff_single,ite_eq_right (by omega)]
  rw [ite_eq_right he,HahnSeries.coeff_zero]
  by_cases hi : i = l.j (-θ)
  · rw [ite_eq_left hi,ite_eq_right (show j ≠ l.j (-θ) from fun h => he (hi.trans h.symm))]
  · rw [ite_eq_right hi]

theorem scaled_rank (h : Bounded τ lam) (hm : 0 < m lam 7)
    (hp : l.Arc p) (hq : l.Arc q) (e : l.T u * N = p * l.T lam * q) (i j : J) :
    (mono (3 * (lam 7 + ip (l.root i) u)) * N i j).coeff 0 =
      initial p i (l.j (-θ)) * initial q (l.j (-θ)) j := by
  have hs : initial (l.scaled (lam 7) u * N) =
      initial p * initial (l.scaled (lam 7) lam) * initial q := by
    rw [l.scale_eq e,initial_mul ((arc_over hp).mul (l.scaled_over h)) (arc_over hq),
      initial_mul (arc_over hp) (l.scaled_over h)]
  have h₁ : initial (l.scaled (lam 7) u * N) i j =
      (mono (3 * (lam 7 + ip (l.root i) u)) * N i j).coeff 0 := by
    rw [initial,of_apply,scaled,diagonal_mul]
  rw [← h₁,hs]
  simp [Matrix.mul_apply,l.scaled_entry h hm,mul_ite,ite_mul]

end Flag8.Lab
