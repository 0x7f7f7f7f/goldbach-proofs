import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Edges
import Conjectures.TwinPrimes.OddtwinCuspGeometricUnfolding

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R)

open DSWBlock.Arr hiding map_mul map_one

abbrev Mat (S : Type) := Matrix (Fin 2) (Fin 2) S
abbrev rat : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)

def array {S : Type} : Arr S ≃ Mat S where
  toFun A := !![A.a, A.b; A.c, A.d]
  invFun A := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma array_det (A : Arr R) : (array A).det = A.det := by
  rw [Matrix.det_fin_two]
  rfl

lemma array_mul (A B : Arr R) : array (A*B) = array A * array B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

def rational (A : Arr K[X]) : Mat (RatFunc K) := (array A).map rat

lemma rational_det (A : Arr K[X]) : (rational A).det = rat A.det := by
  rw [rational, Matrix.det_fin_two, Arr.det, map_sub, map_mul, map_mul]
  rfl

lemma rational_mul (A B : Arr K[X]) : rational (A*B) = rational A * rational B := by
  rw [rational, array_mul]
  rw [Matrix.map_mul]; rfl

lemma rational_scalar (b : K[X]) : rational (Arr.scalar b) = rat b • (1 : Mat (RatFunc K)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rational, Arr.scalar] <;> rfl

lemma rational_inv {A : Arr K[X]} (h : A.det ≠ 0) :
    (rational A)⁻¹ = (rat A.det)⁻¹ • rational A.adj := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, ← rational_mul, adj_mul, rational_scalar, smul_smul,
    inv_mul_cancel₀ (CGU.ed_rat_ne _ h), one_smul]

lemma adj_prod (A B : Arr R) : (A*B).adj = B.adj*A.adj := by
  apply Arr.ext <;> simp [adj] <;> ring

lemma small_iff {b : K[X]} (hb : b.Monic) (p : K[X]) :
    CGU.qsm ((rat b)⁻¹ * rat p) ↔ p = 0 ∨ p.natDegree < b.natDegree := by
  by_cases hp : p=0
  · simp [hp, CGU.qsm]
  have hx : rat b ≠ 0 := CGU.ed_rat_ne _ hb.ne_zero
  have hy : rat p ≠ 0 := CGU.ed_rat_ne _ hp
  rw [CGU.qsm, RatFunc.intDegree_mul (inv_ne_zero hx) hy, RatFunc.intDegree_inv]
  simp only [mul_eq_zero, inv_eq_zero, hx, hy, hp, false_or, rat, RatFunc.intDegree_polynomial]
  omega

lemma small0_iff {b : K[X]} (hb : b.Monic) (p : K[X]) :
    CGU.qsm ((rat b)⁻¹ * rat p) ↔ Slot b.natDegree 0 p ∧ rim b.natDegree 0 p = 0 := by
  rw [small_iff hb]
  constructor
  · rintro (rfl|h)
    · simp
    · exact ⟨.inr (by omega),rim_lt (by omega)⟩
  · rintro ⟨h,he⟩
    exact (h.low he).imp_right fun _ => by omega

lemma small1_iff {b : K[X]} (hb : b.Monic) (p : K[X]) :
    CGU.qsm ((rat b)⁻¹ * rat p - 1) ↔ Slot b.natDegree 0 p ∧ rim b.natDegree 0 p = 1 := by
  have hx : rat b ≠ 0 := CGU.ed_rat_ne _ hb.ne_zero
  have hs : Slot b.natDegree 0 b := .inr (by omega)
  have he : rim b.natDegree 0 b = 1 := by rw [rim_eq (Nat.add_zero _),hb.leadingCoeff]
  rw [show (rat b)⁻¹ * rat p - 1 = (rat b)⁻¹ * rat (p-b) by
        rw [map_sub, mul_sub, inv_mul_cancel₀ hx],
      small0_iff hb, rim_sub, he, sub_eq_zero]
  refine and_congr_left' ⟨fun h => ?_,fun h => h.sub hs⟩
  simpa only [sub_add_cancel] using h.add hs

lemma infinity_iff {b : K[X]} (hb : b.Monic) (A : Arr K[X]) :
    CGU.qK ((rat b)⁻¹ • rational A) ↔ Fits b.natDegree b.natDegree A 1 := by
  have h0 : ∀ p : K[X], CGU.qsm ((rat b)⁻¹ * rat p - 0) ↔
      Slot b.natDegree 0 p ∧ rim b.natDegree 0 p = 0 := fun p => by rw [sub_zero, small0_iff hb]
  constructor
  · intro h
    obtain ⟨ha,ra⟩ := (small1_iff hb A.a).mp (h 0 0)
    obtain ⟨hb',rb⟩ := (h0 A.b).mp (h 0 1)
    obtain ⟨hc,rc⟩ := (h0 A.c).mp (h 1 0)
    obtain ⟨hd,rd⟩ := (small1_iff hb A.d).mp (h 1 1)
    exact ⟨⟨ha,hb',hc,hd⟩,Arr.ext ra rb rc rd⟩
  · rintro ⟨h,he⟩ i j
    obtain ⟨ra,rb,rc,rd⟩ := Arr.ext_iff.mp he
    fin_cases i <;> fin_cases j
    · exact (small1_iff hb A.a).mpr ⟨h.a,ra⟩
    · exact (h0 A.b).mpr ⟨h.b,rb⟩
    · exact (h0 A.c).mpr ⟨h.c,rc⟩
    · exact (small1_iff hb A.d).mpr ⟨h.d,rd⟩

lemma test_iff (f g : Frame K) (hdet : f.mat.det = g.mat.det)
    {Z : Arr K[X]} (hz : Z.det = 1) :
    CGU.qK ((rational f.mat)⁻¹ * rational Z * rational g.mat) ↔
      f.pos = g.pos ∧ ∃ t ∈ V K (depth f.pos), f.gamma.adj * Z * g.gamma = upper t := by
  have h : (f.gamma.adj * Z * g.gamma).det = 1 := by simp [hz,f.unimod,g.unimod]
  rw [rational_inv f.monic.ne_zero, Matrix.smul_mul, Matrix.smul_mul, ← rational_mul,
    ← rational_mul, infinity_iff f.monic, f.degree]
  have he : f.mat.adj * Z * g.mat = f.red.adj * ((f.gamma.adj * Z * g.gamma) * g.red) := by
    simp only [Frame.mat, adj_prod, mul_assoc]
  rw [he, frame_iff, frame_match _ _ h hdet]

end Shell
