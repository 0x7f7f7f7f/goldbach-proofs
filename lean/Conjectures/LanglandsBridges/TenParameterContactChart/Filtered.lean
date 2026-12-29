import Conjectures.LanglandsBridges.TenParameterContactChart.Expansion

noncomputable section
open scoped Classical
open MvPolynomial Matrix

namespace TC.Split
variable {V J R : Type} [CommRing R] [Fintype V]
variable {wt : V → ℕ} {w : J → ℕ} {t : ℕ}
variable {D N A Q : Matrix J J (MvPolynomial V R)}

structure StrictGrade (wt : V → ℕ) (w : J → ℕ) (t : ℕ)
    (A : Matrix J J (MvPolynomial V R)) : Prop where
  deg : grade wt w t A
  vanish : ∀ i j, t ≤ w i + w j → A i j = 0

theorem StrictGrade.sub (h : StrictGrade wt w t A) (g : StrictGrade wt w t N) :
    StrictGrade wt w t (A - N) := by
  refine ⟨fun i j => (h.deg i j).sub (g.deg i j),?_⟩
  intro i j he
  rw [Matrix.sub_apply,h.vanish i j he,g.vanish i j he,sub_zero]

theorem StrictGrade.scale (h : StrictGrade wt w t A) (c : R) :
    StrictGrade wt w t ((C c : MvPolynomial V R) • A) := by
  constructor
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    exact (Hom.C wt c _).trans (h.deg i j)
  intro i j he
  rw [Matrix.smul_apply,h.vanish i j he,smul_zero]

theorem zeroWeight {p : MvPolynomial V R} {n : ℕ}
    (hw : ∀ i, 0 < wt i) (hp : Hom wt p n t) (he : t ≤ n) :
    p = C (constantCoeff p) := by
  rw [constantCoeff_eq,← vars_eq_empty_iff_eq_C]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have := hp.weight_le hi
  have := hw i
  omega

theorem strip_constant (hw : ∀ i, 0 < wt i) (hN : grade wt w t N) :
    StrictGrade wt w t (N - (N.map constantCoeff).map C) := by
  constructor
  · intro i j
    apply (hN i j).sub
    change Hom wt (C (constantCoeff (N i j))) (w i + w j) t
    by_cases he : w i + w j = t
    · rw [he]
      exact Hom.C _ _ _
    rw [(hN i j).constant_zero he,map_zero]
    exact Hom.zero _ _ _
  intro i j he
  exact sub_eq_zero.mpr (zeroWeight hw (hN i j) he)

def close {S : Type} (w : J → ℕ) (t n : ℕ) (A Q : Matrix J J S) :=
  ∀ i j, t < w i + w j + n → A i j = Q i j

variable [Fintype J]
variable {K : Matrix J J R}

theorem StrictGrade.cross (h : StrictGrade wt w t A)
    (hk : ∀ i j, w i + w j ≠ t → K i j = 0) :
    StrictGrade wt w t (Aᵀ * (K.map C * A)) := by
  constructor
  · intro i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Finset.mul_sum]
    apply Hom.sum
    intro k _
    apply Hom.sum
    intro l _
    by_cases he : w k + w l = t
    · exact ((h.deg k i).mul ((Hom.C wt _ _).trans (h.deg l j))).adjust (by omega)
    rw [hk k l he,map_zero,zero_mul,mul_zero]
    exact Hom.zero _ _ _
  intro i j hij
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  by_cases he : w k + w l = t
  · by_cases hki : t ≤ w k + w i
    · rw [h.vanish k i hki,zero_mul]
    rw [h.vanish l j (by omega),mul_zero,mul_zero]
  rw [hk k l he,map_zero,zero_mul,mul_zero]

theorem cross_close {n : ℕ} (h : StrictGrade wt w t A) (g : StrictGrade wt w t Q)
    (hk : ∀ i j, w i + w j ≠ t → K i j = 0) (hn : close w t n A Q) :
    close w t (n+1) (Aᵀ * (K.map C * A)) (Qᵀ * (K.map C * Q)) := by
  intro i j hij
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : w k + w l = t
  · by_cases hki : t ≤ w k + w i
    · rw [h.vanish k i hki,g.vanish k i hki,zero_mul,zero_mul]
    by_cases hlj : t ≤ w l + w j
    · rw [h.vanish l j hlj,g.vanish l j hlj,mul_zero,mul_zero,mul_zero]
    rw [hn k i (by omega),hn l j (by omega)]
  rw [hk k l he,map_zero,zero_mul,zero_mul,mul_zero,mul_zero]

/-- The quadratic correction gains one unit of weight at every iteration.
There is no convergence hypothesis and all iterates are polynomials. -/
theorem filtered_solve (hD : StrictGrade wt w t D) (c : R)
    (hk : ∀ i j, w i + w j ≠ t → K i j = 0) :
    ∃ A : Matrix J J (MvPolynomial V R), StrictGrade wt w t A ∧
      A + (C c : MvPolynomial V R) • (Aᵀ * (K.map C * A)) = D := by
  let F := fun A : Matrix J J (MvPolynomial V R) => D - (C c : MvPolynomial V R) • (Aᵀ * (K.map C * A))
  have hs (A) (ha : StrictGrade wt w t A) : StrictGrade wt w t (F A) :=
    hD.sub ((ha.cross hk).scale c)
  have h (n : ℕ) : ∃ A, StrictGrade wt w t A ∧ close w t n A (F A) := by
    induction n with
    | zero =>
      have hz : StrictGrade wt w t (0 : Matrix J J (MvPolynomial V R)) :=
        ⟨fun _ _ => Hom.zero _ _ _,fun _ _ _ => rfl⟩
      refine ⟨0,hz,?_⟩
      intro i j he
      exact ((hs _ hz).vanish i j (by omega)).symm
    | succ n ih =>
      obtain ⟨A,ha,hn⟩ := ih
      refine ⟨F A,hs _ ha,?_⟩
      intro i j he
      have heq := cross_close ha (hs _ ha) hk hn i j he
      change (D - (C c : MvPolynomial V R) • (Aᵀ * (K.map C * A)) : Matrix J J (MvPolynomial V R)) i j =
        (D - (C c : MvPolynomial V R) • ((F A)ᵀ * (K.map C * F A)) : Matrix J J (MvPolynomial V R)) i j
      rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,heq]
  obtain ⟨A,ha,hc⟩ := h (t+1)
  refine ⟨A,ha,eq_sub_iff_add_eq.mp ?_⟩
  exact Matrix.ext fun i j => hc i j (by omega)

end TC.Split
