import Mathlib

theorem Conjectures.LanglandsBridges.V222Part9E7ParityLattice : (by
  classical
  exact
    let C : Matrix (Fin 7) (Fin 7) ℤ :=
      !![2,0,-1,0,0,0,0;0,2,0,-1,0,0,0;-1,0,2,-1,0,0,0;
        0,-1,-1,2,-1,0,0;0,0,0,-1,2,-1,0;0,0,0,0,-1,2,-1;0,0,0,0,0,-1,2]
    ∀ (d : Fin 7 → ℤ) (deg : (Fin 7 → ℤ) →+ ℤ),
      C.mulVec d = (fun _ => 2) →
      (∀ x, Even (deg (C.mulVec x))) → Odd (deg (Pi.single 6 1)) →
      d 6 = 27 ∧
      ∀ l : Fin 7 → ℤ, (Even (∑ i, d i * l i) ↔ ∃ x, C.mulVec x = l) ∧
        (∑ i, d i * l i) ≡ deg l [ZMOD 2]) := by
  intro C d deg hd he ho
  have h (i) := congrFun hd i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  norm_num [C,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
  have a0 : d 0 = 34 := by omega
  have a1 : d 1 = 49 := by omega
  have a2 : d 2 = 66 := by omega
  have a3 : d 3 = 96 := by omega
  have a4 : d 4 = 75 := by omega
  have a5 : d 5 = 52 := by omega
  have a6 : d 6 = 27 := by omega
  refine ⟨a6,fun l => ?_⟩
  let b := l 1 + l 4 + l 6
  let z := l - b • Pi.single (6 : Fin 7) (1 : ℤ)
  let x : Fin 7 → ℤ := ![
    2*z 0+2*z 1+3*z 2+4*z 3+3*z 4+2*z 5+z 6,
    2*z 0+2*z 1+4*z 2+6*z 3+3*z 4+3*z 5,
    3*z 0+4*z 1+6*z 2+8*z 3+6*z 4+4*z 5+2*z 6,
    4*z 0+6*z 1+8*z 2+12*z 3+9*z 4+6*z 5+3*z 6,
    3*z 0+2*z 1+6*z 2+9*z 3+5*z 4+5*z 5,
    2*z 0+3*z 1+4*z 2+6*z 3+5*z 4+4*z 5+2*z 6,
    z 0+2*z 2+3*z 3+z 4+2*z 5]
  have hx : C.mulVec x = z := by
    ext i
    fin_cases i <;> norm_num [C,x,z,b,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply] <;> ring
  have hdeg := he x
  rw [hx] at hdeg
  unfold z at hdeg
  rw [map_sub,map_zsmul,smul_eq_mul] at hdeg
  obtain ⟨t,ht⟩ := hdeg
  obtain ⟨u,hu⟩ := ho
  have hmod : (∑ i, d i * l i) ≡ deg l [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨t+b*u-(17*l 0+24*l 1+33*l 2+48*l 3+37*l 4+26*l 5+13*l 6),?_⟩
    rw [hu] at ht
    simp [Fin.sum_univ_succ,a0,a1,a2,a3,a4,a5,a6]
    unfold b at *
    linear_combination ht
  refine ⟨?_,hmod⟩
  rw [Int.modEq_iff_dvd] at hmod
  constructor
  · intro h
    rw [even_iff_two_dvd] at h
    have hb : 2 ∣ b := by
      rw [hu] at ht
      have eq : deg l = b + 2*(t+b*u) := by linear_combination ht
      omega
    obtain ⟨v,hv⟩ := hb
    let y : Fin 7 → ℤ := ![2,3,4,6,5,4,3]
    have hy : C.mulVec y = (2:ℤ) • Pi.single (6 : Fin 7) (1:ℤ) := by
      ext i;fin_cases i <;> norm_num [C,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply]
    refine ⟨x + v • y,?_⟩
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,hx,hy,smul_smul,mul_comm v,← hv]
    exact sub_add_cancel _ _
  · rintro ⟨y,rfl⟩
    have h := he y
    rw [even_iff_two_dvd] at h ⊢
    omega
