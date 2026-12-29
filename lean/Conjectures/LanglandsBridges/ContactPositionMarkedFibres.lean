import Mathlib

/-! Each invertible coordinate gives a three-column presentation,
which can then be normalized at any invertible minor. The fibre ideals
are computed with a projection that sets one variable to zero. -/


namespace CM
noncomputable section
variable {R : Type} [CommRing R]

abbrev V (R : Type) := Fin 6 → R
abbrev Pick := Fin 3 → Fin 6
def e (i j : Fin 6) : R := if j = i then 1 else 0
def sh (x : V R) : V R := ![0,0,0,x 0,x 1,x 2]

def mat (p : Pick) (Y : Fin 3 → V R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => Y j (p i)

def det (p : Pick) (x y z : V R) := (mat p ![x,y,z]).det

def pl (d : V R) (p : Pick) :=
  d 0 * det p (e 4) (e 2) (e 5) + d 1 * det p (e 3) (e 2) (e 5) +
    d 2 * (det p (e 4) (e 0) (e 5) + det p (e 4) (e 2) (e 3)) +
    d 3 * det p (e 3) (e 0) (e 5) + d 4 * det p (e 4) (e 0) (e 3) +
    d 5 * det p (e 4) (e 3) (e 5)

def Stable (Y : Fin 3 → V R) := ∀ i, sh (Y i) ∈ Submodule.span R (Set.range Y)
def Present (d : V R) :=
  ∃ (s : R) (Y : Fin 3 → V R), IsUnit s ∧ Stable Y ∧ ∀ q, pl d q = s * (mat q Y).det

lemma rebase (d : V R) (hd : Present d) (p : Pick) (hp : IsUnit (pl d p)) :
    ∃ X : Fin 3 → V R,
       (∀ i j : Fin 3, X j (p i) = if i = j then 1 else 0) ∧
       (∀ q, det q (X 0) (X 1) (X 2) * pl d p = pl d q) ∧ Stable X := by
  obtain ⟨s,Y,_,hy,hq⟩ := hd
  rw [hq] at hp
  have hm := isUnit_of_mul_isUnit_right hp
  let B : Matrix (Fin 6) (Fin 3) R := Matrix.of fun i j => Y j i
  let T := B * (mat p Y)⁻¹
  let X := T.col
  have hmat (q : Pick) : mat q X = mat q Y * (mat p Y)⁻¹ := by
    ext i j
    simp only [mat,Matrix.of_apply,X,T,Matrix.col_apply,Matrix.mul_apply,B]
  have col_mem (M : Matrix (Fin 6) (Fin 3) R) (N : Matrix (Fin 3) (Fin 3) R)
      (j : Fin 3) : (M * N).col j ∈ Submodule.span R (Set.range M.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨N.col j,rfl⟩
  have hle : Submodule.span R (Set.range Y) ≤ Submodule.span R (Set.range X) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h := col_mem T (mat p Y) j
    rw [show T * mat p Y = B from Matrix.nonsing_inv_mul_cancel_right _ _ hm] at h
    exact h
  refine ⟨X,?_,?_,?_⟩
  · intro i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i j)
      ((hmat p).trans (Matrix.mul_nonsing_inv _ hm))
    exact h.trans Matrix.one_apply
  · intro q
    have xx : ![X 0,X 1,X 2] = X := by funext i; fin_cases i <;> rfl
    rw [det,xx,hq p,hq q,hmat q,Matrix.det_mul]
    have hi : ((mat p Y)⁻¹).det * (mat p Y).det = 1 := by
      rw [← Matrix.det_mul,Matrix.nonsing_inv_mul _ hm,Matrix.det_one]
    calc
      _ = s * (mat q Y).det * (((mat p Y)⁻¹).det * (mat p Y).det) := by ring
      _ = _ := by rw [hi,mul_one]
  · intro i
    have he : sh (X i) = ∑ j, (mat p Y)⁻¹ j i • sh (Y j) := by
      funext a
      fin_cases a <;> simp [sh,X,T,Matrix.mul_apply,B, Finset.sum_apply, mul_comm]
    rw [he]
    exact hle (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

lemma unitPl (d : V R) (hu : ∃ i, IsUnit (d i)) : ∃ p, IsUnit (pl d p) := by
  let J : Fin 6 → Pick :=
    ![![4,2,5], ![3,2,5], ![4,0,5], ![3,0,5], ![4,0,3], ![4,3,5]]
  obtain ⟨i,hi⟩ := hu
  refine ⟨J i,?_⟩
  rw [show pl d (J i) = d i by
    fin_cases i <;> norm_num [pl,det,mat,J,e,Matrix.det_fin_three]]
  exact hi

end
end CM

namespace CM
variable {R : Type} [CommRing R]

lemma stable_3 (A B C : V R)
    (ha : sh A = 0) (hc : sh C = 0)
    (hb : ∃ x y : R, sh B = x • A + y • C) :
    Stable ![A,B,C] := by
  let U := Submodule.span R (Set.range ![A,B,C])
  have hA : A ∈ U := Submodule.subset_span ⟨0,rfl⟩
  have hC : C ∈ U := Submodule.subset_span ⟨2,rfl⟩
  obtain ⟨x,y,hb⟩ := hb
  intro i
  fin_cases i
  · change sh A ∈ U
    rw [ha]
    exact U.zero_mem
  · change sh B ∈ U
    rw [hb]
    exact U.add_mem (U.smul_mem _ hA) (U.smul_mem _ hC)
  · change sh C ∈ U
    rw [hc]
    exact U.zero_mem

set_option maxHeartbeats 2000000 in
lemma open_chart (u a h : R) (p : Pick) :
    pl ![1,u,a,a*u,a^2,h] p =
      det p (e 4 + u • e 3) (e 2 + a • e 0 + h • e 3) (e 5 + a • e 3) := by
  simp [pl,det,mat,Matrix.det_fin_three]
  ring

lemma chart0 (u a h : R) : Present ![1,u,a,a*u,a^2,h] := by
  refine ⟨1, ![e 4 + u • e 3,e 2 + a • e 0 + h • e 3,e 5 + a • e 3],isUnit_one,?_,?_⟩
  · apply stable_3
    · funext i; fin_cases i <;> norm_num [sh,e]
    · funext i; fin_cases i <;> norm_num [sh,e]
    · refine ⟨0,1,?_⟩
      funext i; fin_cases i <;> norm_num [sh,e]
  · intro p
    rw [one_mul]
    exact open_chart _ _ _ _

set_option maxHeartbeats 2300000 in
lemma chart1 (a c h : R) : Present ![a,1,a*c,c,a*c^2,h] := by
  refine ⟨1,![e 3 + a • e 4,
    e 2 + c • e 0 - h • e 4,e 5 - (a*c) • e 4],isUnit_one,?_,?_⟩
  · apply stable_3
    · funext i; fin_cases i <;> norm_num [sh,e]
    · funext i; fin_cases i <;> norm_num [sh,e]
    · refine ⟨c,1,?_⟩
      funext i; fin_cases i <;> norm_num [sh,e]
      ring
  · intro p
    simp [pl,det,mat,Matrix.det_fin_three]
    ring

set_option maxHeartbeats 2300000 in
lemma chart3 (a c h : R) : Present ![a*c^2,c,a*c,1,a,h] := by
  refine ⟨1,![e 3 + (a*c) • e 4,
    e 0 + c • e 2 - h • e 4,e 5 - a • e 4],isUnit_one,?_,?_⟩
  · apply stable_3
    · funext i; fin_cases i <;> norm_num [sh,e]
    · funext i; fin_cases i <;> norm_num [sh,e]
    · refine ⟨1,c,?_⟩
      funext i; fin_cases i <;> norm_num [sh,e]
      ring
  · intro p
    simp [pl,det,mat,Matrix.det_fin_three]
    ring

set_option maxHeartbeats 2300000 in
lemma chart4 (a c h : R) : Present ![a^2,a*c,a,c,1,h] := by
  refine ⟨1,![e 4 - c • e 5,
    e 0 + a • e 2 - h • e 5,e 3 + a • e 5],isUnit_one,?_,?_⟩
  · apply stable_3
    · funext i; fin_cases i <;> norm_num [sh,e]
    · funext i; fin_cases i <;> norm_num [sh,e]
    · refine ⟨0,1,?_⟩
      funext i; fin_cases i <;> norm_num [sh,e]
  · intro p
    simp [pl,det,mat,Matrix.det_fin_three]
    ring

end CM

namespace CM
variable {R : Type} [CommRing R]

set_option maxHeartbeats 2800000 in
lemma chart5 (a b c d f : R)
    (he : a * f = c ^ 2) (hd : a*d = b*c) (hf : c*d = b*f) :
    Present ![a,b,c,d,f,1] := by
  let A : V R := e 4 - d • e 0 - b • e 2
  let B : V R := e 3 + c • e 0 + a • e 2
  let C : V R := e 5 - f • e 0 - c • e 2
  refine ⟨1,![A,B,C],isUnit_one,?_,?_⟩
  · let U := Submodule.span R (Set.range ![A,B,C])
    have hb : B ∈ U := Submodule.subset_span ⟨1,rfl⟩
    have hc : C ∈ U := Submodule.subset_span ⟨2,rfl⟩
    intro i
    fin_cases i
    · change sh A ∈ U
      rw [show sh A = (-d) • B + (-b) • C by
        funext i
        fin_cases i <;> norm_num [A,B,C,sh,e] <;>
          first | linear_combination hd | linear_combination hf]
      exact U.add_mem (U.smul_mem _ hb) (U.smul_mem _ hc)
    · change sh B ∈ U
      rw [show sh B = c • B + a • C by
        funext i
        fin_cases i <;> norm_num [B,C,sh,e] <;>
          first | ring1 | linear_combination he]
      exact U.add_mem (U.smul_mem _ hb) (U.smul_mem _ hc)
    · change sh C ∈ U
      rw [show sh C = (-f) • B + (-c) • C by
        funext i
        fin_cases i <;> norm_num [B,C,sh,e] <;>
          first | ring1 | linear_combination he]
      exact U.add_mem (U.smul_mem _ hb) (U.smul_mem _ hc)
  · intro p
    rw [one_mul]
    change pl ![a,b,c,d,f,1] p = det p A B C
    have key :
        pl ![a,b,c,d,f,1] p - det p A B C =
        (a*d-b*c) * det p (e 0) (e 2) (e 5) -
        (c*d-b*f) * det p (e 0) (e 3) (e 2) -
        (a*f-c^2) * det p (e 4) (e 0) (e 2) := by
      simp [A,B,C,pl,det,mat,Matrix.det_fin_three]
      ring
    apply sub_eq_zero.mp
    rw [key,hd,hf,he]
    simp

end CM

namespace CM

variable {R : Type} [CommRing R]

lemma normalized (d : V R) (he : d 0 * d 4 = d 2 ^ 2)
    (hd : d 0 * d 3 = d 1 * d 2) (hf : d 2 * d 3 = d 1 * d 4)
    (i : Fin 6) (hne : i ≠ 2) (hi : d i = 1) :
    Present d := by
  fin_cases i
  · change d 0 = 1 at hi
    rw [hi,one_mul] at he hd
    convert chart0 (d 1) (d 2) (d 5) using 1
    funext j
    fin_cases j <;> simp [hi,he,hd,mul_comm]
  · change d 1 = 1 at hi
    rw [hi,one_mul] at hd hf
    convert chart1 (d 0) (d 3) (d 5) using 1
    funext j
    fin_cases j <;> simp [hi,← hf,← hd]
    ring
  · exact False.elim (hne rfl)
  · change d 3 = 1 at hi
    rw [hi,mul_one] at hd hf
    convert chart3 (d 4) (d 1) (d 5) using 1
    funext j
    fin_cases j <;> simp [hi,hd,hf] <;> ring
  · change d 4 = 1 at hi
    rw [hi,mul_one] at he hf
    convert chart4 (d 2) (d 3) (d 5) using 1
    funext j
    fin_cases j <;> simp [hi,he,← hf]
  · change d 5 = 1 at hi
    convert chart5 _ _ _ _ _ he hd hf using 1
    funext j
    fin_cases j <;> simp [hi]

lemma decomp (d : V R) (he : d 0 * d 4 = d 2 ^ 2)
    (hd : d 0 * d 3 = d 1 * d 2) (hf : d 2 * d 3 = d 1 * d 4)
    (hu : ∃ i, IsUnit (d i)) : Present d := by
  obtain ⟨i,hne,hi⟩ : ∃ i : Fin 6, i ≠ 2 ∧ IsUnit (d i) := by
    obtain ⟨i,hi⟩ := hu
    by_cases e : i = 2
    · subst i
      exact ⟨0,by decide,isUnit_of_mul_isUnit_left (he.symm ▸ hi.pow 2 : IsUnit (d 0 * d 4))⟩
    · exact ⟨i,e,hi⟩
  obtain ⟨t,ht⟩ := hi.exists_left_inv
  let D : V R := fun j => t * d j
  have huD : Present D := by
    refine normalized D ?_ ?_ ?_ i hne ht
    · dsimp only [D]
      linear_combination t^2 * he
    · dsimp only [D]
      linear_combination t^2 * hd
    · dsimp only [D]
      linear_combination t^2 * hf
  obtain ⟨s,Y,hs,hy,hq⟩ := huD
  refine ⟨d i * s,Y,hi.mul hs,hy,?_⟩
  intro q
  have e : pl D q = t * pl d q := by
    unfold pl D
    ring
  rw [mul_assoc,← hq,e,← mul_assoc,mul_comm (d i),ht,one_mul]
end CM

namespace CM

open MvPolynomial

private theorem splitProjection {A : Type} [CommRing A] {I : Ideal A} {a b : A}
    (π : A →+* A) (hπ : I ≤ Ideal.comap π I)
    (ha : π a = a) (hb : π b = 0) (h : ∀ x, b ∣ x - π x) :
    I ⊔ Ideal.span {b * a} = (I ⊔ Ideal.span {a}) ⊓ (I ⊔ Ideal.span {b}) := by
  apply le_antisymm
  · refine le_inf (sup_le le_sup_left (le_trans ?_ le_sup_right))
      (sup_le le_sup_left (le_trans ?_ le_sup_right))
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_left _ _
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
  · intro f hf
    obtain ⟨i, hi, u, hu, rfl⟩ := Submodule.mem_sup.mp hf.1
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨j, hj, v, hv, e⟩ := Submodule.mem_sup.mp hf.2
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hv
    replace e := congrArg π e
    rw [map_add, map_mul, hb, zero_mul, add_zero, map_add, map_mul, ha] at e
    have hh : a * π x ∈ I := by
      have hh := I.sub_mem (show π j ∈ I from hπ hj) (show π i ∈ I from hπ hi)
      rwa [e, add_sub_cancel_left] at hh
    refine Submodule.mem_sup.mpr ⟨i + a * π x, I.add_mem hi hh, a * (x - π x), ?_, by ring⟩
    obtain ⟨z, hz⟩ := h x
    rw [Ideal.mem_span_singleton, hz]
    exact ⟨z, by ring⟩

variable {R : Type} [CommRing R]

private noncomputable def dropOne :
    MvPolynomial (Fin 6) R →+* MvPolynomial (Fin 6) R :=
  (bind₁ (fun i : Fin 6 => if i = 1 then 0 else (X i : MvPolynomial (Fin 6) R))).toRingHom

private theorem dropOne_X (i : Fin 6) :
    dropOne (X i : MvPolynomial (Fin 6) R) = if i = 1 then 0 else X i := by
  simp [dropOne]

private theorem dropOne_dvd (f : MvPolynomial (Fin 6) R) :
    X 1 ∣ f - dropOne f := by
  let φ := Ideal.Quotient.mk (Ideal.span {(X 1 : MvPolynomial (Fin 6) R)})
  have h : φ = φ.comp dropOne := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dropOne]
    · intro i
      rw [RingHom.comp_apply, dropOne_X]
      split
      · subst i
        rw [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      · rfl
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun h f))

private theorem dropSub {A : Type} [CommRing A] {I : Ideal A} {x y : A}
    (hx : x ∈ I) : I ⊔ Ideal.span {x - y} = I ⊔ Ideal.span {y} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right (Ideal.subset_span (by simp)))
  · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have hm : x - (x - y) ∈ I ⊔ Ideal.span {x - y} :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hx)
        (Submodule.mem_sup_right (Ideal.subset_span (by simp)))
    rwa [sub_sub_cancel] at hm

theorem ideal {R : Type} [CommRing R] :
    let x : Fin 6 → MvPolynomial (Fin 6) R := MvPolynomial.X
    let span := fun s : Set (MvPolynomial (Fin 6) R) => Ideal.span s
    let K := span {x 0 * x 4 - x 2 ^ 2, x 0 * x 3 - x 1 * x 2, x 2 * x 3 - x 1 * x 4}
    let left := span {x 0, x 2, x 4}
    let right := span {x 0, x 2, x 1}
    let jet := span {x 5}
    let node := fun t : R => K ⊔ span {x 0, x 2, MvPolynomial.C t * x 5}
    (K ⊔ span {x 1, x 3} = span {x 1, x 3, x 0 * x 4 - x 2 ^ 2}) ∧
    node 0 = left ⊓ right ∧
    ∀ t : R, IsUnit t → node t = (left ⊔ jet) ⊓ (right ⊔ jet) := by
  intro x span K left right jet node
  let B := span {x 1, x 3}
  let I := span {x 0, x 2}
  have h0 : x 0 ∈ I := Ideal.subset_span (by simp)
  have h2 : x 2 ∈ I := Ideal.subset_span (by simp)
  have h1 : x 1 ∈ B := Ideal.subset_span (by simp)
  have h3 : x 3 ∈ B := Ideal.subset_span (by simp)
  have K0 : K ⊔ I = I ⊔ span {x 1 * x 4} := by
    have ha : span {x 0 * x 4 - x 2 ^ 2} ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (I.sub_mem (I.mul_mem_right _ h0) (by rw [sq]; exact I.mul_mem_right _ h2))
    have hb : span {x 0 * x 3 - x 1 * x 2} ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (I.sub_mem (I.mul_mem_right _ h0) (I.mul_mem_left _ h2))
    dsimp only [K, span]
    rw [Ideal.span_insert, Ideal.span_insert, sup_comm _ I, ← sup_assoc,
      sup_eq_left.mpr ha, ← sup_assoc, sup_eq_left.mpr hb, dropSub (I.mul_mem_right (x 3) h2)]
  have hI : I ≤ Ideal.comap dropOne I := by
    apply Ideal.span_le.mpr
    intro f hf
    change dropOne f ∈ I
    rcases hf with (rfl | hf)
    · simpa [x, dropOne_X] using h0
    · rw [Set.mem_singleton_iff] at hf
      subst f
      simpa [x, dropOne_X] using h2
  have ha : dropOne (x 4) = x 4 := by simp [x, dropOne_X]
  have hb : dropOne (x 1) = 0 := by simp [x, dropOne_X]
  have n : ∀ t, node t = (I ⊔ span {C t * x 5}) ⊔ span {x 1 * x 4} := by
    intro t
    have e : span {x 0, x 2, C t * x 5} = I ⊔ span {C t * x 5} := by
      simp only [I, span, Ideal.span_insert, sup_assoc]
    dsimp only [node]
    rw [e, ← sup_assoc, K0]
    ac_rfl
  have hl : left = I ⊔ span {x 4} := by simp only [left, I, span, Ideal.span_insert, sup_assoc]
  have hr : right = I ⊔ span {x 1} := by simp only [right, I, span, Ideal.span_insert, sup_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have hc : span {x 0 * x 3 - x 1 * x 2} ⊔ span {x 2 * x 3 - x 1 * x 4} ≤ B :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr
        (B.sub_mem (B.mul_mem_left _ h3) (B.mul_mem_right _ h1)))
        ((Ideal.span_singleton_le_iff_mem _).mpr
        (B.sub_mem (B.mul_mem_left _ h3) (B.mul_mem_right _ h1)))
    change K ⊔ B = _
    dsimp only [K, span]
    rw [Ideal.span_insert, Ideal.span_insert, sup_assoc, sup_eq_right.mpr hc]
    simp only [B, span, Ideal.span_insert]
    ac_rfl
  · rw [n, hl, hr, map_zero, zero_mul]
    have h : span {0} = ⊥ := by simp [span]
    rw [h, sup_bot_eq]
    exact splitProjection dropOne hI ha hb dropOne_dvd
  · intro t ht
    rw [n, hl, hr]
    have h : span {C t * x 5} = jet := Ideal.span_singleton_mul_left_unit (ht.map C) _
    have hJ : I ⊔ jet ≤ Ideal.comap dropOne (I ⊔ jet) := by
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · intro f hf
        exact Submodule.mem_sup_left (show dropOne f ∈ I from hI hf)
      · rw [Ideal.mem_comap]
        apply Submodule.mem_sup_right
        simp only [x, dropOne_X, show (5 : Fin 6) ≠ 1 by decide, ite_false]
        exact Ideal.subset_span (by simp [x])
    rw [h, splitProjection dropOne hJ ha hb dropOne_dvd]
    congr 1 <;> ac_rfl

end CM

theorem Conjectures.LanglandsBridges.ContactPositionMarkedFibres : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let V := Fin 6 → R
      let e := fun (i j : Fin 6) => if j = i then (1 : R) else 0
      let shift := fun x : V => ![0,0,0,x 0,x 1,x 2]
      let det := fun (p : Fin 3 → Fin 6) (x y z : V) =>
        (Matrix.of fun i j : Fin 3 => (![x,y,z] j) (p i)).det
      let pl := fun (d : V) (p : Fin 3 → Fin 6) =>
        d 0 * det p (e 4) (e 2) (e 5) + d 1 * det p (e 3) (e 2) (e 5) +
        d 2 * (det p (e 4) (e 0) (e 5) + det p (e 4) (e 2) (e 3)) +
        d 3 * det p (e 3) (e 0) (e 5) + d 4 * det p (e 4) (e 0) (e 3) +
        d 5 * det p (e 4) (e 3) (e 5)
      (∀ (u a h : R) (p : Fin 3 → Fin 6),
        pl ![1,u,a,a*u,a^2,h] p =
          det p (e 4 + u • e 3) (e 2 + a • e 0 + h • e 3) (e 5 + a • e 3)) ∧
      (∀ d : V, d 0 * d 4 = d 2 ^ 2 → d 0 * d 3 = d 1 * d 2 →
        d 2 * d 3 = d 1 * d 4 → (∃ i, IsUnit (d i)) →
        (∃ p, IsUnit (pl d p)) ∧
        ∀ p, IsUnit (pl d p) → ∃ X : Fin 3 → V,
          (∀ i j : Fin 3, X j (p i) = if i = j then 1 else 0) ∧
          (∀ q, det q (X 0) (X 1) (X 2) * pl d p = pl d q) ∧
          (∀ i, shift (X i) ∈ Submodule.span R (Set.range X))) ∧
      let x : Fin 6 → MvPolynomial (Fin 6) R := MvPolynomial.X
      let span := fun s : Set (MvPolynomial (Fin 6) R) => Ideal.span s
      let K := span {x 0 * x 4 - x 2 ^ 2, x 0 * x 3 - x 1 * x 2, x 2 * x 3 - x 1 * x 4}
      let left := span {x 0, x 2, x 4}
      let right := span {x 0, x 2, x 1}
      let jet := span {x 5}
      let node := fun t : R => K ⊔ span {x 0, x 2, MvPolynomial.C t * x 5}
      (K ⊔ span {x 1, x 3} = span {x 1, x 3, x 0 * x 4 - x 2 ^ 2}) ∧
      node 0 = left ⊓ right ∧
      ∀ t : R, IsUnit t → node t = (left ⊔ jet) ⊓ (right ⊔ jet)) := by
  intro R _ V e shift det pl
  refine ⟨CM.open_chart,?_,CM.ideal (R := R)⟩
  intro d he hd hf hu
  have h := CM.decomp d he hd hf hu
  exact ⟨CM.unitPl d hu, CM.rebase d h⟩
