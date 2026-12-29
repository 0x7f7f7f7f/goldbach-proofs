import Mathlib

namespace E7Kernel100

theorem data : (let C : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2,0,-1,0,0,0,0; 0,2,0,-1,0,0,0; -1,0,2,-1,0,0,0;
     0,-1,-1,2,-1,0,0; 0,0,0,-1,2,-1,0; 0,0,0,0,-1,2,-1; 0,0,0,0,0,-1,2]
∀ (k : Type) [Field k] [CharP k 2],
  let M := C.map (Int.castRingHom k)
  let R := LinearMap.ker (Matrix.toLin' M)
  let z : Fin 7 → k := ![0,1,0,0,1,0,1]
  R = Submodule.span k {z} ∧ Module.finrank k R = 1 ∧
  Module.finrank k ((Fin 7 → k) ⧸ R) = 6 ∧
  (∀ x, dotProduct x (M.mulVec x)=0)) := by
  intro C k _ _ M R z
  have h2 : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have hneg (x : k) : -x=x := by linear_combination -x*h2
  have hform (x : Fin 7 → k) : M.mulVec x =
      ![x 2,x 3,x 0+x 3,x 1+x 2+x 4,x 3+x 5,x 4+x 6,x 5] := by
    funext i
    fin_cases i <;>
      norm_num [M,C,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hneg] <;> simp [h2,add_assoc]
  have hR : R = Submodule.span k {z} := by
    apply le_antisymm
    · intro x hx
      change (Matrix.toLin' M) x = 0 at hx
      rw [Matrix.toLin'_apply,hform] at hx
      have h2x : x 2 = 0 := congrFun hx 0
      have h3x : x 3 = 0 := congrFun hx 1
      have h0x : x 0+x 3 = 0 := congrFun hx 2
      have h14 : x 1+x 2+x 4 = 0 := congrFun hx 3
      have h46 : x 4+x 6 = 0 := congrFun hx 5
      have h5x : x 5 = 0 := congrFun hx 6
      have e0 : x 0=0 := by simpa [h3x] using h0x
      have e4 : x 1=x 4 := by
        calc
          _ = -x 4 := by linear_combination h14-h2x
          _ = _ := hneg _
      have e6 : x 4=x 6 := by
        calc
          _ = -x 6 := by linear_combination h46
          _ = _ := hneg _
      refine Submodule.mem_span_singleton.mpr ⟨x 1,?_⟩
      funext i
      fin_cases i <;> simp [z,h2x,h3x,h5x,e0,e4,e6]
    · rw [Submodule.span_singleton_le_iff_mem]
      change (Matrix.toLin' M) z = 0
      rw [Matrix.toLin'_apply,hform]
      funext i
      fin_cases i <;> norm_num [z] <;> exact h2
  have hz : z ≠ 0 := by
    intro he
    have : (1:k)=0 := congrFun he 1
    exact one_ne_zero this
  have hdim : Module.finrank k R=1 := by rw [hR,finrank_span_singleton hz]
  refine ⟨hR,hdim,?_,?_⟩
  · have h := R.finrank_quotient_add_finrank
    rw [hdim,Module.finrank_pi,Fintype.card_fin] at h
    omega
  · intro x
    rw [hform]
    simp only [dotProduct,Fin.sum_univ_succ]
    norm_num
    linear_combination (x 0*x 2+x 1*x 3+x 2*x 3+x 3*x 4+x 4*x 5+x 5*x 6)*h2

end E7Kernel100

namespace E7Form100

theorem descend {k : Type} [Field k] (M : Matrix (Fin 7) (Fin 7) k)
    (ha : ∀ x, dotProduct x (M.mulVec x) = 0) :
    let R := LinearMap.ker (Matrix.toLin' M)
    ∃ B : LinearMap.BilinForm k ((Fin 7 → k) ⧸ R),
      B.Nondegenerate ∧ (∀ x, B x x = 0) ∧
      ∀ x y, B (R.mkQ x) (R.mkQ y) = dotProduct x (M.mulVec y) := by
  intro R
  obtain ⟨s, hs⟩ := R.mkQ.exists_rightInverse_of_surjective R.range_mkQ
  have hs' : Function.RightInverse s R.mkQ := LinearMap.ext_iff.mp hs
  let D := Matrix.toBilin' M
  have hd : D.IsAlt := fun x => (Matrix.toBilin'_apply' M x x).trans (ha x)
  have hM (y : Fin 7 → k) : M.mulVec (s (R.mkQ y)) = M.mulVec y := by
    have hy : s (R.mkQ y) - y ∈ R := by
      apply (Submodule.Quotient.mk_eq_zero R).mp
      change R.mkQ (s (R.mkQ y) - y) = 0
      rw [map_sub, hs' _, sub_self]
    change Matrix.toLin' M (s (R.mkQ y) - y) = 0 at hy
    rw [map_sub, Matrix.toLin'_apply, Matrix.toLin'_apply] at hy
    exact sub_eq_zero.mp hy
  have hright (x y : Fin 7 → k) : D x (s (R.mkQ y)) = D x y := by
    rw [show D = Matrix.toBilin' M from rfl, Matrix.toBilin'_apply', hM, Matrix.toBilin'_apply']
  let B := LinearMap.BilinForm.comp D s s
  have hb : B.IsAlt := fun x => hd (s x)
  have he (x y : Fin 7 → k) : B (R.mkQ x) (R.mkQ y) = dotProduct x (M.mulVec y) := by
    change D (s (R.mkQ x)) (s (R.mkQ y)) = _
    rw [hright, ← hd.neg_eq y _, hright, hd.neg_eq]
    exact Matrix.toBilin'_apply' M x y
  have sep : ∀ y, (∀ x, B x y = 0) → y = 0 := by
    intro y hy
    obtain ⟨v, rfl⟩ := R.mkQ_surjective y
    apply (Submodule.Quotient.mk_eq_zero R).mpr
    change Matrix.toLin' M v = 0
    rw [Matrix.toLin'_apply]
    apply dotProduct_eq_zero
    intro x
    rw [dotProduct_comm, ← he]
    exact hy _
  refine ⟨B, ⟨?_, sep⟩, hb, he⟩
  intro x hx
  apply sep x
  intro y
  rw [← hb.neg_eq, hx, neg_zero]

end E7Form100

theorem Conjectures.Liuxiv.E7Char2CartanCenter : (let C : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2,0,-1,0,0,0,0; 0,2,0,-1,0,0,0; -1,0,2,-1,0,0,0;
     0,-1,-1,2,-1,0,0; 0,0,0,-1,2,-1,0; 0,0,0,0,-1,2,-1; 0,0,0,0,0,-1,2]
C.det = 2 ∧ ∀ (k : Type) [Field k] [CharP k 2],
  let M := C.map (Int.castRingHom k)
  let R := LinearMap.ker (Matrix.toLin' M)
  let z : Fin 7 → k := ![0,1,0,0,1,0,1]
  R = Submodule.span k {z} ∧ Module.finrank k R = 1 ∧
  Module.finrank k ((Fin 7 → k) ⧸ R) = 6 ∧
  ∃ B : LinearMap.BilinForm k ((Fin 7 → k) ⧸ R),
    B.Nondegenerate ∧ (∀ x, B x x = 0) ∧
    ∀ x y, B (R.mkQ x) (R.mkQ y) = dotProduct x (M.mulVec y)) := by
  intro C
  constructor
  · simpa only [C,CartanMatrix.E_seven_eq] using CartanMatrix.E₇_det
  · intro k _ _ M R z
    obtain ⟨hr,hd,hq,ha⟩ := E7Kernel100.data k
    exact ⟨hr,hd,hq,E7Form100.descend M ha⟩
