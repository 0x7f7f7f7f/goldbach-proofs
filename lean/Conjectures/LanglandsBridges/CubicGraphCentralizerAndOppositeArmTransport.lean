import Mathlib

namespace Cent138

theorem identities {R : Type} [CommRing R] (p q c : R) :
    let A := (!![0,-p,-c;1,0,-q;0,1,0] : Matrix (Fin 3) (Fin 3) R)
    let ant := (!![0,0,1;0,1,0;1,0,0] : Matrix (Fin 3) (Fin 3) R)
    A^3 + (p+q) • A + c • (1 : Matrix (Fin 3) (Fin 3) R) = 0 ∧
      ant * A.transpose * ant = !![0,-q,-c;1,0,-p;0,1,0] := by
  intro A ant
  constructor
  · unfold A
    rw [pow_succ, pow_two, Matrix.mul_fin_three, Matrix.mul_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, ant, Matrix.mul_apply, Fin.sum_univ_three] <;> rfl

theorem determines {R : Type} [CommRing R] (p q c : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    let A := (!![0,-p,-c;1,0,-q;0,1,0] : Matrix (Fin 3) (Fin 3) R)
    Commute X A → Commute Y A → (∀ i, X i 0 = Y i 0) → X = Y := by
  intro A hx hy h0
  have hcol (j : Fin 3) (h : ∀ i, X i j = Y i j) (i : Fin 3) :
      (X * A) i j = (Y * A) i j := by
    rw [hx.eq, hy.eq]
    simp only [Matrix.mul_apply, h]
  have h1 (i : Fin 3) : X i 1 = Y i 1 := by
    simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using hcol 0 h0 i
  have h2 (i : Fin 3) : X i 2 = Y i 2 := by
    simpa [A, Matrix.mul_apply, Fin.sum_univ_three, h0] using hcol 1 h1 i
  ext i j
  fin_cases j
  · exact h0 i
  · exact h1 i
  · exact h2 i

theorem first : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let I := Fin 3
      let M := Matrix I I R
      let V := I → R
      let ant : M := !![0,0,1;0,1,0;1,0,0]
      let _N := fun y z : R => (!![1,-y,-z;0,1,0;0,0,1] : M)
      let C := fun p q c : R => (!![0,-p,-c;1,0,-q;0,1,0] : M)
      let _graph := fun a p y : R =>
        (!![a,-y,-(y^2+p);0,1,0;0,0,1] : M)
      let _dual := fun d q y : R => (!![y^2+q,0,d;y,d,0;1,0,0] : M)
      let _cleanRow := fun A : M => A 0 1 = 0 ∧ A 0 2 = 0
      let pol := fun (A : M) (x : V) =>
        x 0 • (1 : M) + x 1 • A + x 2 • A^2
      ∀ p q c : R,
        let A := C p q c
        let _f := fun y : R => y^3 + (p+q)*y + c
        A^3 + (p+q) • A + c • (1 : M) = 0 ∧
        ant * A.transpose * ant = C q p c ∧
        (∀ X : M, (Commute X A ↔ ∃! x : V, X = pol A x)) ∧
        (∀ (X Y : Mˣ) (a : R),
          let i := (↑(X⁻¹) : M)
          let j := (↑(Y⁻¹) : M)
          (i * (Y : M) = 1 ∧ i * A * (Y : M) = A ∧
            j * (a • (1 : M)) * (X : M) = a • (1 : M) ↔
            X = Y ∧ ∃ x : V, (X : M) = pol A x))) := by
  classical
  intro R _ I M V ant _N C _graph _dual _cleanRow pol p q c A _f
  have hp (x : V) : Commute (pol A x) A :=
    (((Commute.one_left A).smul_left (x 0)).add_left
      ((Commute.refl A).smul_left (x 1))).add_left (((Commute.refl A).pow_left 2).smul_left (x 2))
  let coeff := fun X : M => (![X 0 0 + p * X 2 0, X 1 0, X 2 0] : V)
  have hval (x : V) : coeff (pol A x) = x := by
    funext i
    change Fin 3 at i
    fin_cases i <;> simp [coeff, pol, M, I, A, C, pow_two]
    ring
  have hcent (X : M) : Commute X A ↔ ∃! x : V, X = pol A x := by
    constructor
    · intro h
      refine ⟨coeff X, determines p q c X _ h (hp (coeff X)) ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [coeff, pol, M, I, A, C, pow_two]
        ring
      · intro y hy
        rw [hy, hval]
    · rintro ⟨x, rfl, _⟩
      exact hp x
  obtain ⟨hcube, htrans⟩ := identities p q c
  refine ⟨hcube, htrans, hcent, ?_⟩
  intro X Y a i j
  constructor
  · rintro ⟨hxy, hx, _⟩
    have hu : X = Y := Units.ext (Units.inv_mul_eq_one.mp hxy)
    subst Y
    refine ⟨rfl, ((hcent X).mp ?_).exists⟩
    change (X:M) * A = A * (X:M)
    have he : (X:M) * (i * A * (X:M)) = (X:M) * A := congrArg (fun t : M => (X:M) * t) hx
    rw [← mul_assoc, ← mul_assoc, show (X:M) * i = 1 from X.mul_inv, one_mul] at he
    exact he.symm
  · rintro ⟨rfl, x, hx⟩
    have hu : Commute (X : M) A := hx.symm ▸ hp x
    refine ⟨X.inv_mul, ?_, ?_⟩
    · rw [mul_assoc, ← hu.eq, ← mul_assoc, show i * (X:M) = 1 from X.inv_mul, one_mul]
    · rw [mul_smul_comm, mul_one, smul_mul_assoc, show j * (X:M) = 1 from X.inv_mul]

end Cent138

namespace Graph138

theorem first : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let I := Fin 3
      let M := Matrix I I R
      let V := I → R
      let _ant : M := !![0,0,1;0,1,0;1,0,0]
      let _N := fun y z : R => (!![1,-y,-z;0,1,0;0,0,1] : M)
      let C := fun p q c : R => (!![0,-p,-c;1,0,-q;0,1,0] : M)
      let graph := fun a p y : R =>
        (!![a,-y,-(y^2+p);0,1,0;0,0,1] : M)
      let _dual := fun d q y : R => (!![y^2+q,0,d;y,d,0;1,0,0] : M)
      let _cleanRow := fun A : M => A 0 1 = 0 ∧ A 0 2 = 0
      let pol := fun (A : M) (x : V) =>
        x 0 • (1 : M) + x 1 • A + x 2 • A^2
      ∀ p q c : R,
        let A := C p q c
        let f := fun y : R => y^3 + (p+q)*y + c
        (∀ (d y : R) (v : V),
          ((∃ x : V, (graph d p y).mulVec x = v) ↔
            d ∣ v 0 + y*v 1 + (y^2+p)*v 2)) ∧
        (∀ (d y s : R), (f y = d*s →
          let U := (!![y,0,-s;d,-y,-(y^2+p+q);0,1,0] : M)
          A * graph d p y = graph d p y * U ∧
          (∀ x : V, pol A x * graph d p y = graph d p y * pol U x) ∧
          (Function.Injective (fun z : R => d*z) →
            ∀ x : V, (IsUnit (pol A x) → IsUnit (pol U x)))))) := by
  classical
  intro R _ I M V ant N C graph dual cleanRow pol p q c A f
  constructor
  · intro d y v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, ?_⟩
      simp [graph, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨![t, v 1, v 2], ?_⟩
      funext i
      change Fin 3 at i
      fin_cases i <;> simp [graph, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      linear_combination -ht
  · intro d y s hf U
    have hu : A * graph d p y = graph d p y * U := by
      change y^3 + (p+q)*y + c = d*s at hf
      ext i j
      change Fin 3 at i j
      fin_cases i <;> fin_cases j <;>
        simp [A, C, graph, U, Matrix.mul_apply, Fin.sum_univ_succ] <;>
        first | ring1 | linear_combination -hf
    have hpol : ∀ x : V, pol A x * graph d p y = graph d p y * pol U x := by
      intro x
      have hsq : A^2 * graph d p y = graph d p y * U^2 := by
        rw [sq, sq, mul_assoc, hu, ← mul_assoc, hu, mul_assoc]
      simp only [pol, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hu, hsq]
    refine ⟨hu, hpol, ?_⟩
    intro hd x hx
    have hdet : (graph d p y).det = d := by
      simp [graph, Matrix.det_fin_three]
    have hdeq : (pol A x).det = (pol U x).det := by
      apply hd
      have he := congrArg Matrix.det (hpol x)
      rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_comm _ d] at he
      exact he
    rw [Matrix.isUnit_iff_isUnit_det, ← hdeq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hx

end Graph138

namespace Dual138

theorem first : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let I := Fin 3
      let M := Matrix I I R
      let V := I → R
      let ant : M := !![0,0,1;0,1,0;1,0,0]
      let _N := fun y z : R => (!![1,-y,-z;0,1,0;0,0,1] : M)
      let C := fun p q c : R => (!![0,-p,-c;1,0,-q;0,1,0] : M)
      let graph := fun a p y : R =>
        (!![a,-y,-(y^2+p);0,1,0;0,0,1] : M)
      let dual := fun d q y : R => (!![y^2+q,0,d;y,d,0;1,0,0] : M)
      let _cleanRow := fun A : M => A 0 1 = 0 ∧ A 0 2 = 0
      let _pol := fun (A : M) (x : V) =>
        x 0 • (1 : M) + x 1 • A + x 2 • A^2
      ∀ p q c : R,
        let A := C p q c
        let f := fun y : R => y^3 + (p+q)*y + c
        ∀ (a d y : R) (u : Rˣ), (f y = (u : R)*a*d →
          let B := dual d q y
          let L := (!![-(u : R),0,0;0,-y,1;0,1,0] : M)
          (graph d q y).transpose * ant * B = d • (1 : M) ∧
          L.det = (u : R) ∧
          (A - y • (1 : M)) * B = d • (graph a p y * L) ∧
          (Function.Injective (fun z : R => d*z) →
            ∀ v : V, ((∃ x : V, B.mulVec x = v) ↔
              ∀ w : V, d ∣ dotProduct ((graph d q y).mulVec w) (ant.mulVec v))))) := by
  intro R _ I M V ant _ C graph dual _ _ p q c A f a d y u hf B L
  have hone : (1 : M) = !![1,0,0;0,1,0;0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hone]
  dsimp only [M, I, V] at *
  unfold f at hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, graph, ant, B, dual]
  · simp [L, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, graph, A, C, L, B, dual] <;>
      first | ring1 | linear_combination -hf
  · intro _ v
    constructor
    · rintro ⟨x,rfl⟩ w
      refine ⟨w 0*x 0 + w 1*x 1 + w 2*x 2, ?_⟩
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, graph, B, dual, ant]
      ring
    · intro h
      have h₁ := h ![0,1,0]
      have h₂ := h ![0,0,1]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, graph, ant] at h₁ h₂
      obtain ⟨t,ht⟩ := h₁
      obtain ⟨s,hs⟩ := h₂
      refine ⟨![v 2,t,s], ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B, dual]
      · linear_combination -hs
      · linear_combination -ht

end Dual138

theorem Conjectures.LanglandsBridges.CubicGraphCentralizerAndOppositeArmTransport : (by
  classical
  exact
    (let V := Fin 6 → ℤ
     let simple := fun x : V =>
       ![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3,
         2*x 3-x 2, 2*x 4-x 0-x 5, 2*x 5-x 4]
     let b : V := ![1,1,1,1,0,0] + ![1,0,1,1,1,0]
     let g : V := ![1,0,1,0,1,1] + ![1,1,0,0,1,1]
     simple (b+g) = ![0,0,0,1,0,1] ∧
     simple (b+b+g) = ![0,0,0,3,0,0]) ∧
    (∀ (k : Type) [Field k] [CharP k 2] (x : Fin 12 → k),
      (![x 0,x 1,x 2,x 3+x 4,x 4,x 5,x 5+x 6,
        x 7,x 7+x 8,x 9,x 10,x 11] = (0 : Fin 12 → k) → x = 0)) ∧
    ∀ (R : Type) [CommRing R],
      let I := Fin 3
      let M := Matrix I I R
      let V := I → R
      let ant : M := !![0,0,1;0,1,0;1,0,0]
      let N := fun y z : R => (!![1,-y,-z;0,1,0;0,0,1] : M)
      let C := fun p q c : R => (!![0,-p,-c;1,0,-q;0,1,0] : M)
      let graph := fun a p y : R =>
        (!![a,-y,-(y^2+p);0,1,0;0,0,1] : M)
      let dual := fun d q y : R => (!![y^2+q,0,d;y,d,0;1,0,0] : M)
      let cleanRow := fun A : M => A 0 1 = 0 ∧ A 0 2 = 0
      let pol := fun (A : M) (x : V) =>
        x 0 • (1 : M) + x 1 • A + x 2 • A^2
      ∀ p q c : R,
        let A := C p q c
        let f := fun y : R => y^3 + (p+q)*y + c
        A^3 + (p+q) • A + c • (1 : M) = 0 ∧
        ant * A.transpose * ant = C q p c ∧
        (∀ X : M, (Commute X A ↔ ∃! x : V, X = pol A x)) ∧
        (∀ (X Y : Mˣ) (a : R),
          let i := (↑(X⁻¹) : M)
          let j := (↑(Y⁻¹) : M)
          (i * (Y : M) = 1 ∧ i * A * (Y : M) = A ∧
            j * (a • (1 : M)) * (X : M) = a • (1 : M) ↔
            X = Y ∧ ∃ x : V, (X : M) = pol A x)) ∧
        (∀ y z t w : R,
          (cleanRow (N (-y) (-z) * N t w) ∧
           cleanRow (N (-y) (-z) * A * N t w) ↔
            y = t ∧ z = w ∧ z = y^2+p ∧ f y = 0)) ∧
        (∀ (d y : R) (v : V),
          ((∃ x : V, (graph d p y).mulVec x = v) ↔
            d ∣ v 0 + y*v 1 + (y^2+p)*v 2)) ∧
        (∀ (d y s : R), (f y = d*s →
          let U := (!![y,0,-s;d,-y,-(y^2+p+q);0,1,0] : M)
          A * graph d p y = graph d p y * U ∧
          (∀ x : V, pol A x * graph d p y = graph d p y * pol U x) ∧
          (Function.Injective (fun z : R => d*z) →
            ∀ x : V, (IsUnit (pol A x) → IsUnit (pol U x))))) ∧
        ∀ (a d y : R) (u : Rˣ), (f y = (u : R)*a*d →
          let B := dual d q y
          let L := (!![-(u : R),0,0;0,-y,1;0,1,0] : M)
          (graph d q y).transpose * ant * B = d • (1 : M) ∧
          L.det = (u : R) ∧
          (A - y • (1 : M)) * B = d • (graph a p y * L) ∧
          (Function.Injective (fun z : R => d*z) →
            ∀ v : V, ((∃ x : V, B.mulVec x = v) ↔
              ∀ w : V, d ∣ dotProduct ((graph d q y).mulVec w) (ant.mulVec v))))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro V simple b g
    constructor <;> funext i <;> fin_cases i <;> decide
  · intro k _ _ x h
    have eq (i : Fin 12) := congrFun h i
    have h3 : x 3 + x 4 = 0 := eq 3
    have h6 : x 5 + x 6 = 0 := eq 6
    have h8 : x 7 + x 8 = 0 := eq 8
    rw [show x 4 = 0 from eq 4,add_zero] at h3
    rw [show x 5 = 0 from eq 5,zero_add] at h6
    rw [show x 7 = 0 from eq 7,zero_add] at h8
    funext i
    fin_cases i
    · exact eq 0
    · exact eq 1
    · exact eq 2
    · exact h3
    · exact eq 4
    · exact eq 5
    · exact h6
    · exact eq 7
    · exact h8
    · exact eq 9
    · exact eq 10
    · exact eq 11
  · intro R _ I M V ant N C graph dual cleanRow pol p q c A f
    obtain ⟨h1,h2,h3,h4⟩ := Cent138.first R p q c
    obtain ⟨h6,h7⟩ := Graph138.first R p q c
    refine ⟨h1,h2,h3,h4,?_,h6,h7,Dual138.first R p q c⟩
    intro y z t w
    simp [cleanRow,A,N,C,I]
    unfold f
    constructor
    · rintro ⟨⟨ht,hw⟩,he,hf⟩
      have hyt : y = t := by linear_combination ht
      have hzw : z = w := by linear_combination hw
      subst t w
      have hz : z = y^2+p := by linear_combination he
      refine ⟨rfl,rfl,hz,?_⟩
      linear_combination -hf - y*hz
    · rintro ⟨rfl,rfl,hz,hf⟩
      refine ⟨⟨by ring,by ring⟩,?_,?_⟩
      · linear_combination hz
      · linear_combination -hf - y*hz
