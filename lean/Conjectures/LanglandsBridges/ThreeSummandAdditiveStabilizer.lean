import Mathlib
import Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer.Coordinates
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in

theorem Conjectures.LanglandsBridges.ThreeSummandAdditiveStabilizer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let I := Fin 56
      let H := Fin 8 → ℤ
      let D := Fin 4 → ℤ
      let dot := fun x y : H => ∑ i, x i * y i
      let rt := fun x : H => dot x x = 8 ∧
        ((∀ i, Even (x i)) ∨ ((∀ i, Odd (x i)) ∧ 4 ∣ ∑ i, x i))
      let levi := fun x : H => rt x ∧ x 6 + x 7 = 0
      let top : H := ![0,0,0,0,0,0,2,2]
      let b : H := ![0,0,0,0,0,2,0,2]
      let d : Fin 3 → H :=
        ![![0,0,0,0,-2,0,0,2], ![0,0,0,0,0,2,2,0], ![0,0,0,0,2,0,0,2]]
      let cut := fun x : H => fun j : Fin 4 => x ⟨j.val, by omega⟩
      ∀ a : I → H, (Function.Injective a →
        (∀ x : H, (x ∈ Set.range a ↔ rt x ∧ x 6 + x 7 = 2)) →
        let M := Matrix I I k
        let R := MvPolynomial (I × I) k
        let X := fun (S : Type) [CommRing S] (r : H) (s : S) =>
          (1 : Matrix I I S) + Matrix.of (fun i j => if a i = a j + r then s else 0)
        let G := Submonoid.closure {g : M | ∃ r : H, levi r ∧ ∃ s : k, g = X k r s}
        let coord := fun (g : M) (p : I × I) => g p.1 p.2
        let J : Ideal R := ⨅ g : ↥G, RingHom.ker (MvPolynomial.eval (coord g.val))
        let v := fun i : I => if a i ∈ Set.range d then (1 : k) else 0
        let B := fun i : I => if a i = b then (1 : k) else 0
        let gen := fun i j : I => (MvPolynomial.X (i,j) : R)
        let held := fun (x : I → k) (l : Bool) =>
          let u := fun i => ∑ j, gen i j * MvPolynomial.C (x j)
          if l then Ideal.span (Set.range fun p : I × I =>
            u p.1 * MvPolynomial.C (x p.2) - u p.2 * MvPolynomial.C (x p.1))
          else Ideal.span (Set.range fun i => u i - MvPolynomial.C (x i))
        let tang := fun C : Ideal R => Submodule.span k {Y : M | ∀ f ∈ C,
          (∑ p : I × I, MvPolynomial.eval (coord 1) (MvPolynomial.pderiv p f) *
            coord Y p) = 0}
        let row := fun β : D => Matrix.of fun i j : I =>
          let r := a i - a j
          if levi r ∧ dot r b = 0 ∧ cut r = β then (1 : k) else 0
        let root := fun β : D => (∑ i, β i * β i) = 4 ∨ (∑ i, β i * β i) = 8
        let bracket := fun x y : M => x*y - y*x
        ∀ l : Bool,
          let A := J ⊔ held v l
          let C := A ⊔ held B true
          let L := C ⊔ Ideal.span {z | ∃ i j, dot (a i) b ≠ dot (a j) b ∧ z = gen i j}
          let r : ℕ := if l then 1 else 0
          A.radical = C ∧
          ringKrullDim (R ⧸ C) = (↑((78+r : ℕ) : ENat) : WithBot ENat) ∧
          Module.finrank k ↥(tang C) = 78+r ∧
          Module.finrank k ↥(tang A) = 79+r ∧
          Module.finrank k ↥(tang L) = 52+r ∧
          (∀ β, (root β → row β ∈ tang L ∧
            bracket (row β) (row (-β)) ≠ 0)) ∧
          (∀ U : Submodule k M, (U ≤ tang L →
            (∀ Y ∈ U, Y^56 = 0) →
            (∀ Y ∈ U, ∀ Z ∈ tang L, bracket Z Y ∈ U) →
            (∀ Y ∈ U, ∀ β : D, (Matrix.of (fun i j : I =>
              if cut (a i - a j) = β then Y i j else 0) : M) ∈ U) → U = ⊥)) ∧
          (∀ Y ∈ tang A, ∃ c u : k,
            (l = false → c = 0) ∧ Y.mulVec v = c • v ∧
            Y.mulVec B = u • v + c • B ∧ (u = 0 ↔ Y ∈ tang C) ∧
            (Y * Y = Y → u = 0) ∧
            (∀ (P : M) (t : I → k), (IsUnit P → Y * P = P * Matrix.diagonal t → u = 0))) ∧
          ∃ q : Fin 27 → H, Function.Injective q ∧
            (∀ x, (x ∈ Set.range q ↔ levi x ∧ dot x b = 4)) ∧
            let L₀ := fun (S : Type) [CommRing S] (t : Fin 27 → S) =>
              ∑ i, if b - q i ∈ Set.range d then t i else 0
            Function.Surjective (L₀ k) ∧
            ∀ (S : Type) [CommRing S] [Algebra k S],
              let pt := fun (I₀ : Ideal R) (g : Matrix I I S) =>
                ∀ f ∈ I₀, MvPolynomial.eval₂Hom (algebraMap k S)
                  (fun p : I × I => g p.1 p.2) f = 0
              let un := fun t : Fin 27 → S =>
                (List.ofFn fun i => X S (q i) (t i)).prod
              let n := fun s : S =>
                X S (top - d 0 - d 1) s * X S (top - d 0 - d 2) s *
                X S (top - d 1 - d 2) s
              Function.Injective un ∧
              (∀ t, (pt A (un t) ↔ L₀ S t = 0)) ∧
              (∀ g, (pt C g ↔ ∃! p : (Fin 27 → S) × Matrix I I S,
                L₀ S p.1 = 0 ∧ pt L p.2 ∧ un p.1 * p.2 = g)) ∧
              (∀ g, (pt A g ↔ ∃! p : S × Matrix I I S,
                p.1 ^ 2 = 0 ∧ pt C p.2 ∧ n p.1 * p.2 = g)))) := by
  classical
  intro k _ _ _ I H D dot rt levi top b d cut a hinj ha M R X G coord J v B gen held tang row root bracket l A C L r
  change ∀ x, x ∈ Set.range a ↔ ThreeB.wt x at ha
  obtain ⟨hr,hd⟩ := ThreeB.geometry k hinj ha l
  refine ⟨hr,hd,ThreeB.size_C (k:=k) hinj ha l,ThreeB.size_A (k:=k) hinj ha l,
    ThreeB.size_L (k:=k) hinj ha l,?_,ThreeB.nil_ideal (k:=k) hinj ha l,?_,
    ThreeB.q,ThreeB.q_inj,ThreeB.q_iff,ThreeB.L₀_surj k,?_⟩
  · intro β hβ
    have he (x : D) : row x = ThreeB.row k a x := by
      ext i j
      simp only [row,ThreeB.row,Matrix.of_apply]
      split <;> split <;> first | rfl | contradiction
    rw [he,he]
    exact ⟨ThreeB.row_mem (k:=k) hinj ha l hβ,(ThreeB.bracket_info (k:=k) hinj ha hβ).1⟩
  · intro Y hY
    exact ThreeB.plane_result (k:=k) (l:=l) hinj ha (Y:=Y) hY
  · intro S _ _ pt un n
    exact ⟨ThreeB.un_inj (S:=S) ha,ThreeB.un_A (k:=k) (S:=S) hinj ha l,
      ThreeB.layer_one (k:=k) (S:=S) hinj ha l,ThreeB.layer_two (k:=k) (S:=S) hinj ha l⟩
