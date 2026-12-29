import Mathlib
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Result

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.WhittakerJetSphericalStratum : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (r n : ℕ),
      let I := Fin n
      let V := Fin r → ℤ
      let J := Fin r ⊕ (Bool × I)
      let e := fun i : Fin r => fun j : Fin r => if i = j then (1 : ℤ) else 0
      ∀ (a : I → V) (Q : Matrix (Fin r) (Fin r) ℤ),
        let B := fun u v : V => ∑ i, ∑ j, Q i j * u i * v j
        let ht := fun u : V => ∑ i, u i
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let R := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let pair := fun u v : V => 2 * B u v / B v v
        Q.IsSymm → (∀ u : V, u ≠ 0 → 0 < B u u) → Function.Injective a →
        (∀ i, e i ∈ Set.range a) →
        (∀ i, a i ≠ 0 ∧ ∀ j, 0 ≤ a i j) →
        (∀ u v : V, R u → R v → B v v ∣ 2 * B u v ∧
          R (u - (pair u v) • v) ∧ (B u v ^ 2 = B u u * B v v → u = v ∨ u = -v)) →
        ∀ N : V → V → ℤ,
          (∀ u v : V, R u → R v → R (u+v) →
            N u v = -N v u ∧ (N u v).natAbs = 1 +
              ((Finset.range 3).filter (fun d => R (v - (d+1) • u))).card) →
          let br := fun i j l : J =>
            let u := root i
            let v := root j
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : ℤ)
            | Sum.inl q, Sum.inr _ => if l = j then pair v (e q) else 0
            | Sum.inr _, Sum.inl q => if l = i then -(pair u (e q)) else 0
            | Sum.inr _, Sum.inr _ =>
                if v = -u then
                  match l with
                  | Sum.inl q => u q * B (e q) (e q) / B u u
                  | Sum.inr _ => 0
                else if root l = u + v then N u v else 0
          (∀ i j l s : J, ∑ b : J,
            (br i j b * br b l s + br j l b * br b i s + br l i b * br b j s) = 0) →
          ∀ (ell : Fin r → ℤ) (M : ℕ),
            let p := fun u : V => ∑ j, ell j * pair u (e j)
            ell ≠ 0 → (∀ i, 0 ≤ p (e i)) →
            (∀ i, p (a i) ≤ (M : ℤ)) → (∃ i, p (a i) = (M : ℤ)) →
            let D := PowerSeries k
            ∀ A : J → D, (∀ j, (PowerSeries.coeff 0 (A j) ≠ 0 ↔ ht (root j) = 1)) →
              let W := Fin M × I
              let S := fun (j : ℕ) (i : I) => (j : ℤ) < p (a i)
              let E := fun i : I =>
                Matrix.of fun l b : J => br (Sum.inr (true,i)) b l
              let step := fun (x : W → k) (j : Fin M) (i : I) =>
                let t := PowerSeries.C (x (j,i)) * (PowerSeries.X : D) ^ j.val
                Matrix.of fun l b : J => ∑ d ∈ Finset.range 4,
                  (((E i ^ d) l b / (Nat.factorial d : ℤ) : ℤ) : D) * t ^ d
              let g := fun x : W → k =>
                (List.ofFn (fun j : Fin M => (List.ofFn (step x j)).prod)).prod
              let X := {x : W → k |
                (∀ w : W, ¬ S w.1.val w.2 → x w = 0) ∧
                ∀ i : I, (PowerSeries.X : D) ^ (p (a i)).toNat ∣
                  ∑ l : J, A l * g x l (Sum.inr (false,i))}
              let K := fun j : ℕ => {u : I → k |
                (∀ i, ¬ S j i → u i = 0) ∧
                ∀ i, S j i → ∑ l : I, ∑ b : J,
                  u l * (E l b (Sum.inr (false,i)) : k) * PowerSeries.coeff 0 (A b) = 0}
              let rank := fun P : Submodule k (I → k) => Module.finrank k ↥P
              let dim := fun j => rank (Submodule.span k (K j))
              let v := M - 1
              let drop := fun (x : W → k) (w : W) => if w.1.val = v then 0 else x w
              let join := fun (x : W → k) (u : I → k) (w : W) =>
                if w.1.val = v then u w.2 else x w
              let Y := drop '' X
              let H := MvPolynomial.vanishingIdeal k X
              let m := ringKrullDim (MvPolynomial W k ⧸ H)
              2 ≤ M ∧ (X.Nonempty →
                (∀ x ∈ X, ∀ w : W, w.1.val = 0 → x w = 0) ∧
                MvPolynomial.zeroLocus k H = X ∧
                MvPolynomial.zeroLocus k (MvPolynomial.vanishingIdeal k Y) = Y ∧
                (∃ f : I → MvPolynomial W k, ∀ y ∈ Y, ∀ u : I → k,
                  (join y u ∈ X ↔ (fun i => u i - MvPolynomial.eval y (f i)) ∈ K v)) ∧
                1 ≤ dim v ∧ (↑(dim v : ENat) : WithBot ENat) ≤ m ∧
                m ≤ (↑((∑ j ∈ Finset.Ico 1 M, dim j : ℕ) : ENat) : WithBot ENat))) := by
  classical
  intro k _ _ r n I V J e a Q B ht root R pair hQ hpos hinj he ha hroot N hN br hJac
    ell M p hell hp hm hmax D A hA W S E step g X K rank dim v drop join Y H m
  let d : WJS.Data := ⟨r,n,a,Q,hQ,hpos,hinj,he,ha,hroot,N,by
    intro u v hu hv hh
    have ht' := hN u v hu hv hh
    refine ⟨ht'.1,ht'.2.trans ?_⟩
    apply congrArg (fun n : ℕ => 1+n)
    apply congrArg Finset.card
    ext m
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl⟩
  have hbr : br = d.br := by
    funext i j l
    cases i <;> cases j <;> cases l <;> rfl
  have law : d.Jacobi := by
    unfold WJS.Data.Jacobi
    rw [← hbr]
    exact hJac
  have hstep : step = d.step (M := M) (k := k) := by
    funext x j i l b
    dsimp only [step,E,Matrix.of_apply,WJS.Data.step]
    rw [hbr,d.x_apply]
    rfl
  have hg : g = d.g (M := M) (k := k) := by
    dsimp only [g]
    rw [hstep]
    rfl
  have hX : X = d.stratum ell A M := by
    dsimp only [X]
    rw [hg]
    rfl
  have hK : K = d.K ell A := by
    dsimp only [K,E]
    rw [hbr]
    rfl
  let goal := fun (Z : Set (W → k)) (Q' : ℕ → Set (I → k)) =>
    let d' := fun n => rank (Submodule.span k (Q' n))
    let Y' := drop '' Z
    2 ≤ M ∧ (Z.Nonempty →
      (∀ x ∈ Z, ∀ w : W, w.1.val = 0 → x w = 0) ∧
      WJS.ClosedSet Z ∧ WJS.ClosedSet Y' ∧
      (∃ f : I → MvPolynomial W k, ∀ y ∈ Y', ∀ u : I → k,
        join y u ∈ Z ↔ (fun i => u i - MvPolynomial.eval y (f i)) ∈ Q' v) ∧
      1 ≤ d' v ∧ (↑(d' v : ENat) : WithBot ENat) ≤ WJS.dimension Z ∧
      WJS.dimension Z ≤ (↑((∑ j ∈ Finset.Ico 1 M, d' j : ℕ) : ENat) : WithBot ENat))
  change goal X K
  rw [hX,hK]
  exact d.result law ell M hell hp hm hmax A hA
