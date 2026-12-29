import Mathlib
import Conjectures.LanglandsBridges.RibbonEndpointBound.Components

theorem Conjectures.LanglandsBridges.RibbonEndpointBound : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (m : ℕ),
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let G := Matrix (Fin 2) (Fin 2) (DualNumber K)
      let reg := fun (n : ℕ) (x : K) => s ^ n * x ∈ Set.range inc
      let pole := fun (n : ℕ) (x : DualNumber K) =>
        reg n (TrivSqZeroExt.fst x) ∧ reg n (TrivSqZeroExt.snd x)
      let bound := fun (n : ℕ) (g : G) =>
        Matrix.det g = 1 ∧ ∀ i j : Fin 2, pole n (g i j)
      let ordinary := fun (q : ℕ) (g : G) =>
        ∀ i j : Fin 2, reg q (TrivSqZeroExt.fst (g i j))
      let stratum := fun (q : ℕ) (g : G) =>
        bound m g ∧ ordinary q g ∧ (q = 0 ∨ ¬ ordinary (q - 1) g)
      let reached := fun g : G =>
        ∃ (A : Fin m → G) (B : G), (∀ j, bound 1 (A j)) ∧ bound 0 B ∧
          (List.ofFn A).prod = g * B
      let rows := Fin 2 × Fin 2 × Fin (2 * m)
      let idx := Fin (4 * m) → rows
      let cols := Fin (4 * m) → Fin 2 → DualNumber K
      let coord := fun (y : Fin 2 → DualNumber K) (j : rows) =>
        let u := if j.2.1 = 0 then TrivSqZeroExt.fst (y j.1)
                 else TrivSqZeroExt.snd (y j.1)
        if h : ∃ x : PowerSeries k, inc x = s ^ m * u
        then PowerSeries.coeff j.2.2.val (Classical.choose h)
        else 0
      let pl := fun (g : G) (x : cols) (a : k) (J : idx) =>
        a * Matrix.det (Matrix.of (fun (r c : Fin (4 * m)) =>
          coord (Matrix.mulVec g (x c)) (J r)))
      let van : (G → Prop) → Ideal (MvPolynomial idx k) := fun P =>
        ⨅ g : {g : G // P g},
          ⨅ x : {x : cols // ∀ c i, pole 0 (x c i)},
            ⨅ a : k, RingHom.ker (MvPolynomial.eval (pl g.val x.val a))
      let dim := fun I : Ideal (MvPolynomial idx k) =>
        ringKrullDim (MvPolynomial idx k ⧸ I)
      (van (bound m)).IsPrime ∧
      dim (van (bound m)) = (↑((4 * m + 1 : ℕ) : ENat) : WithBot ENat) ∧
      (∀ q : ℕ, q ≤ m →
        dim (van (stratum q)) = (↑((3 * m + q + 1 : ℕ) : ENat) : WithBot ENat)) ∧
      (∀ g : G, reached g → bound m g) ∧
      (∀ g : G, stratum m g → reached g) ∧
      van reached = van (bound m)) := by
  classical
  intro k _ _ _ m K inc s G reg pole bound ordinary stratum reached rows idx cols coord pl van dim
  apply LiuRibbon39.endpointFromHeight k m
  intro hm
  have hi : Function.Injective inc := IsFractionRing.injective (PowerSeries k) K
  have hs : inc PowerSeries.X ≠ 0 := (map_ne_zero_iff inc hi).mpr PowerSeries.X_ne_zero
  exact LiuRibbon39.RibbonProof.componentLower inc hi hs m hm
