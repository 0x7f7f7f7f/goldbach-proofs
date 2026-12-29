import Conjectures.LanglandsBridges.OpenHeckeCellOrigin.Proof

theorem Conjectures.LanglandsBridges.OpenHeckeCellOrigin : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
      (q : ℕ) (m w : ℤ), 0 < q → 0 < w → 4*((q : ℤ)+28*w) < m →
      let S := Fin q
      let O := PowerSeries k
      let inc := algebraMap O K
      let t := inc PowerSeries.X
      let reg := fun x : K => ∃ a : O, inc a = x
      let Λ := Fin 8 → ℤ
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let pair := fun a b : Λ => D a b + D b a
      let θ : Λ := ![6,3,4,2,5,4,3,2]
      let I := Fin 120
      let J := Fin 8 ⊕ (Bool × I)
      let W := (Fin 8 → K) × (Λ → K)
      ∀ (a : I → Λ) (b : Fin 56 → Λ) (v : S → Fin 56 → k) (y : S → k × k),
        Function.Injective b → Set.range b = {r | D r r = 1 ∧ r 7 = 1} →
        Function.Injective a → Set.range a = {b | D b b = 1 ∧ ∀ i, 0 ≤ b i} →
        let root := fun p : Bool × I => if p.1 then a p.2 else -a p.2
        let coord := fun (x : W) => Sum.elim x.1 (fun p => x.2 (root p))
        let ok := fun x : W => ∀ j : J, reg (coord x j)
        let scale := fun (l : Λ) (x : W) =>
          ((x.1, fun b => t ^ (pair l b) * x.2 b) : W)
        let step := fun (x : W) (b : Λ) (c : K) =>
          let h := ∑ j : Fin 8, (pair b (e j) : K) * x.1 j
          (((fun j => x.1 j - c * (b j : K) * x.2 (-b)),
            fun r => if D r r = 1 then x.2 r +
              (if r = b then c^2 * x.2 (-b) - c * h else 0) +
              (if D (r-b) (r-b) = 1 then
                (if D b (r-b) % 2 = 0 then c else -c) * x.2 (r-b) else 0)
              else x.2 r) : W)
        let emb := fun x : k => inc (PowerSeries.C x)
        let h := fun s => emb (y s).1 + t * emb (y s).2
        ∀ word : List (Fin 56), word = List.finRange 56 →
        ∀ U V : S → W → W,
          U = (fun s x => word.reverse.foldl
            (fun g i => step g (b i) (emb (v s i))) (step x θ (h s))) →
          V = (fun s x => step (word.foldl
            (fun g i => step g (b i) (-(emb (v s i)))) x) θ (-(h s))) →
          ∀ (T M : Type) [AddCommGroup T] [Module k T] [AddCommGroup M] [Module k M]
            [FiniteDimensional k M] (B : T →ₗ[k] (M →ₗ[k] k)) (C : T →ₗ[k] k)
            (loc : S → M → W) (frame : S → J → ℕ → T) (old : S → I → ℕ → T),
            (∀ s x, ok (scale (-θ) (V s (loc s x)))) →
            (∀ x : M, (∀ s, ok (loc s x)) → (∀ v, B v x = 0) → x = 0) →
            (∀ s x j, ∃ f : O,
              inc f = t^2 * coord (V s (loc s x)) j ∧
              ∀ n < 2, B (frame s j n) x = PowerSeries.coeff n f) →
            (∀ s j n, n < 2 → (C (frame s j n) ≠ 0 ↔
              n = 1 ∧ ∃ i, j = Sum.inr (false,i) ∧ a i = e 7)) →
            (∀ s i n, a i ≠ e 7 →
              (C (old s i n) ≠ 0 ↔ n = 0 ∧ (∃ l, a i = e l))) →
            (∀ x i, a i ≠ e 7 → (∀ s, reg ((loc s x).2 (-a i))) →
              ∀ s (f : O), inc f = (loc s x).2 (-a i) →
                ∀ n, B (old s i n) x = PowerSeries.coeff n f) →
            (∀ x i, 0 < a i 7 → (∃ s, (loc s x).2 (a i) ≠ 0) →
              (m - (q : ℤ)) * a i 7 ≤ (1 + ∑ j, a i j) * w + 2*(q : ℤ)) →
            let cut := fun p : T => (B p,C p)
            Function.Surjective B ∧
            ((v ≠ 0 ∨ y ≠ 0) → Function.Surjective cut) ∧
            ∀ (E F : ℤ → Type) (sp : ∀ i, E i → F i),
              (Function.Surjective cut → ∀ i, Function.Bijective (sp i)) →
              ((∃ i, ¬ Function.Bijective (sp i)) → v = 0 ∧ y = 0)) := by
  intro k K _ _ _ _ _ _ q m w hq hw hm S O inc t reg Λ D e pair θ I J W
    a b v y hb_inj hb_range ha_inj ha_range root coord ok scale step emb h
    word hword U V hU hV T M _ _ _ _ _ B C loc frame old
    hH1 hH2 hH3 hH4 hH5 hH6 hH7 cut
  exact Conjectures.LanglandsBridges.OpenHeckeCellOrigin.main_theorem
    q m w hq hw hm a b v y hb_inj hb_range ha_inj ha_range word hword U V hU hV
    B C loc frame old hH1 hH2 hH3 hH4 hH5 hH6 hH7
