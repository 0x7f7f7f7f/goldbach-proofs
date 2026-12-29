import Conjectures.LanglandsBridges.FFourRegularCubicOrbit.Part4

theorem Conjectures.LanglandsBridges.FFourRegularCubicOrbit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3],
      let I := Fin 24
      let J := Fin 4 ⊕ (Bool × I)
      let V := Fin 4 → ℤ
      let len := fun i : Fin 4 => if i.val < 2 then (2 : ℤ) else 1
      let B := fun x y : V =>
        (∑ i, len i * x i * y i) - 2 * x 0 * y 1 - 2 * x 1 * y 2 - x 2 * y 3
      let ht := fun x : V => ∑ i, x i
      ∀ a : I → V, Function.Injective a →
        (∀ v : V, (v ∈ Set.range a ↔
          (∀ i, 0 ≤ v i) ∧ (B v v = 1 ∨ B v v = 2))) →
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let isRoot := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let e := fun i : Fin 4 => fun j : Fin 4 => if i = j then (1 : ℤ) else 0
        ∀ N : V → V → ℤ,
          (∀ u v : V, isRoot u → isRoot v → isRoot (u+v) →
            N u v = -N v u ∧ (N u v).natAbs = 1 +
              ((Finset.range 2).filter (fun d => isRoot (v - (d+1) • u))).card) →
          let br := fun i j l : J =>
            let u := root i
            let v := root j
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : ℤ)
            | Sum.inl q, Sum.inr _ =>
                if l = j then (B v (e q) + B (e q) v) / len q else 0
            | Sum.inr _, Sum.inl q =>
                if l = i then -((B u (e q) + B (e q) u) / len q) else 0
            | Sum.inr _, Sum.inr _ =>
                if v = -u then
                  match l with
                  | Sum.inl q => u q * len q / B u u
                  | Sum.inr _ => 0
                else if root l = u + v then N u v else 0
          (∀ i j l r : J, ∑ b : J,
            (br i j b * br b l r + br j l b * br b i r + br l i b * br b j r) = 0) →
          let step := fun {S : Type} [CommRing S] (d : Bool × I × S) =>
            let D := Matrix.of fun i j : J => (br (Sum.inr (d.1, d.2.1)) j i : S)
            1 + d.2.2 • D - (d.2.2 ^ 2) • (D * D)
          let act := fun {S : Type} [CommRing S] (y : J → S) (g : List (Bool × I × S)) =>
            fun j : J => ∑ l : J, y l * ((g.map step).prod l j)
          let ξ := fun j : J => if ht (root j) = 1 then (1 : k) else 0
          let word := fun {S : Type} (x : I → S) =>
            List.ofFn (fun i : I => (true, i, x i))
          let M := fun {S : Type} [CommRing S] (x : I → S) => ((word x).map step).prod
          let w := fun i : I => (ht (a i)).toNat
          let φ := fun x : I → k => act ξ (word x)
          let ev := fun {U W : Type} (f : W → MvPolynomial U k) (x : U → k) =>
            fun i => MvPolynomial.eval x (f i)
          (∀ y : J → k, (∀ j : J, 0 < ht (root j) → y j = ξ j) →
            ((∃ g : List (Bool × I × k), ∀ j : J,
              ht (root j) ≤ 0 → act y g j = 0) ↔ y ∈ Set.range φ)) ∧
          ∃ (q : I) (C D : I → MvPolynomial I k)
            (E : J → MvPolynomial I k) (R : I → MvPolynomial J k),
            w q = 4 ∧
            (∀ x : I → k,
              ev C (ev D x) = x ∧ ev D (ev C x) = x ∧ ev R (ev E x) = x ∧
              φ x = ev E (fun i => if i = q then (ev C x i) ^ 3 else ev C x i)) ∧
            (∀ (s : kˣ) (x : I → k),
              ev C (fun i => (s : k) ^ w i * x i) =
                (fun i => (s : k) ^ w i * ev C x i) ∧
              ev E (fun i => (s : k) ^ (if i = q then 12 else w i) * x i) =
                (fun j => (s : k) ^ (1 - ht (root j)) * ev E x j)) ∧
            (∀ (y : I → k) (z : k),
              let L := fun j : J => if ht (root j) = -11 then z else 0
              ev E (fun i => if i = q then y i + z else y i) = ev E y + L ∧
              act L (word y) = L) ∧
            ∀ (S : Type) [CommRing S] [Algebra k S],
              let κ := fun z : S => fun i : I =>
                MvPolynomial.eval₂Hom (algebraMap k S)
                  (fun j => if j = q then z else 0) (D i)
              let b := fun i : J => algebraMap k S (ξ i)
              (∀ x : I → S, (act b (word x) = b ↔
                ∃! z : S, z ^ 3 = 0 ∧ κ z = x)) ∧
              (∀ z t : S, z ^ 3 = 0 → t ^ 3 = 0 → M (κ (z + t)) = M (κ z) * M (κ t))) := by
  intro k _ _ _ I J V len B ht a ha_inj ha_range root isRoot e N hN br hJac step act ξ word M w φ ev
  have hlen : len = F4CubicOrbit.f4_len := by
    ext i; dsimp only [len, F4CubicOrbit.f4_len]; try split_ifs; try rfl
  have hB : B = F4CubicOrbit.f4_B := by
    ext x y; dsimp only [B, F4CubicOrbit.f4_B]; simp_rw [hlen]
  have he : e = F4CubicOrbit.f4_e := by
    ext i j; dsimp only [e, F4CubicOrbit.f4_e]; try split_ifs; try rfl
  have hroot : root = Sum.elim (fun _ => 0) (fun t : Bool × I => if t.1 then a t.2 else -(a t.2)) := by
    ext x; rcases x with q | ⟨b, ii⟩
    · rfl
    · cases b <;> dsimp [root] <;> try split_ifs <;> try rfl
  have ha_range' : ∀ v : V, v ∈ Set.range a ↔
      (∀ i, 0 ≤ v i) ∧ (F4CubicOrbit.f4_B v v = 1 ∨ F4CubicOrbit.f4_B v v = 2) := by
    simpa only [hB] using ha_range
  obtain ⟨σ, eps, ha_σ, heps, heps_simp, hbr⟩ :=
    F4CubicOrbit.f4_full_gauge_bridge a ha_inj ha_range' N hN br
      (by
        intro i j l
        dsimp only [br]
        rw [hroot, hB, hlen, he]
        rcases i with q | ⟨bi, ii⟩ <;> rcases j with r | ⟨bj, ij⟩
        · rfl
        · dsimp only; try split_ifs
        · dsimp only; try split_ifs
        · dsimp only; rcases l with ql | ⟨bl, il⟩ <;> (dsimp only; try split_ifs))
      hJac
  exact ⟨F4CubicOrbit.f4_first_conjunct k a br hJac σ eps ha_σ heps heps_simp hbr,
         F4CubicOrbit.f4_second_conjunct k a br σ eps ha_σ heps heps_simp hbr⟩
