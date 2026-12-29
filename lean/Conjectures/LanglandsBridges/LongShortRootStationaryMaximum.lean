import Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.Proof

theorem Conjectures.LanglandsBridges.LongShortRootStationaryMaximum : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let I := Fin 4
      let V := I → ℤ
      let J := I ⊕ (Bool × Fin 24)
      let Q := fun a : V => 2*(a 0)^2 + 2*(a 1)^2 + (a 2)^2 + (a 3)^2 -
        2*a 0*a 1 - 2*a 1*a 2 - a 2*a 3
      let root := fun a : V => Q a = 1 ∨ Q a = 2
      let e : I → V := fun i j : I => if i = j then (1 : ℤ) else 0
      let pair : V → I → ℤ := fun (a : V) (i : I) => (Q (fun j => a j + e i j) - Q a - Q (e i)) / Q (e i)
      ∀ β : Fin 24 → V,
        Function.Injective β →
        Set.range β = {a | root a ∧ ∀ i, 0 ≤ a i} →
        let w : J → V := Sum.elim (fun _ => 0)
          (fun z => if z.1 then β z.2 else -(β z.2))
        let step := fun (i : Fin 24) (z : R) =>
          let a := β i
          Matrix.of fun s b : J =>
            let v := w b
            (if s = b then (1 : R) else 0) +
            match b with
            | Sum.inl j => if w s = a then (pair a j : R) * z else 0
            | Sum.inr _ =>
              if v = -a then
                match s with
                | Sum.inl j => ((a j * Q (e j) / Q a : ℤ) : R) * z
                | Sum.inr _ => if w s = a then z^2 else 0
              else if w s = v+a ∧ ¬ root (v-a) then z
              else if w s = v+2 • a then z^2 else 0
        ∀ (n h : ℕ) (c P : R), 2 ≤ n → 1 ≤ h → h < n →
          t ∣ c → ¬ t^2 ∣ c → t^h ∣ P → ¬ t^(h+1) ∣ P →
          let A := fun b : J =>
            if (∑ j, w b j) = 1 then (1 : R)
            else if w b = ![0,-1,-2,-2] then c else 0
          let val := fun z : Fin 24 → R =>
            Matrix.vecMul A (List.ofFn (fun j => step j (z j))).prod
          let H := fun B : J → R =>
            ∑ i : I, ((![(2 : ℕ),3,2,1] i : R) * B (Sum.inl i))
          let D := fun (j b : ℕ) => ![j,b,0,0]
          let hgt := fun u : I → ℕ => 2*u 0 + 3*u 1 + 4*u 2 + 2*u 3
          let ord := fun u : I → ℕ =>
            ![hgt u, 3*u 0+6*u 1+8*u 2+4*u 3,
              2*u 0+4*u 1+6*u 2+3*u 3, u 0+2*u 1+3*u 2+2*u 3]
          let dom := fun u v : I → ℕ => ∀ i, ord u i ≤ ord v i
          let ok := fun u : I → ℕ =>
            let L := hgt u - n
            dom u (D n 0) ∧
            (u = ![0,0,0,1] ∨ (u = D (u 0) (u 1) ∧ u 1 ≤ 1)) ∧
            ∃ z : Fin 24 → R, (∀ i, t ∣ z i) ∧
              (∀ i, t ^ (∑ j, (β i j).toNat * u j) ∣ val z (Sum.inr (false,i))) ∧
              (0 < L → L ≤ u 0 ∧ t^L ∣ H (val z) - P)
          let top := if n ≤ 2*h+1 then D n 0
            else if n = 2*h+2 then D (2*h+1) 0
            else if n ≤ 3*h+2 then D (2*h) 1
            else if Even (n+h) then D ((n+h)/2) 0 else D ((n+h-3)/2) 1
          (∀ j : ℕ, ok (D j 0) → n+h < 2*j → j ≤ 2*h+1) ∧
          (∀ j : ℕ, ok (D j 1) → n+h < 2*j+3 → j ≤ 2*h) ∧
          ok top ∧
          (∀ u, ok u → dom u top) ∧
          (h = 1 → (6 ≤ n → ∀ u, ok u → hgt u ≤ n+1) ∧
            (4 ≤ n → ¬ ok (D n 0)))) := by
  intro k _ _ _ R t I V J Q root e pair β hinj hrange w step n h c P hn hh hhn hc1 hc2 hP1 hP2
    A val H D hgt ord dom ok top
  have hstep : step = Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.stepOf β := by
    classical
    funext i z s b
    dsimp only [step, Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.stepOf,
      Matrix.of_apply]
    congr 1
    rcases b with jb | pb
    · exact if_congr Iff.rfl rfl rfl
    · refine if_congr Iff.rfl ?_ (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl))
      rcases s with js | ps
      · rfl
      · exact if_congr Iff.rfl rfl rfl
  have hA : A = Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.AOf β c := rfl
  have htop : top = Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.top n h := rfl
  have hok : ok = fun u : I → ℕ =>
      let L := Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.hgt u - n
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.dom u
        (Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.D n 0) ∧
      (u = ![0, 0, 0, 1] ∨ (u = Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.D (u 0) (u 1) ∧ u 1 ≤ 1)) ∧
      ∃ z : Fin 24 → PowerSeries k, (∀ i, (PowerSeries.X : PowerSeries k) ∣ z i) ∧
        (∀ i, (PowerSeries.X : PowerSeries k) ^ (∑ j, (β i j).toNat * u j) ∣
          Matrix.vecMul (Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.AOf β c)
            (List.ofFn fun j => Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.stepOf β j (z j)).prod
            (Sum.inr (false, i))) ∧
        (0 < L → L ≤ u 0 ∧ (PowerSeries.X : PowerSeries k) ^ L ∣
          Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.H0
            (Matrix.vecMul (Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.AOf β c)
              (List.ofFn fun j => Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.stepOf β j (z j)).prod) - P) := by
    funext u
    dsimp only [ok, val, H, D, hgt, ord, dom,
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.H0,
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.D,
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.hgt,
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.ord,
      Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.dom]
    rw [hA, hstep]
  have hres := Conjectures.LanglandsBridges.LongShortRootStationaryMaximum.main_theorem
    β hinj hrange n h hn hh hhn c P hc1 hc2 hP1 hP2
  rw [hok, htop]
  exact hres
