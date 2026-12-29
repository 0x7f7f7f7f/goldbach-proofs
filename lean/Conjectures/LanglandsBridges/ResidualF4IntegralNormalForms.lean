import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Bridge
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Classification

set_option maxHeartbeats 350000 in
theorem Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (r₀ : PowerSeries k),
      PowerSeries.order r₀ = 1 →
      let O := PowerSeries k
      let K := FractionRing O
      let ι := algebraMap O K
      let r := ι r₀
      let t := ι (PowerSeries.X : O)
      let L := Fin 6 → ℤ
      let V := (Fin 6 → K) × (L → K)
      let W := List (L × K)
      let e := fun i j : Fin 6 => if i = j then (1 : ℤ) else 0
      let θ : L := ![3,2,2,1,2,1]
      let ρ : L := ![1,0,1,1,1,1]
      let flip := fun a : L => ![a 0,a 1,a 4,a 5,a 2,a 3]
      let B := fun a b : L =>
        (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
      let root := fun a : L => B a a = 1
      let inv := fun v : V =>
        v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
        (∀ a : L, v.2 (flip a) = v.2 a ∧ (¬ root a → v.2 a = 0))
      let pole := fun (m : ℕ) (x : K) => ∃ p : O, t ^ m * x = ι p
      let base := {v : V | inv v ∧ (∀ i, pole 0 (v.1 i)) ∧ (∀ a, pole 0 (v.2 a))}
      let Ψ := fun v : V => v.2 (e 1) + v.2 (e 0) + v.2 (e 2) + v.2 (e 3) + r * v.2 (-ρ)
      let step := fun (v : V) (a : L) (z : K) =>
        let h := ∑ j, ((B a (e j) + B (e j) a : ℤ) : K) * v.1 j
        ((fun j : Fin 6 => v.1 j - z * v.2 (-a) * (a j : K)),
         (fun b : L => if root b then v.2 b +
           (if b = a then z ^ 2 * v.2 (-a) - z * h else 0) +
           (if root (b - a) then z * v.2 (b - a) else 0) else 0))
      let move := fun (v : V) (p : L × K) =>
        if flip p.1 = p.1 then step v p.1 p.2 else step (step v p.1 p.2) (flip p.1) p.2
      ∀ (act : W → V → V) (a : Fin 14 → L),
        act = (fun w v => w.reverse.foldl move v) →
        a = ![![0,1,0,0,0,0],![1,1,0,0,0,0],![1,1,1,0,0,0],
          ![1,1,1,0,1,0],![1,1,1,1,0,0],![2,1,1,0,1,0],
          ![1,1,1,1,1,0],![2,1,1,1,1,0],![1,1,1,1,1,1],
          ![2,1,2,1,1,0],![2,1,1,1,1,1],![2,1,2,1,1,1],
          ![2,1,2,1,2,1],![3,1,2,1,2,1]] →
        let group := fun w : W => ∀ p ∈ w, root p.1
        let rad := fun w : W => ∀ p ∈ w, root p.1 ∧ p.1 1 < 0
        let same := fun g h : V → V => g '' base = h '' base
        let ok := fun g : V → V => ∀ v ∈ base, pole 0 (Ψ (g v))
        let eq := fun g h : V → V => ∀ v : V, (inv v → g v = h v)
        let centre := fun g : V → V => ∀ v : V, (inv v → Ψ (g v) = Ψ v)
        let H := fun x : K => [(-(a 0),r*x), (-(a 9),x), (-(a 10),x)]
        let N := fun y : K => [(-(a 3),r*y), (-(a 4),r*y), (-(a 13),y)]
        let C := fun x z : K => act (H x ++ [(-θ,z)])
        let tor := fun (m : ℕ) (v : V) =>
          let h := fun b : L => ((m / 2 : ℕ) : ℤ) * b 1 +
            (if m % 2 = 0 then 0 else b 0 - b 1)
          (v.1, fun b : L => t ^ (h b) * v.2 b)
        let G := fun (m : ℕ) (x y z : K) =>
          act (H x ++ N y ++ [(-(a 8), if m = 1 then r⁻¹ else 0), (-θ,z)]) ∘ tor m
        let scaled := fun j : ℕ => ((0,fun b => if b = -θ then t ^ (-(j : ℤ)) else 0) : V)
        (∀ w : W, (group w →
          (ok (act w) ↔ ∃ (m : ℕ) (x y z : K), pole m y ∧ same (act w) (G m x y z)))) ∧
        (∀ x z : K, centre (C x z) ∧
          ∀ x' z' : K, eq (C x z ∘ C x' z') (C (x + x') (z + z')) ∧
            (eq (C x z) (C x' z') ↔ x = x' ∧ z = z')) ∧
        (∀ w : W, (rad w → (centre (act w) ↔ ∃ x z : K, eq (act w) (C x z)))) ∧
        ∀ m : ℕ,
          (ok (tor m) ↔ m ≠ 1) ∧
          (∀ y : K, (pole m y →
            ∃! c : Fin (m / 2) → k, ∃ p : O, t ^ m * y =
              (∑ i, ι (PowerSeries.C (c i)) * t ^ i.val) + t ^ (m / 2) * ι p)) ∧
          ∀ x y z : K, (pole m y →
            ok (G m x y z) ∧
            (∀ j : ℕ, (scaled j ∈ G m x y z '' base ↔ j ≤ m)) ∧
            ∀ (l : ℕ) (x' y' z' : K), (pole l y' →
              (same (G m x y z) (G l x' y' z') ↔
                m = l ∧ pole (m / 2) (x - x') ∧
                pole ((m + 1) / 2) (y - y') ∧ pole m (z - z')) ∧
              ((∃ u v : K, same (C u v ∘ G m x y z) (G l x' y' z')) ↔
                m = l ∧ pole ((m + 1) / 2) (y - y'))))) := by
  classical
  intro k _ _ _ r₀ hr O K ι r t L V W e θ ρ flip B root inv pole base Ψ step move
    act a ha hroot
  have he : act = @RankOne.RawBridge.vAct (RankOne.F k) _ := ha
  subst a
  have solved := Residual.Bridge.from_internal (k:=k) (RankOne.ι k r₀) (Residual.internal k r₀ hr)
  simp only [Residual.Bridge.rC,Residual.Bridge.rG,←he] at solved
  exact solved
