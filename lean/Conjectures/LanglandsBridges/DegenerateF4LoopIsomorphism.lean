import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Bridge
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Criterion

set_option maxHeartbeats 650000 in
theorem Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (r₀ : PowerSeries k),
      PowerSeries.coeff 1 r₀ ≠ 0 →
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
      let ψ := fun (v : V) => v.2 (e 0) + v.2 (e 2) + v.2 (e 3) + r * v.2 (-ρ)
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
        let E := fun b : L =>
          ((0,fun h => if h = b ∨ h = flip b then 1 else 0) : V)
        let s : W := [(θ,1),(-θ,1),(θ,1)]
        let upper := fun x y z : K =>
          [(a 0,x),(a 9,r*x),(a 10,r*x),(a 3,y),(a 4,y),(a 13,r*y),(θ,z)]
        let b : L := ![1,0,1,0,1,0]
        let c : L := ![1,0,1,1,0,0]
        let lin := fun (f : K) => [(b,f),(c,f)]
        let low := fun (f : K) => [(-b,f),(-c,f)]
        let swap := lin 1 ++ low 1 ++ lin 1
        let refl := fun (a : L) (x : K) => [(a,x),(-a,x⁻¹),(a,x)]
        let tor := fun (a : L) (x : K) => refl a x ++ refl a 1
        let levi := fun (x y : K) =>
          let h := x^2 + r*y^2
          let p := if x = 0 then y else x
          (if x = 0 then swap else low (y/x)) ++ tor θ p ++ tor (e 1) (h/p^2) ++
            (if x = 0 then [] else lin (r*y/x))
        let gen := fun (D : K → Prop) (w : W) =>
          (∃ x y z : K, D x ∧ D y ∧ D z ∧ (w = upper x y z ∨ w = s ++ upper x y z ++ s)) ∨
          (∃ x y : K, D x ∧ D y ∧ x^2 + r*y^2 ≠ 0 ∧ D ((x^2 + r*y^2)⁻¹) ∧ w = levi x y)
        let group := fun (D : K → Prop) (w : W) =>
          ∃ l : List W, l.flatten = w ∧ ∀ v ∈ l, gen D v
        let H := group (fun _ => True)
        let H₀ := group (pole 0)
        let A := E (a 0) + r • (E (a 9) + E (a 10))
        let Y := E (a 3) + E (a 4) + r • E (a 13)
        let Z := E (-b) + E (-c) + r • (E b + E c)
        let h : V := (fun i => (θ i : K),0)
        let mid := Submodule.span K ({A,Y,act s A,act s Y,Z,h} : Set V)
        let M := Matrix (Fin 2) (Fin 2) K
        let π := fun w : W =>
          (!![(act w (E θ)).2 θ,(act w (E (-θ))).2 θ;
              (act w (E θ)).2 (-θ),(act w (E (-θ))).2 (-θ)] : M)
        let int := fun m : M => ∀ i j, pole 0 (m i j)
        let same := fun u w : W => act u '' base = act w '' base
        let eq := fun u w : W => ∀ v : V, (inv v → act u v = act w v)
        let test := fun w : W => ∀ v ∈ base, pole 0 (ψ (act w v))
        (∀ u : W, (H u →
          (∀ v ∈ mid, act u v ∈ mid) ∧ (π u).det = 1 ∧
          (∀ v : V, (inv v → ψ (act u v) = ψ v)) ∧
          ∀ w : W, (H w →
            π (u ++ w) = π u * π w ∧
            (π u = π w ↔ eq u w) ∧
            (same u w ↔ ∃ m : M, int m ∧ m.det = 1 ∧ π u * m = π w)))) ∧
        (∀ m : M, (m.det = 1 → (∃ w, H w ∧ π w = m) ∧
          (int m ↔ ∃ w, H₀ w ∧ π w = m))) ∧
        ∀ (der : K → K),
          let diff := fun f : O => PowerSeries.mk
            (fun i : ℕ => ((i : k) + 1) * PowerSeries.coeff (i+1) f)
          (∀ x y : O, (y ≠ 0 → der (ι x / ι y) * (ι y)^2 =
            ι (diff x) * ι y - ι x * ι (diff y))) →
          ∀ log : W → V, log = (fun w => w.foldr
            (fun p v => der p.2 • E p.1 + move v p) (0 : V)) →
          ∀ w : W, ((∀ p ∈ w, root p.1) →
            (test w ↔ ∃ u, H u ∧ same u w) ∧
            (test w → ∃ (n : ℕ) (f : O), t ^ n * ψ (log w) = ι f ∧
              (n = 0 ∨ PowerSeries.coeff (n-1) f = 0)))) := by
  classical
  intro k _ _ _ r₀ hr O K ι r t L V W e θ ρ flip B root inv pole base ψ step move
    act a ha hroot
  have he : act = @RankOne.RawBridge.vAct (RankOne.F k) _ := ha
  subst a
  intro E s upper b c lin low swap refl tor levi gen group H H₀
  have hv : Loop.levi r = levi := by
    funext x y
    dsimp only [Loop.levi,levi]
    rw [show QME.e 1 = e 1 from congrFun RankOne.RawBridge.unit_eq.symm 1]
    by_cases hx : x = 0
    · simp only [ite_eq_left hx]; rfl
    · simp only [ite_eq_right hx]; rfl
  have hg : Loop.grp r = group := by
    funext S w
    dsimp only [Loop.grp,Loop.gen]
    rw [hv]
    rfl
  have hh : Loop.loop r = H := congrFun hg _
  have hh₀ : Loop.loop0 r = H₀ := congrFun hg _
  have hi := Loop.internal k r₀ hr
  have hb := Loop.Bridge.rep_raw _ hi
  have solved := Loop.Bridge.from_internal (k:=k) r hi hb
  simp only [Loop.Bridge.rRep,Loop.Bridge.rMid,Loop.Bridge.rPi,Loop.Bridge.rEq,
    Loop.Bridge.rTest,←he,hh,hh₀] at solved
  exact ⟨solved.1.1,solved.1.2,solved.2⟩
