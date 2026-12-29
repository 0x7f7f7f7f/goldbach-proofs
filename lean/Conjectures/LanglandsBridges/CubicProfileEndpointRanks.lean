import Mathlib
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Bridge
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.PBW
import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Counting

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv 2612.0205v1, Theorem 32.11(3), pp. 1710–1712, display (5),
   and the elimination argument on pp. 1715–1716.
   https://jihaoliu.org/abs/2612.0205v1/
   The frozen statement and coordinate data come from the Goldbach task
   L-langlands-bridges-cubic-profile-endpoint-ranks. The proof develops
   the bracket calculation, ordered basis, quadratic reduction, dimension
   asymptotics and endpoint inequalities over Mathlib. -/

theorem Conjectures.LanglandsBridges.CubicProfileEndpointRanks : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ∃ (h : ℕ → ℕ → ℕ) (B : ℝ), 1 < B ∧
      B + B⁻¹ = (9 + Real.sqrt 13) / 2 ∧
      Filter.Tendsto (fun r : ℕ => (h r r : ℝ) * r / B ^ r)
        Filter.atTop (nhds 1) ∧
      ∀ r : ℕ, 2 ≤ r →
      let U := Fin 27
      let W := Fin 56
      let I := Fin r
      let G := I × I
      let V := U → K
      let M := W → W → K
      let Y := (I → W) → List G → K
      let C := fun i j k : U =>
        let u := min i (min j k)
        let v := max i (max j k)
        let z := 729*u.val + 27*(i.val+j.val+k.val-u.val-v.val) + v.val
        if z ∈ [431,483,562,1078,1131,1238,1727,1992,2428,2561,3104,3236,3369,3858,
          3937,4771,4851,5446,6095,6255,7604,7657,8412] then (1 : K)
        else if z ∈ [457,536,1025,1290,1780,1833,1966,2402,2587,2667,3156,3262,
          3832,3911,4071,4745,5420,5553,6121,6902,6955,9114] then -1 else 0
      let g := fun i : W => if i = 0 then 0 else if i.val ≤ 27 then 1
        else if i.val ≤ 54 then 2 else (3 : ℕ)
      let idx := fun i : W => (⟨(i.val - 1) % 27, Nat.mod_lt _ (by decide)⟩ : U)
      let b := fun (v : V) (i j : U) => ∑ k, v k * C k i j
      let raw := fun (s : W → W → Prop) (F : M) =>
        ∃ (v l : V) (A : U → U → K) (d : K),
          (∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
            A k t * C i j t)) = d * C i j k) ∧
          let B := fun (i j : W) =>
            let p := idx i
            let q := idx j
            if g i = 0 ∧ g j = 2 then -l q / 5
            else if g i = 0 ∧ g j = 3 then -(∑ t, A t t) / 3
            else if g i = 1 ∧ g j = 1 then b l p q / 10
            else if g i = 1 ∧ g j = 2 then A q p
            else if g i = 1 ∧ g j = 3 then -3 * v p / 2
            else if g i = 2 ∧ g j = 2 then b v p q else 0
          ∀ i j, s i j → F i j = if g i ≤ g j then B i j else B j i
      let drop := fun (p : G) (f : List G → K) (w : List G) =>
        let h := fun i : I => if i = p.2 then p.1 else i
        ∑ j : Fin w.length,
          if p.1 ≠ p.2 ∧ (w.get j = p ∨ w.get j = p.swap) then
            (-1 : K) ^ j.val * f ((w.eraseIdx j.val).map (Prod.map h h)) else 0
      let eval := fun (w H : List G) => H.foldr drop (fun a => if a = [] then 1 else 0) w
      let edge := fun j : ℕ =>
        Submodule.span K {f : List G → K | ∃ w : List G, w.length = j ∧ f = eval w}
      let base := fun (j : ℕ) (s : Equiv.Perm I → Prop) (X : Y) =>
        (∀ c, X c ∈ edge j) ∧
        ∀ σ : Equiv.Perm I, s σ → ∀ (c : I → W) (H : List G),
          X (c ∘ σ.symm) (H.map (Prod.map σ σ)) = X c H
      let test := fun (X : Y) (P : G → M → Prop) =>
        ∀ p : G, p.1 ≠ p.2 → ∀ (c : I → W) (H : List G), P p (fun i j =>
          X (Function.update (Function.update c p.1 i) p.2 j) (p :: H))
      let full := fun (_ : G) => raw (fun _ _ => True)
      let top := fun (n : ℕ) (X : Y) =>
        base (r-1) (fun _ => True) X ∧ test X full ∧
        ∀ c : I → W, (∑ i, g (c i)) ≠ n → X c = 0
      let cut := fun (d : I → ℕ) (X : Y) (c : I → W) =>
        if g ∘ c = d then X c else 0
      let mixed := fun (d : I → ℕ) (X : Y) =>
        cut d X = X ∧ base (r-1) (fun σ => d ∘ σ = d) X ∧
        test X (fun p => raw (fun i j => g i = d p.1 ∧ g j = d p.2))
      let R := fun (x : V) (a z : W) =>
        if g a = 1 ∧ g z = 0 then x (idx a)
        else if g a = 2 ∧ g z = 1 then 2 * b x (idx a) (idx z)
        else if g a = 3 ∧ g z = 2 then 3 * x (idx z)
        else 0
      let raise := fun (x : V) (f : Y) (c : I → W) (H : List G) =>
        ∑ i : I, ∑ z : W, R x (c i) z * f (Function.update c i z) H
      (∀ d : I → ℕ, (∀ i, d i = 1 ∨ d i = 2) →
        h r (∑ i, d i) = Module.finrank K (Submodule.span K {f : Y | mixed d f})) ∧
      ∀ (t : ℕ) (s : ℕ → ℕ) (F : (n : ℕ) → Fin (s n) → Fin t → Y),
        let image := fun n => Submodule.span K (Set.range (F n))
        let rank := fun n => Module.finrank K (image n)
        let ones := fun _ : I => (1 : ℕ)
        (∀ n, ∀ X ∈ image n, ∀ k, top n (X k)) →
        (∀ n, ∀ X ∈ image n, ∀ x : V, (fun k => raise x (X k)) ∈ image (n+1)) →
        (∀ Z : Fin t → Y, (∀ k, mixed ones (Z k)) →
          ∃ X ∈ image r, ∀ k, cut ones (X k) = Z k) →
        rank r = h r r * t ∧ rank (2*r) = h r r * t ∧
        h r (2*r) = h r r ∧
        ∀ n : ℕ,
          ((n < r ∨ 2*r < n) → rank n = 0) ∧
          (r ≤ n → n ≤ 2*r →
            h r r * t ≤ rank n ∧ rank n ≤ h r n * t ∧ rank n ≤ s n)) := by
  intro K _ _ _
  have hX := EPR.gen_universal K
  have hb := EPR.PBW.basis_count (EPR.gen K) hX
  have he := EPR.PBW.euler (EPR.PBW.sizes K (EPR.gen K)) (EPR.series K (EPR.gen K))
    (fun n => (hb n).2) (fun n => (hb n).1)
  exact EPR.growth (EPR.gen K) hX he
