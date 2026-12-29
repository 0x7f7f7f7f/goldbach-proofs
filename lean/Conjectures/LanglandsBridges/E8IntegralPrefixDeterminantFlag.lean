import Mathlib
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Finish

private theorem precompose_eq {U V : Type} {f g : V → Prop} {i j : U → V}
    (hf : f = g) (hi : i = j) :
    (fun u => f (i u)) = (fun u => g (j u)) := by rw [hf,hi]

private theorem move_pred {U : Type} {P Q : U → Prop} (e : P = Q) {x y : U} (h : x = y) (hx : P x) : Q y := by
  subst y Q
  exact hx


private theorem switchPair {A : Type} {P Q : A → A → Prop}
    {i j i' j' : A → A} (e : P = Q) (ei : i = i') (ej : j = j')
    (g p : A) (h : P (i g) (j p)) : Q (i' g) (j' p) := by
  subst Q i' j'
  exact h

private theorem flagFormula {k : Type} [Field k] {U J : Type}
    [DecidableEq U] [Fintype U] [DecidableEq J] [Fintype J] :
    let F := LaurentSeries k
    let M := Matrix J J F
    ∀ (mono : ℤ → HahnSeries ℤ k) (reg : F → Prop),
    mono = (fun n : ℤ => (HahnSeries.single n (1 : k) : F)) →
    reg = (fun x : F => ∀ l : ℤ, l < 0 → x.coeff l = 0) →
    ∀ (g b p : M) (w w' : U → J) (s : k) (n : ℤ),
    Flag8.Leading ((g⁻¹ * b).submatrix id w) p⁻¹ w' s (14*n) →
      let V := (g⁻¹ * b).submatrix id w
      let lead := fun I : U → J => ((p⁻¹).submatrix I w').det.coeff 0
      (∃ I, lead I ≠ 0) ∧
      ∀ (C : Matrix U U F), C.det ≠ 0 →
        ∀ I : U → J,
          let y := mono (-14 * n) * ((V * C).submatrix I id).det / C.det
          reg y ∧ y.coeff 0 = s * lead I := by
  intro F M mono reg em er g b p w w' s n h
  subst mono reg
  have hlead := h.results
  rw [← neg_mul] at hlead
  exact hlead

set_option maxHeartbeats 3000000 in
private theorem flagStatement : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (c : k), c ≠ 0 →
      let F := LaurentSeries k
      let D := Fin 8 → ℤ
      let J := Fin 8 ⊕ Fin 240
      let M := Matrix J J F
      let B := fun x y : D => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
      let pair := fun x y : D => B x y + B y x
      let ht := fun x : D => ∑ i, x i
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let ν : D := ![10,5,7,4,8,6,4,2]
      let μ : D := ![12,6,8,4,10,8,6,3]
      let θ₆ : D := ![3,2,2,1,2,1,0,0]
      let delta := fun d : D => ν -
        (if d 6 % 3 = 0 then 0 else if d 6 % 3 = 1 then ![2,1,2,2,1,0,0,0]
          else ![4,2,3,2,3,2,0,0])
      ∀ a : Fin 240 → D, Function.Injective a →
        (∀ x, x ∈ Set.range a ↔ B x x = 1) →
        let root : J → D := Sum.elim (fun _ => 0) a
        let mono := fun n : ℤ => (HahnSeries.single n (1 : k) : F)
        let T := fun d : D => Matrix.diagonal (fun j : J => mono (3 * pair (root j) d))
        let reg := fun x : F => ∀ l : ℤ, l < 0 → x.coeff l = 0
        let base := fun x : F => ∀ l : ℤ, l % 3 ≠ 0 → x.coeff l = 0
        let step := fun z : D × F =>
          let u := z.1
          let t := z.2
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : F) else 0) +
            match j with
            | Sum.inl q => if root l = u then -(pair u (e q) : F) * t else 0
            | Sum.inr _ =>
                if v = -u then
                  (match l with
                  | Sum.inl q => -(u q : F) * t
                  | Sum.inr _ => if root l = u then t ^ 2 else 0)
                else if root l = u + v then (if B u v % 2 = 0 then t else -t)
                else 0
        let words := fun (P : D → F → Prop) (A : M) =>
          ∃ w : List (D × F), (∀ z ∈ w, B z.1 z.1 = 1 ∧ P z.1 z.2) ∧
            A = (w.map step).prod
        let arc := words (fun _ t => base t ∧ reg t)
        let neg := words (fun u t => ht u < 0 ∧ (u 6 ≠ 0 ∨ u 7 ≠ 0) ∧ base t)
        let ξ := fun j : J => if ht (root j) = -1 then (1 : F) else 0
        let A := fun j : J => ξ j + (if root j = θ₆ then HahnSeries.single (3 : ℤ) c else 0)
        let integral := fun g : M => ∀ j, reg ((g⁻¹).mulVec A j)
        let plane := fun (τ : D) (w : Fin 14 → J) =>
          Function.Injective w ∧ ∀ j, (j ∈ Set.range w ↔ pair (root j) τ = -2)
        ∀ (d : D) (n k₀ : M), neg n → arc k₀ →
          let g := n * T d * k₀
          integral g →
          (∀ (τ lam d' : D) (a₁ a₂ n' k' : M), τ ∈ ({ν, μ} : Set D) →
            (∀ j, 0 ≤ pair (e j) lam ∧ lam j ≤ τ j) →
            arc a₁ → arc a₂ → neg n' → arc k' →
            let h := a₁ * T lam * a₂
            g * h = n' * T d' * k' → integral (g * h) →
            d' 6 - d 6 ≤ τ 6 ∧
            (d' 6 - d 6 = τ 6 →
              lam = τ ∧ ∃ u, arc u ∧ k₀ * h = T (if τ = ν then delta d else μ) * u)) ∧
          ∀ (b : M) (w : Fin 14 → J),
            words (fun r x => 0 < ht r ∧ r 6 = 0 ∧ r 7 = 0 ∧
              ∃ m : ℕ, ht r = 4 * (m : ℤ) ∧ ∃ z : k, x = HahnSeries.single (m : ℤ) z) b →
            b.mulVec ξ = A → plane ν w →
            ∃ (w' : Fin 14 → J) (s : k), plane (delta d) w' ∧ s ≠ 0 ∧
              let V := (g⁻¹ * b).submatrix id w
              let lead := fun I : Fin 14 → J => ((k₀⁻¹).submatrix I w').det.coeff 0
              (∃ I, lead I ≠ 0) ∧
              ∀ (C : Matrix (Fin 14) (Fin 14) F), C.det ≠ 0 →
                ∀ I : Fin 14 → J,
                  let y := mono (-14 * d 6) * ((V * C).submatrix I id).det / C.det
                  reg y ∧ y.coeff 0 = s * lead I) := by
  classical
  intro k _ _ _ c hc
  whnf
  have : CharP (Flag8.F k) 3 :=
    charP_of_injective_ringHom (algebraMap k (Flag8.F k)).injective 3
  have eB : (fun x y : Fin 8 → ℤ => (∑ i, x i * y i) -
      (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)) = EIC.D := by
    funext x y
    unfold EIC.D
    ring
  rw [eB]
  intro a ha hr
  let l : Flag8.Lab := ⟨a,ha,hr⟩
  intro root mono T reg base step words
  have hw : words = l.Wd (K:=Flag8.F k) := by
    funext P m
    exact propext (l.words_iff P m)
  rw [hw]
  intro arc neg
  have hneg : neg = l.Neg (k:=k) := by
    funext N
    unfold neg
    apply propext
    exact ⟨fun h => h.mono (fun _ _ _ ht => ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩),
      fun h => h.mono (fun _ _ _ ht => ⟨ht.1.1,ht.1.2,ht.2⟩)⟩
  rw [hneg]
  intro ξ A integral
  have eint : integral = fun v : Matrix Flag8.J Flag8.J (Flag8.F k) =>
      Flag8.Lab.regular ((v⁻¹).mulVec (l.target c)) := by
    let f := fun m : (Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (LaurentSeries k)) => ∀ j, reg (m.mulVec A j)
    have ef : f = fun m : Matrix Flag8.J Flag8.J (Flag8.F k) =>
        Flag8.Lab.regular (m.mulVec (l.target c)) := by
      have eA : A = l.target c := by rfl
      unfold f
      rw [eA]
      delta Flag8.Mat Flag8.J Flag8.F
      rfl
    have einv : @Inv.inv (Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (LaurentSeries k)) _ = @Inv.inv (Matrix Flag8.J Flag8.J (Flag8.F k)) _ := by
      delta Flag8.Mat Flag8.J Flag8.F
      rfl
    exact precompose_eq ef einv
  have eT : T = l.T (k:=k) := by rfl
  rw [eT]
  intro plane d n p hn hp g hg
  change l.Arc p at hp
  let matProd := fun u v : Flag8.Mat (Flag8.F k) => u * l.T d * v
  have eg : g = matProd n p := by
    unfold g matProd
    delta Flag8.Mat Flag8.J Flag8.F
    rfl
  unfold matProd at eg
  have hiG := move_pred eint eg hg
  have hd := Flag8.Lab.integral_small (d:=d) hc hn hp hiG
  constructor
  · intro τ lam d' b₁ b₂ n' p' ht' hl ha' hb' hn' hp' h he hi
    have ht'' : Flag8.Edge τ := ht'
    let frame := fun u v : Flag8.Mat (Flag8.F k) => u * l.T d' * v
    have eg' : (n' * l.T d' * p' : Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (HahnSeries ℤ k)) = frame n' p' := by
      unfold frame
      delta Flag8.Mat Flag8.J Flag8.F LaurentSeries
      rfl
    unfold frame at eg'
    have hi' := move_pred eint (he.trans eg') hi
    have hd' := Flag8.Lab.integral_small (d:=d') hc hn' hp' hi'
    rw [eg] at he
    have hpre := Flag8.Lab.prefix_bound (τ:=τ) (lam:=lam) (d':=d') (a:=b₁) (b:=b₂)
      (n':=n') (p':=p') hn hp hd ht'' hl ha' hb' hn' hp'
    revert hpre
    intro hpre
    unfold h at he ⊢
    delta Flag8.Mat Flag8.J Flag8.F at he hpre
    exact hpre he hd'
  intro b w hb hi hpw
  obtain ⟨w',s,hw',hs,hy⟩ :=
    Flag8.Lab.flags (B:=b) (w:=w) hc hn hp hd hb hi hpw
  refine ⟨w',s,hw',hs,?_⟩
  refine flagFormula (k:=k) (U:=Fin 14) (J:=Fin 8 ⊕ Fin 240) mono reg rfl rfl g b p w w' s (d 6) ?_
  rw [← eg] at hy
  let P := fun (B : Flag8.Mat (Flag8.F k)) (u v : Flag8.Dim → Flag8.J)
      (x y : Flag8.Mat (Flag8.F k)) =>
    Flag8.Leading ((x*B).submatrix id u) y v s (14*d 6)
  let Q := fun (x : Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (LaurentSeries k))
      (y : Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (Flag8.F k)) =>
    Flag8.Leading ((x*b).submatrix id w) y w' s (14*d 6)
  have e : P b w w' = Q := by
    unfold P Q
    delta Flag8.Mat Flag8.Dim Flag8.J Flag8.F
    rfl
  have ei : @Inv.inv (Matrix Flag8.J Flag8.J (Flag8.F k)) _ =
      @Inv.inv (Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (LaurentSeries k)) _ := by
    delta Flag8.J Flag8.F
    rfl
  have ej : @Inv.inv (Matrix Flag8.J Flag8.J (Flag8.F k)) _ =
      @Inv.inv (Matrix (Fin 8 ⊕ Fin 240) (Fin 8 ⊕ Fin 240) (Flag8.F k)) _ := by
    delta Flag8.J
    rfl
  exact switchPair e ei ej g p hy

/- The two case splits are the sum eliminators of the displayed theorem,
   written out with their motives to also give its portable statement. -/
set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag (k : Type) : (by
  classical
  exact
    ∀ [Field k] [IsAlgClosed k] [CharP k 3] (c : k), c ≠ 0 →
      let F := LaurentSeries k
      let D := Fin 8 → ℤ
      let J := Fin 8 ⊕ Fin 240
      let M := Matrix J J F
      let B := fun x y : D => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
      let pair := fun x y : D => B x y + B y x
      let ht := fun x : D => ∑ i, x i
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let ν : D := ![10,5,7,4,8,6,4,2]
      let μ : D := ![12,6,8,4,10,8,6,3]
      let θ₆ : D := ![3,2,2,1,2,1,0,0]
      let delta := fun d : D => ν -
        (if d 6 % 3 = 0 then 0 else if d 6 % 3 = 1 then ![2,1,2,2,1,0,0,0]
          else ![4,2,3,2,3,2,0,0])
      ∀ a : Fin 240 → D, Function.Injective a →
        (∀ x, x ∈ Set.range a ↔ B x x = 1) →
        let root : J → D := Sum.elim (fun _ => 0) a
        let mono := fun n : ℤ => (HahnSeries.single n (1 : k) : F)
        let T := fun d : D => Matrix.diagonal (fun j : J => mono (3 * pair (root j) d))
        let reg := fun x : F => ∀ l : ℤ, l < 0 → x.coeff l = 0
        let base := fun x : F => ∀ l : ℤ, l % 3 ≠ 0 → x.coeff l = 0
        let step := fun z : D × F =>
          let u := z.1
          let t := z.2
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : F) else 0) +
            (let I := Fin 8 ⊕ Fin 240
             fun (motive : I → Type) (i : I)
                 (f : ∀ q : Fin 8, motive (Sum.inl q))
                 (g : ∀ q : Fin 240, motive (Sum.inr q)) =>
               @Sum.casesOn (Fin 8) (Fin 240) (fun x : I => motive x) i
                 (fun q : Fin 8 => f q) (fun q : Fin 240 => g q))
              (fun _ : J => F) j
              (fun q : Fin 8 => if root l = u then -(pair u (e q) : F) * t else 0)
              (fun _ : Fin 240 =>
                if v = -u then
                  (let I := Fin 8 ⊕ Fin 240
                   fun (motive : I → Type) (i : I)
                       (f : ∀ q : Fin 8, motive (Sum.inl q))
                       (g : ∀ q : Fin 240, motive (Sum.inr q)) =>
                     @Sum.casesOn (Fin 8) (Fin 240) (fun x : I => motive x) i
                       (fun q : Fin 8 => f q) (fun q : Fin 240 => g q))
                    (fun _ : J => F) l
                    (fun q : Fin 8 => -(u q : F) * t)
                    (fun _ : Fin 240 => if root l = u then @HPow.hPow F ℕ F (instHPow (α := F) (β := ℕ)) t 2 else 0)
                else if root l = u + v then (if B u v % 2 = 0 then t else -t)
                else 0)
        let words := fun (P : D → F → Prop) (A : M) =>
          ∃ w : List (D × F), (∀ z ∈ w, B z.1 z.1 = 1 ∧ P z.1 z.2) ∧
            A = (w.map step).prod
        let arc := words (fun _ t => base t ∧ reg t)
        let neg := words (fun u t => ht u < 0 ∧ (u 6 ≠ 0 ∨ u 7 ≠ 0) ∧ base t)
        let ξ := fun j : J => if ht (root j) = -1 then (1 : F) else 0
        let A := fun j : J => ξ j + (if root j = θ₆ then HahnSeries.single (3 : ℤ) c else 0)
        let integral := fun g : M => ∀ j, reg ((g⁻¹).mulVec A j)
        let plane := fun (τ : D) (w : Fin 14 → J) =>
          Function.Injective w ∧ ∀ j, (j ∈ Set.range w ↔ pair (root j) τ = -2)
        ∀ (d : D) (n k₀ : M), neg n → arc k₀ →
          let g := n * T d * k₀
          integral g →
          (∀ (τ lam d' : D) (a₁ a₂ n' k' : M), τ ∈ ({ν, μ} : Set D) →
            (∀ j, 0 ≤ pair (e j) lam ∧ lam j ≤ τ j) →
            arc a₁ → arc a₂ → neg n' → arc k' →
            let h := a₁ * T lam * a₂
            g * h = n' * T d' * k' → integral (g * h) →
            d' 6 - d 6 ≤ τ 6 ∧
            (d' 6 - d 6 = τ 6 →
              lam = τ ∧ ∃ u, arc u ∧ k₀ * h = T (if τ = ν then delta d else μ) * u)) ∧
          ∀ (b : M) (w : Fin 14 → J),
            words (fun r x => 0 < ht r ∧ r 6 = 0 ∧ r 7 = 0 ∧
              ∃ m : ℕ, ht r = 4 * (m : ℤ) ∧ ∃ z : k, x = HahnSeries.single (m : ℤ) z) b →
            b.mulVec ξ = A → plane ν w →
            ∃ (w' : Fin 14 → J) (s : k), plane (delta d) w' ∧ s ≠ 0 ∧
              let V := (g⁻¹ * b).submatrix id w
              let lead := fun I : Fin 14 → J => ((k₀⁻¹).submatrix I w').det.coeff 0
              (∃ I, lead I ≠ 0) ∧
              ∀ (C : Matrix (Fin 14) (Fin 14) F), C.det ≠ 0 →
                ∀ I : Fin 14 → J,
                  let y := mono (-14 * d 6) * ((V * C).submatrix I id).det / C.det
                  reg y ∧ y.coeff 0 = s * lead I) := by
  have h := @flagStatement k
  revert h
  intro h
  delta flagStatement.match_1 at h
  exact @h
