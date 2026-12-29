import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Matrix
import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Metric
import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Paths

theorem Conjectures.LanglandsBridges.E8IntegralHistoryDistance : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let K := HahnSeries ℤ k
      let t : K := HahnSeries.single 1 1
      let reg := fun x : K => ∀ i : ℤ, (i < 0 → x.coeff i = 0)
      let I := Fin 240
      let J := Fin 8 ⊕ I
      let V := Fin 8 → ℤ
      let B := fun x y : V => (∑ i, x i * y i) -
        (x 0 * (y 1 + y 2 + y 4) + x 2 * y 3 + x 4 * y 5 + x 5 * y 6 + x 6 * y 7)
      let ht := fun x : V => ∑ i, x i
      let e := fun i : Fin 8 => fun j : Fin 8 => if i = j then (1 : ℤ) else 0
      (∀ a : I → V, (Function.Injective a →
        (∀ x : V, (x ∈ Set.range a ↔ B x x = 1)) →
        let mat := fun p : I × K =>
          let u := a p.1
          let s := p.2
          (1 : Matrix J J K) + Matrix.of (fun i j : J =>
            match i, j with
            | Sum.inl _, Sum.inl _ => (0 : K)
            | Sum.inl q, Sum.inr v => if a v = -u then s * (u q : K) else 0
            | Sum.inr w, Sum.inl q =>
                if a w = u then s * ((B u (e q) + B (e q) u : ℤ) : K) else 0
            | Sum.inr w, Sum.inr v =>
                if a v = -u ∧ a w = u then s ^ 2 else
                if a w = u + a v then s else 0)
        let M := Matrix J J K
        let acts := fun g : M => ∃ w : List (I × K), (w.map mat).prod = g
        let origin := fun g : M => ∃ w : List (I × K),
          (∀ p ∈ w, reg p.2) ∧ (w.map mat).prod = g
        let scalar := fun x y : V => B x y + B y x
        let bound := fun (n : ℕ) (g : M) =>
          ∃ (u v : M) (d : V), origin u ∧ origin v ∧
            (∀ i, 0 ≤ scalar d (e i)) ∧
            (∀ i, d i ≤ (n : ℤ) * (![6,3,4,2,5,4,3,2] : V) i) ∧
            g = u * Matrix.diagonal (fun j : J =>
              match j with
              | Sum.inl _ => (1 : K)
              | Sum.inr i => t ^ scalar d (a i)) * v
        let odd := fun x : K => ∀ i : ℤ, (x.coeff i ≠ 0 → 0 < i ∧ Odd i)
        ∀ r s z : K, (odd r → odd s → odd z → z.coeff 1 ≠ 0 →
          let A := fun j : J =>
            match j with
            | Sum.inl _ => (0 : K)
            | Sum.inr i => if ht (a i) = -1 then 1 else
                if a i = ![2,1,1,0,1,0,0,0] then r else
                if a i = ![2,1,1,0,2,2,1,0] then s else
                if a i = ![4,2,3,2,3,2,1,0] then z else 0
          let integral := fun g : M =>
            acts g ∧ ∃ f : J → K, (∀ i, reg (f i)) ∧ g.mulVec f = A
          ∀ (g : M) (n : ℕ), (integral g →
            (bound n g ↔ (∃ X : ℕ → M, origin (X 0) ∧ X n = g ∧
              (∀ i, (i ≤ n → integral (X i))) ∧
              ∀ i, (i < n → ∃ h, bound 1 h ∧ X (i+1) = X i * h))))))) ∧
      (let tail := fun (x : K) (n : ℕ) => ∀ i : ℤ, (-(n : ℤ) ≤ i → x.coeff i = 0)
       let p := fun x : K => sInf {n : ℕ | reg (t ^ n * x)}
       let W := Fin 4 → K
       let u := fun w : W => t * (w 0) ^ 2 + (w 1) ^ 2
       let good := fun (m : ℕ) (w : W) =>
         let d := (m+1)/2
         tail (w 0) ((d+1)/2) ∧ tail (w 1) (d/2) ∧ tail (w 2) (m/2) ∧ tail (w 3) m
       let step := fun (i j : ℕ) (x : W) =>
         let m := max i j
         let d := (i-j) + (j-i)
         d ≤ 2 ∧ i+j ≠ 1 ∧
           p (u x) ≤ (if m = 0 then 0 else if d = 2 then (m+1)/2 else m/2+1) ∧
           p (x 2) ≤ (if d = 2 then m/2 else (m+1)/2) ∧
           p (x 3) ≤ m + (if d = 0 then 1 else 0)
       ∀ (n m : ℕ) (w : W), (good m w →
         let h := n + m/2
         ((∃ (f : ℕ → ℕ) (X : ℕ → W), f 0 = 0 ∧ X 0 = 0 ∧ f n = m ∧ X n = w ∧
           (∀ i, (i ≤ n → good (f i) (X i))) ∧
           ∀ i, (i < n → step (f i) (f (i+1)) (X (i+1)-X i))) ↔
          m ≤ h ∧ (m = 1 → 2 ≤ n) ∧ (n = 1 → m = 0 → p (u w) = 0) ∧
          p (w 3) ≤ h ∧ p (u w) ≤ (if Even m then (h+1)/2 else h/2+1) ∧
          p (w 2) ≤ (if Even m then h/2 else (h+1)/2))))) := by
  intro k _ _ _ K t reg I J V B ht e
  constructor
  · intro a hi hr mat
    let l : Hist.Raw.Lab := ⟨a,hi,fun v => by
      rw [hr]
      change Hist.Raw.rawB v v = 1 ↔ MX8.root v
      rw [Hist.Raw.rawB_eq]
      constructor
      · intro h
        unfold MX8.root
        rw [←AffO.B_swap,h]
        decide
      · exact AffO.B_diag⟩
    have hmat : mat = l.mat := by
      funext p
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;> rfl
    rw [hmat]
    intro M acts origin scalar bound
    have hb : bound = (l.bound (k:=k)) := by
      have hd : ∀ d, Matrix.diagonal (fun j : J =>
          match j with
          | Sum.inl _ => (1 : K)
          | Sum.inr i => t ^ scalar d (a i)) = l.diag k d := by
        intro d
        apply congrArg Matrix.diagonal
        funext j
        cases j <;> rfl
      funext n g
      simp only [bound,hd]
      rfl
    rw [hb]
    intro odd r s z h₁ h₂ h₃ _ A
    have hA : A = l.start r s z := by
      funext j
      cases j <;> rfl
    rw [hA]
    intro integral g n hg
    exact l.solve Hist.history r s z h₁ h₂ h₃ g n hg
  · exact Hist.metric k
