import Mathlib
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Conclusions

theorem Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels : (by
  classical
  exact
    ∀ (k G : Type) [NontriviallyNormedField k] [LocallyCompactSpace k]
      [Group G] (n q : ℕ) (hn : 2 ≤ n) (ord : k → ℤ) (π d : k) (ψ : k → ℂ),
      2 ≤ q → d ≠ 0 → π ≠ 0 → ord π = 1 →
      (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
      (∀ x : k, (x ≠ 0 → ‖x‖ = (q : ℝ)^(-ord x))) →
      (∃ r : Fin q → k, (∀ i, ‖r i‖ ≤ 1) ∧
        ∀ x : k, (‖x‖ ≤ 1 → ∃! i, ‖x-r i‖ < 1)) →
      (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ x, (‖x‖ < ε → ψ x = 1)) →
      let J := Fin (2*n)
      let T := Fin (n-1)
      let I := J ⊕ (J ⊕ Unit)
      let e := fun i : J => (Sum.inl i : I)
      let f := fun i : J => (Sum.inr (Sum.inl i) : I)
      let o : I := Sum.inr (Sum.inr ())
      let last : J := ⟨2*n-1, by omega⟩
      let pen : J := ⟨2*n-2, by omega⟩
      let right := fun i : T => (⟨n+i.val, by omega⟩ : J)
      let W := I → k
      let Q := fun x : W => (∑ i, x (e i) * x (f i)) + d*x o^2
      let pol := fun x y => Q (x+y)-Q x-Q y
      let gr := fun (p : J → ℕ) (i : I) =>
        Sum.elim p (Sum.elim (fun j => 2*n-p j) (fun _ => n)) i
      let ng := gr (fun i => min i.val n)
      let pg := gr (fun i => if i = last then n else i.val/2)
      let ad := fun (x : W) =>
        (!![x o,x (e last)/d;x (f last),-x o] : Matrix (Fin 2) (Fin 2) k)
      let pick := fun x : W => ∀ i, (i ≠ e last → i ≠ f last → i ≠ o → x i = 0)
      ∀ (g : G →* Matrix I I k) (L : W →ₗ[k] k) (H : Subgroup G),
        Function.Injective g →
        (∀ X : Matrix I I k, (X ∈ Set.range g ↔
          X.det = 1 ∧ ∀ x, Q (X.mulVec x) = Q x)) →
        (∀ i : J, (i ≠ last → L (Pi.single (e i) 1) = 0 ∧
          L (Pi.single (f i) 1) = 0)) →
        (∃ x, pick x ∧ L x ≠ 0) →
        let Z := {x : W | (∀ i, ng i ≠ n → x i = 0) ∧ L x = 0}
        (∀ x ∈ Z, ((∀ y ∈ Z, pol x y = 0) → x = 0)) →
        (∀ a, (a ∈ H ↔ (∀ x ∈ Z, (g a).mulVec x ∈ Z) ∧
          (∀ x, ((∀ y ∈ Z, pol x y = 0) → (g a).mulVec x = x)) ∧
          ((2 : k) = 0 → Even (g a - 1).rank))) →
        let P := fun a => ∀ i j, (pg j < pg i → g a i j = 0)
        let N := fun a => ∀ i j, (ng j ≤ ng i →
          g a i j = if i = j then 1 else 0)
        let B := fun a : ↥H => ∀ i : T, ∀ j : I,
          g a j (e (right i)) ≠ 0 → ∃ r : T, r ≤ i ∧ j = e (right r)
        let spin := fun (a : G) (s c : ℂ) => ∃ D : Matrix (Fin 2) (Fin 2) k,
          D.det ≠ 0 ∧ c = s ^ ord D.det ∧
          ∀ x, (pick x → D * ad x = ad ((g a).mulVec x) * D)
        let ζ := fun (a : G) => ψ ((∑ i : T, g a (e ⟨i.val, by omega⟩)
          (e ⟨i.val+1, by omega⟩)) + L (fun j => g a j (f ⟨n-1, by omega⟩)))
        let det := fun (a : G) (i : T) =>
          let l := e ⟨2*i.val, by omega⟩
          let h := e ⟨2*i.val+1, by omega⟩
          g a l l * g a h h - g a l h * g a h l
        ∀ (α : T → ℂ) (z s : ℂ),
          (∀ i, α i ≠ 0) → z ≠ 0 → (s = 1 ∨ s = -1) →
          let rad : ℂ := ↑(Real.sqrt q)
          let A := fun (z₀ : ℂ) (a : G) =>
            (z₀ / rad^3) ^ ord (g a (e pen) (e pen)) *
              ∏ i : T, (α i / (q : ℂ)^(2*n-2*i.val-1)) ^ ord (det a i)
          let D := fun a : ↥H => ∏ i : T,
            (α i / (q : ℂ)^(n-1-i.val)) ^ ord (g a (e (right i)) (e (right i)))
          let near := fun (a : G) (ε : ℝ) => ∀ i j, ‖(g a - 1) i j‖ < ε
          let source := fun (z₀ s₀ : ℂ) (v : G → ℂ) =>
            (∀ a, (P a → ∀ c, spin a s₀ c → ∀ x, v (a*x) = c * A z₀ a * v x)) ∧
            ∃ ε : ℝ, 0 < ε ∧ ∀ a, (near a ε → ∀ x, v (x*a) = v x)
          let src := source z s
          let dst := fun v : ↥H → ℂ =>
            (∀ a, (B a → ∀ c, spin a s c → ∀ x, v (a*x) = c * D a * v x)) ∧
            ∃ ε : ℝ, 0 < ε ∧ ∀ a : ↥H, (near a ε → ∀ x, v (x*a) = v x)
          let rt := fun (a : G) (v : G → ℂ) => fun x => v (x*a)
          let R := Submodule.span ℂ {x : G → ℂ |
            ∃ a : G, N a ∧ ∃ v, src v ∧ x = rt a v - ζ a • v}
          (∀ a, (P a → ∃! c, spin a s c)) ∧
          (∀ a : ↥H, (B a → ∃! c, spin a s c)) ∧
          ∃ F : (G → ℂ) →ₗ[ℂ] (↥H → ℂ),
            (∀ v, (src v → dst (F v) ∧ (F v = 0 ↔ v ∈ R) ∧
              ∀ a : ↥H, ∀ x, F (rt a v) x = F v (x*a))) ∧
            (∀ w, (dst w → ∃ v, src v ∧ F v = w)) ∧
            ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
              (ρ : G →* Module.End ℂ V),
              let surj := fun (z₀ s₀ : ℂ) (W₀ : Submodule ℂ (G → ℂ))
                (p : (G → ℂ) →ₗ[ℂ] V) =>
                (∀ v ∈ W₀, source z₀ s₀ v) ∧
                (∀ v ∈ W₀, ∀ a : G, rt a v ∈ W₀ ∧ p (rt a v) = ρ a (p v)) ∧
                ∀ w : V, ∃ v ∈ W₀, p v = w
              let R₀ := Submodule.span ℂ {x : V |
                ∃ a : G, N a ∧ ∃ w, x = ρ a w - ζ a • w}
              ∀ (W₀ : Submodule ℂ (G → ℂ)) (p : (G → ℂ) →ₗ[ℂ] V),
                surj z s W₀ p →
                (∀ h : ↥H, ∀ v ∈ R₀, ρ h v ∈ R₀) ∧
                ((∃ x, pick x ∧ L x = 0 ∧ x ≠ 0 ∧ Q x = 0) →
                  (∀ (z' : ℂ) W' p', (z' ≠ 0 → surj z' (-s) W' p' → R₀ = ⊤))) ∧
                ∃ E : (↥H → ℂ) →ₗ[ℂ] V,
                  (∀ v ∈ W₀, E (F v) - p v ∈ R₀) ∧
                  (∀ v : V, ∃ x ∈ W₀.map F, v - E x ∈ R₀) ∧
                  ∀ (C : Type) [Group C] (l : C →* G) (ν : C →* kˣ)
                    (b : ℂˣ) (J₀ : Subgroup C),
                    (∀ a, (N a ↔ ∃ j ∈ J₀, l j = a)) →
                    (∀ j ∈ J₀, ν j = 1) →
                    let β := fun j => (b : ℂ) ^ ord (ν j : k)
                    let act := fun j v => β j • ρ (l j) v
                    Submodule.span ℂ {v : V | ∃ j ∈ J₀, ∃ w : V,
                      v = act j w - ζ (l j) • w} = R₀ ∧
                    ∀ (j : C) (h : ↥H), (l j = h →
                      (∀ x ∈ W₀.map F,
                        let y := fun a : ↥H => β j * x (a*h)
                        y ∈ W₀.map F ∧ E y - act j (E x) ∈ R₀) ∧
                      ((∀ i, ‖α i‖ = 1) → ‖(b : ℂ)‖ = 1 →
                        ‖β j * ∏ i : T, (α i)^ord (g h (e (right i)) (e (right i)))‖ = 1))) := by
  intro k G _ _ _ n q hn ord π d ψ hq hd hp ho na norm reps add zero nontriv eps
  dsimp only
  intro g L H gi hg htail hL hZ hs α z s αne zne sign
  let D : TJ.Raw k G n := ⟨hn, q, ord, π, d, ψ, hq, hd, hp, ho, na, norm, reps, add,
    zero, nontriv, eps, g, L, H, gi, hg, htail, hL, hZ, hs, α, z, s, αne, zne, sign⟩
  obtain ⟨F,hf,ho⟩ := D.setup.full_transform
  refine ⟨D.spin_unique,D.upper_unique,F,?_,?_,?_⟩
  · intro v hv
    obtain ⟨ht,hker,he⟩ := hf v ((D.src_iff _).mpr hv)
    rw [D.rel_eq] at hker
    exact ⟨(D.dst_iff _).mp ht,hker,he⟩
  · intro w hw
    obtain ⟨v,hv,he⟩ := ho w ((D.dst_iff w).mpr hw)
    exact ⟨v,(D.src_iff _).mp hv,he⟩
  intro V _ _ ρ
  exact D.conclusion ρ F hf
