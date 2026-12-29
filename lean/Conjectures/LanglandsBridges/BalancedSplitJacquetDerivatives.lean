import Mathlib
import Conjectures.LanglandsBridges.CosetCoinvariantModulus
import Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives.Part006

theorem Conjectures.LanglandsBridges.BalancedSplitJacquetDerivatives : (by
  classical
  exact
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
      (μ : MeasureTheory.Measure K) [μ.IsAddHaarMeasure] (U : Set K),
      IsOpen U → IsCompact U → U.Nonempty →
      let abs := fun a : K => (μ ((fun x => a*x) '' U)).toReal / (μ U).toReal
      ∀ (ψ : K → ℂ) (m N : ℕ) (c : ℕ → K), Continuous ψ → ψ 0 = 1 →
        (∀ x y : K, ψ (x+y) = ψ x * ψ y) → (∃ x, ψ x ≠ 1) →
        1 ≤ m → 2 ≤ N → (∀ i, (i+1 < N → c i ≠ 0)) →
        let n := m + N
        let Mat := fun l => Matrix (Fin l) (Fin l) K
        let G := Mat n
        let D := Mat m
        let lift := fun g : D => Matrix.of fun i j : Fin n =>
          if hi : i.val < m then
            if hj : j.val < m then g ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
          else if i = j then 1 else 0
        let shear := fun (i j : Fin n) (a : K) =>
          (1 : G) + Matrix.of (fun u v => if u = i ∧ v = j then a else 0)
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G → Module.End ℂ V),
          ρ 1 = 1 →
          (∀ g h : G, (g.det ≠ 0 → h.det ≠ 0 → ρ (g*h) = ρ g * ρ h)) →
          (∀ v : V, ∀ᶠ g in nhds (1 : G), ρ g v = v) →
          let rel := fun (P : ℕ → ℕ → Prop) (w : ℕ → ℕ → K) =>
            Submodule.span ℂ {v : V | ∃ (i j : Fin n) (a : K) (u : V), P i.val j.val ∧
              v = ρ (shear i j a) u - ψ (w i.val j.val * a) • u}
          let jac := fun l : ℕ =>
            rel (fun i j => (m ≤ i ∧ i < j) ∨ (m ≤ i ∧ i < m+l ∧ j < m) ∨
                (i < m ∧ m+l+1 ≤ j))
              (fun i j => if m ≤ i ∧ i+1 = j then c (i-m) else 0)
          let der := fun s : ℕ => rel (fun i j => i < j ∧ n-s ≤ j)
            (fun i j => if n-s < j ∧ i+1 = j then 1 else 0)
          let high := ∀ s : ℕ, (N < s → s ≤ n → der s = ⊤)
          let q := fun P : Submodule ℂ V => P.mkQ
          (high →
            (∀ (i j : Fin n) (a : K) (v : V), (i.val < m → j.val = m →
              q (jac 0) (ρ (shear i j a) v) = q (jac 0) v)) ∧
            ∀ l : ℕ, (l < N →
              ∃ e : (V ⧸ jac l) ≃ₗ[ℂ] (V ⧸ der N),
                ∀ (g : D) (v w : V), (g.det ≠ 0 → e (q (jac l) v) = q (der N) w →
                  e (q (jac l) (ρ (lift g) v)) =
                    ((abs g.det : ℂ) ^ l)⁻¹ • q (der N) (ρ (lift g) w)))) ∧
          (m = N →
            ∀ χ : Fin N → K → ℂ,
              (∀ i, χ i 1 = 1 ∧ (∀ a : K, (a ≠ 0 → χ i a ≠ 0)) ∧
                (∀ a b : K, (a ≠ 0 → b ≠ 0 → χ i (a*b) = χ i a * χ i b)) ∧
                (∀ᶠ a in nhds (1 : K), χ i a = 1)) →
              let induced := fun {l : ℕ} (b : ℕ) (f : Mat l → ℂ) =>
                let get := fun (g : Mat l) (i j : ℕ) =>
                  if hi : i < l then (if hj : j < l then g ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0
                let block := fun (g : Mat l) (i : Fin N) =>
                  let a := i.val*b
                  if b = 1 then get g a a else
                    get g a a * get g (a+1) (a+1) - get g a (a+1) * get g (a+1) a
                (∀ g : Mat l, (g.det = 0 → f g = 0)) ∧
                (∀ᶠ u in nhds (1 : Mat l), ∀ g, f (g*u) = f g) ∧
                ∀ p g : Mat l, (p.det ≠ 0 →
                  (∀ i j : Fin l, (j.val/b < i.val/b → p i j = 0)) →
                  f (p*g) =
                    (∏ i : Fin N, χ i (block p i) *
                      (Real.sqrt (abs (block p i)) : ℂ) ^
                        ((b : ℤ) * ((N : ℤ) - 1 - 2 * (i.val : ℤ)))) * f g)
              let model := fun {l : ℕ} (b : ℕ) (ι : Mat l → G)
                  (P : Submodule ℂ V) (tw : Mat l → ℂ) (full : Prop) =>
                ∃ (A : Submodule ℂ (Mat l → ℂ)) (L : (Mat l → ℂ) →ₗ[ℂ] (V ⧸ P)),
                  (∀ f ∈ A, induced b f) ∧
                  (∀ v : V, ∃ f ∈ A, L f = q P v) ∧
                  (∀ (g : Mat l) (f : Mat l → ℂ) (v : V),
                    (g.det ≠ 0 → f ∈ A → L f = q P v →
                      (fun x => f (x*g)) ∈ A ∧
                      tw g • L (fun x => f (x*g)) = q P (ρ (ι g) v))) ∧
                  (full → (∀ f, (induced b f → f ∈ A)) ∧ Set.InjOn L (A : Set (Mat l → ℂ)))
              ∀ full : Prop, (model 2 (id : G → G) ⊥ (fun _ => 1) full →
                high ∧
                let P := jac (N / 2)
                let irr := ∀ (i j : Fin N),
                  ∃ a : K, a ≠ 0 ∧ χ i a ≠ (abs a : ℂ) * χ j a
                model 1 lift P
                  (fun g => if Even N then (Real.sqrt (abs g.det) : ℂ)⁻¹ else 1)
                  (full ∨ (irr ∧ P ≠ ⊤))))) := by
  classical
  intro K _ _ _ _ _ _ μ _ U hu huc hun abs ψ m N c hψ h0 hadd hne hm hN hc
    n Mat G D lift shear V _ _ ρ hρ1 hρm hρs rel jac der high q
  have : SecondCountableTopology K := Osc61.count_top K
  have hψ' : Jac65.Char ψ := ⟨hψ,h0,hadd,hne⟩
  have hρ : Jac65.Smooth ρ := ⟨hρ1,hρm,hρs⟩
  refine ⟨Jac65.first μ U hu huc hun ψ hψ' m N c ρ hρ hm hN hc,?_⟩
  intro hmn
  subst m
  intro χ hχ induced model full hmodel
  exact Jac65.second μ U hu huc hun ψ hψ' N c ρ hρ hN hc χ
    (Jac65.top_derivative μ U hu huc hun ψ hψ' N hN χ hχ)
    (Jac65.PS.simple μ U hu huc hun (Jac65.PS.swaps μ U hu huc hun) N χ hχ) full hmodel
