import Mathlib
import Conjectures.LanglandsBridges.CasimirResidueInsertionDecomposition.Proof

set_option maxHeartbeats 3500000 in


theorem Conjectures.LanglandsBridges.CasimirResidueInsertionDecomposition : (by
  classical
  exact
    ∀ (E W : Type) [Field E] [CharZero E] [AddCommGroup W] [Module E W]
      [FiniteDimensional E W] (n : ℕ), 1 ≤ n →
      let I := Fin n
      let P := I × I
      let Word := fun r : ℕ => Fin r → P
      let T := fun r : ℕ => Word r → W
      let conn := fun {r : ℕ} (f : Word r) (s : ℕ) =>
        Relation.EqvGen (fun i j : I => ∃ t : Fin r, t.val < s ∧ f t = (i,j))
      let mon := fun {r : ℕ} (l f : Word r) =>
        (Matrix.of fun i j : Fin r =>
          if ¬ conn f i.val (l j).1 (l j).2 ∧ conn f (i.val+1) (l j).1 (l j).2
          then (1 : E) else 0).det
      ∀ B : I → I → Module.End E W,
        (∀ i, B i i = 0) → (∀ i j, B i j = B j i) →
        (∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
          Commute (B i j) (B k l)) →
        (∀ i j k, i ≠ k → j ≠ k → Commute (B i j) (B i k + B j k)) →
        (∀ s : Finset I,
          let C := ∑ i ∈ s, ∑ j ∈ s, B i j
          IsCompl (LinearMap.ker C) (LinearMap.range C) ∧
          ∀ x, (C x = 0 ↔ ∀ i ∈ s, ∀ j ∈ s, B i j x = 0)) →
        let os := fun r : ℕ => Submodule.span E {x : T r |
          ∃ (l : Word r) (w : W), ∀ f, x f = mon l f • w}
        let K := fun r : ℕ => {x : T r | x ∈ os r ∧
          ∀ (f : Word r) (i : Fin r), i.val = 0 →
            x f ∈ LinearMap.range (B (f i).1 (f i).2)}
        let gen := fun {r : ℕ} (R : I → I → Prop)
            (g : Equiv.Perm I) (p : Fin r → I) (w : W) (f : Word r) =>
          ∑ z : Fin r → I,
            if ∀ i, z i < p i ∧ R (g (z i)) (g (p i)) then
              let l := fun i => (g (z i),g (p i))
              mon l f • ((List.ofFn (fun i => B (l i).1 (l i).2)).prod w)
            else 0
        let span := fun r : ℕ => Submodule.span E {x : T r |
          ∃ (g : Equiv.Perm I) (p : Fin r → I) (w : W),
            StrictAnti p ∧ x = gen (fun _ _ => True) g p w}
        let part := fun (r : ℕ) (R : Setoid I) =>
          Submodule.span E {x : T r |
            ∃ (g : Equiv.Perm I) (p : Fin r → I) (w : W),
              StrictAnti p ∧
              (∀ i, (i ∈ Set.range p ↔ ∃ j, j < i ∧ R.r (g j) (g i))) ∧
              x = gen R.r g p w}
        let L := {x : W | ∀ i j, B i j x = 0}
        let X := (r : Fin n) → T r.val
        let parity := fun b : ℕ => {x : X |
          ∀ r : Fin n, x r ∈ K r.val ∧ (r.val % 2 ≠ b → x r = 0)}
        let act := fun (g : Equiv.Perm I) (u : Module.End E W) (x : X) =>
          fun (r : Fin n) (f : Word r.val) =>
            u (x r (fun i => (g.symm (f i).1,g.symm (f i).2)))
        (∀ r : ℕ, K r = (↑(span r) : Set (T r)) ∧
          (n ≤ r → K r = {0}) ∧
          span r = ⨆ R : Setoid I, part r R) ∧
        (∀ (r : ℕ) (R : Setoid I) (x : T r), x ∈ part r R →
          ∀ f, x f ≠ 0 → ∀ i j, (conn f r i j ↔ R.r i j)) ∧
        (∀ r (l f : Word r) (s : Equiv.Perm (Fin r)),
          mon (l ∘ s) f = (((Equiv.Perm.sign s : ℤˣ) : ℤ) : E) * mon l f) ∧
        ∃ Φ : X →ₗ[E] (W × X),
          Set.BijOn Φ (parity 0) (Set.prod L (parity 1)) ∧
          ∀ (g : Equiv.Perm I) (u : Module.End E W),
            (∀ i j, u * B i j = B (g i) (g j) * u) →
            ∀ x ∈ parity 0,
              Φ (act g u x) = (u (Φ x).1, act g u (Φ x).2)) := by
  classical
  intro E W _ _ _ _ _ n hn
  intro I P Word T conn mon
  have hm : @mon = (fun {r : ℕ} => @LiuCas.mon n r E _ ) := by
    funext r l f
    unfold mon LiuCas.mon LiuCas.mat
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    split <;> split <;> first | rfl | contradiction
  clear_value mon
  subst mon
  intro B hd hs he hb hc
  intro os K gen span part L X parity act
  have h : LiuCas.Data B := ⟨hd,hs,he,hb,hc⟩
  refine ⟨LiuCas.span_full h hn,?_,?_,LiuCas.phi h,LiuCas.bij h hn,?_⟩
  · intro r R x hx f hf i j
    exact Setoid.ext_iff.mp (LiuCas.part_support B R hx f hf) i j
  · intro r l f s
    exact LiuCas.mon_sign E l f s
  · intro g u hu x hx
    exact LiuCas.natural h hn (g:=g) (u:=u) hu hx
