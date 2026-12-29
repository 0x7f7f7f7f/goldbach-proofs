import Mathlib
import Conjectures.LanglandsBridges.EqualTriplePoleLatticesAndFullTopCell.Proof

set_option maxHeartbeats 3500000 in


theorem Conjectures.LanglandsBridges.EqualTriplePoleLatticesAndFullTopCell : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [CharP K 2] [Algebra (PowerSeries k) K]
      [IsFractionRing (PowerSeries k) K] (r : ℕ), 0 < r →
      let R := PowerSeries k
      let inc := algebraMap R K
      let t := inc PowerSeries.X
      let reg := fun q : K => ∃ u : R, inc u = q
      let pol := fun {n : ℕ} (a : Fin n → k) =>
        ∑ i : Fin n, inc (PowerSeries.C (a i)) * t ^ i.val
      let J := Fin r ⊕ Fin r
      let u := fun x : J → k => pol (fun i : Fin r => x (Sum.inl i))
      let w := fun x : J → k => pol (fun i : Fin r => x (Sum.inr i))
      let A := fun x => u x / t^r
      let B := fun x => w x / t^r
      let lower := fun (l : ℕ) (x : J → k) =>
        {v : Fin 3 → K | reg (v 0 / t^l) ∧
          reg (v 1 + A x * v 0) ∧
          reg (v 2 + A x * v 1 + ((A x)^2+B x) * v 0)}
      let upper := fun (b : Fin (2*r) → k) =>
        let y := t^r * pol b
        {v : Fin 3 → K | reg ((v 0 + y*v 1 + y^2*v 2) / t^(2*r)) ∧
          reg (t^r * v 1) ∧ reg (t^r * v 2)}
      let leading := fun {n : ℕ} (b : Fin n → k) =>
        ∃ i : Fin n, i.val = 0 ∧ b i ≠ 0
      let affine := fun (l : ℕ) (x : J → k) =>
        (fun i : Fin r ⊕ Fin (r-l) =>
          Sum.elim (fun j => x (Sum.inl j))
            (fun j => x (Sum.inr (Fin.castLE (Nat.sub_le r l) j))) i)
      (∀ (l : ℕ) (x y : J → k), (lower l x = lower l y ↔
        affine l x = affine l y)) ∧
      (∀ l, Function.Surjective (affine l) ∧
        Module.finrank k ((Fin r ⊕ Fin (r-l)) → k) = r + (r-l)) ∧
      Function.Injective upper ∧
      (∀ (x : J → k) (b : Fin (2*r) → k),
        (lower 0 x = upper b ↔
          leading (fun i : Fin r => x (Sum.inl i)) ∧
          reg ((((u x)^2 + t^r * w x) * pol b + u x) / t^(2*r)))) ∧
      (∀ x : J → k, (leading (fun i : Fin r => x (Sum.inl i)) →
        ∃! b, lower 0 x = upper b)) ∧
      (∀ b, (leading b → ∃! x, lower 0 x = upper b)) ∧
      ∀ (Y : Type) [TopologicalSpace Y]
        (point : Set (Fin 3 → K) → Y),
        let polynomial := fun {I : Type} (f : (I → k) → Y) =>
          ∀ D : Set Y, (IsClosed D → ∀ z, (f z ∉ D →
            ∃ P : MvPolynomial I k, MvPolynomial.eval z P ≠ 0 ∧
              ∀ x, (f x ∈ D → MvPolynomial.eval x P = 0)))
        let low := fun l x => point (lower l x)
        let high := fun b => point (upper b)
        let Z := fun l => closure (Set.range (low l))
        (∀ l, polynomial (low l)) → polynomial high →
        (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l)) ∧
        Z 0 = closure (Set.range high) ∧
        (∀ b, high b ∈ Z 0) ∧
        ∀ D : ℕ → Set Y, ((∀ l, IsClosed (D l)) →
          (∀ b, high b ∈ D 0) →
          (∀ l x, (low 0 x ∈ D 0 → low l x ∈ D l)) →
          ∀ l, Z l ⊆ D l)) := by
  classical
  intro k K _ _ _ _ _ _ _ r hr R inc t reg pol J u w A B lower upper leading affine
  refine ⟨LiuTriple.lo_eq (k:=k) (r:=r) K,fun l => ⟨LiuTriple.aff_surj (k:=k) (r:=r) l,?_⟩,LiuTriple.hi_inj (k:=k) (r:=r) K,
    LiuTriple.criterion (k:=k) (r:=r) K hr,LiuTriple.toHigh (k:=k) (r:=r) K hr,LiuTriple.toLow (k:=k) (r:=r) K hr,?_⟩
  · simp [Module.finrank_pi]
  intro Y _ point polynomial low high Z hl hh
  have hmem : ∀ b, high b ∈ Z 0 := by
    apply LiuTriple.dense (f:=high) hh (⟨0,by omega⟩ : Fin (2*r)) isClosed_closure
    intro b hb
    obtain ⟨x,hx,_⟩ := LiuTriple.toLow (k:=k) (r:=r) K hr b ⟨⟨0,by omega⟩,rfl,hb⟩
    exact subset_closure (Set.mem_range.mpr ⟨x,congrArg point hx⟩)
  have hsub : Z 0 ⊆ closure (Set.range high) := by
    apply closure_minimal _ isClosed_closure
    apply Set.range_subset_iff.mpr
    apply LiuTriple.dense (f:=low 0) (hl 0) (Sum.inl (⟨0,hr⟩ : Fin r)) isClosed_closure
    intro x hx
    obtain ⟨b,hb,_⟩ := LiuTriple.toHigh (k:=k) (r:=r) K hr x ⟨⟨0,hr⟩,rfl,hx⟩
    exact subset_closure (Set.mem_range.mpr ⟨b,congrArg point hb.symm⟩)
  refine ⟨fun l => ⟨isClosed_closure,LiuTriple.irred (f:=low l) (hl l)⟩,
    Set.Subset.antisymm hsub (closure_minimal (Set.range_subset_iff.mpr hmem) isClosed_closure),
    hmem,?_⟩
  intro D hd hb hx l
  have H := closure_minimal (Set.range_subset_iff.mpr hb) (hd 0)
  apply closure_minimal _ (hd l)
  exact Set.range_subset_iff.mpr fun x => hx l x (H (hsub (subset_closure (Set.mem_range_self x))))
