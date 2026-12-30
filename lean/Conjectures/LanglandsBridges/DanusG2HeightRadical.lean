import Mathlib

theorem Conjectures.LanglandsBridges.DanusG2HeightRadical : (by
  classical
  exact
    ∀ (k : Type) [CommRing k] (a b : k) (c : Fin 4 → k),
      IsUnit a → (∀ i, IsUnit (c i)) →
      let P := (Fin 2 → k) × (Fin 4 → k)
      let N := (Fin 2 → k) × ((Fin 4 → k) × (k × k))
      let F := fun (x : P) (y : N) =>
        (2*x.1 0 - 3*x.1 1)*y.1 0 + (2*x.1 1 - x.1 0)*y.1 1 +
        (∑ i, c i * x.2 i * y.2.1 i) + b * x.2 0 * y.2.2.1
      let B := fun x y : P × N => F x.1 y.2 - F y.1 x.2
      c 0 = a →
      ∃ e : (k × k) →ₗ[k] (P × N), Function.Injective e ∧
        (∀ u, (e u).2.2.2 = u) ∧
        ∀ x, (x ∈ LinearMap.range e ↔ ∀ y, B x y = 0)) := by
  classical
  intro k _ a b c ha hc P N F B h
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (hc 0)
  let e : (k × k) →ₗ[k] (P × N) :=
    { toFun := fun u => (0,0,(fun i => if i = 0 then -(d*b*u.1) else 0),u)
      map_add' := by
        intro x y
        ext i <;> simp [P,N] <;> split <;> ring
      map_smul' := by
        intro t x
        ext i <;> simp [P,N] <;> split <;> ring }
  refine ⟨e, ?_, fun _ => rfl, ?_⟩
  · intro x y hxy
    exact congrArg (fun z : P × N => z.2.2.2) hxy
  intro x
  constructor
  · rintro ⟨u,rfl⟩ y
    simp [B,F,e,Fin.sum_univ_succ]
    linear_combination b * u.1 * y.1.2 0 * hd
  intro hB
  have h1 := hB (0, ![1,0],0)
  have h2 := hB (0, ![0,1],0)
  have h3 := hB ((![1,0],0),0)
  have h4 := hB ((![0,1],0),0)
  simp [B,F] at h1 h2 h3 h4
  have h5 (i : Fin 4) := hB (0, 0, (fun j => if j = i then 1 else 0),0)
  have h6 (i : Fin 4) := hB ((0,fun j => if j = i then 1 else 0),0)
  simp [B,F,Finset.sum_ite_eq',mul_ite,ite_mul] at h5 h6
  refine ⟨x.2.2.2, ?_⟩
  change ((0 : P),(0 : Fin 2 → k),(fun i : Fin 4 => if i = 0 then -(d*b*x.2.2.2.1) else 0),x.2.2.2) = x
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext i
    fin_cases i
    · simp; linear_combination -2*h1 - 3*h2
    · simp; linear_combination -h1 - 2*h2
  · funext i
    exact (hc i).mul_right_inj.mp (by simpa using (h5 i).symm)
  · funext i
    fin_cases i
    · simp; linear_combination 2*h3 + h4
    · simp; linear_combination 3*h3 + 2*h4
  · funext i
    apply (hc i).mul_right_inj.mp
    by_cases hi : i = 0
    · subst i
      simp
      have h7 := h6 0
      simp at h7
      linear_combination h7 - b*x.2.2.2.1*hd
    · symm; simpa [hi,Ne.symm hi] using h6 i
