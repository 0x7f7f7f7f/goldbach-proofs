import Conjectures.TriangleLogSaving.Rv01.CFreeze

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc PrimeRows MeasureTheory
open scoped Classical

private lemma subtype_map {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] :
    MeasurePreserving (fun x : κ → ℝ => fun i : Subtype p => x i.val)
      (cube κ) (cube (Subtype p)) := by
  have h₁ := measurePreserving_piEquivPiSubtypeProd (α := fun _ : κ => ℝ)
    (fun _ => unitLaw) p
  have h₂ := (measurePreserving_fst (μ := cube (Subtype p))
    (ν := cube {k : κ // ¬p k})).comp h₁
  exact h₂

private lemma reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (fun x : κ → ℝ => fun i => x (e i)) (cube κ) (cube ι) := by
  have hh := (measurePreserving_piCongrLeft
    (α := fun _ : κ => ℝ) (fun _ => unitLaw) e).symm
  exact hh

private lemma reindex_sub {ι κ : Type} [Fintype ι] [Fintype κ] 
    (p : κ → Prop) [DecidablePred p] (e : ι ≃ Subtype p) :
    MeasurePreserving (fun x : κ → ℝ => fun i => x (e i).val) (cube κ) (cube ι) := by
  exact (reindex e).comp (subtype_map p)

private lemma coordinate_map {ι κ : Type} [Fintype ι] [Fintype κ]
    {j : ι → κ} (hj : Function.Injective j) :
    MeasurePreserving (fun x : κ → ℝ => fun i => x (j i)) (cube κ) (cube ι) := by
  let p : κ → Prop := fun k => k ∈ Set.range j
  let e : ι ≃ Subtype p := Equiv.ofInjective j hj
  exact reindex_sub p e

variable {c : Case} (e : Setup c)

private lemma small_of_mem {l : ℕ} (hl : l ∈ P e.q) : l ∈ P c.p :=
  mem_prime.mpr ⟨(mem_prime.mp hl).1,(mem_prime.mp hl).2.trans e.q_le⟩

private def select (i : Fin (c.K+1)) : Small c ⊕ Fin (c.K+1) :=
  if h : i.val ∈ P e.q then Sum.inl ⟨i.val,e.small_of_mem h⟩ else Sum.inr i

private lemma select_injective : Function.Injective e.select := by
  intro i j he
  unfold select at he
  split at he <;> split at he
  · exact Fin.ext (congrArg Subtype.val (Sum.inl.inj he))
  · contradiction
  · contradiction
  exact Sum.inr.inj he

lemma freeze_preserving :
    MeasurePreserving (Function.uncurry e.freeze)
      ((Osc.cube (Small c)).prod (Osc.law c.K)) (PrimeRows.μ c.K) := by
  have hh := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Small c ⊕ Fin (c.K+1) => ℝ) (fun _ => unitLaw)
  have hm := (coordinate_map e.select_injective).comp hh
  have he : Function.uncurry e.freeze =
      (fun x : Small c ⊕ Fin (c.K+1) → ℝ => fun i => x (e.select i)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Small c ⊕ Fin (c.K+1) => ℝ)).symm := by
    funext z i
    rcases z with ⟨x,y⟩
    simp only [Function.uncurry_apply_pair,Function.comp_apply,select,freeze]
    by_cases hi : i.val ∈ P e.q
    · rw [ite_eq_left hi,dif_pos hi,value,dif_pos (e.small_of_mem hi)]
      rfl
    rw [ite_eq_right hi,dif_neg hi]
    rfl
  rw [he,show PrimeRows.μ c.K = Osc.law c.K from cube_eq.symm]
  exact hm

end TriangleRv01.Low.Setup
end
