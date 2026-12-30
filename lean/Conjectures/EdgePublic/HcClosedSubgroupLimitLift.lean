import Mathlib

open Filter

theorem hc_s5 : ∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (G : Subgroup (Matrix (Fin n) (Fin n) F)ˣ)
    (u : F → (Matrix (Fin n) (Fin n) F)ˣ)
    (h : (Matrix (Fin n) (Fin n) F)ˣ),
    IsClosed (G : Set (Matrix (Fin n) (Fin n) F)ˣ) →
    (∀ s : F, s ≠ 0 → u s ∈ G) →
    Filter.Tendsto (fun s : F => ((u s) : Matrix (Fin n) (Fin n) F))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds ((h) : Matrix (Fin n) (Fin n) F)) →
    Filter.Tendsto (fun s : F => (↑((u s)⁻¹) : Matrix (Fin n) (Fin n) F))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds (↑h⁻¹ : Matrix (Fin n) (Fin n) F)) →
    h ∈ G := by
  intro F _ n G u h hclosed hmem hlim hliminv
  have hprod : Filter.Tendsto
      (fun s : F => (((u s) : Matrix (Fin n) (Fin n) F),
        MulOpposite.op (↑((u s)⁻¹) : Matrix (Fin n) (Fin n) F)))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds (((h) : Matrix (Fin n) (Fin n) F),
        MulOpposite.op (↑(h⁻¹) : Matrix (Fin n) (Fin n) F))) := by
    rw [nhds_prod_eq]
    exact hlim.prodMk ((MulOpposite.continuous_op.tendsto _).comp hliminv)
  have hTend : Filter.Tendsto u (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds h) := by
    have hemb := Units.isClosedEmbedding_embedProduct
      (α := Matrix (Fin n) (Fin n) F)
    rw [hemb.isEmbedding.tendsto_nhds_iff]
    apply Filter.Tendsto.congr _ hprod
    intro s
    rfl
  exact hclosed.mem_of_tendsto hTend (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hmem s (by simpa using hs))


theorem Conjectures.EdgePublic.HcClosedSubgroupLimitLift : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (G : Subgroup (Matrix (Fin n) (Fin n) F)ˣ)
    (u : F → (Matrix (Fin n) (Fin n) F)ˣ)
    (h : (Matrix (Fin n) (Fin n) F)ˣ),
    IsClosed (G : Set (Matrix (Fin n) (Fin n) F)ˣ) →
    (∀ s : F, s ≠ 0 → u s ∈ G) →
    Filter.Tendsto (fun s : F => ((u s) : Matrix (Fin n) (Fin n) F))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds ((h) : Matrix (Fin n) (Fin n) F)) →
    Filter.Tendsto (fun s : F => (↑((u s)⁻¹) : Matrix (Fin n) (Fin n) F))
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds (↑h⁻¹ : Matrix (Fin n) (Fin n) F)) →
    h ∈ G) := hc_s5
