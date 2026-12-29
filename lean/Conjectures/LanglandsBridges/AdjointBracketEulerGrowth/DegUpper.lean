import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegLower
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegSign

/-! Bound the space of brackets with a fixed letter. The mixed block
uses every pair of basis vectors, the fixed block only one triangle. -/

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ABEG.Degree

abbrev UpperIndex (m n : ℕ) :=
  (Fin m × Fin n) ⊕ (Σ i : Fin m, ↥(Finset.Iic i))

private theorem upper_size {m n : ℕ} (hm : m ≤ 16) (he : m + n = 248) :
    Fintype.card (UpperIndex m n) ≤ 3848 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.card_coe,Fin.card_Iic,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) m,Finset.sum_range_id]
  have hn : n = 248 - m := by omega
  rw [hn]
  interval_cases m <;> decide

variable {K : Type} [Field K]

private theorem from_basis {P : Submodule K (V8 K)} {W : Submodule K (Alg K)}
    {ι : Type} [Fintype ι] (B : Basis ι K P) (z : Alg K)
    (h : ∀ i, comm 1 z (letter K (B i).val) ∈ W) (x : V8 K) (hx : x ∈ P) :
    comm 1 z (letter K x) ∈ W := by
  let u : P := ⟨x,hx⟩
  let F : P →ₗ[K] Alg K := (comm 1 z).comp ((letter K).comp P.subtype)
  change F u ∈ W
  rw [← B.sum_repr u,map_sum]
  refine W.sum_mem fun i _ => ?_
  rw [map_smul]
  exact W.smul_mem _ (h i)

private theorem comm_span {P U : Submodule K (V8 K)} {W : Submodule K (Alg K)}
    (hc : IsCompl P U)
    {ι κ : Type} [Fintype ι] [Fintype κ] (B : Basis ι K P) (C : Basis κ K U)
    (h0 : ∀ i j, comm 1 (letter K (B i).val) (letter K (B j).val) ∈ W)
    (h1 : ∀ i j, comm 1 (letter K (B i).val) (letter K (C j).val) ∈ W)
    {x : V8 K} (hx : x ∈ P) (y : V8 K) :
    comm 1 (letter K x) (letter K y) ∈ W := by
  rw [comm_one_symm]
  refine from_basis B _ (fun i => ?_) x hx
  rw [comm_one_symm]
  have hy : y ∈ P ⊔ U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,map_add]
  exact W.add_mem (from_basis B _ (h0 i) _ hu) (from_basis C _ (h1 i) _ hv)

variable [CharZero K]

theorem rank_denom {H : GroupSet K} (hr : Red H) (hd : d H 1 ≤ 16) :
    finrank K (denom (fixed H) 2) ≤ 3848 := by
  obtain ⟨f,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let P := sign H
  obtain ⟨U,hc⟩ := P.exists_isCompl
  let B := finBasis K P
  let C := finBasis K U
  let v (i) := letter K (B i).val
  let w (i) := letter K (C i).val
  let J := UpperIndex (finrank K P) (finrank K U)
  let g : J → Alg K := Sum.elim (fun p => comm 1 (v p.1) (w p.2))
    (fun p => comm 1 (v p.1) (v p.2.val))
  let W := Submodule.span K (Set.range g)
  let _ : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range g)
  have hm : finrank K P ≤ 16 := (rank_sign hr).trans hd
  have he : finrank K P + finrank K U = 248 := by
    rw [Submodule.finrank_add_eq_of_isCompl hc,finrank_eq_card_basis (rootBasis hf),card_letter]
  have h0 (i j) : comm 1 (v i) (v j) ∈ W := by
    apply Submodule.subset_span
    rcases le_total j i with h | h
    · exact ⟨.inr ⟨i,j,Finset.mem_Iic.mpr h⟩,rfl⟩
    · exact ⟨.inr ⟨j,i,Finset.mem_Iic.mpr h⟩,comm_one_symm _ _⟩
  have h1 (i j) : comm 1 (v i) (w j) ∈ W :=
    Submodule.subset_span ⟨.inl (i,j),rfl⟩
  refine le_trans (Submodule.finrank_mono (show denom (fixed H) 2 ≤ W from ?_))
    ((finrank_range_le_card (R := K) g).trans (upper_size hm he))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,x,y,hij,hx,hfx,hy,rfl⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  rw [layers_zero] at hx hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact comm_span hc B C h0 h1 (fixed_letter hfx) b

theorem positive_two {H : GroupSet K} (hr : Red H) (hd : d H 1 ≤ 16) :
    0 < residue (fixed H) 2 := by
  have hl := rank_two K
  have hu := rank_denom hr hd
  change 0 < finrank K (layers K 1) - finrank K (denom (fixed H) 2)
  omega

end ABEG.Degree
