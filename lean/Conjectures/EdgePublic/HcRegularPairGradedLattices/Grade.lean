import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RegPair

theorem grade : ∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
  (e:E) (N b:Submodule F E) (L:ℤ → Submodule F E)
  (r:ℕ) (v:Module.Basis (Fin r) F N) (h:Fin r → ℤ),
  let z:=LinearMap.ker (br.flip e)
  let _ω:=fun x y => B e (br x y)
  IsCompl N b → z≤b → (∀ x,br x x=0) →
  e∈L (-1) → iSupIndep L →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x,(∀ y,B x y=0) → x=0) →
  (∀ i,0<h i ∧ (v i).val∈L (h i)) →
  (∀ i j,∀ x∈L i,∀ y∈L j,br x y∈L (i+j)) →
  (∀ j:ℤ,j≠1 → ∀ x∈L j,B e x=0) →
  b=⨆ j:{j:ℤ // j≤0},L j.val →
  z=(⨆ i:ℤ,z⊓L i) ∧ (∃ n:ℕ,∃ d:Module.Basis (Fin n) F z,∀ i,∃ j,(d i).val∈L j) := by
  intro F E _ _ _ _ _ br B e N b L r v h z _ω _hNb hzb _halt he hL _hinv _hnd _hv hbr _hB hb
  have hshift : iSupIndep (fun i : ℤ => L (i + (-1))) :=
    hL.comp (f := fun i : ℤ => i + (-1)) (fun _ _ hij => add_right_cancel hij)
  have hz : z = ⨆ i : ℤ, z ⊓ L i := by
    refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
    intro x hx
    have hxL : x ∈ ⨆ i, L i := by
      have hle : b ≤ ⨆ i, L i := by
        rw [hb]
        exact iSup_le fun j => le_iSup L j.val
      exact hle (hzb hx)
    obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp L x).mp hxL
    change ∑ i ∈ f.support, f i = x at hfx
    have hsum : ∑ i ∈ f.support, (br.flip e) (f i) = 0 := by
      rw [← map_sum, hfx]
      exact LinearMap.mem_ker.mp hx
    have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hshift
      f.support (fun i => (br.flip e) (f i)) (fun i _ => hbr i (-1) _ (hf i) e he) hsum
    rw [← hfx]
    exact Submodule.sum_mem _ fun i hi =>
      (le_iSup (fun j => z ⊓ L j) i : z ⊓ L i ≤ _) ⟨LinearMap.mem_ker.mpr (hzero i hi), hf i⟩
  refine ⟨hz, ?_⟩
  let S : Set z := {x | ∃ j, x.val ∈ L j}
  have hgen : z ≤ (Submodule.span F S).map z.subtype := by
    calc
      z = ⨆ i : ℤ, z ⊓ L i := hz
      _ ≤ _ := by
        refine iSup_le fun i x hx => ?_
        exact ⟨⟨x, hx.1⟩, Submodule.subset_span (show (⟨x, hx.1⟩ : z) ∈ S from ⟨i, hx.2⟩), rfl⟩
  have htop : ⊤ ≤ Submodule.span F S := by
    intro x _
    obtain ⟨y, hy, hyx⟩ := hgen x.property
    exact (Subtype.ext hyx : y = x) ▸ hy
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent F S
  have htsp : ⊤ ≤ Submodule.span F (Set.range ((↑) : t → z)) := by
    rw [Subtype.range_coe, hspan]
    exact htop
  let d := Module.Basis.mk hli htsp
  let _ : Finite t := Module.Finite.finite_basis d
  let _ := Fintype.ofFinite t
  refine ⟨Fintype.card t, d.reindex (Fintype.equivFin t), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  unfold d
  rw [Module.Basis.mk_apply]
  exact ht ((Fintype.equivFin t).symm i).property

end RegPair
