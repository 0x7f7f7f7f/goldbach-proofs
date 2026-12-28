import Mathlib

noncomputable section
open Finset
open scoped Classical Topology
namespace NilChart

theorem contract :
∀ (F E G A:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 (a b:ℕ) (σ:G →* (Matrix (Fin b) (Fin b) F)ˣ)
 (ρ:G →* (Matrix (Fin a) (Fin a) F)ˣ)
 (D:E →ₗ[F] Matrix (Fin b) (Fin b) F) (p:Matrix (Fin a) (Fin a) F →ₗ[F] E)
 (ad:G →* (E ≃L[F] E)) (co:A → Fˣ →* G)
 (pos:A → Submodule F E) (Un:A → Subgroup G)
 (h:∀ l,pos l → G) (γ Γ:OpenPartialHomeomorph E G),
 let θ:=fun g:G => p ((ρ g:Matrix (Fin a) (Fin a) F)-1)
 let U:={g:G | IsNilpotent ((σ g:Matrix (Fin b) (Fin b) F)-1)}
 let N:={X:E | IsNilpotent (D X)}
 let z:=Filter.comap (fun t:Fˣ => (t:F)) (nhds (0:F))
 Function.Injective σ → Function.Injective D →
 (∀ g∈U,θ g∈N) → Set.InjOn θ U →
 (∀ l,Continuous (h l) ∧ h l 0=1) →
 (∀ l (X:pos l),h l X∈Un l ∧ θ (h l X)=X.val) →
 (∀ l,(Un l:Set G)⊆U) →
 (∀ l g,g∈Un l ↔ Filter.Tendsto (fun t:Fˣ => co l t*g*(co l t)⁻¹)
   z (nhds 1)) →
 (∀ l t X,X∈pos l → ad (co l t) X∈pos l) →
 (∀ X∈N,∃ l,X∈pos l ∧ Filter.Tendsto (fun t:Fˣ => ad (co l t) X)
   z (nhds 0)) →
 (∀ l t g,θ (co l t*g*(co l t)⁻¹)=ad (co l t) (θ g)) →
 0∈γ.source → γ 0=1 → γ.source⊆Γ.source →
 (∀ X∈γ.source,θ (γ X)=X ∧ Γ X=γ X) →
 (∀ g∈γ.target,γ (θ g)=g) →
 (∀ l t X,ad (co l t) X∈Γ.source ↔ X∈Γ.source) →
 (∀ l t X,X∈Γ.source → Γ (ad (co l t) X)=co l t*Γ X*(co l t)⁻¹) →
 (∀ g∈U,∃ l,Filter.Tendsto (fun t:Fˣ => co l t*g*(co l t)⁻¹)
   z (nhds 1)) ∧
 (∀ X∈N,X∈Γ.source ∧ Γ X∈U ∧ θ (Γ X)=X ∧
   ∀ g∈U,θ g=X → g=Γ X) ∧
 ∀ l (X:pos l),Γ X.val=h l X := by
  intro F E G A _ _ _ _ _ _ a b σ ρ D p ad co pos Un h γ Γ θ U N z
    _ _ hN hinj _ hh hU hlim _ hcontract hequiv hzero hone hsub hlocal _ hstable hchart
  have hz : z.NeBot := by
    apply Filter.comap_neBot
    intro s hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨x, hx, hxr⟩ := NormedField.exists_norm_lt F hr
    refine ⟨Units.mk0 x (norm_pos_iff.mp hx), hball ?_⟩
    change x ∈ Metric.ball (0 : F) r
    rwa [Metric.mem_ball, dist_zero_right]
  have main : ∀ X ∈ N, X ∈ Γ.source ∧ Γ X ∈ U ∧ θ (Γ X) = X ∧
      ∀ g ∈ U, θ g = X → g = Γ X := by
    intro X hX
    obtain ⟨l, _, ht⟩ := hcontract X hX
    have hev : ∀ᶠ t in z, ad (co l t) X ∈ γ.source :=
      ht.eventually (γ.open_source.mem_nhds hzero)
    obtain ⟨t, htγ⟩ := hev.exists
    have hsrc := (hstable l t X).mp (hsub htγ)
    have hmem : Γ X ∈ U := by
      apply hU l
      apply (hlim l (Γ X)).mpr
      have hg := (γ.continuousAt hzero).tendsto.comp ht
      rw [hone] at hg
      apply hg.congr'
      filter_upwards [hev] with s hs
      exact (hlocal _ hs).2.symm.trans (hchart l s X hsrc)
    have heq : θ (Γ X) = X := by
      apply (ad (co l t)).injective
      rw [← hequiv, ← hchart l t X hsrc, (hlocal _ htγ).2, (hlocal _ htγ).1]
    exact ⟨hsrc, hmem, heq, fun g hg hgX => hinj hg hmem (hgX.trans heq.symm)⟩
  refine ⟨?_, main, ?_⟩
  · intro g hg
    obtain ⟨l, hl, _⟩ := hcontract _ (hN g hg)
    obtain ⟨hu, he⟩ := hh l ⟨θ g, hl⟩
    have heq := hinj (hU l hu) hg he
    exact ⟨l, (hlim l g).mp (heq ▸ hu)⟩
  · intro l X
    obtain ⟨hu, he⟩ := hh l X
    have hg := hU l hu
    have hx : X.val ∈ N := he ▸ hN _ hg
    exact ((main _ hx).2.2.2 _ hg he).symm

end NilChart
