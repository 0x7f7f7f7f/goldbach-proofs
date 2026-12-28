import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

theorem lie :
 (∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E]
  (T V Z U:Submodule F E) (B:E →ₗ[F] E →ₗ[F] F)
  (br:E →ₗ[F] E →ₗ[F] E) (I:Type) (e:I → E) (a:I → E →ₗ[F] F),
  IsCompl T U → U=Submodule.span F (Set.range e) →
  V⊔Z=T → Disjoint V Z →
  (∀ i,∃ t∈T,a i t≠0) →
  (∀ z,z∈Z ↔ z∈T ∧ ∀ i,a i z=0) →
  (∀ x y,br x y= -br y x) → (∀ t∈T,∀ s∈T,br t s=0) →
  (∀ t∈T,∀ i,br t (e i)=a i t • e i) →
  LinearIndependent F e →
  (∀ v∈V, v∈Submodule.span F {z | ∃ x y,br x y=z}) →
  (∀ x y z,B (br x y) z=B x (br y z)) →
  (∀ x y,B x y=B y x) → (∀ x,(∀ y,B x y=0) → x=0) →
  let D:=V⊔U
  IsCompl Z D ∧ Z⊓D=⊥ ∧ (∀ z,(∀ x,br z x=0) ↔ z∈Z) ∧
  (∀ z∈Z,∀ x∈D,B z x=0) ∧ (∀ x∈D,(∀ y∈D,B x y=0) → x=0)) := by
  intro F E _ _ _ T V Z U B br I e a hTU hU hT hVZ ha hZ hsk hTT he hli hV hinv hsym hnd
  let D := V ⊔ U
  have vT : V ≤ T := hT ▸ le_sup_left
  have zT : Z ≤ T := hT ▸ le_sup_right
  have dec (x : E) : ∃ t ∈ T, ∃ u ∈ U, t + u = x :=
    Submodule.mem_sup.mp (by rw [hTU.sup_eq_top]; exact Submodule.mem_top)
  have hc : IsCompl Z D := by
    constructor
    · refine Submodule.disjoint_def.mpr ?_
      intro z hz hd
      obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.mp hd
      have hut : u ∈ T := by simpa using T.sub_mem (zT hz) (vT hv)
      have hu0 := Submodule.disjoint_def.mp hTU.disjoint u hut hu
      subst u
      rw [add_zero] at hz ⊢
      exact Submodule.disjoint_def.mp hVZ v hv hz
    · rw [codisjoint_iff]
      change Z ⊔ (V ⊔ U) = ⊤
      rw [← sup_assoc, sup_comm Z V, hT, hTU.sup_eq_top]
  have center (z : E) : (∀ x, br z x = 0) ↔ z ∈ Z := by
    constructor
    · intro hz
      obtain ⟨v, hv, u, hu, rfl⟩ := dec z
      have hu0 : u = 0 := by
        rw [hU] at hu
        obtain ⟨c, hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
        change ∑ i ∈ c.support, c i • e i = u at hc'
        rw [← hc']
        refine Finset.sum_eq_zero ?_
        intro i hi
        obtain ⟨t, ht, hne⟩ := ha i
        have htu : br t u = 0 := by
          have h : br t (v + u) = 0 := by rw [hsk, hz, neg_zero]
          rwa [map_add, hTT t ht v hv, zero_add] at h
        have hs : ∑ j ∈ c.support, (c j * a j t) • e j = 0 := by
          rw [← hc', map_sum] at htu
          simpa only [map_smul, he t ht, smul_smul] using htu
        have hci := linearIndependent_iff'.mp hli c.support (fun j => c j * a j t) hs i hi
        rw [(mul_eq_zero.mp hci).resolve_right hne, zero_smul]
      subst u
      rw [add_zero] at hz ⊢
      refine (hZ v).mpr ⟨hv, fun i => ?_⟩
      have h := hz (e i)
      rw [he v hv i] at h
      exact (smul_eq_zero.mp h).resolve_right (hli.ne_zero i)
    · intro hz x
      obtain ⟨ht, ho⟩ := (hZ z).mp hz
      have hker : U ≤ LinearMap.ker (br z) := by
        rw [hU]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, he z ht, ho, zero_smul]
      obtain ⟨t, ht', u, hu, rfl⟩ := dec x
      rw [map_add, hTT z ht t ht', zero_add]
      exact hker hu
  have orth (z : E) (hz : z ∈ Z) : D ≤ LinearMap.ker (B z) := by
    have hh (x y : E) : B z (br x y) = 0 := by
      rw [← hinv, (center z).mpr hz, map_zero, LinearMap.zero_apply]
    have hv : Submodule.span F {w | ∃ x y, br x y = w} ≤ LinearMap.ker (B z) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      exact hh x y
    refine sup_le (fun x hx => hv (hV x hx)) ?_
    rw [hU]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht, hne⟩ := ha i
    have h := hh t (e i)
    rw [he t ht, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hne
  refine ⟨hc, hc.inf_eq_bot, center, fun z hz _ hx => orth z hz hx, ?_⟩
  intro x hx h
  apply hnd x
  intro y
  have hy : y ∈ Z ⊔ D := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨z, hz, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, h d hd, add_zero, hsym]
  exact orth z hz hx

end Weyl
