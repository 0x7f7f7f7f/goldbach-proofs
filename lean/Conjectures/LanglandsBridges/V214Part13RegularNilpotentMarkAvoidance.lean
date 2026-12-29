import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped Topology

private theorem rn_avoid {I : Type} [Fintype I] (W : Set (I → ℂ)) (hW : IsOpen W)
    (u : I → ℂ) (hu : u ∈ W) (bad : I → Finset ℂ) :
    ∃ z ∈ W, ∀ i, z i ∉ bad i := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW u hu
  have hex (i : I) : ∃ z ∈ Metric.ball (u i) ε, z ∉ bad i :=
    (infinite_of_mem_nhds (u i) (Metric.ball_mem_nhds _ hε)).exists_notMem_finset (bad i)
  let z := fun i => (hex i).choose
  refine ⟨z, hball ?_, fun i => (hex i).choose_spec.2⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact fun i => (hex i).choose_spec.1
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V214Part13RegularNilpotentMarkAvoidance : (by
  classical
  exact
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (I : Type) [Fintype I] (H T : Type)
      [AddCommGroup H] [Module ℂ H] [AddCommGroup T] [Module ℂ T]
      (K : Type) [Field K] (U V : Type) [AddCommGroup U] [AddCommGroup V]
      [Module K U] [Module K V] (br : U →ₗ[K] V)
      (r : Module.Dual ℂ H → Module.Dual K V)
      (s : Module.Dual ℂ T → Module.Dual K U)
      (q : F →ₗ[ℂ] H) (a : T →ₗ[ℂ] H) (lift : T →ₗ[ℂ] E)
      (f : E → F) (p : E → I → ℂ)
      (df : E →L[ℂ] F) (dp : E →L[ℂ] (I → ℂ)) (x : E),
      let D := df.toLinearMap
      let P := dp.toLinearMap
      Function.Surjective br → Function.Injective r → s 0 = 0 →
      (∀ (l : Module.Dual ℂ H) (u : U), s (l.comp a) u = r l (br u)) →
      (∀ t, P (lift t) = 0 ∧ q (D (lift t)) = a t) →
      (∀ b ∈ LinearMap.ker q, ∃ e, P e = 0 ∧ D e = b) →
      Function.Surjective P →
      HasStrictFDerivAt f df x → HasStrictFDerivAt p dp x → f x = 0 →
      Function.Surjective a ∧
      Function.Surjective (fun e => (D e, P e)) ∧
      ∀ O : Set E, IsOpen O → x ∈ O →
        (∃ W : Set (I → ℂ), IsOpen W ∧ p x ∈ W ∧
          ∀ z ∈ W, ∃ y ∈ O, f y = 0 ∧ p y = z) ∧
        (∀ bad : I → Finset ℂ, ∃ y ∈ O, f y = 0 ∧ ∀ i, p y i ∉ bad i)) := by
  intro E F _ _ _ _ _ _ I _ H T _ _ _ _ K _ U V _ _ _ _ br r s q a lift f p df dp x D P
  intro hbr hr _ hs hlift hker hP hf hp hfx
  have ha : Function.Surjective a := by
    apply LinearMap.dualMap_injective_iff.mp
    intro l l' he
    change l.comp a = l'.comp a at he
    apply hr
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := hbr v
    rw [← hs l u, ← hs l' u, he]
  have hsur : Function.Surjective (fun e => (D e, P e)) := by
    rintro ⟨b, z⟩
    obtain ⟨e, he⟩ := hP z
    obtain ⟨t, ht⟩ := ha (q (b - D e))
    obtain ⟨htP, htD⟩ := hlift t
    have hk : b - D e - D (lift t) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub q (b - D e) (D (lift t)), htD, ht, sub_self]
    obtain ⟨v, hvP, hvD⟩ := hker _ hk
    refine ⟨v + lift t + e, Prod.ext ?_ ?_⟩
    · change D (v + lift t + e) = b
      rw [map_add, map_add, hvD, sub_add_cancel, sub_add_cancel]
    · change P (v + lift t + e) = z
      rw [map_add, map_add, hvP, htP, he, zero_add, zero_add]
  refine ⟨ha, hsur, ?_⟩
  intro O hO hx
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have htop : (df.prod dp).range = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hmem : ((fun y => (f y, p y)) '' O) ∈ 𝓝 (f x, p x) := by
    rw [← (hf.prodMk hp).map_nhds_eq_of_surj htop]
    exact Filter.image_mem_map (hO.mem_nhds hx)
  rw [hfx] at hmem
  obtain ⟨B, hB, hBo, hxB⟩ := mem_nhds_iff.mp hmem
  let W := (fun z : I → ℂ => ((0 : F), z)) ⁻¹' B
  have hWo : IsOpen W := hBo.preimage (continuous_const.prodMk continuous_id)
  have hxW : p x ∈ W := hxB
  have hl (z : I → ℂ) (hz : z ∈ W) : ∃ y ∈ O, f y = 0 ∧ p y = z := by
    have hpair : ((0 : F), z) ∈ B := hz
    obtain ⟨y, hy, he⟩ := hB hpair
    exact ⟨y, hy, congrArg Prod.fst he, congrArg Prod.snd he⟩
  refine ⟨⟨W, hWo, hxW, hl⟩, ?_⟩
  intro bad
  obtain ⟨z, hz, hgood⟩ := rn_avoid W hWo (p x) hxW bad
  obtain ⟨y, hy, hfy, hpy⟩ := hl z hz
  exact ⟨y, hy, hfy, by rw [hpy]; exact hgood⟩
