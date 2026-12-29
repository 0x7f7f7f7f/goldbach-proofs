import Mathlib

private theorem maSparse {K Γ W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (u : Γ → W) (x : W) (hx : x ∈ Submodule.span K (Set.range u)) :
    ∃ (s : Finset Γ) (b : Γ → K), s.card ≤ Module.finrank K W ∧ ∑ g ∈ s, b g • u g = x := by
  classical
  obtain ⟨ι, a, ha, he, hi⟩ := exists_linearIndependent' K u
  haveI : Finite ι := hi.finite
  letI := Fintype.ofFinite ι
  rw [← he] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  refine ⟨Finset.univ.image a, Function.extend a c 0, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
    exact hi.fintype_card_le_finrank
  · rw [Finset.sum_image ha.injOn]
    simpa only [Function.comp_apply, ha.extend_apply] using hc


private theorem maOrbit {K Γ V : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
    (ρ : Γ →* Module.End K V)
    (h : ∀ U : Submodule K V,
          (∀ g : Γ, ∀ v : V, v ∈ U → ρ g v ∈ U) →
          ∀ f : V →ₗ[K] K,
            (∀ g : Γ, ∀ v : V, v ∈ U → f (ρ g v) = f v) →
            ∀ v : V, v ∈ U → f v = 0) (x : V) :
    x ∈ Submodule.span K (Set.range fun g => ρ g x - x) := by
  let U := Submodule.span K (Set.range fun g => ρ g x)
  have hu : x ∈ U := by
    simpa using (show ρ 1 x ∈ U from Submodule.subset_span ⟨1, rfl⟩)
  by_contra hn
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hf' (g : Γ) : f (ρ g x) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    have hm : f (ρ g x - x) ∈ (Submodule.span K (Set.range fun j => ρ j x - x)).map f :=
      ⟨_, Submodule.subset_span ⟨g,rfl⟩,rfl⟩
    rwa [hz, Submodule.mem_bot] at hm
  apply hf
  refine h U ?_ f ?_ x hu
  · intro g v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Submodule.subset_span ⟨g*j, by simp [map_mul]⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul r _ _ ha => rw [map_smul]; exact U.smul_mem r ha
  · intro g v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact (show f (ρ g (ρ j x)) = f x by simpa [map_mul] using hf' (g*j)).trans (hf' j).symm
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
    | smul r _ _ ha => simp only [map_smul,ha]


private theorem maKill {K Γ V : Type*} [Field K] [Group Γ] [AddCommGroup V] [Module K V]
    (ρ : Γ →* Module.End K V)
    (hor : ∀ x : V, x ∈ Submodule.span K (Set.range fun g => ρ g x - x))
    (t : Finset V) :
    ∃ F : Module.End K V, (F,(1 : K)) ∈ Submodule.span K (Set.range fun g => (ρ g, (1 : K))) ∧
      ∀ v ∈ t, F v = 0 := by
  classical
  let S := Submodule.span K (Set.range fun g => (ρ g, (1 : K)))
  have stable (g : Γ) (z : Module.End K V × K) (hz : z ∈ S) : (ρ g * z.1, z.2) ∈ S := by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨g*j, by simp [map_mul]⟩
    | zero => change (ρ g * 0, (0 : K)) ∈ S; rw [mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => change (ρ g * (a.1 + b.1), a.2 + b.2) ∈ S; rw [mul_add]; exact S.add_mem ha hb
    | smul r a _ ha => change (ρ g * (r • a.1), r • a.2) ∈ S; rw [mul_smul_comm]; exact S.smul_mem r ha
  induction t using Finset.induction_on with
  | empty => exact ⟨ρ 1, Submodule.subset_span ⟨1,rfl⟩, by simp⟩
  | @insert x t _ ih =>
    obtain ⟨F,hF,hFt⟩ := ih
    have lift (y : V) (hy : y ∈ Submodule.span K (Set.range fun g => ρ g (F x) - F x)) :
        ∃ A : Module.End K V, (A,(0 : K)) ∈ S ∧ A x = y ∧ ∀ v ∈ t, A v = 0 := by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g,rfl⟩ := hz
        refine ⟨ρ g * F - F, ?_, rfl, ?_⟩
        · simpa using S.sub_mem (stable g (F,1) hF) hF
        · intro v hv
          simp [Module.End.mul_apply, hFt v hv]
      | zero => exact ⟨0, S.zero_mem, rfl, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨A,hA,hx,hv⟩ := ha
        obtain ⟨B,hB,hy,hw⟩ := hb
        exact ⟨A+B, by simpa using S.add_mem hA hB, by simp [hx,hy],
          fun v h => by simp [hv v h, hw v h]⟩
      | smul r a _ ha =>
        obtain ⟨A,hA,hx,hv⟩ := ha
        exact ⟨r • A, by simpa using S.smul_mem r hA, by simp [hx],
          fun v h => by simp [hv v h]⟩
    obtain ⟨A,hA,hx,hv⟩ := lift (F x) (hor (F x))
    refine ⟨F-A, by simpa using S.sub_mem hF hA, ?_⟩
    intro v h
    rcases Finset.mem_insert.mp h with rfl | hu
    · simp [hx]
    · simp [hv v hu,hFt v hu]

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.MonodromyAffineCertificate : (by
  classical
  exact
    ∀ (K Γ V : Type*) [Field K] [Group Γ] [AddCommGroup V]
      [Module K V] [FiniteDimensional K V] (ρ : Γ →* Module.End K V),
      ((∀ U : Submodule K V,
          (∀ g : Γ, ∀ v : V, v ∈ U → ρ g v ∈ U) →
          ∀ f : V →ₗ[K] K,
            (∀ g : Γ, ∀ v : V, v ∈ U → f (ρ g v) = f v) →
            ∀ v : V, v ∈ U → f v = 0) ↔
        ∃ (s : Finset Γ) (b : Γ → K),
          s.card ≤ (Module.finrank K V) ^ 2 + 1 ∧
          (∑ g ∈ s, b g) = 1 ∧
          (∑ g ∈ s, b g • ρ g) = 0)) := by
  classical
  intro K Γ V _ _ _ _ _ ρ
  constructor
  · intro h
    let e := Module.finBasis K V
    obtain ⟨F,hF,h0⟩ := maKill ρ (maOrbit ρ h) (Finset.univ.image e)
    have he : F = 0 := by
      apply e.ext
      intro i
      exact h0 (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    rw [he] at hF
    obtain ⟨s,b,hs,hb⟩ := maSparse (K := K) (fun g => (ρ g,(1 : K))) _ hF
    refine ⟨s,b,?_,?_,?_⟩
    · simpa [Module.finrank_prod, Module.finrank_linearMap, Module.End, sq] using hs
    · simpa using congrArg (LinearMap.snd K (Module.End K V) K) hb
    · simpa using congrArg (LinearMap.fst K (Module.End K V) K) hb
  · rintro ⟨s,b,_,hs,hb⟩ U _ f hf v hv
    calc
      f v = (∑ g ∈ s, b g) • f v := by rw [hs, one_smul]
      _ = f ((∑ g ∈ s, b g • ρ g) v) := by
        rw [Finset.sum_smul, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [LinearMap.smul_apply, map_smul, hf g v hv]
      _ = 0 := by rw [hb, LinearMap.zero_apply, map_zero]

