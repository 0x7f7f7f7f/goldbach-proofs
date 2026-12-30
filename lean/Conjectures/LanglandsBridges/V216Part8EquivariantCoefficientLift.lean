import Mathlib

theorem Conjectures.LanglandsBridges.V216Part8EquivariantCoefficientLift : (by
  classical
  exact
    ∀ (G V M : Type) [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G V)
      (σ : Representation ℂ G M) (a : V →ₗ[ℂ] ℂ) (q : M →ₗ[ℂ] (G → ℂ)),
      let stable := fun U : Submodule ℂ M => ∀ g : G, ∀ m ∈ U, σ g m ∈ U
      (∀ g m h, q (σ g m) h = q m (g⁻¹ * h)) →
      (∀ m, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g => σ g m))) →
      (∀ U W : Submodule ℂ M, U ≤ W → stable U → stable W → FiniteDimensional ℂ W →
        ∃ L : Submodule ℂ M, stable L ∧ Disjoint U L ∧ U ⊔ L = W) →
      (∀ v, ∃ m, ∀ h, q m h = a (ρ h⁻¹ v)) →
      ∃ (T : V →ₗ[ℂ] M) (W : Submodule ℂ M),
        stable W ∧ FiniteDimensional ℂ W ∧ LinearMap.range T ≤ W ∧
        (∀ g v, T (ρ g v) = σ g (T v)) ∧ ∀ v h, q (T v) h = a (ρ h⁻¹ v)) := by
  classical
  intro G V M _ _ _ _ _ _ ρ σ a q stable hq hfin hcompl hlift
  let Sp : M → Submodule ℂ M := fun m => Submodule.span ℂ (Set.range fun g => σ g m)
  let b := Module.finBasis ℂ V
  choose l hl using hlift
  let W : Submodule ℂ M := ⨆ i, Sp (l (b i))
  have hSpst : ∀ m, stable (Sp m) := by
    intro m g
    change Sp m ≤ (Sp m).comap (σ g)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    change σ g (σ h m) ∈ Sp m
    have e : σ g (σ h m) = σ (g * h) m := by rw [map_mul]; rfl
    rw [e]
    exact Submodule.subset_span ⟨g * h, rfl⟩
  have hWst : stable W := by
    intro g
    change W ≤ W.comap (σ g)
    exact iSup_le fun i => fun x hx => (le_iSup (fun i => Sp (l (b i))) i) (hSpst _ g x hx)
  haveI hWfin : FiniteDimensional ℂ W := by
    haveI : ∀ i, FiniteDimensional ℂ (Sp (l (b i))) := fun i => hfin _
    exact Submodule.finiteDimensional_iSup _
  let U : Submodule ℂ M := W ⊓ LinearMap.ker q
  have hUst : stable U := by
    intro g m hm
    refine ⟨hWst g m hm.1, ?_⟩
    change q (σ g m) = 0
    funext h
    rw [hq, show q m = 0 from hm.2]
    rfl
  obtain ⟨L, hLst, hdis, hsup⟩ := hcompl U W inf_le_left hUst hWst hWfin
  have hLW : L ≤ W := hsup ▸ le_sup_right
  have hinj : ∀ x ∈ L, ∀ y ∈ L, q x = q y → x = y := by
    intro x hx y hy hxy
    have h1 : x - y ∈ L := L.sub_mem hx hy
    have h2 : x - y ∈ U := ⟨hLW h1, by change q (x - y) = 0; rw [map_sub, hxy, sub_self]⟩
    exact sub_eq_zero.1 ((Submodule.disjoint_def.1 hdis) _ h2 h1)
  let c : V →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun h => a.comp (ρ h⁻¹)
  have hc : ∀ v h, c v h = a (ρ h⁻¹ v) := fun v h => rfl
  have hcov : ∀ v, ∃ x ∈ L, q x = c v := by
    have h1 : (⊤ : Submodule ℂ V) ≤ (L.map q).comap c := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h2 : l (b i) ∈ W := (le_iSup (fun i => Sp (l (b i))) i) (Submodule.subset_span ⟨1, by
        change σ 1 _ = _
        rw [map_one]
        rfl⟩)
      rw [← hsup] at h2
      obtain ⟨u, hu, x, hx, hux⟩ := Submodule.mem_sup.1 h2
      refine ⟨x, hx, ?_⟩
      have h3 : q (l (b i)) = q x := by
        rw [← hux, map_add, show q u = 0 from hu.2, zero_add]
      rw [← h3]
      exact funext fun h => hl _ h
    exact fun v => h1 (x := v) Submodule.mem_top
  choose t ht1 ht2 using hcov
  let T : V →ₗ[ℂ] M :=
    { toFun := t
      map_add' := fun x y => hinj _ (ht1 _) _ (L.add_mem (ht1 _) (ht1 _)) (by rw [ht2, map_add, map_add, ht2, ht2])
      map_smul' := fun r x => hinj _ (ht1 _) _ (L.smul_mem _ (ht1 _)) (by rw [ht2, map_smul, RingHom.id_apply, map_smul, ht2]) }
  have hT : ∀ v, T v = t v := fun v => rfl
  refine ⟨T, W, hWst, hWfin, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hLW (ht1 v)
  · intro g v
    refine hinj _ (ht1 _) _ (hLst g _ (ht1 v)) ?_
    rw [ht2]
    funext h
    rw [hq, hT, ht2, hc, hc, mul_inv_rev, inv_inv, map_mul]
    rfl
  · intro v h
    rw [hT, ht2, hc]
