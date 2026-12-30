import Mathlib

theorem Conjectures.LanglandsBridges.V29Part5TwistedFibreQuotient : (by
  classical
  exact
    ∀ (B R V : Type) [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
      [T2Space B] [Group R] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ R V)
      (β : Multiplicative B →* MulAut R) (χ : R →* ℂˣ)
      (S : Submodule ℂ (B → V)) (I : S →ₗ[ℂ] V),
      (∀ f, f ∈ S ↔ IsLocallyConstant f ∧ IsCompact (Function.support f)) →
      (∀ r v, IsLocallyConstant (fun b => ρ (β (Multiplicative.ofAdd b) r) v)) →
      (∀ r, IsLocallyConstant (fun b => χ (β (Multiplicative.ofAdd b) r))) →
      Function.Surjective I →
      (∀ (f : S) (b : B), ∃ g : S, (∀ x, g.val x = f.val (x+b)) ∧ I g = I f) →
      LinearMap.ker I = Submodule.span ℂ
        {g : S | ∃ (b : B) (f : S), ∀ x, g.val x = f.val (x+b) - f.val x} →
      (∀ v, ∀ U : Set B, IsCompact U → IsOpen U → U.Nonempty →
        ∃ f : S, f.val = U.indicator (fun _ => v) ∧
          ∃ a : ℂ, a ≠ 0 ∧ I f = a • v) →
      let W := Submodule.span ℂ {v : V | ∃ r w, v = ρ r w - (χ r).val • w}
      let L := Submodule.span ℂ {g : S |
        (∃ (b : B) (f : S), ∀ x, g.val x = f.val (x+b) - f.val x) ∨
        (∃ (r : R) (f : S), ∀ x, g.val x =
          ρ (β (Multiplicative.ofAdd x) r) (f.val x) - (χ (β (Multiplicative.ofAdd x) r)).val • (f.val x))}
      ∃ e : (S ⧸ L) ≃ₗ[ℂ] (V ⧸ W), ∀ f : S, e (L.mkQ f) = W.mkQ (I f)) := by
  classical
  intro B R V _ _ _ _ _ _ _ ρ β χ S I hS hρ hχ hI htr hker hind W L
  have fin : ∀ (Z : Type) (F : B → Z), IsLocallyConstant F → ∀ K : Set B, IsCompact K →
      (F '' K).Finite := by
    intro Z F hF K hK
    letI : TopologicalSpace Z := ⊥
    haveI : DiscreteTopology Z := ⟨rfl⟩
    exact isCompact_iff_finite.mp (hK.image hF.continuous)
  have hWL : ∀ v ∈ W, ∃ l ∈ L, I l = v := by
    have h1 : W ≤ L.map I := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨r, w, rfl⟩
      by_cases h0 : ∀ f : S, f = 0
      · obtain ⟨f, hf⟩ := hI (ρ r w - (χ r).val • w)
        exact ⟨0, L.zero_mem, by rw [← h0 f, hf]⟩
      · push Not at h0
        obtain ⟨f, hf⟩ := h0
        obtain ⟨b, hb⟩ : ∃ b, f.val b ≠ 0 := by
          by_contra h
          push Not at h
          exact hf (Subtype.ext (funext h))
        obtain ⟨g, hg, -⟩ := htr f b
        have hg0 : g.val 0 ≠ 0 := by rw [hg, zero_add]; exact hb
        have hgS := (hS g.val).mp g.2
        let F : B → V × V × ℂˣ := fun x => (g.val x, ρ (β (Multiplicative.ofAdd x) r) w,
          χ (β (Multiplicative.ofAdd x) r))
        have hF : IsLocallyConstant F := hgS.1.prodMk ((hρ r w).prodMk (hχ r))
        have hβ0 : β (Multiplicative.ofAdd (0:B)) r = r := by
          rw [ofAdd_zero, map_one]; rfl
        have hU := hF.isClopen_fiber (F 0)
        have hUc : IsCompact {x | F x = F 0} := by
          refine hgS.2.of_isClosed_subset hU.1 fun x hx => ?_
          have h2 : g.val x = g.val 0 := congrArg Prod.fst hx
          change g.val x ≠ 0
          rw [h2]; exact hg0
        obtain ⟨f1, hf1, -⟩ := hind w _ hUc hU.2 ⟨0, rfl⟩
        obtain ⟨f2, hf2, a, ha, hIa⟩ := hind (ρ r w - (χ r).val • w) _ hUc hU.2 ⟨0, rfl⟩
        have hmem : f2 ∈ L := by
          refine Submodule.subset_span (Or.inr ⟨r, f1, fun x => ?_⟩)
          rw [hf1, hf2]
          by_cases hx : F x = F 0
          · have h3 : ρ (β (Multiplicative.ofAdd x) r) w = ρ r w := by
              have : ρ (β (Multiplicative.ofAdd x) r) w =
                ρ (β (Multiplicative.ofAdd (0:B)) r) w := congrArg (fun z => z.2.1) hx
              rw [this, hβ0]
            have h4 : χ (β (Multiplicative.ofAdd x) r) = χ r := by
              have : χ (β (Multiplicative.ofAdd x) r) =
                χ (β (Multiplicative.ofAdd (0:B)) r) := congrArg (fun z => z.2.2) hx
              rw [this, hβ0]
            rw [Set.indicator_of_mem (show x ∈ {x | F x = F 0} from hx),
              Set.indicator_of_mem (show x ∈ {x | F x = F 0} from hx), h3, h4]
          · rw [Set.indicator_of_notMem (show x ∉ {x | F x = F 0} from hx),
              Set.indicator_of_notMem (show x ∉ {x | F x = F 0} from hx), map_zero, smul_zero,
              sub_zero]
        exact ⟨a⁻¹ • f2, L.smul_mem _ hmem, by rw [map_smul, hIa, inv_smul_smul₀ ha]⟩
    exact fun v hv => h1 hv
  have hLW : ∀ l ∈ L, I l ∈ W := by
    have h1 : L ≤ W.comap I := by
      refine Submodule.span_le.mpr ?_
      rintro g (⟨b, f, h⟩ | ⟨r, f, h⟩)
      · have h2 : g ∈ LinearMap.ker I := by
          rw [hker]; exact Submodule.subset_span ⟨b, f, h⟩
        change I g ∈ W
        rw [LinearMap.mem_ker.mp h2]; exact W.zero_mem
      · have hfS := (hS f.val).mp f.2
        let F : B → V × V × ℂˣ := fun x => (f.val x, ρ (β (Multiplicative.ofAdd x) r) (f.val x),
          χ (β (Multiplicative.ofAdd x) r))
        have h2 : IsLocallyConstant fun x => ρ (β (Multiplicative.ofAdd x) r) (f.val x) := by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro x
          filter_upwards [hfS.1.eventually_eq x, (hρ r (f.val x)).eventually_eq x] with y h3 h4
          rw [h3, h4]
        have hF : IsLocallyConstant F := hfS.1.prodMk (h2.prodMk (hχ r))
        have hfi := fin _ F hF _ hfS.2
        let wt : V × V × ℂˣ → V := fun c => c.2.1 - c.2.2.val • c.1
        have hne : ∀ c ∈ F '' Function.support f.val, c.1 ≠ 0 := by
          rintro c ⟨x, hx, rfl⟩; exact hx
        have ex : ∀ c, ∃ s : S, c ∈ F '' Function.support f.val →
            s.val = {x | F x = c}.indicator (fun _ => wt c) ∧ I s ∈ W := by
          intro c
          by_cases hc : c ∈ F '' Function.support f.val
          · have hU := hF.isClopen_fiber c
            have hUc : IsCompact {x | F x = c} := by
              refine hfS.2.of_isClosed_subset hU.1 fun x hx => ?_
              have h3 : f.val x = c.1 := congrArg Prod.fst hx
              change f.val x ≠ 0
              rw [h3]; exact hne c hc
            obtain ⟨x, hx, hxc⟩ := hc
            obtain ⟨s, hs, a, -, hIs⟩ := hind (wt c) _ hUc hU.2 ⟨x, hxc⟩
            refine ⟨s, fun _ => ⟨hs, ?_⟩⟩
            rw [hIs]
            refine W.smul_mem _ (Submodule.subset_span
              ⟨β (Multiplicative.ofAdd x) r, f.val x, ?_⟩)
            rw [← hxc]
          · exact ⟨0, fun h => absurd h hc⟩
        choose s hs using ex
        have hg : g = ∑ c ∈ hfi.toFinset, s c := by
          refine Subtype.ext (funext fun x => ?_)
          rw [Submodule.coe_sum, Finset.sum_apply, h x]
          have h5 : ∀ c ∈ hfi.toFinset, (s c).val x = if F x = c then wt c else 0 := by
            intro c hc
            rw [(hs c (hfi.mem_toFinset.mp hc)).1]
            by_cases hx : F x = c
            · rw [if_pos hx]; exact Set.indicator_of_mem (show x ∈ {x | F x = c} from hx) _
            · rw [if_neg hx]; exact Set.indicator_of_notMem (show x ∉ {x | F x = c} from hx) _
          rw [Finset.sum_congr rfl h5, Finset.sum_ite_eq]
          by_cases hx : F x ∈ hfi.toFinset
          · rw [if_pos hx]
          · rw [if_neg hx]
            have h6 : f.val x = 0 := by
              by_contra h7
              exact hx (hfi.mem_toFinset.mpr ⟨x, h7, rfl⟩)
            rw [h6, map_zero, smul_zero, sub_zero]
        change I g ∈ W
        rw [hg, map_sum]
        exact W.sum_mem fun c hc => (hs c (hfi.mem_toFinset.mp hc)).2
    exact fun l hl => h1 hl
  let q : S →ₗ[ℂ] (V ⧸ W) := W.mkQ.comp I
  have hq : Function.Surjective q := W.mkQ_surjective.comp hI
  have hLq : L = LinearMap.ker q := by
    ext f
    have h1 : f ∈ LinearMap.ker q ↔ I f ∈ W := by
      rw [LinearMap.mem_ker]; exact Submodule.Quotient.mk_eq_zero W
    rw [h1]
    refine ⟨hLW f, fun h => ?_⟩
    obtain ⟨l, hl, hlf⟩ := hWL _ h
    have h2 : f - l ∈ LinearMap.ker I := by rw [LinearMap.mem_ker, map_sub, hlf, sub_self]
    have h3 : LinearMap.ker I ≤ L := by
      rw [hker]; exact Submodule.span_mono fun g hg => Or.inl hg
    have h4 := L.add_mem (h3 h2) hl
    rwa [sub_add_cancel] at h4
  exact ⟨(Submodule.quotEquivOfEq L _ hLq).trans (q.quotKerEquivOfSurjective hq), fun f => rfl⟩
