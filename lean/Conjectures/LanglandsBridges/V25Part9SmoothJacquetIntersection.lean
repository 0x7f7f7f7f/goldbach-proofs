import Mathlib

theorem Conjectures.LanglandsBridges.V25Part9SmoothJacquetIntersection : (by
  classical
  exact
    ∀ (N V : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ N V)
      (ψ : N →* ℂˣ) (U : Submodule ℂ V),
      (∀ F : Finset N, ∃ K : Subgroup N, IsCompact (K : Set N) ∧ ∀ g ∈ F, g ∈ K) →
      (∀ v, IsLocallyConstant (fun g => ρ g v)) → IsLocallyConstant ψ →
      (∀ g x, x ∈ U → ρ g x ∈ U) →
      let R := fun W : Submodule ℂ V => Submodule.span ℂ
        {v : V | ∃ g : N, ∃ x ∈ W, v = ρ g x - (ψ g).val • x}
      U ⊓ R ⊤ = R U ∧
      ∀ x ∈ U, x ∈ R ⊤ →
        ∃ K : Subgroup N, IsCompact (K : Set N) ∧
          ∃ F : Finset K, F.Nonempty ∧
            (∑ g ∈ F, ((ψ g.val)⁻¹).val • ρ g.val x) = 0) := by
  classical
  intro N V _ _ _ _ _ ρ ψ U hk hl hp hu R
  let T := fun g : N => (ψ g).val⁻¹ • ρ g
  have ht (a b : N) (x) : T (a*b) x = T a (T b x) := by
    simp [T,map_mul,← mul_smul,mul_comm]
  have aux (x) (hx : x ∈ R ⊤) : ∃ s : Finset N, ∃ t : Finset V,
      ∀ L : V →ₗ[ℂ] V, (∀ g ∈ s, ∀ v ∈ t, L (T g v) = L v) → L x = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,v,_,rfl⟩ := hx
      refine ⟨{g},{v},fun L h => ?_⟩
      have e := h g (by simp) v (by simp)
      rw [map_sub,map_smul,sub_eq_zero,← e]
      simp [T,← mul_smul]
    | zero => exact ⟨∅,∅,fun L _ => map_zero L⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨s,t,h⟩ := h1
      obtain ⟨a,b,f⟩ := h2
      exact ⟨s ∪ a,t ∪ b,fun L he => by
        rw [map_add,h L (fun g hg v hv => he g (by simp [hg]) v (by simp [hv])),
          f L (fun g hg v hv => he g (by simp [hg]) v (by simp [hv]))];simp⟩
    | smul c x _ h =>
      obtain ⟨s,t,h⟩ := h
      exact ⟨s,t,fun L he => by rw [map_smul,h L he,smul_zero]⟩
  have avg (x) (hx : x ∈ R ⊤) : ∃ K : Subgroup N, IsCompact (K : Set N) ∧
      ∃ F : Finset K, F.Nonempty ∧ (∑ g ∈ F, T g.val x) = 0 := by
    obtain ⟨s,t,he⟩ := aux x hx
    obtain ⟨K,hc,hs⟩ := hk s
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc
    let O := fun v => Set.range (fun g : K => T g.val v)
    have ho (v) : (O v).Finite := by
      have h1 := ((hl v).comp_continuous (continuous_subtype_val : Continuous (fun x : K => x.val))).range_finite
      have h2 := (hp.comp_continuous (continuous_subtype_val : Continuous (fun x : K => x.val))).range_finite
      apply ((h2.prod h1).image (fun p => p.1.val⁻¹ • p.2)).subset
      rintro _ ⟨g,rfl⟩
      exact ⟨(ψ g.val,ρ g.val v),⟨⟨g,rfl⟩,⟨g,rfl⟩⟩,rfl⟩
    have hfin (v) : Finite (O v) := (ho v).to_subtype
    let B := ∀ v : t, O v → O v
    let f (g : K) : B := fun v y => ⟨T g.val y.val,by
      obtain ⟨a,ha⟩ := y.property
      exact ⟨g*a,by change T (g.val*a.val) _ = _;rw [ht]; exact congrArg _ ha⟩⟩
    let Y := Set.range f
    haveI : Finite Y := inferInstanceAs (Finite (Set.range f))
    letI := Fintype.ofFinite Y
    choose r hr using (fun y : Y => y.property)
    have hin : Function.Injective r := fun i j h => Subtype.ext (by rw [← hr,← hr,h])
    let F := Finset.univ.image r
    refine ⟨K,hc,F,⟨r ⟨f 1,1,rfl⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩,?_⟩
    let L := ∑ g ∈ F, T g.val
    have hL (z) : L z = ∑ g ∈ F, T g.val z := LinearMap.sum_apply _ _ _
    rw [← hL]
    apply he
    intro g hg v hv
    let a : K := ⟨g,hs g hg⟩
    have mul (i j k : K) (h : f i = f j) : f (i*k) = f (j*k) := by
      funext z y
      apply Subtype.ext
      change T (i.val*k.val) y.val = T (j.val*k.val) y.val
      rw [ht,ht]
      exact congrArg Subtype.val (congrFun (congrFun h z) (f k z y))
    let e : Y ≃ Y :=
      { toFun := fun y => ⟨_,r y*a,rfl⟩
        invFun := fun y => ⟨_,r y*a⁻¹,rfl⟩
        left_inv := fun y => Subtype.ext (by
          have hh := mul _ (r y*a) a⁻¹ (hr ⟨_,r y*a,rfl⟩)
          simpa [hr] using hh)
        right_inv := fun y => Subtype.ext (by
          have hh := mul _ (r y*a⁻¹) a (hr ⟨_,r y*a⁻¹,rfl⟩)
          simpa [hr] using hh) }
    rw [hL,hL, Finset.sum_image hin.injOn,Finset.sum_image hin.injOn]
    apply Fintype.sum_equiv e
    intro i
    have h : f (r (e i)) = f (r i*a) := hr _
    have hvo : v ∈ O v := ⟨1,by simp [T]⟩
    rw [← ht]
    exact congrArg (fun b : B => (b ⟨v,hv⟩ ⟨v,hvo⟩).val) h.symm
  refine ⟨le_antisymm ?_ ?_,fun x _ hx => by simpa [T] using avg x hx⟩
  · rintro x ⟨hx,h⟩
    obtain ⟨K,_,F,hF,he⟩ := avg x h
    have hh (g : K) : T g.val x - x ∈ R U := by
      have h1 : ρ g.val x - (ψ g.val).val • x ∈ R U := Submodule.subset_span ⟨_,_,hx,rfl⟩
      simpa [T,smul_sub,← mul_smul] using (R U).smul_mem (ψ g.val).val⁻¹ h1
    have hsum : ∑ g ∈ F, (T g.val x - x) ∈ R U := (R U).sum_mem (fun g _ => hh g)
    rw [Finset.sum_sub_distrib,he,zero_sub,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ] at hsum
    simpa [← mul_smul,hF.card_pos.ne'] using (R U).smul_mem (F.card : ℂ)⁻¹ ((R U).neg_mem hsum)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,x,hx,rfl⟩
    exact ⟨U.sub_mem (hu _ _ hx) (U.smul_mem _ hx),Submodule.subset_span ⟨g,x,trivial,rfl⟩⟩
