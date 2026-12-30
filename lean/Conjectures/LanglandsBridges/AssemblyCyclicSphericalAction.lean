import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyCyclicSphericalAction : (by
  classical
  exact
    ∀ (G H V : Type) [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [T2Space H] [AddCommGroup V] [Module ℂ V]
      (ι : H →* G) (π : Representation ℂ G V) (L : Subgroup H) (x : V),
      IsCompact (L : Set H) → (∀ z, IsLocallyConstant fun k : L => π (ι k) z) →
      (∀ k ∈ L, π (ι k) x = x) →
      Submodule.span ℂ (Set.range fun g => π g x) = ⊤ →
      (∀ g, ∃ (h : H) (c : G), g = ι h * c ∧ ∀ k, Commute c (ι k)) →
      (∀ h : H, ∃ (n : ℕ) (p : Fin n → H) (a : ℂ),
        ((∀ z, z ∈ DoubleCoset.doubleCoset h L L ↔ ∃ j, (p j)⁻¹ * z ∈ L) ∧
        (∀ j k, (p j)⁻¹ * p k ∈ L → j = k)) ∧ ∑ i, π (ι (p i)) x = a • x) →
      ∀ (n : ℕ) (p : Fin n → H) (a : ℂ), (∑ i, π (ι (p i)) x = a • x) →
        ∀ y : V, (∀ k ∈ L, π (ι k) y = y) → ∑ i, π (ι (p i)) y = a • y) := by
  classical
  intro G H V _ _ _ _ _ _ _ ι π L x hL hlc hx hcyc hfac hcos n p a hpa y hy
  have hmul : ∀ g g' z, π (g * g') z = π g (π g' z) := by
    intro g g' z
    rw [map_mul]
    rfl
  let K : Submodule ℂ V := Submodule.span ℂ {z | ∃ k ∈ L, ∃ v : V, z = π (ι k) v - v}
  let W : Submodule ℂ V := Submodule.span ℂ {z | ∃ c : G, (∀ k, Commute c (ι k)) ∧ z = π c x}
  have hWfix : ∀ z ∈ W, ∀ k ∈ L, π (ι k) z = z := by
    intro z hz k hk
    refine Submodule.span_induction (p := fun z _ => π (ι k) z = z) ?_ (map_zero _) ?_ ?_ hz
    · rintro z ⟨c, hc, rfl⟩
      rw [← hmul, ← (hc k).eq, hmul, hx k hk]
    · intro u v _ _ hu hv
      rw [map_add, hu, hv]
    · intro r u _ hu
      rw [map_smul, hu]
  have hWT : ∀ z ∈ W, ∑ i, π (ι (p i)) z = a • z := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ∑ i, π (ι (p i)) z = a • z) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨c, hc, rfl⟩
      rw [← map_smul, ← hpa, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hmul, ← hmul, (hc (p i)).eq]
    · rw [smul_zero]
      exact Finset.sum_eq_zero fun i _ => map_zero _
    · intro u v _ _ hu hv
      rw [smul_add, ← hu, ← hv, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => map_add _ _ _
    · intro r u _ hu
      rw [smul_comm, ← hu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hred : ∀ z ∈ Submodule.span ℂ (Set.range fun g => π g x), ∃ w ∈ W, z - w ∈ K := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ∃ w ∈ W, z - w ∈ K) ?_ ?_ ?_ ?_ hz
    · rintro z ⟨g, rfl⟩
      obtain ⟨h, c, hg, hc⟩ := hfac g
      obtain ⟨m, q, b, ⟨hq1, hq2⟩, hqb⟩ := hcos h
      have hgx : π g x = π c (π (ι h) x) := by
        rw [hg, ← (hc h).eq, hmul]
      have hm : (m : ℂ) ≠ 0 := by
        have h1 : h ∈ DoubleCoset.doubleCoset h (L : Set H) (L : Set H) :=
          DoubleCoset.mem_doubleCoset.2 ⟨1, L.one_mem, 1, L.one_mem, by rw [one_mul, mul_one]⟩
        obtain ⟨j, _⟩ := (hq1 h).1 h1
        have h2 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        exact Nat.cast_ne_zero.2 h2.ne'
      have hj : ∀ j, π c (π (ι (q j)) x) - π c (π (ι h) x) ∈ K := by
        intro j
        have h1 : q j ∈ DoubleCoset.doubleCoset h (L : Set H) (L : Set H) :=
          (hq1 _).2 ⟨j, by rw [inv_mul_cancel]; exact L.one_mem⟩
        obtain ⟨k, hk, k', hk', he⟩ := DoubleCoset.mem_doubleCoset.1 h1
        refine Submodule.subset_span ⟨k, hk, π c (π (ι h) x), ?_⟩
        rw [he, map_mul ι, map_mul ι, hmul, hmul, hx k' hk', ← hmul c, (hc k).eq, hmul]
      have hsum := K.sum_mem (t := Finset.univ) fun j _ => hj j
      rw [Finset.sum_sub_distrib, ← map_sum, hqb, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ] at hsum
      refine ⟨((m : ℂ)⁻¹ * b) • π c x, W.smul_mem _ (Submodule.subset_span ⟨c, hc, rfl⟩), ?_⟩
      have h3 := K.smul_mem (-(m : ℂ)⁻¹) hsum
      have h4 : -(m : ℂ)⁻¹ • (b • π c x - (m : ℂ) • π c (π (ι h) x)) = π g x - ((m : ℂ)⁻¹ * b) • π c x := by
        rw [hgx, smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, inv_mul_cancel₀ hm, neg_smul, neg_smul, one_smul]
        abel
      rw [h4] at h3
      exact h3
    · exact ⟨0, W.zero_mem, by rw [sub_zero]; exact K.zero_mem⟩
    · rintro u v _ _ ⟨w, hw, hw'⟩ ⟨w2, hw2, hw2'⟩
      refine ⟨w + w2, W.add_mem hw hw2, ?_⟩
      rw [add_sub_add_comm]
      exact K.add_mem hw' hw2'
    · rintro r u _ ⟨w, hw, hw'⟩
      refine ⟨r • w, W.smul_mem r hw, ?_⟩
      rw [← smul_sub]
      exact K.smul_mem r hw'
  have hK : ∀ z ∈ K, (∀ k ∈ L, π (ι k) z = z) → z = 0 := by
    intro z hz hfix
    refine (Module.forall_dual_apply_eq_zero_iff ℂ z).1 fun l => ?_
    haveI : CompactSpace L := isCompact_iff_compactSpace.1 hL
    letI : MeasurableSpace L := borel L
    haveI : BorelSpace L := ⟨rfl⟩
    let μ : MeasureTheory.Measure L := MeasureTheory.Measure.haar
    let f : V → L → ℂ := fun v k => l (π (ι ((k⁻¹ : L) : H)) v)
    have hf : ∀ v, MeasureTheory.Integrable (f v) μ := by
      intro v
      have h1 : IsLocallyConstant (f v) := ((hlc v).comp l).comp_continuous continuous_inv
      exact h1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero : ∫ k, f z k ∂μ = 0 := by
      refine Submodule.span_induction (p := fun z _ => ∫ k, f z k ∂μ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨k0, hk0, v, rfl⟩
        have h1 : f (π (ι k0) v - v) = fun k => f v ((⟨k0, hk0⟩ : L)⁻¹ * k) - f v k := by
          funext k
          change l (π _ (π (ι k0) v - v)) = l (π _ v) - l (π _ v)
          rw [map_sub, map_sub, ← hmul, ← map_mul, mul_inv_rev, inv_inv]
          rfl
        rw [h1, MeasureTheory.integral_sub ((hf v).comp_mul_left _) (hf v), MeasureTheory.integral_mul_left_eq_self, sub_self]
      · have h1 : f 0 = fun _ => 0 := by
          funext k
          change l (π _ 0) = 0
          rw [map_zero, map_zero]
        rw [h1, MeasureTheory.integral_zero]
      · intro u v _ _ hu hv
        have h1 : f (u + v) = fun k => f u k + f v k := by
          funext k
          change l (π _ (u + v)) = l (π _ u) + l (π _ v)
          rw [map_add, map_add]
        rw [h1, MeasureTheory.integral_add (hf u) (hf v), hu, hv, zero_add]
      · intro r u _ hu
        have h1 : f (r • u) = fun k => r * f u k := by
          funext k
          change l (π _ (r • u)) = r * l (π _ u)
          rw [map_smul, map_smul, smul_eq_mul]
        rw [h1, MeasureTheory.integral_const_mul, hu, mul_zero]
    have hconst : f z = fun _ => l z := by
      funext k
      change l (π _ z) = l z
      rw [hfix _ (k⁻¹).2]
    rw [hconst, MeasureTheory.integral_const] at hzero
    refine (smul_eq_zero.1 hzero).resolve_left ?_
    exact MeasureTheory.measureReal_univ_ne_zero
  obtain ⟨w, hw, hyw⟩ := hred y (by rw [hcyc]; exact Submodule.mem_top)
  have h0 := hK _ hyw (fun k hk => by rw [map_sub, hy k hk, hWfix w hw k hk])
  rw [sub_eq_zero.1 h0]
  exact hWT w hw
