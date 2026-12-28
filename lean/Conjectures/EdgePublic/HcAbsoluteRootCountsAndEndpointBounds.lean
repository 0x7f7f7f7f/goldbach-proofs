import Mathlib

theorem Conjectures.EdgePublic.HcAbsoluteRootCountsAndEndpointBounds : (by
  classical
  exact ((∀ (I:Type) [Fintype I] [Nonempty I] (r d:I → ℕ),
      (∀ i, 0<r i ∧ 0<d i) →
      let c:=fun i => (d i:ℝ)/r i
      ∃! h:ℝ, (∀ i,c i≤h) ∧ (∃ i,c i=h) ∧
        1≤(Set.ncard {i | c i=h}) ∧ 1/2<(1/2+1/h:ℝ) ∧
        2*(1/2+1/h)=1+2/h) ∧
    (∀ (X F:Type) [TopologicalSpace X] [MeasurableSpace X]
      [NontriviallyNormedField F] (μ:MeasureTheory.Measure X)
      (D:X → F) (v:X → WithTop ℤ) (θ:X → ℂ) (h q:ℝ) (a:ℕ),
      0<h → 1<q → 0<a →
      (∀ x, (v x=⊤ ↔ D x=0)) →
      (∀ x n, v x=(n:ℤ) → ‖D x‖=q^(-(n:ℝ))) →
      let l:ℝ:=1/2+1/h
      let B:=∀ C:Set X, IsCompact C → ∃ A:ℝ, 0<A ∧
        ∀ x∈C, D x≠0 → ‖θ x‖≤A*‖D x‖^(-(1:ℝ)/2)
      let V:=∀ C:Set X, IsCompact C → ∃ M:ℝ, 0<M ∧
        ∀ n:ℕ, μ (C ∩ {x | ((n:ℤ):WithTop ℤ)≤v x})≤
          ENNReal.ofReal (M*(1+(n:ℝ))^(a-1)*q^(-l*n))
      (B ↔ (∀ C:Set X, IsCompact C → ∃ A:ℝ, 0<A ∧
        ∀ x∈C, ‖θ x‖*Real.sqrt ‖D x‖≤A)) ∧
      (V ↔ (∀ C:Set X, IsCompact C → ∃ M:ℝ, 0<M ∧ ∀ n:ℕ,
        μ (C ∩ {x | ‖D x‖≤q^(-(n:ℝ))})≤
          ENNReal.ofReal (M*(1+(n:ℝ))^(a-1)*q^(-l*n)))) ∧
      (V → ∀ C:Set X, IsCompact C → μ (C ∩ {x | D x=0})=0) ∧
      (∀ C:Set X, μ C<⊤ →
        (∃ M:ℝ, 0<M ∧ ∀ t:ℝ, 2≤t →
          μ (C ∩ {x | t<‖θ x‖})≤
            ENNReal.ofReal (M*t^(-1-2/h)*(1+Real.log t)^(a-1))) →
        a=1 → ∃ M:ℝ, 0<M ∧ ∀ t:ℝ, 0<t →
          μ (C ∩ {x | t<‖θ x‖})≤ENNReal.ofReal (M*t^(-(2*l)))) ∧
      (∀ u δ:ℝ, 0≤u → (u/2+δ<l ↔ 0<l-u/2-δ)) ∧
      (∀ x, ‖θ x‖^(0:ℝ)=1)) ∧
    ∀ (X F:Type) [TopologicalSpace X] [Field F]
      (θ:X → ℂ) (roots:Fin 0 → X → F), Continuous θ →
      (∀ x:X, (∏ i,roots i x)=1) ∧
      ∀ C:Set X, IsCompact C → ∃ M:ℝ, ∀ x∈C, ‖θ x‖≤M)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro I _ _ r d hp c
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
    have hc : 0 < c i := div_pos (by exact_mod_cast (hp i).2) (by exact_mod_cast (hp i).1)
    refine ⟨c i, ⟨fun j => hi j (Finset.mem_univ j),⟨i,rfl⟩,
      (Set.ncard_pos (Set.toFinite _)).2 ⟨i,rfl⟩,by linarith [one_div_pos.mpr hc],by ring⟩, ?_⟩
    rintro y ⟨hy,⟨j,rfl⟩,_⟩
    exact le_antisymm (hi j (Finset.mem_univ _)) (hy i)
  · intro X F _ _ _ μ D v θ h q a hh hq _ hv hd l B V
    have hq0 : 0 < q := by linarith
    have hl : 0 < l := by unfold l; positivity
    have he (x : X) (hD : D x ≠ 0) (A : ℝ) :
        (‖θ x‖ ≤ A*‖D x‖^(-(1:ℝ)/2)) ↔ ‖θ x‖*Real.sqrt ‖D x‖ ≤ A := by
      rw [neg_div, Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hD))]
    refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,fun _ => Real.rpow_zero _⟩
    · intro hB C hC
      obtain ⟨A,hA,h⟩ := hB C hC
      refine ⟨A,hA,fun x hx => ?_⟩
      by_cases hx' : D x = 0
      · simpa [hx'] using hA.le
      exact (he x hx' A).1 (h x hx hx')
    · intro hB C hC
      obtain ⟨A,hA,h⟩ := hB C hC
      exact ⟨A,hA,fun x hx hx' => (he x hx' A).2 (h x hx)⟩
    · have hs (n : ℕ) : {x | ((n:ℤ):WithTop ℤ)≤v x} = {x | ‖D x‖≤q^(-(n:ℝ))} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        cases hx : v x using WithTop.recTopCoe with
        | top => rw [(hv x).1 hx,norm_zero]; exact iff_of_true le_top (by positivity)
        | coe k =>
          rw [hd x k hx, WithTop.coe_le_coe, Real.rpow_le_rpow_left_iff hq,neg_le_neg_iff]
          norm_cast
      unfold V
      simp_rw [hs]
    · intro hV C hC
      obtain ⟨M,hM,hm⟩ := hV C hC
      let r := q^(-l)
      have h0 : 0 < r := by unfold r; positivity
      have h1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
      have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (a-1) h0.le h1).comp
        (Filter.tendsto_add_atTop_nat 1)
      have ht' : Filter.Tendsto (fun n : ℕ => M*(1+(n:ℝ))^(a-1)*q^(-l*n))
          Filter.atTop (nhds 0) := by
        have heq (n : ℕ) : M*(1+(n:ℝ))^(a-1)*q^(-l*n) =
            (M/r) * (((n+1:ℕ):ℝ)^(a-1)*r^(n+1)) := by
          rw [Real.rpow_mul_natCast hq0.le, pow_succ, Nat.cast_add, Nat.cast_one, add_comm (n:ℝ) 1]
          change M * _ * r^n = _
          field_simp
        simp_rw [heq]
        simpa only [Function.comp_def,mul_zero] using ht.const_mul (M/r)
      apply le_antisymm _ zero_le
      have hu := ENNReal.tendsto_ofReal ht'
      rw [ENNReal.ofReal_zero] at hu
      apply ge_of_tendsto hu
      exact Filter.Eventually.of_forall fun n => (MeasureTheory.measure_mono
        (show C ∩ {x | D x=0} ⊆ C ∩ {x | ((n:ℤ):WithTop ℤ)≤v x} from fun x hx => ⟨hx.1,by rw [Set.mem_ofPred_eq,(hv x).2 hx.2];exact le_top⟩)).trans (hm n)
    · rintro C hC ⟨M,hM,hM'⟩ rfl
      let N := (μ C).toReal * 2^(2*l)
      refine ⟨max M N,lt_of_lt_of_le hM (le_max_left _ _),fun t ht => ?_⟩
      rcases le_total 2 t with ht'|ht'
      · apply (hM' t ht').trans
        rw [show -1-2/h = -(2*l) by unfold l;ring, Nat.sub_self,pow_zero,mul_one]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · apply (MeasureTheory.measure_mono Set.inter_subset_left).trans
        rw [← ENNReal.ofReal_toReal hC.ne]
        apply ENNReal.ofReal_le_ofReal
        have hu : (μ C).toReal = N*2^(-(2*l)) := by
          unfold N
          rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
        exact hu.le.trans (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_nonpos ht ht' (by linarith)) (by positivity)
          (hM.le.trans (le_max_left _ _)))
    · intro u δ _
      constructor <;> intro <;> linarith
  · intro X F _ _ θ roots hθ
    exact ⟨fun x => by simp,fun C hc => hc.exists_bound_of_continuousOn hθ.continuousOn⟩
