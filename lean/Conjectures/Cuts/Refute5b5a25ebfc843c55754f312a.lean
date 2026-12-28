import Mathlib

open Set MeasureTheory Filter Topology
set_option maxHeartbeats 1200000 in

theorem Conjectures.Cuts.Refute5b5a25ebfc843c55754f312a : ¬ (by
  classical
  exact ((∀ (r d : ℕ) (V : Submodule ℚ (Fin r → ℚ)), Module.finrank ℚ V ≤ d →
      ∃ J : Finset (Fin r), J.card ≤ d ∧
        ∀ x ∈ V, ∀ y ∈ V, (∀ j ∈ J, x j=y j) → x=y) ∧
    (∀ (T G : Type) [CommGroup T] [Group G] [TopologicalSpace T]
      [IsTopologicalGroup T] [MeasurableSpace T] [BorelSpace T]
      (μ : MeasureTheory.Measure T) [μ.IsHaarMeasure]
      (K Λ : Subgroup T) (i : T →* G) (h : G) (A : Set G)
      (r d L : ℕ) (root : Λ → Fin r → ℤ)
      (V : Submodule ℚ (Fin r → ℚ)),
      let E := {s:T | i s*h ∈ A}
      let S := {c:Λ | ∃ k ∈ K, c.val⁻¹*k ∈ E}
      μ (K:Set T)=1 → Function.Injective root → Module.finrank ℚ V ≤ d →
      (∀ c, (fun j => (root c j:ℚ)) ∈ V) →
      (∀ k ∈ K, ∃ c:Λ, i c.val*(i k*h) ∈ A) →
      (∀ c b:Λ, ∀ k ∈ K, ∀ l ∈ K, ∀ u ∈ A, ∀ v ∈ A,
        i (c.val⁻¹*b.val*k*l⁻¹)=u*v⁻¹ → ∀ j, |root c j-root b j| ≤ (L:ℤ)) →
      (K:Set T) ⊆ ⋃ c ∈ S, (fun e => c.val*e) '' E ∧
      S.Finite ∧ S.ncard ≤ (2*L+1)^d ∧
      1 ≤ (((2*L+1)^d:ℕ):ENNReal)*μ E) ∧
    (∀ (Q G : Type) [MeasurableSpace Q] [MeasurableSpace G]
      (ν : MeasureTheory.Measure Q) (μ : MeasureTheory.Measure G)
      (f : Q → ℂ) (F : G → ℂ) (A : Set G) (vol : Q → ℝ) (C : ℝ),
      0 < C → MeasureTheory.IntegrableOn (fun g => ‖F g‖) A μ →
      MeasureTheory.AEStronglyMeasurable f ν →
      MeasureTheory.Integrable (fun y => vol y*‖f y‖) ν →
      (∀ y, f y ≠ 0 → 1 ≤ C*vol y) →
      (∫ g in A, ‖F g‖ ∂μ)=(∫ y, vol y*‖f y‖ ∂ν) →
      MeasureTheory.Integrable f ν ∧ ‖∫ y, f y ∂ν‖ ≤ C*(∫ g in A, ‖F g‖ ∂μ)) ∧
    (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      [MeasureTheory.IsFiniteMeasure μ] (v:X → ℤ) (d:ℕ) (F : X → ℂ) (g:X → ℝ)
      (q B κ σ δ ε : ℝ),
      let S := fun k:ℕ => {x | v x = (k:ℤ)}
      1<q → 0<B → 0<κ → 0≤σ → 0≤δ → 0≤ε → δ+σ*ε<κ →
      Measurable v → Measurable F → MeasureTheory.Integrable g μ →
      (∀ x, 0 ≤ g x) →
      (∀ n:ℕ, (∫ x in S n, g x ∂μ) ≤ B*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))) →
      (∀ n:ℕ, ∀ x, v x ≤ (n:ℤ) → g x ≤ B*(1+(n:ℝ))^d*q^(σ*n) ∧
        ‖F x‖ ≤ B*(1+(n:ℝ))^d*g x) →
      let W := fun x => ‖F x‖^(1+ε)*q^(δ*v x)
      MeasureTheory.Integrable W μ ∧ ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
        (∫ x in S n, ‖F x‖ ∂μ) ≤ C*(1+(n:ℝ))^(2*d)*q^(-κ*(n:ℝ)) ∧
        (∫ x in {x | (n:ℤ) ≤ v x}, W x ∂μ) ≤
          C*(1+(n:ℝ))^(2*(d:ℝ)*(1+ε))*q^(-(κ-δ-σ*ε)*(n:ℝ))) ∧
    (∀ (G T Q : Type) [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace Q]
      [MeasurableSpace Q] (ν : MeasureTheory.Measure Q)
      (π : G × T → G) (g : G) (x : T) (K : Set Q) (V : Set T)
      (Ω : G → ℂ) (f : T × Q → ℂ),
      IsOpen V → x ∈ V → IsCompact K →
      (∀ U:Set T, IsOpen U → x ∈ U → ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧
        O ⊆ π '' (Set.univ ×ˢ U)) →
      (∀ y ∈ V, ∀ h, Ω (π (h,y)) = ∫ z in K, f (y,z) ∂ν) →
      (∀ z ∈ K, ∃ U:Set (T × Q), IsOpen U ∧ (x,z) ∈ U ∧ ∀ u ∈ U, f u=f (x,z)) →
      ∃ O:Set G, IsOpen O ∧ π (g,x) ∈ O ∧ ∀ p ∈ O, Ω p=Ω (π (g,x))) ∧
    ∀ (Y Z : Type) [MeasurableSpace Y] [MeasurableSpace Z]
      (μ : MeasureTheory.Measure Y) (ν : MeasureTheory.Measure Z)
      (r : ℕ) (s : Fin r → Z → Y) (f:Y → ℂ) (g:Z → ℂ),
      0<r → (∀ i z, f (s i z) = g z) →
      (∫ y, f y ∂μ)=(∫ z, ∑ i, f (s i z) ∂ν) →
      (∫ z, g z ∂ν)=(∫ y, f y ∂μ)/(r:ℂ) ∧
      ‖∫ z, g z ∂ν‖ ≤ ‖∫ y, f y ∂μ‖ ∧
      (r=1 → (∫ z, g z ∂ν)=(∫ y, f y ∂μ)))) := by
  classical
  intro claim
  letI : MeasurableSpace Bool := ⊥
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  let K : Set Bool := {true}
  let ν : Measure Bool := Measure.dirac true
  let f : ℝ × Bool → ℂ := fun u => if u.1 = 0 ∨ u.2 = true then 1 else 0
  let Ω := fun y : ℝ => ∫ z in K,f (y,z) ∂ν
  have mk : ν K = 1 := Measure.dirac_apply_of_mem (show true ∈ K from rfl)
  have eq : Ω 0 = 1 := by
    have h (z) : f (0,z) = 1 := by simp [f]
    unfold Ω
    simp only [h,setIntegral_const,Measure.real,mk,ENNReal.toReal_one,one_smul]
  have zero (y : ℝ) (h : y ≠ 0) : Ω y = 0 := by
    apply integral_undef
    intro e
    let F := fun z => f (y,z)
    have hm : AEStronglyMeasurable F (ν.restrict K) := e.aestronglyMeasurable
    have null : ν.restrict K {z | ¬ F z = hm.mk F z} = 0 := ae_iff.mp hm.ae_eq_mk
    obtain ⟨S,sub,ms,s0⟩ := exists_measurable_superset_of_null null
    have empty : S = ∅ := by
      rcases MeasurableSpace.measurableSet_bot_iff.mp ms with a|a
      · exact a
      · rw [a,Measure.restrict_apply_univ,mk] at s0
        exact (one_ne_zero s0).elim
    have fe (z) : F z = hm.mk F z := by
      by_contra ne
      have hz : z ∈ S := sub ne
      simp [empty] at hz
    have fm : Measurable F := by
      rw [funext fe]; exact hm.stronglyMeasurable_mk.measurable
    have t := MeasurableSpace.measurableSet_bot_iff.mp (fm (measurableSet_singleton (1:ℂ)))
    rcases t with t|t
    · have b : true ∈ F ⁻¹' {1} := by simp [F,f]
      simp [t] at b
    · have b : false ∈ F ⁻¹' {1} := by rw [t];exact mem_univ _
      simp [F,f,h] at b
  have g := claim.2.2.2.2.1 ℝ ℝ Bool ν (fun t => t.2) 0 0 K univ Ω f
    isOpen_univ (mem_univ _) isCompact_singleton
    (fun U u mu => ⟨U,u,mu,fun y hy => ⟨(0,y),⟨mem_univ _,hy⟩,rfl⟩⟩)
    (fun _ _ _ => rfl) (by
      intro z hz
      change z = true at hz
      subst z
      refine ⟨Prod.snd ⁻¹' ({true}:Set Bool),(isOpen_discrete _).preimage continuous_snd,rfl,?_⟩
      intro u hu
      change u.2 = true at hu
      simp [f,hu])
  obtain ⟨O,op,mem,con⟩ := g
  obtain ⟨r,rp,bs⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (show (0:ℝ) ∈ O from mem))
  have val : Ω (r/2) = Ω 0 := con _ (bs (by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity)];linarith))
  rw [zero _ (by positivity),eq] at val
  exact zero_ne_one val

