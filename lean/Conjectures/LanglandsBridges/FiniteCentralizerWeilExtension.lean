import Mathlib

open Filter Topology in
private theorem fwComm {P Γ E : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CommGroup Γ] [NormedField E] (d : P →* Γ)
    (W : Subgroup P) (w : W) (hw : d.ker ≤ W)
    (n : ℕ) (π : E) (v : Fin n → ℤ) (T : Matrix (Fin n) (Fin n) E)
    (ρ : W →* Matrix (Fin n) (Fin n) E)
    (hπ : 0 < ‖π‖) (hπ' : ‖π‖ < 1)
    (hwlim : Filter.Tendsto (fun m : ℕ => (w : P) ^ m.factorial) Filter.atTop (nhds 1))
    (hTlim : Filter.Tendsto (fun m : ℕ => T ^ m.factorial) Filter.atTop (nhds 1))
    (hcom : Commute (Matrix.diagonal (fun i => π ^ (v i))) T)
    (hrw : ρ w = Matrix.diagonal (fun i => π ^ (v i)) * T)
    (hker : Continuous (fun x : ↥(d.ker) => ρ ⟨x.1, hw x.2⟩)) :
    ∀ u : W, Commute (Matrix.diagonal (fun i => π ^ (v i))) (ρ u) := by
  intro u
  -- These commutators lie in the subgroup where continuity is known.
  let c (m : ℕ) : W := w ^ m.factorial * u * (w ^ m.factorial)⁻¹ * u⁻¹
  have hc (m : ℕ) : (c m : P) ∈ d.ker := by
    simp only [MonoidHom.mem_ker, c, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  let b (m : ℕ) : ↥d.ker := ⟨c m, hc m⟩
  have hb : Tendsto b atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    have hu : Tendsto (fun _ : ℕ => (u : P)) atTop (𝓝 u.val) := tendsto_const_nhds
    simpa only [b, c, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow,
      Subgroup.coe_one, one_mul, inv_one, mul_one, mul_inv_cancel] using
      (((hwlim.mul hu).mul hwlim.inv).mul hu.inv)
  have hcρ : Tendsto (fun m => ρ (c m)) atTop (𝓝 1) := by
    have h := (hker.tendsto (1 : ↥d.ker)).comp hb
    change Tendsto (fun m => ρ (c m)) atTop (𝓝 (ρ 1)) at h
    rwa [map_one] at h
  let R := Matrix.diagonal (fun i => π ^ (v i))
  let A (m : ℕ) := ρ (c m) * ρ u * T ^ m.factorial
  let B (m : ℕ) := T ^ m.factorial * ρ u
  have huρ : Tendsto (fun _ : ℕ => ρ u) atTop (𝓝 (ρ u)) := tendsto_const_nhds
  have hA : Tendsto A atTop (𝓝 (ρ u)) := by
    simpa only [one_mul, mul_one] using (hcρ.mul huρ).mul hTlim
  have hB : Tendsto B atTop (𝓝 (ρ u)) := by
    simpa only [one_mul] using hTlim.mul huρ
  have he (m : ℕ) : A m * R ^ m.factorial = R ^ m.factorial * B m := by
    have heq : ρ (c m) * ρ u * ρ (w ^ m.factorial) = ρ (w ^ m.factorial) * ρ u := by
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1
      unfold c
      group
    rw [map_pow, hrw, hcom.mul_pow] at heq
    unfold A B R
    rw [mul_assoc, ← (hcom.pow_pow m.factorial m.factorial).eq, heq, mul_assoc]
  -- If the powers have distinct valuations, their quotient contracts.
  have hπ0 := norm_pos_iff.mp hπ
  have decay (a b : ℤ) (hab : a < b) (f g : ℕ → E) (x : E)
      (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 x))
      (hfg : ∀ m : ℕ, f m * (π ^ a) ^ m.factorial = g m * (π ^ b) ^ m.factorial) :
      x = 0 := by
    have hq : ‖π ^ (b-a)‖ < 1 := by
      rw [norm_zpow]
      exact zpow_lt_one₀ hπ hπ' (sub_pos.mpr hab)
    have hfac : Tendsto Nat.factorial atTop atTop :=
      tendsto_atTop_mono Nat.self_le_factorial tendsto_id
    have hlim := hg.mul ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hfac)
    rw [mul_zero] at hlim
    refine tendsto_nhds_unique_of_eventuallyEq hf hlim (Eventually.of_forall fun m => ?_)
    change f m = g m * (π ^ (b-a)) ^ m.factorial
    rw [zpow_sub₀ hπ0, div_pow, ← mul_div_assoc, ← hfg,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (zpow_ne_zero _ hπ0))]
  change R * ρ u = ρ u * R
  ext i j
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) E => M i j) :=
    continuous_id.matrix_elem i j
  have ha : Tendsto (fun m => A m i j) atTop (𝓝 (ρ u i j)) := (hcont.tendsto _).comp hA
  have hb' : Tendsto (fun m => B m i j) atTop (𝓝 (ρ u i j)) := (hcont.tendsto _).comp hB
  have hij (m : ℕ) : A m i j * (π ^ v j) ^ m.factorial =
      B m i j * (π ^ v i) ^ m.factorial := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) (he m)
    simpa only [R, Matrix.diagonal_pow, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.pow_apply, mul_comm (B m i j)] using h
  unfold R
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rcases lt_trichotomy (v i) (v j) with h | h | h
  · rw [decay _ _ h _ _ _ hb' ha (fun m => (hij m).symm), mul_zero, zero_mul]
  · rw [h, mul_comm]
  · rw [decay _ _ h _ _ _ ha hb' hij, mul_zero, zero_mul]

private theorem fwExtend {P Γ Δ : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [CommGroup Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [T2Space Γ] [Group Δ] [Finite Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ]
    (d : P →* Γ) (s : Γ →* P) (δ : P →* Δ)
    (W : Subgroup P) (w : W) (hw : d.ker ≤ W)
    (hd : Continuous d) (hs : Continuous s) (hδ : Continuous δ)
    (hds : ∀ t, d (s t) = t) (hdense : Dense (W : Set P))
    (hsz : s (d (w : P)) = (w : P))
    (hcyc : ∀ v : W, ∃ j : ℤ, d (v : P) = d (w : P) ^ j)
    {E : Type} [NormedField E] [CharZero E] (n : ℕ)
    (eqs : Δ → Set (MvPolynomial (Fin n × Fin n) E))
    (ρ : W →* Matrix (Fin n) (Fin n) E)
    (f : Γ →* Matrix (Fin n) (Fin n) E) (hf : Continuous f) (hfz : f (d (w : P)) = ρ w)
    (hfib : ∀ u : W, ∀ p ∈ eqs (δ (u : P)),
      MvPolynomial.eval (fun ij : Fin n × Fin n => ρ u ij.1 ij.2) p = 0)
    (hker : Continuous (fun x : ↥(d.ker) => ρ ⟨x.1, hw x.2⟩)) :
    ∃! g : P →* Matrix (Fin n) (Fin n) E, Continuous g ∧
      (∀ u : W, g (u : P) = ρ u) ∧
      (∀ x : P, IsUnit (g x) ∧ ∀ p ∈ eqs (δ x),
        MvPolynomial.eval (fun ij : Fin n × Fin n => g x ij.1 ij.2) p = 0) := by
  classical
  let κ : P → d.ker := fun x => ⟨x * (s (d x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hds, mul_inv_cancel]⟩
  have hk : Continuous κ :=
    (continuous_id.mul (hs.comp hd).inv).subtype_mk _
  let c : P → W := fun x => ⟨(κ x).1, hw (κ x).2⟩
  let g := fun x : P => ρ (c x) * f (d x)
  have hg : Continuous g := (hker.comp hk).matrix_mul (hf.comp hd)
  have hW (v : W) : g (v : P) = ρ v := by
    obtain ⟨j, hj⟩ := hcyc v
    let H := (f.comp (d.comp W.subtype)).eqLocus ρ
    have hw' : w ∈ H := hfz
    have hp : f (d ((w ^ j : W) : P)) = ρ (w ^ j) := H.zpow_mem hw' j
    have h₁ : d (v : P) = d ((w ^ j : W) : P) := by
      rw [Subgroup.coe_zpow, map_zpow, hj]
    have h₂ : s (d (v : P)) = ((w ^ j : W) : P) := by
      rw [hj, map_zpow, hsz, Subgroup.coe_zpow]
    have h₃ : c (v : P) * w ^ j = v := by
      apply Subtype.ext
      change (v : P) * (s (d (v : P)))⁻¹ * ((w ^ j : W) : P) = (v : P)
      rw [h₂, inv_mul_cancel_right]
    change ρ (c (v : P)) * f (d (v : P)) = ρ v
    rw [h₁, hp, ← map_mul, h₃]
  have hmul (x y : P) : g (x*y) = g x * g y := by
    refine eqOn_closure₂ (s := (W : Set P)) (t := (W : Set P))
      (f := fun a b => g (a*b)) (g := fun a b => g a * g b) ?_
      (hg.comp continuous_mul) ((hg.comp continuous_fst).matrix_mul (hg.comp continuous_snd))
      x (hdense x) y (hdense y)
    intro a ha b hb
    let v : W := ⟨a, ha⟩
    let u : W := ⟨b, hb⟩
    change g ((v * u : W) : P) = g (v : P) * g (u : P)
    rw [hW, hW, hW, map_mul]
  let G : P →* Matrix (Fin n) (Fin n) E :=
    { toFun := g
      map_one' := (hW 1).trans (map_one ρ)
      map_mul' := hmul }
  refine ⟨G, ⟨hg, hW, ?_⟩, ?_⟩
  · intro x
    refine ⟨⟨G.toHomUnits x, rfl⟩, ?_⟩
    intro p hp
    let F := fun y : P => MvPolynomial.eval (fun ij : Fin n × Fin n => g y ij.1 ij.2) p
    have hF : Continuous F :=
      (MvPolynomial.continuous_eval p).comp (continuous_pi (fun ij => hg.matrix_elem ij.1 ij.2))
    let A := δ ⁻¹' {j | p ∉ eqs j}
    let B := {y : P | F y = 0}
    have hc : IsClosed (A ∪ B) :=
      ((isClosed_discrete _).preimage hδ).union (isClosed_eq hF continuous_const)
    have hsub : (W : Set P) ⊆ A ∪ B := by
      intro y hy
      by_cases hpy : p ∈ eqs (δ y)
      · right
        let v : W := ⟨y, hy⟩
        change MvPolynomial.eval (fun ij : Fin n × Fin n => g (v : P) ij.1 ij.2) p = 0
        rw [hW]
        exact hfib v p hpy
      · exact Or.inl hpy
    exact (closure_minimal hsub hc (hdense x)).resolve_left (fun h => h hp)
  · rintro H ⟨hH, hHW, _⟩
    apply DFunLike.coe_injective
    refine Continuous.ext_on hdense hH hg ?_
    intro x hx
    exact (hHW ⟨x, hx⟩).trans (hW ⟨x, hx⟩).symm

private theorem fwWeight {E : Type} [NormedField E] (π : E) (hπ : 0 < ‖π‖) (hπ' : ‖π‖ < 1)
    (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (c : ℤ → ℕ → E)
    (hlim : ∀ e : ℤ, ∀ a : ℕ, Filter.Tendsto (fun m : ℕ => c e (m.factorial + a))
      Filter.atTop (nhds (c e a)))
    (hzero : ∀ k : ℕ, ∑ e ∈ S, (π ^ e) ^ (N * k) * c e k = 0) :
    ∀ e ∈ S, ∀ k : ℕ, c e k = 0 := by
  have hπ0 : π ≠ 0 := norm_pos_iff.mp hπ
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert e S hmin ih =>
    have he : e ∉ S := fun h => (hmin e h).false
    let tail := fun k : ℕ => ∑ j ∈ S, π ^ ((j-e).toNat * (N*k)) * c j k
    have heq (k : ℕ) : c e k + tail k = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (N*k) (zpow_ne_zero e hπ0))
      rw [mul_zero,← hzero k,Finset.sum_insert he,mul_add]
      congr 1
      unfold tail
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hje := hmin j hj
      have hprod : (π^e) * (π^(j-e).toNat) = π^j := by
        rw [← zpow_natCast,← zpow_add₀ hπ0,show e+↑(j-e).toNat = j by omega]
      rw [← mul_assoc,pow_mul π (j-e).toNat (N*k),← mul_pow,hprod]
    have hz (a : ℕ) : c e a = 0 := by
      have htail : Filter.Tendsto (fun m : ℕ => tail (m.factorial + a))
          Filter.atTop (nhds 0) := by
        have ht (j : ℤ) (hj : j ∈ S) :
            Filter.Tendsto (fun m : ℕ =>
              π ^ ((j-e).toNat * (N * (m.factorial+a))) * c j (m.factorial+a))
              Filter.atTop (nhds 0) := by
          have hj0 : 0 < (j-e).toNat := by have := hmin j hj; omega
          have hidx : Filter.Tendsto (fun m : ℕ => (j-e).toNat * (N * (m.factorial+a)))
              Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_mono (f:=id) (fun m =>
              (((Nat.self_le_factorial m).trans (Nat.le_add_right _ a)).trans
                (Nat.le_mul_of_pos_left _ hN)).trans (Nat.le_mul_of_pos_left _ hj0))
              Filter.tendsto_id
          simpa only [zero_mul,Function.comp_def] using
            ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ').comp hidx).mul (hlim j a)
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum S ht
      have hsum := (hlim e a).add htail
      have hsum' : Filter.Tendsto (fun _ : ℕ => (0:E)) Filter.atTop (nhds (c e a)) := by
        simpa only [heq,add_zero] using hsum
      exact tendsto_nhds_unique hsum' tendsto_const_nhds
    have hrest (k : ℕ) : ∑ j ∈ S, (π ^ j) ^ (N * k) * c j k = 0 := by
      simpa only [Finset.sum_insert he,hz,mul_zero,zero_add] using hzero k
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hz
    · exact ih hrest j hj

private theorem fwParts {E : Type} [NormedField E] (n : ℕ) (π : E) (v : Fin n → ℤ)
    (hπ : π ≠ 0) (p : MvPolynomial (Fin n × Fin n) E) :
    ∃ (S : Finset ℤ) (c : ℤ → Matrix (Fin n) (Fin n) E → E),
      (∀ e, Continuous (c e)) ∧ (∀ e ∉ S, ∀ X, c e X = 0) ∧
      ∀ (k : ℕ) (X : Matrix (Fin n) (Fin n) E),
        MvPolynomial.eval (fun ij : Fin n × Fin n =>
          (Matrix.diagonal (fun i => π ^ (v i)) ^ k * X) ij.1 ij.2) p =
          ∑ e ∈ S, (π ^ e) ^ k * c e X := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{0}, fun e _ => if e = 0 then a else 0, fun _ => continuous_const, ?_, ?_⟩
    · intro e he X
      simp at he
      simp [he]
    · intro k X
      simp
  | add p q hp hq =>
    obtain ⟨S, c, hc, hcz, hc'⟩ := hp
    obtain ⟨T, d, hd, hdz, hd'⟩ := hq
    refine ⟨S ∪ T, fun e X => c e X + d e X, fun e => (hc e).add (hd e), ?_, ?_⟩
    · intro e he X
      dsimp only
      rw [hcz e (fun h => he (Finset.mem_union_left _ h)),
        hdz e (fun h => he (Finset.mem_union_right _ h)), add_zero]
    · intro k X
      rw [map_add, hc' k X, hd' k X]
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [hcz i hi, mul_zero]
      · exact Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [hdz i hi, mul_zero]
  | mul_X p ij hp =>
    obtain ⟨S, c, hc, hcz, hc'⟩ := hp
    refine ⟨S.image (fun e => e + v ij.1), fun e X => c (e - v ij.1) X * X ij.1 ij.2,
      fun e => (hc _).mul (continuous_id.matrix_elem _ _), ?_, ?_⟩
    · intro e he X
      have h : e - v ij.1 ∉ S :=
        fun h => he (Finset.mem_image.mpr ⟨_, h, sub_add_cancel _ _⟩)
      dsimp only
      rw [hcz _ h, zero_mul]
    · intro k X
      rw [map_mul, hc' k X, MvPolynomial.eval_X, Matrix.diagonal_pow, Matrix.diagonal_mul,
        Pi.pow_apply, Finset.sum_mul, Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only
      rw [add_sub_cancel_right, zpow_add₀ hπ, mul_pow]
      ring

theorem Conjectures.LanglandsBridges.FiniteCentralizerWeilExtension : (by
  classical
  exact
    ∀ (P Γ Δ : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      [CompactSpace P] [T2Space P] [CommGroup Γ] [TopologicalSpace Γ]
      [IsTopologicalGroup Γ] [T2Space Γ] [Group Δ] [Finite Δ]
      [TopologicalSpace Δ] [DiscreteTopology Δ]
      (d : P →* Γ) (s : Γ →* P) (δ : P →* Δ)
      (W : Subgroup P) (w : W) (hw : d.ker ≤ W),
      Continuous d → Continuous s → Continuous δ →
      (∀ t, d (s t) = t) → Dense (W : Set P) →
      let z := d (w : P)
      s z = (w : P) →
      (∀ v : W, ∃ j : ℤ, d (v : P) = z ^ j) →
      Filter.Tendsto (fun m : ℕ => z ^ m.factorial) Filter.atTop (nhds 1) →
      ∀ (E : Type) [NormedField E] [CharZero E] (n : ℕ), 0 < n →
        let I := Fin n
        let M := Matrix I I E
        let integral := fun X : M => ∀ i j, ‖X i j‖ ≤ 1
        (∀ X Y : M, (X*Y = 1 → Y*X = 1 → integral X → integral Y →
          ∃ f : Γ →* M, Continuous f ∧ f z = X)) →
        ∀ (π : E) (v : I → ℤ) (T T' : M)
          (eqs : Δ → Set (MvPolynomial (I × I) E)) (ρ : W →* M),
          let R := Matrix.diagonal (fun i => π ^ (v i))
          let fiber := fun (a : Δ) (X : M) =>
            IsUnit X ∧ ∀ p ∈ eqs a, MvPolynomial.eval (fun ij : I × I => X ij.1 ij.2) p = 0
          let fixed := {X : M | fiber 1 X ∧ ∀ u : W, Commute X (ρ u)}
          0 < ‖π‖ → ‖π‖ < 1 →
          T*T' = 1 → T'*T = 1 → integral T → integral T' →
          Commute R T → ρ w = R*T →
          (∀ u : W, fiber (δ (u : P)) (ρ u)) →
          Continuous (fun x : ↥(d.ker) => ρ ⟨x.1, hw x.2⟩) →
          fixed.Finite →
          (∀ i, v i = 0) ∧
          ∃! g : P →* M, Continuous g ∧
            (∀ u : W, g (u : P) = ρ u) ∧
            (∀ x : P, fiber (δ x) (g x))) := by
  classical
  intro P Γ Δ _ _ _ _ _ _ _ _ _ _ _ _ _ d s δ W w hw hd hs hδ hds hdense z hsz hcyc hz
    E _ _ n _ I M integral hin π v T T' eqs ρ R fiber fixed
    hπ hπ' htt ht't ht ht' hcom hrw hfib hker hfin
  obtain ⟨f, hf, hfz⟩ := hin T T' htt ht't ht ht'
  have hwlim : Filter.Tendsto (fun m : ℕ => (w : P) ^ m.factorial) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, map_pow, hsz, map_one] using (hs.tendsto 1).comp hz
  have hTlim : Filter.Tendsto (fun m : ℕ => T ^ m.factorial) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, map_pow, hfz, map_one] using (hf.tendsto 1).comp hz
  have hcentral : ∀ u : W, Commute R (ρ u) :=
    fwComm d W w hw n π v T ρ hπ hπ' hwlim hTlim hcom hrw hker
  have hR : IsUnit R := (hcom.isUnit_mul_iff.mp (hrw ▸ (hfib w).1 : IsUnit (R*T))).1
  have hfixed (l : ℕ) : R^l ∈ fixed := by
    refine ⟨⟨hR.pow l, ?_⟩, fun u => (hcentral u).pow_left _⟩
    intro p hp
    obtain ⟨S, c, hc, _, hpart⟩ := fwParts n π v (norm_pos_iff.mp hπ) p
    let N := Nat.card Δ
    have hN : 0 < N := Nat.card_pos
    let b := fun (e : ℤ) (k : ℕ) => c e (T ^ (N*k))
    have hb (e : ℤ) (a : ℕ) : Filter.Tendsto (fun m : ℕ => b e (m.factorial + a))
        Filter.atTop (nhds (b e a)) := by
      apply (hc e).tendsto (T ^ (N*a)) |>.comp
      have htend := (hTlim.pow N).mul_const (T ^ (N*a))
      simpa only [Nat.add_mul, pow_add, ← pow_mul, Nat.mul_comm N, one_pow, one_mul] using htend
    have hzero (k : ℕ) : ∑ e ∈ S, (π ^ e) ^ (N*k) * b e k = 0 := by
      have hx : δ ((w ^ (N*k) : W) : P) = 1 := by
        rw [Subgroup.coe_pow, map_pow, pow_mul, show δ (w : P) ^ N = 1 from pow_card_eq_one', one_pow]
      have hy := (hfib (w ^ (N*k))).2 p (by rwa [hx])
      rw [map_pow, hrw, hcom.mul_pow] at hy
      exact (hpart (N*k) (T ^ (N*k))).symm.trans hy
    have hz' := fwWeight π hπ hπ' N hN S b hb hzero
    have hc0 (e : ℤ) (he : e ∈ S) : c e 1 = 0 := by simpa [b] using hz' e he 0
    have h := hpart l 1
    rw [mul_one, Finset.sum_eq_zero (fun e he => by rw [hc0 e he, mul_zero])] at h
    exact h
  let _ : Finite fixed := hfin.to_subtype
  obtain ⟨k, l, hne, hkl⟩ := Finite.exists_ne_map_eq_of_infinite (fun l : ℕ => (⟨R^l, hfixed l⟩ : fixed))
  have hrkl : R^k = R^l := congrArg Subtype.val hkl
  have hv (i : I) : v i = 0 := by
    have he := congrArg (fun X : M => ‖X i i‖) hrkl
    simp only [R, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, norm_pow, norm_zpow] at he
    have he' : ‖π‖ ^ (v i * (k : ℤ)) = ‖π‖ ^ (v i * (l : ℤ)) := by
      simpa only [zpow_mul, zpow_natCast] using he
    have hm := (zpow_right_strictAnti₀ hπ hπ').injective he'
    by_contra hi
    exact hne (by exact_mod_cast (mul_left_cancel₀ hi hm))
  have hR1 : R = 1 := by simp [R, hv]
  have hfw : f (d (w : P)) = ρ w := by rw [hrw, hR1, one_mul]; exact hfz
  exact ⟨hv, fwExtend d s δ W w hw hd hs hδ hds hdense hsz hcyc n eqs ρ f hf hfw
    (fun u => (hfib u).2) hker⟩
