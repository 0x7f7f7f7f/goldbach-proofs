import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.EdgePublic.HcRationalRemovalOfHigherWeights : (by
  classical
  exact ((∀ (F G V:Type) [Field F] [Group G]
      [AddCommGroup V] [Module F V] (d:ℕ) (W U:Fin d → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
      [∀ i, AddCommGroup (U i)] [∀ i, Module F (U i)] (ρ:G →* (V ≃ₗ[F] V))
      (p:V → (i:Fin d) → W i) (low:V → V) (E e:V)
      (A:∀ i, U i →ₗ[F] W i) (N:Subgroup G) (θ:N → (i:Fin d) → U i)
      (π:F) (b:ℕ) (t:G), Function.Surjective θ →
      (∀ x y, low x=low y → p x=p y → x=y) → low E=low e →
      (∀ i, p e i=0 ∧ Function.Surjective (A i)) →
      (∀ i (g:N) x, low x=low e → (∀ j < i, θ g j=0) →
        low (ρ g.val x)=low x ∧ (∀ j < i, p (ρ g.val x) j=p x j) ∧
        p (ρ g.val x) i=p x i+A i (θ g i)) →
      0<b → π≠0 → ρ t e=π^b • e →
      (∀ i x, low x=low e → ∃ g:N, A i (θ g i) = -p x i ∧
        (∀ j < i, θ g j=0 ∧ p (ρ g.val x) j=p x j) ∧
        low (ρ g.val x)=low e ∧ p (ρ g.val x) i=0) ∧
      (∃ g:N, ρ g.val E=e) ∧ (∃ g:G, ρ g E=π^b • E) ∧ ρ t 0=π^b • (0:V)) ∧
    (∀ (X I:Type) [TopologicalSpace X] [T2Space X]
      (K:Set X) (B:I → Set X), IsCompact K → IsOpen K →
      (∀ i, IsOpen (B i) ∧ IsCompact (B i)) → K⊆⋃ i, B i →
      ∃ (n:ℕ) (P:Fin n → Set X), (⋃ i, P i)=K ∧
        (∀ i, IsCompact (P i) ∧ IsOpen (P i) ∧ ∃ j, P i⊆B j) ∧
        ∀ i j, i≠j → Disjoint (P i) (P j)) ∧
    ∀ (X Y F:Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
      [SecondCountableTopology X] [SecondCountableTopology Y]
      [NontriviallyNormedField F] (μ:MeasureTheory.Measure X) (ν:MeasureTheory.Measure Y)
      [MeasureTheory.IsLocallyFiniteMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure ν]
      [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
      (f:LocallyConstant (X×Y) ℂ) (D:Y → F) (u:X×Y → F)
      (q:ℝ) (c:ℤ) (Θ:Y → ℂ) (J:ℂ),
      1<q → HasCompactSupport (f:X×Y → ℂ) →
      (∀ z, f z≠0 → ‖u z‖=q^(-(c:ℝ))) →
      (∀ n:ℤ, MeasureTheory.Integrable
        (fun z:X×Y => if ‖D z.2‖=q^(-(n:ℝ)) then J*f z*Θ z.2 else 0) (μ.prod ν)) →
      ∃ a:LocallyConstant Y ℂ, HasCompactSupport (a:Y → ℂ) ∧
        (∀ y, a y=∫ x, J*f (x,y) ∂μ) ∧ ∀ n:ℤ,
        (∫ z, if ‖u z*D z.2‖=q^(-(n:ℝ)) then J*f z*Θ z.2 else 0 ∂μ.prod ν)=
        ∫ y, if ‖D y‖=q^(-((n-c:ℤ):ℝ)) then a y*Θ y else 0 ∂ν)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F G V _ _ _ _ d W U _ _ _ _ ρ p low E e A N θ π b t hs hinj hE hp hact _ _ ht
    have step : ∀ i x, low x = low e → ∃ g : N, A i (θ g i) = -p x i ∧
        (∀ j < i, θ g j = 0 ∧ p (ρ g.val x) j = p x j) ∧
        low (ρ g.val x) = low e ∧ p (ρ g.val x) i = 0 := by
      intro i x hx
      obtain ⟨v, hv⟩ := (hp i).2 (-p x i)
      obtain ⟨g, hg⟩ := hs (Pi.single i v)
      have hz : ∀ j < i, θ g j = 0 := by
        intro j hj
        rw [hg, Pi.single_eq_of_ne hj.ne]
      have ha : A i (θ g i) = -p x i := by rw [hg, Pi.single_eq_same, hv]
      obtain ⟨hl, hj, hi⟩ := hact i g x hx hz
      exact ⟨g, ha, fun j h => ⟨hz j h, hj j h⟩, hl.trans hx, by rw [hi, ha, add_neg_cancel]⟩
    have aux : ∀ k : ℕ, k ≤ d → ∃ g : N, low (ρ g.val E) = low e ∧
        ∀ j : Fin d, j.val < k → p (ρ g.val E) j = 0 := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨1, by simpa using hE, fun j hj => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨g, hl, hprev⟩ := ih (by omega)
        let i : Fin d := ⟨k, hk⟩
        obtain ⟨h, _, hkeep, hl', hi⟩ := step i _ hl
        refine ⟨h * g, ?_⟩
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
        refine ⟨hl', fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact (hkeep j hlt).2.trans (hprev j hlt)
        · exact (Fin.ext heq : j = i) ▸ hi
    obtain ⟨g, hl, hg⟩ := aux d le_rfl
    have he := hinj _ _ hl (funext fun j => (hg j j.isLt).trans (hp j).1.symm)
    refine ⟨step, ⟨g, he⟩, ⟨g.val⁻¹ * (t * g.val), ?_⟩, by simp⟩
    have back : ρ g.val⁻¹ e = E := by
      rw [← he, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, he, ht, map_smul, back]
  · intro X I _ _ K B hk ho hb hc
    obtain ⟨s, hs⟩ := hk.elim_finite_subcover B (fun i => (hb i).1) hc
    let e := (Fintype.equivFin ↥s).symm
    let C := fun i => K ∩ B (e i).val
    have hC : ∀ i, IsClopen (C i) := fun i =>
      ⟨hk.isClosed.inter (hb (e i).val).2.isClosed, ho.inter (hb (e i).val).1⟩
    have hsup : ∀ t : Finset (Fin (Fintype.card ↥s)), IsClopen (t.sup C) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (isClopen_empty : IsClopen (∅ : Set X))
      | @insert i t hi ih =>
        rw [Finset.sup_insert]
        exact (hC i).union ih
    refine ⟨_, disjointed C, ?_, ?_, fun _ _ h => disjoint_disjointed C h⟩
    · rw [iUnion_disjointed]
      refine Set.Subset.antisymm (Set.iUnion_subset fun i => Set.inter_subset_left) ?_
      intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨hj', hxj⟩ := Set.mem_iUnion.mp hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj'⟩
      exact Set.mem_iUnion.mpr ⟨i, hx, by rw [hi]; exact hxj⟩
    · intro i
      rw [disjointed_apply]
      have h := (hC i).inter (hsup (Finset.Iio i)).compl
      exact ⟨hk.of_isClosed_subset h.1 (fun _ hx => hx.1.1), h.2, (e i).val, fun _ hx => hx.1.2⟩
  · intro X Y F _ _ _ _ _ _ _ _ _ _ _ μ ν _ _ _ _ f D u q c Θ J hq hf hu hint
    let a := fun y : Y => ∫ x, J * f (x,y) ∂μ
    have hK : IsCompact (tsupport (f : X × Y → ℂ)) := hf
    have hl : IsLocallyConstant a := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      let S := {z : X × Y | f z = f (z.1,y)}
      have ho : IsOpen S := by
        rw [isOpen_iff_forall_mem_open]
        intro z hz
        let U := {w : X × Y | f w = f z}
        have hU : IsOpen U := f.isLocallyConstant.isOpen_fiber _
        refine ⟨U ∩ (fun w : X × Y => (w.1,y)) ⁻¹' U, fun w hw => ?_,
          hU.inter (hU.preimage (continuous_fst.prodMk continuous_const)), rfl, ?_⟩
        · exact Eq.trans hw.1 (Eq.symm hw.2)
        · exact Eq.symm hz
      obtain ⟨A, B, _, hB, hA, hy, hab⟩ :=
        generalized_tube_lemma (hK.image continuous_fst) (isCompact_singleton (x := y)) ho
          (by rintro ⟨x,z⟩ hz; have : z = y := hz.2; subst z; exact rfl)
      filter_upwards [hB.mem_nhds (hy (Set.mem_singleton y))] with z hz
      have eq : ∀ x, f (x,z) = f (x,y) := by
        intro x
        by_cases hx : x ∈ Prod.fst '' tsupport (f : X × Y → ℂ)
        · exact hab (show (x,z) ∈ A ×ˢ B from ⟨hA hx, hz⟩)
        have zero : ∀ w, f (x,w) = 0 := by
          intro w
          by_contra hn
          exact hx ⟨(x,w), subset_tsupport f hn, rfl⟩
        rw [zero, zero]
      simp only [a, eq]
    refine ⟨⟨a, hl⟩, ?_, fun _ => rfl, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
      intro y hy
      by_contra hn
      have zero : ∀ x, f (x,y) = 0 := by
        intro x
        by_contra hx
        exact hn ⟨(x,y), subset_tsupport f hx, rfl⟩
      apply hy
      change a y = 0
      simp [a, zero]
    · intro n
      have hpos : 0 < q := lt_trans zero_lt_one hq
      have eq : (fun z : X × Y => if ‖u z * D z.2‖ = q^(-(n:ℝ)) then J*f z*Θ z.2 else 0) =
          (fun z : X × Y => if ‖D z.2‖ = q^(-((n-c:ℤ):ℝ)) then J*f z*Θ z.2 else 0) := by
        funext z
        by_cases h : f z = 0
        · simp [h]
        have pow : q^(-(n:ℝ)) = q^(-(c:ℝ)) * q^(-((n-c:ℤ):ℝ)) := by
          rw [← Real.rpow_add hpos, Int.cast_sub]
          congr 1
          ring
        rw [norm_mul, hu z h, pow]
        simp only [mul_right_inj' (Real.rpow_pos_of_pos hpos (-(c:ℝ))).ne']
      rw [eq, MeasureTheory.integral_prod_symm _ (hint (n-c))]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      by_cases h : ‖D y‖ = q^(-((n-c:ℤ):ℝ))
      · simp only [h, ite_true]
        exact MeasureTheory.integral_mul_const (Θ y) (fun x => J*f (x,y))
      · simp only [h, ite_false, MeasureTheory.integral_zero]
