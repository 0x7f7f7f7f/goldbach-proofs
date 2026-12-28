import Mathlib

open MeasureTheory Filter Topology
set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcSupercuspidalOrthogonalityAndFullTrace : (by
  classical
  exact (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] [MeasureTheory.SigmaFinite μ],
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)
      (ip : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) (v : V)
      (U : Subgroup G) (P : V →ₗ[ℂ] V) (d : ℝ),
      let coeff := fun w h => ip w (ρ h v)
      let form := fun w z => ∫ h, coeff w h * star (coeff z h) ∂μ
      ∀ W : Submodule ℂ V, (∀ w, (w ∈ W ↔ ∀ u : U, ρ u.val w = w)) →
      (∀ g w z, ip (ρ g w) (ρ g z) = ip w z) →
      (∀ w, ip w w = 0 → w = 0) → ip v v = 1 →
      (∀ w, w ≠ 0 → Submodule.span ℂ (Set.range fun g => ρ g w) = ⊤) →
      (∀ w, Continuous (coeff w) ∧ HasCompactSupport (coeff w)) →
      Module.Finite ℂ W → v ∈ W → LinearMap.range P ≤ W →
      (∀ z, z - P z ∈ Submodule.span ℂ {x | ∃ u : U, ∃ y, x = ρ u.val y - y}) →
      0 < d → (d:ℂ)*form v v = 1 →
      (∀ g w z, form (ρ g w) (ρ g z) = form w z) ∧
      (∃ L : W →ₗ[ℂ] W, ∀ w : W, ∀ z, form w.val z = ip (L w).val z) ∧
      ∀ w z, (d:ℂ)*form w z = ip w z) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)
      (ip : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) (v : V) (U : Subgroup G)
      (L : V →ₗ[ℂ] V) (m : ℕ) (e : Fin m → V)
      (φ : G → ℂ) (C : ℕ → Set G) (d : ℝ),
      let f := fun x => (d:ℂ)*ip (ρ x v) v
      let P := fun w => ∑ i, ip w (e i) • e i
      let a := fun i h => ip (e i) (ρ h v)
      let A : Matrix (Fin m) (Fin m) ℂ := fun i j => ip (L (e j)) (e i)
      let T := fun n x => ∫ h in C n, f (h⁻¹*x*h) ∂μ
      let B := fun h => ∑ i, ∑ j, A i j * a i h * star (a j h)
      Continuous φ → HasCompactSupport φ → Continuous f →
      (∀ i, Continuous (a i) ∧ HasCompactSupport (a i)) →
      (∀ g w z, ip (ρ g w) (ρ g z) = ip w z) →
      (∀ w z, ip w z = star (ip z w)) → (∀ w, ip w w = 0 → w = 0) →
      (∀ w z, Continuous (fun x => ip (ρ x w) z)) →
      (∀ w z, ip (L w) z = ∫ x, φ x * ip (ρ x w) z ∂μ) →
      (∀ u : U, ∀ x, φ (u.val*x) = φ x ∧ φ (x*u.val) = φ x) →
      (∀ u : U, MeasureTheory.Measure.map (fun x => x*u.val) μ = μ) →
      (∀ i j, ip (e i) (e j) = if i=j then 1 else 0) →
      (∀ w, (P w = w ↔ ∀ u : U, ρ u.val w = w)) →
      (∀ w, w - P w ∈ Submodule.span ℂ {x | ∃ u : U, ∃ y, x = ρ u.val y - y}) →
      (∀ i j, (d:ℂ)*(∫ h, a i h * star (a j h) ∂μ) = if i=j then 1 else 0) →
      Monotone C → (∀ n, IsCompact (C n) ∧ IsOpen (C n)) → (⋃ n, C n)=Set.univ →
      (∀ w, P (L w) = L w ∧ L (P w) = L w) ∧
      (∀ h, ip (L (ρ h v)) (ρ h v) = B h) ∧
      (∀ n, (∫ x, φ x * T n x ∂μ) = (d:ℂ)*(∫ h in C n, B h ∂μ)) ∧
      (∃ N, ∀ n ≥ N, (∀ h, h ∉ C n → B h = 0) ∧
        (∫ x, φ x * T n x ∂μ) = A.trace) ∧
      ∀ (F : G → ℂ) (p : ENNReal), 1 < p → p < ⊤ →
        (∀ K : Set G, IsCompact K → MeasureTheory.IntegrableOn F K μ ∧
          Filter.Tendsto (fun n => MeasureTheory.eLpNorm (T n - F) p (μ.restrict K))
            Filter.atTop (nhds 0)) →
        (∫ x, φ x * F x ∂μ) = A.trace) ∧
    (∀ (D R : (G → ℂ) → ℂ) (F : G → ℂ) (T : ℕ → G → ℂ),
      (∀ φ, IsLocallyConstant φ → HasCompactSupport φ →
        (∃ N, ∀ n ≥ N, (∫ x, φ x * T n x ∂μ) = D φ) ∧
        Filter.Tendsto (fun n => ∫ x, φ x * T n x ∂μ) Filter.atTop
          (nhds (∫ x, φ x * F x ∂μ)) ∧
        D φ = (∫ x, φ x * F x ∂μ) + R φ) →
      ∀ φ, IsLocallyConstant φ → HasCompactSupport φ →
        D φ = (∫ x, φ x * F x ∂μ) ∧ R φ = 0) ∧
    ∀ (F : G → ℂ) (S : Set G),
      (∀ x ∈ S, ∀ g : G, g⁻¹*x*g ∈ S) →
      (∀ x ∈ S, ∃ V : Set G, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, F y = F x) →
      (∀ x : G, ∀ V : Set G, IsOpen V → x ∈ V →
        ∃ K : Set G, x ∈ K ∧ K ⊆ V ∧ IsOpen K ∧ IsCompact K) →
      (∀ g : G, ∀ K : Set G, IsOpen K → IsCompact K →
        (∫ x in K, F (g⁻¹*x*g) ∂μ) = (∫ x in K, F x ∂μ)) →
      ∀ g : G, ∀ x ∈ S, F (g⁻¹*x*g) = F x)) := by
  classical
  intro G _ _ _ _ _ _ _ _ μ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ ρ ip v U P d coeff form W hW hi hn hv hor hc hfin vw hp hdif hd hnorm
    have intg (w z : V) : Integrable (fun h => coeff w h * star (coeff z h)) μ :=
      ((hc w).1.mul (hc z).1.star).integrable_of_hasCompactSupport ((hc w).2.mul_right)
    have fa (x y z : V) : form (x+y) z = form x z + form y z := by
      unfold form
      rw [← integral_add (intg x z) (intg y z)]
      simp [coeff, add_mul]
    have fs (c : ℂ) (x z : V) : form (c • x) z = c * form x z := by
      simp [form, coeff, mul_assoc, integral_const_mul]
    have fa' (x y z : V) : form x (y+z) = form x y + form x z := by
      unfold form
      rw [← integral_add (intg x y) (intg x z)]
      simp [coeff, mul_add]
    have fs' (c : ℂ) (x z : V) : form x (c • z) = star c * form x z := by
      unfold form
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with h
      simp [coeff]
      ring
    let Q : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ :=
      { toFun := fun w => { toFun := form w, map_add' := fa' w,
                            map_smul' := fun c z => fs' c w z }
        map_add' := by intro x y; ext z; exact fa x y z
        map_smul' := by intro c x; ext z; exact fs c x z }
    have shift (g : G) (w : V) (h : G) : coeff (ρ g w) (g*h) = coeff w h := by
      simp [coeff, hi]
    have inv (g : G) (w z : V) : Q (ρ g w) (ρ g z) = Q w z := by
      change form _ _ = form _ _
      unfold form
      rw [← integral_mul_left_eq_self (fun h => coeff (ρ g w) h * star (coeff (ρ g z) h)) g]
      simp only [shift]
    refine ⟨inv, ?_⟩
    have proj (R : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ)
        (hr : ∀ g w z, R (ρ g w) (ρ g z) = R w z) (w : W) (z : V) :
        R w.val z = R w.val (P z) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      change z - P z ∈ LinearMap.ker (R w.val)
      refine Submodule.span_le.mpr ?_ (hdif z)
      rintro _ ⟨u,y,rfl⟩
      have e := hr u.val w.val y
      rw [(hW _).mp w.property u] at e
      simp [LinearMap.mem_ker, e]
    let b := Module.finBasis ℂ W
    let coord (R : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) :
        W →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
      { toFun := fun w i => R w.val (b i).val
        map_add' := by intro x y; funext i; simp
        map_smul' := by intro c x; funext i; simp }
    have extend (x y : V →ₛₗ[starRingEnd ℂ] ℂ)
        (h : ∀ i, x (b i).val = y (b i).val) (z : W) : x z.val = y z.val := by
      have hz : z ∈ Submodule.span ℂ (Set.range b) := by simp
      induction hz using Submodule.span_induction with
      | mem _ ht => obtain ⟨i,rfl⟩ := ht; exact h i
      | zero => simp
      | add _ _ _ _ hx hy => simp [hx,hy]
      | smul _ _ _ hx => simp [hx]
    have inj : Function.Injective (coord ip) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro w hw
      apply Subtype.ext
      apply hn
      exact (extend (ip w.val) 0 (fun i => congrFun hw i) w)
    let E := LinearEquiv.ofInjectiveOfFinrankEq (coord ip) inj (by simp)
    let L := E.symm.toLinearMap.comp (coord Q)
    have rep (w : W) (z : V) : Q w.val z = ip (L w).val z := by
      rw [proj Q inv w, proj ip hi (L w)]
      have eq : coord ip (L w) = coord Q w := E.apply_symm_apply _
      exact extend _ _ (fun i => (congrFun eq i).symm) ⟨P z,hp ⟨z,rfl⟩⟩
    refine ⟨⟨L,rep⟩, ?_⟩
    have vn : v ≠ 0 := by intro e; simp [e] at hv
    let _ : Nontrivial W := ⟨⟨⟨v,vw⟩, 0, fun e => vn (congrArg Subtype.val e)⟩⟩
    obtain ⟨c, he⟩ := Module.End.exists_eigenvalue L
    obtain ⟨w, hw⟩ := he.exists_hasEigenvector
    have wn : w.val ≠ 0 := fun e => hw.2 (Subtype.ext e)
    have all (x z : V) : Q x z = c * ip x z := by
      have hx : x ∈ Submodule.span ℂ (Set.range fun g => ρ g w.val) := by rw [hor _ wn]; trivial
      induction hx using Submodule.span_induction with
      | mem _ ht =>
        obtain ⟨g,rfl⟩ := ht
        have e : ρ g (ρ g⁻¹ z) = z := by rw [← mul_apply_eq_comp, ← map_mul]; simp
        calc
          _ = Q w.val (ρ g⁻¹ z) := by rw [← inv g w.val (ρ g⁻¹ z), e]
          _ = _ := by rw [rep, hw.apply_eq_smul, Submodule.coe_smul, map_smul,
                            LinearMap.smul_apply, smul_eq_mul, ← hi g w.val (ρ g⁻¹ z), e]
      | zero => simp
      | add _ _ _ _ hx hy => simp [hx,hy,mul_add]
      | smul _ _ _ hx => simp [hx]; ring
    change (d:ℂ) * Q v v = 1 at hnorm
    rw [all,hv,mul_one] at hnorm
    intro x z
    change (d:ℂ) * Q x z = _
    rw [all, ← mul_assoc, hnorm, one_mul]
  · intro V _ _ ρ ip v U L m e φ C d f P a A T B cφ kφ cf ca hi herm hn cc hL hφ hμ ho hP hspan hort monoC hc cover
    have extip (w y : V) (h : ∀ z, ip w z = ip y z) : w = y := by
      apply sub_eq_zero.mp
      apply hn
      simp [h]
    have left (w : V) : P (L w) = L w := by
      apply (hP _).mpr
      intro u
      apply extip
      intro z
      have r : ρ u.val (ρ u.val⁻¹ z) = z := by rw [← mul_apply_eq_comp, ← map_mul]; simp
      calc
        _ = ip (L w) (ρ u.val⁻¹ z) := by rw [← hi u.val (L w) (ρ u.val⁻¹ z), r]
        _ = _ := by
          rw [hL,hL, ← integral_mul_left_eq_self (fun x => φ x * ip (ρ x w) z) u.val]
          apply integral_congr_ae
          filter_upwards with x
          rw [(hφ u x).1, map_mul, mul_apply_eq_comp, ← hi u.val (ρ x w) (ρ u.val⁻¹ z), r]
    have right (w : V) : L (P w) = L w := by
      symm
      apply sub_eq_zero.mp
      rw [← map_sub]
      change w - P w ∈ LinearMap.ker L
      refine Submodule.span_le.mpr ?_ (hspan w)
      rintro _ ⟨u,y,rfl⟩
      change L (ρ u.val y - y) = 0
      rw [map_sub, sub_eq_zero]
      apply extip
      intro z
      have eq := integral_map (f := fun x => φ x * ip (ρ x y) z) (μ := μ) (φ := fun x => x*u.val)
        (by fun_prop) (cφ.mul (cc y z)).aestronglyMeasurable
      rw [hμ u] at eq
      rw [hL,hL,eq]
      apply integral_congr_ae
      filter_upwards with x
      rw [(hφ u x).2, map_mul, mul_apply_eq_comp]
    have quad (h : G) : ip (L (ρ h v)) (ρ h v) = B h := by
      let w := ρ h v
      have aux (i : Fin m) : ip (L w) (e i) = ∑ j, star (a j h) * A i j := by
        rw [← right w]
        simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => congrArg (· * A i j) (herm w (e j))
      change ip (L w) w = _
      rw [← left w]
      simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, aux, Finset.sum_mul]
      unfold B
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change star (a j h) * A i j * a i h = _
      ring
    refine ⟨fun w => ⟨left w,right w⟩,quad,?_⟩
    let K := tsupport φ
    have kK : IsCompact K := kφ
    have cut (H : G → ℂ) : (∫ x in K, φ x * H x ∂μ) = ∫ x, φ x * H x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have e : φ x = 0 := by
        by_contra ne
        exact hx (subset_closure (show x ∈ Function.support φ from ne))
      simp [e]
    let J := fun x h : G => φ x * f (h⁻¹*x*h)
    have ji (n : ℕ) : Integrable (Function.uncurry J) ((μ.restrict K).prod (μ.restrict (C n))) := by
      rw [Measure.prod_restrict]
      have cj : Continuous (Function.uncurry J) := by unfold Function.uncurry J; fun_prop
      exact cj.continuousOn.integrableOn_compact (kK.prod (hc n).1)
    have inner (n : ℕ) (x : G) : φ x * T n x = ∫ h in C n, J x h ∂μ := by
      unfold J T
      rw [← integral_const_mul]
    have pair (n : ℕ) : (∫ x, φ x * T n x ∂μ) = (d:ℂ)*(∫ h in C n, B h ∂μ) := by
      rw [← cut (T n)]
      simp_rw [inner n]
      rw [integral_integral_swap (ji n), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with h
      unfold J
      rw [cut (fun x => f (h⁻¹*x*h)), ← quad, hL, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      have e : ip (ρ (h⁻¹*x*h) v) v = ip (ρ x (ρ h v)) (ρ h v) := by
        rw [← hi h (ρ (h⁻¹*x*h) v) v, ← mul_apply_eq_comp, ← map_mul,
          ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul, mul_apply_eq_comp]
      unfold f
      rw [e]
      ring
    refine ⟨pair,?_⟩
    have ib (i j : Fin m) : Integrable (fun h => A i j * a i h * star (a j h)) μ :=
      ((continuous_const.mul (ca i).1).mul (ca j).1.star).integrable_of_hasCompactSupport
        ((ca i).2.mul_left.mul_right)
    have tr : (d:ℂ)*(∫ h, B h ∂μ) = A.trace := by
      unfold B
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ib i j),
        Finset.mul_sum, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, integral_finsetSum _ (fun j _ => ib i j), Finset.mul_sum]
      have term (j : Fin m) : (d:ℂ)*(∫ h, A i j * a i h * star (a j h) ∂μ) =
          A i j * (if i=j then 1 else 0) := by
        simp_rw [mul_assoc (A i j)]
        rw [integral_const_mul, mul_left_comm, hort]
      exact (Finset.sum_congr rfl (fun j _ => term j)).trans (by simp)
    have kb : HasCompactSupport B := by
      have k : IsCompact (⋃ i, tsupport (a i)) := isCompact_iUnion fun i => (ca i).2
      apply k.of_isClosed_subset (isClosed_tsupport B)
      apply closure_minimal _ k.isClosed
      intro h hh
      by_contra no
      have za (i : Fin m) : a i h = 0 := by
        by_contra ne
        exact no (Set.mem_iUnion.mpr ⟨i,subset_closure (show h ∈ Function.support (a i) from ne)⟩)
      exact hh (by simp [B,za])
    obtain ⟨N,hN⟩ := (show IsCompact (tsupport B) from kb).elim_directed_cover C
      (fun n => (hc n).2) (by rw [cover]; exact Set.subset_univ _) monoC.directed_le
    have ev (n : ℕ) (hn : n ≥ N) : (∀ h, h ∉ C n → B h = 0) ∧
        (∫ x, φ x * T n x ∂μ) = A.trace := by
      have z : ∀ h, h ∉ C n → B h = 0 := by
        intro h hh
        by_contra ne
        exact hh (monoC hn (hN (subset_closure (show h ∈ Function.support B from ne))))
      exact ⟨z, by rw [pair, setIntegral_eq_integral_of_forall_compl_eq_zero z, tr]⟩
    refine ⟨⟨N,ev⟩,?_⟩
    intro F p hp pt hF
    obtain ⟨fi,lim⟩ := hF K kK
    obtain ⟨M,hM⟩ := kK.exists_bound_of_continuousOn cφ.continuousOn
    have ti (n : ℕ) : Integrable (fun x => φ x * T n x) (μ.restrict K) := by
      simp_rw [inner n]
      exact (ji n).integral_prod_left
    have tm (n : ℕ) : AEStronglyMeasurable (T n) (μ.restrict K) := by
      have c : Continuous (Function.uncurry (fun x h : G => f (h⁻¹*x*h))) := by
        unfold Function.uncurry
        fun_prop
      exact (c.stronglyMeasurable.integral_prod_right (ν := μ.restrict (C n))).aestronglyMeasurable
    let D := (μ.restrict K) Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / p.toReal)
    have dn : D ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg
      · have hp' := ENNReal.toReal_mono pt.ne hp.le
        rw [ENNReal.toReal_one] at hp' ⊢
        exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp')
      · rw [Measure.restrict_apply_univ]
        exact kK.measure_lt_top.ne
    have bd := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const lim (Or.inr dn))
      (Or.inr (show ENNReal.ofReal M ≠ ⊤ from ENNReal.ofReal_ne_top))
    rw [zero_mul, mul_zero] at bd
    have fm : AEStronglyMeasurable (fun x => φ x * F x) (μ.restrict K) :=
      cφ.aestronglyMeasurable.mul fi.aestronglyMeasurable
    rw [← cut F]
    refine tendsto_nhds_unique (f := fun n => ∫ x in K, φ x * T n x ∂μ)
      (l := atTop) ?_ (tendsto_const_nhds.congr' ?_)
    · refine tendsto_integral_of_L1 _ fm (Eventually.of_forall ti) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bd (fun _ => zero_le) ?_
      intro n
      have sm := (ti n).aestronglyMeasurable.sub fm
      refine le_trans (eLpNorm_one_eq_lintegral_eNorm sm).symm.le ?_
      refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := T n - F) (c := M) sm ?_ 1)
        (mul_le_mul_of_nonneg_left (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le
          ((tm n).sub fi.aestronglyMeasurable)) zero_le)
      filter_upwards [ae_restrict_mem kK.measurableSet] with x hx
      simp only [Pi.sub_apply, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact ((cut (T n)).trans (ev n hn).2).symm
  · intro D R F T h φ hl hc
    obtain ⟨⟨N,hN⟩,ht,he⟩ := h φ hl hc
    have eq := tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop N).mono fun n hn => (hN n hn).symm)) ht
    exact ⟨eq, add_left_cancel (he.symm.trans (eq.trans (add_zero _).symm))⟩
  · intro F S hs hl hb he g x hx
    obtain ⟨V,oV,xV,hV⟩ := hl x hx
    obtain ⟨W,oW,xW,hW⟩ := hl _ (hs x hx g)
    have c : Continuous (fun y => g⁻¹*y*g) := by fun_prop
    obtain ⟨K,xK,hK,oK,kK⟩ := hb x _ (oV.inter (oW.preimage c)) ⟨xV,xW⟩
    have pos := oK.measure_pos μ ⟨x,xK⟩
    have nz : μ.real K ≠ 0 := (ENNReal.toReal_pos pos.ne' kK.measure_lt_top.ne).ne'
    have eq : (∫ _ in K, F (g⁻¹*x*g) ∂μ) = ∫ _ in K, F x ∂μ := by
      refine Eq.trans ?_ ((he g K oK kK).trans ?_)
      · exact setIntegral_congr_fun oK.measurableSet fun y hy => (hW _ (hK hy).2).symm
      · exact setIntegral_congr_fun oK.measurableSet fun y hy => hV _ (hK hy).1
    rw [setIntegral_const, setIntegral_const] at eq
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (show μ.real K • (F (g⁻¹*x*g) - F x) = 0 by rw [smul_sub, eq, sub_self])).resolve_left nz
