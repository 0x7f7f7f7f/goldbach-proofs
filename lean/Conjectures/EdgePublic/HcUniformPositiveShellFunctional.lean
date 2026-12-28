import Mathlib

theorem Conjectures.EdgePublic.HcUniformPositiveShellFunctional : (by
  classical
  exact (∀ (F R I:Type) [NontriviallyNormedField F] [ProperSpace F]
 [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup R] [NormedSpace ℂ R]
 [FiniteDimensional ℂ R] [Fintype I] (d N:ℕ),
 let E:=Fin d → F
 ∀ (T:Submodule ℂ (LocallyConstant E ℂ))
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (π:F) (q:ℝ)
 (ft:T ≃ₗ[ℂ] T) (δ:T →ₗ[ℂ] T) (C A:Set E) (D:E → F)
 (S:R →ₗ[ℂ] R) (v:I → R) (m:I → ℕ) (σ:Equiv.Perm I)
 (H:Submodule ℂ T) (ev:R →ₗ[ℂ] H →ₗ[ℂ] ℂ) (f:T) (h:H)
 (scale:H →ₗ[ℂ] H),
 let rep:=fun (r:R) (W:T →ₗ[ℂ] ℂ) => ∀ g:H,ev r g=W (ft g.val)
 let cut:=fun l:ℤ => A∩{x:E | ‖D x‖≤q^(-(l:ℝ))}
 let val:=fun (l:ℤ) (g:T) => ∫ x in cut l,g.val x ∂μ
 1<q → ‖π‖=q⁻¹ → IsCompact C → IsOpen C →
 (fun x:E => π • x) '' C⊆C → IsClosed A → Continuous D →
 (∀ g,g∈T ↔ HasCompactSupport (g:E → ℂ)) →
 (∀ g:T,g∈H ↔ tsupport (g.val:E → ℂ)⊆C) → ft h.val=f →
 (∀ g x,(δ g).val x=g.val (π • x)) →
 (∀ g x,(scale g).val.val x=(↑(q^d):ℂ)*g.val.val (π⁻¹ • x)) →
 (∀ g,ft (scale g).val=δ (ft g.val)) →
 Function.Injective ev → (∀ r g,ev (S r) g=ev r (scale g)) →
 LinearMap.range (S^Module.finrank ℂ R)=Submodule.span ℂ (Set.range v) →
 (∀ i,m i≤N ∧ S (v i)=(↑(q^(m i)):ℂ) • v (σ i)) →
 (∀ l:ℤ,∃ (W:T →ₗ[ℂ] ℂ) (r:R),rep r W ∧ ∀ g,W g=val l g) →
 (∃ n:ℕ,∃ g:Fin n → H,Function.Injective (fun r:R => fun i => ev r (g i))) ∧
 (∀ r W,rep r W → ∀ j:ℕ,rep ((S^j) r) (W.comp (δ^j)) ∧
    W ((δ^j) f)=ev ((S^j) r) h) ∧
 (∃ c:ℝ,0<c ∧ ∀ (j:ℕ) (r:R),‖(S^j) r‖≤c*q^(N*j)*‖r‖) ∧
 ∃ (K:Set E) (c:ℝ),IsCompact K ∧ IsOpen K ∧ 0<c ∧
   ∀ (l:ℤ) (j:ℕ), ‖∫ x in cut l,f.val (π^j • x) ∂μ‖≤
     c*q^(N*j)*(μ (K∩cut l)).toReal)) := by
  classical
  intro F R I _ _ _ _ _ _ _ _ d N E T μ _ π q ft δ C A D S v m σ H ev f h scale rep cut val hq _ _ _ _ ha hd ht _ hh hδ _ hs hi hS hr hv hw
  have hq0 : 0 < q := zero_lt_one.trans hq
  letI : ProperSpace R := FiniteDimensional.proper ℂ R
  have hprobes : ∃ n:ℕ, ∃ g:Fin n → H, Function.Injective (fun r:R => fun i => ev r (g i)) := by
    let U := fun a : H => {x:R | ev x a ≠ 0}
    have hop (a:H) : IsOpen (U a) :=
      isOpen_ne_fun (ev.flip a).continuous_of_finiteDimensional continuous_const
    have hcov : Metric.sphere (0:R) 1 ⊆ ⋃ a, U a := by
      intro x hx
      by_contra hn
      have hz : x = 0 := by
        apply hi
        rw [map_zero]
        ext a
        exact not_ne_iff.mp fun he => hn (Set.mem_iUnion.mpr ⟨a,he⟩)
      simp [hz] at hx
    obtain ⟨s,hs'⟩ := (isCompact_sphere (0:R) 1).elim_finite_subcover U hop hcov
    let e := s.equivFin.symm
    refine ⟨s.card,fun i => (e i).val,fun x y hxy => ?_⟩
    by_contra hne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmem : (‖x-y‖⁻¹ : ℂ) • (x-y) ∈ Metric.sphere (0:R) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
    obtain ⟨a,has,hne'⟩ := Set.mem_iUnion₂.mp (hs' hmem)
    obtain ⟨i,hi'⟩ := e.surjective ⟨a,has⟩
    have he : ev x a=ev y a := by
      have hxi : ev x (e i).val=ev y (e i).val := congrFun hxy i
      rwa [hi'] at hxi
    apply hne'
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, he, sub_self, smul_zero]
  have hpow (r:R) (W:T →ₗ[ℂ] ℂ) (hrep : rep r W) (j:ℕ) :
      rep ((S^j) r) (W.comp (δ^j)) ∧ W ((δ^j) f)=ev ((S^j) r) h := by
    have he : rep ((S^j) r) (W.comp (δ^j)) := by
      induction j with
      | zero => simpa [rep] using hrep
      | succ j ih =>
        intro a
        rw [pow_succ' S, Module.End.mul_apply, hS, ih, LinearMap.comp_apply,
          hs, pow_succ δ, LinearMap.comp_apply, Module.End.mul_apply]
    exact ⟨he,by rw [he, LinearMap.comp_apply, hh]⟩
  have hbd : ∃ c:ℝ, 0<c ∧ ∀ (j:ℕ) (r:R), ‖(S^j) r‖≤c*q^(N*j)*‖r‖ := by
    let P := fun x : R => ∃ B : ℝ, ∀ j : ℕ, ‖(S^j) x‖ ≤ q^(N*j)*B
    obtain ⟨M,hM⟩ := (Set.finite_range (fun i => ‖v i‖)).bddAbove
    have hb (j : ℕ) (i : I) : ‖(S^j) (v i)‖ ≤ q^(N*j)*M := by
      induction j generalizing i with
      | zero => simpa using (show ‖v i‖ ≤ M from hM (Set.mem_range_self i))
      | succ j ih =>
        rw [pow_succ, Module.End.mul_apply, (hv i).2, map_smul, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ q^(m i))]
        calc
          _ ≤ q^N * (q^(N*j)*M) :=
            mul_le_mul (pow_le_pow_right₀ hq.le (hv i).1) (ih (σ i)) (norm_nonneg _) (by positivity)
          _ = _ := by rw [← mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm N]
    have hspan (x : R) (hx : x ∈ Submodule.span ℂ (Set.range v)) : P x := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        exact ⟨M,fun j => hb j i⟩
      | zero => exact ⟨0,fun j => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a,ha'⟩ := hx
        obtain ⟨b,hb'⟩ := hy
        refine ⟨a+b,fun j => ?_⟩
        rw [map_add,mul_add]
        exact (norm_add_le _ _).trans (add_le_add (ha' j) (hb' j))
      | smul z x _ hx =>
        obtain ⟨a,ha'⟩ := hx
        refine ⟨‖z‖*a,fun j => ?_⟩
        rw [map_smul,norm_smul,mul_left_comm _ ‖z‖ a]
        exact mul_le_mul_of_nonneg_left (ha' j) (norm_nonneg _)
    let L := fun j : ℕ => ((↑(q^(N*j)):ℂ)⁻¹) • (S^j).toContinuousLinearMap
    have hL (j:ℕ) (x:R) : ‖L j x‖=‖(S^j) x‖/q^(N*j) := by
      change ‖((↑(q^(N*j)):ℂ)⁻¹) • ((S^j) x)‖ = _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ q^(N*j)), div_eq_inv_mul]
    have hpoint (x:R) : ∃ B:ℝ, ∀ j, ‖L j x‖ ≤ B := by
      let n := Module.finrank ℂ R
      obtain ⟨a,ha'⟩ := hspan ((S^n) x) (by rw [← hr]; exact ⟨x,rfl⟩)
      obtain ⟨b,hb'⟩ := ((Finset.range n).finite_toSet.image (fun j => ‖L j x‖)).bddAbove
      refine ⟨max b a,fun j => ?_⟩
      rcases lt_or_ge j n with hj | hj
      · exact (hb' ⟨j,Finset.mem_range.mpr hj,rfl⟩).trans (le_max_left _ _)
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
      apply le_trans _ (le_max_right _ _)
      rw [hL, div_le_iff₀ (by positivity), Nat.add_comm n, pow_add, Module.End.mul_apply, mul_comm a]
      have ha0 : 0 ≤ a := by simpa using (norm_nonneg _).trans (ha' 0)
      exact (ha' l).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq.le (Nat.mul_le_mul_left N (Nat.le_add_right _ _))) ha0)
    obtain ⟨c,hc⟩ := banach_steinhaus (g := L) hpoint
    refine ⟨max 1 c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun j x => ?_⟩
    have hu := ((L j).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hc j).trans (le_max_right 1 c)) (norm_nonneg _))
    rw [hL,div_le_iff₀ (by positivity)] at hu
    exact hu.trans_eq (by ring)
  refine ⟨hprobes,hpow,hbd,?_⟩
  obtain ⟨n,g,hg⟩ := hprobes
  obtain ⟨c,hc,hbound⟩ := hbd
  let P : R →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi (fun i => ev.flip (g i))
  obtain ⟨b,hb,hanti⟩ := P.injective_iff_antilipschitz.mp hg
  let u := fun i => (ft (g i).val).val
  let K := ⋃ i, tsupport (u i : E → ℂ)
  have hK : IsCompact K := isCompact_iUnion (fun i => (ht _).mp (ft (g i).val).property)
  have hKo : IsOpen K := by
    apply isOpen_iUnion
    intro i
    have hcl : IsClopen (Function.support (u i:E → ℂ)) :=
      ((u i).isLocallyConstant.isClopen_fiber 0).compl
    rw [tsupport, hcl.isClosed.closure_eq]
    exact hcl.isOpen
  choose B hB using fun i => hK.exists_bound_of_continuousOn (u i).continuous.continuousOn
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  let Z := max 1 M
  have hZ : 0 < Z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  let L := (ev.flip h).toContinuousLinearMap
  refine ⟨K,(‖L‖+1)*c*(b:ℝ)*Z,hK,hKo,by positivity,fun l j => ?_⟩
  obtain ⟨W,r,hr',hW⟩ := hw l
  have hmeas : MeasurableSet (cut l) :=
    (ha.inter (isClosed_le hd.norm continuous_const)).measurableSet
  have hpr : ‖P r‖ ≤ Z * (μ (K∩cut l)).toReal := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ Z * (μ (K∩cut l)).toReal)).mpr
    intro i
    change ‖ev r (g i)‖ ≤ _
    rw [hr',hW]
    change ‖∫ x in cut l, u i x ∂μ‖ ≤ _
    have heq : (∫ x in cut l, u i x ∂μ) = ∫ x in K∩cut l, u i x ∂μ := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas Set.inter_subset_right
      intro x hx
      by_contra hn
      exact hx.2 ⟨Set.mem_iUnion.mpr ⟨i,subset_tsupport _ hn⟩,hx.1⟩
    rw [heq]
    exact MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hK.measure_lt_top)
      (fun x hx => (hB i x hx.1).trans ((hM (Set.mem_range_self i)).trans (le_max_right _ _)))
  have hnr := hanti.le_mul_dist r 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hnr
  have hit (k:ℕ) (x:E) : ((δ^k) f).val x=f.val (π^k • x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' δ, Module.End.mul_apply, hδ, ih, ← mul_smul, pow_succ]
  have heq : (∫ x in cut l, f.val (π^j • x) ∂μ) = W ((δ^j) f) := by
    rw [hW]
    unfold val
    simp_rw [hit]
  rw [heq,(hpow r W hr' j).2]
  change ‖L ((S^j) r)‖ ≤ _
  calc
    _ ≤ (‖L‖+1) * (c*q^(N*j)*((b:ℝ)*(Z*(μ (K∩cut l)).toReal))) := by
      apply (L.le_opNorm _).trans
      exact mul_le_mul (by linarith) ((hbound j r).trans (mul_le_mul_of_nonneg_left
        (hnr.trans (mul_le_mul_of_nonneg_left hpr hb0.le)) (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by ring
