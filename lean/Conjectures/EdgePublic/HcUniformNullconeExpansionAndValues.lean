import Mathlib

section
open scoped Classical in
private theorem hcc39p0 : ((∀ (E G W J:Type) [TopologicalSpace E] [T2Space E] [Zero E] [Group G]
 (T:Submodule ℂ (LocallyConstant E ℂ)) (act:G → E → E)
 (pull:G → T ≃ₗ[ℂ] T) (ft:T ≃ₗ[ℂ] T)
 (U:ℕ → Set E) (N:Set E) (C:ℕ → Set E)
 (cut:ℕ → T →ₗ[ℂ] T) (TW:W → T →ₗ[ℂ] ℂ)
 (term:ℕ → J → T → T) (piece:ℕ → J → Set E) (K:ℕ),
 (∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 Monotone U → (∀ k, IsOpen (U k) ∧ IsClosed (U k)) →
 (⋃ k,U k)=Set.univ →
 (∀ k g X, act g X∈U k ↔ X∈U k) →
 (∀ k f X, (X∈U k → (cut k f).val X=f.val X) ∧
   (X∉U k → (cut k f).val X=0)) →
 (∀ g f X, (pull g f).val X=f.val (act g X)) →
 (∀ w g f, TW w (pull g f)=TW w f) →
 (∀ a, C a⊆C 0 ∧ IsOpen (C a) ∧ IsCompact (C a) ∧ 0∈C a) →
 (∀ V:Set E, IsOpen V → 0∈V → ∃ a, C a⊆V) →
 (∀ k, LocallyFinite (piece k)) →
 (∀ (k:ℕ) (f:T), tsupport (f.val:E → ℂ)⊆C 0 → ∀ S:Finset J,
   (∀ j, ¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ)) → j∈S) →
   cut (k+1) (ft f)-cut k (ft f)=∑ j∈S,term k j f) →
 (∀ w k, K≤k → ∀ j f, tsupport (f.val:E → ℂ)⊆C 0 → TW w (term k j f)=0) →
 let inv:=fun D:T →ₗ[ℂ] ℂ => ∀ g f, D (pull g f)=D f
 let supp:=fun (S:Set E) (D:T →ₗ[ℂ] ℂ) => ∀ f:T,
   (∀ X∈S,f.val X=0) → D f=0
 let DN:={D:T →ₗ[ℂ] ℂ | inv D ∧ supp N D}
 (∀ k, ∃ a:ℕ, ∀ D:T →ₗ[ℂ] ℂ, inv D → supp (U k) D →
   ∃ V∈DN, ∀ f:T, tsupport (f.val:E → ℂ)⊆C a → V (ft f)=D (ft f)) →
 (∀ a (D H:DN), (∀ f:T, tsupport (f.val:E → ℂ)⊆C a →
   D.val (ft f)=H.val (ft f)) → D=H) →
 (∀ k (f:T), {j | ¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ))}.Finite) ∧
 (∀ w k, K≤k → ∀ f:T, tsupport (f.val:E → ℂ)⊆C 0 →
   TW w (cut k (ft f))=TW w (ft f)) ∧
 (∀ f:T, ∃ k, ∀ l≥k, cut l f=f) ∧
 ∃ a:ℕ, ∀ w:W, ∃! D:DN,
   ∀ f:T, tsupport (f.val:E → ℂ)⊆C a → D.val (ft f)=TW w (ft f))) := by
  classical
  intro E G W J _ _ _ _ T act pull ft U N C cut TW term piece K
    hT hmono hU hcover hact hcut hpull htw hc _ hloc hpart hvan inv supp DN hext huniq
  have hcomp (f : T) : IsCompact (tsupport (f.val : E → ℂ)) := (hT _).mp f.prop
  have hfin (k : ℕ) (f : T) :
      {j | ¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ))}.Finite := by
    simpa only [Set.not_disjoint_iff_nonempty_inter] using
      (hloc k).finite_nonempty_inter_compact (hcomp (ft f))
  have hstop (f : T) : ∃ k, ∀ l ≥ k, cut l f = f := by
    obtain ⟨k,hk⟩ := (hcomp f).elim_directed_cover U (fun i => (hU i).1)
      (by rw [hcover]; exact Set.subset_univ _)
      (fun i j => ⟨max i j,hmono (le_max_left i j),hmono (le_max_right i j)⟩)
    refine ⟨k,fun l hl => Subtype.ext (LocallyConstant.ext fun X => ?_)⟩
    by_cases hx : X ∈ U l
    · exact (hcut l f X).1 hx
    · rw [(hcut l f X).2 hx]
      by_contra hn
      exact hx (hmono hl (hk (subset_tsupport (f.val : E → ℂ) (Ne.symm hn))))
  have hstab (w : W) (k : ℕ) (hk : K ≤ k) (f : T)
      (hf : tsupport (f.val : E → ℂ) ⊆ C 0) : TW w (cut k (ft f)) = TW w (ft f) := by
    have step (l : ℕ) (hl : k ≤ l) : TW w (cut (l+1) (ft f)) = TW w (cut l (ft f)) := by
      rw [← sub_eq_zero, ← map_sub, hpart l f hf (hfin l f).toFinset
        (fun j hj => (hfin l f).mem_toFinset.mpr hj), map_sum]
      exact Finset.sum_eq_zero (fun j _ => hvan w l (hk.trans hl) j f hf)
    have he (l : ℕ) (hl : k ≤ l) : TW w (cut l (ft f)) = TW w (cut k (ft f)) := by
      induction l, hl using Nat.le_induction with
      | base => rfl
      | succ l hl ih => exact (step l hl).trans ih
    obtain ⟨n,hn⟩ := hstop (ft f)
    exact (he (max k n) (le_max_left _ _)).symm.trans
      (congrArg (TW w) (hn _ (le_max_right _ _)))
  refine ⟨hfin,hstab,hstop,?_⟩
  obtain ⟨a,ha⟩ := hext K
  refine ⟨a,fun w => ?_⟩
  let D := (TW w).comp (cut K)
  have hi : inv D := by
    intro g f
    have he : cut K (pull g f) = pull g (cut K f) := by
      refine Subtype.ext (LocallyConstant.ext fun X => ?_)
      rw [hpull]
      by_cases hx : X ∈ U K
      · rw [(hcut K _ X).1 hx, hpull,(hcut K f _).1 ((hact K g X).mpr hx)]
      · rw [(hcut K _ X).2 hx,(hcut K f _).2 (mt (hact K g X).mp hx)]
    change TW w (cut K (pull g f)) = TW w (cut K f)
    rw [he,htw]
  have hs : supp (U K) D := by
    intro f hf
    have he : cut K f = 0 := by
      refine Subtype.ext (LocallyConstant.ext fun X => ?_)
      change (cut K f).val X = 0
      by_cases hx : X ∈ U K
      · exact ((hcut K f X).1 hx).trans (hf X hx)
      · exact (hcut K f X).2 hx
    change TW w (cut K f) = 0
    rw [he,map_zero]
  obtain ⟨V,hV,hv⟩ := ha D hi hs
  have hmatch (f : T) (hf : tsupport (f.val : E → ℂ) ⊆ C a) :
      V (ft f) = TW w (ft f) :=
    (hv f hf).trans (hstab w K le_rfl f (hf.trans (hc a).1))
  exact ⟨⟨V,hV⟩,hmatch,fun D' hm =>
    huniq a D' ⟨V,hV⟩ (fun f hf => (hm f hf).trans (hmatch f hf).symm)⟩
end

section
open scoped Classical in
private theorem hcc39p1 : ((∀ (F E G:Type) [NontriviallyNormedField F] [AddCommGroup E] [Module F E] [Group G]
 (T:Subgroup G) (g:G) (X:E) (r n:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (q:ℕ → E → Matrix (Fin n) (Fin n) F)
 (ad:G →* (E ≃ₗ[F] E)) (A:E ≃ₗ[F] E)
 (root:Fin r → T →* Fˣ) (v:Fin r → E) (d:Fin r → F),
 Function.Injective ρ →
 HasSum (fun k => q k X) (ρ g:Matrix (Fin n) (Fin n) F) →
 (∀ t∈T,ad t X=X) →
 (∀ t∈T,∀ k Y,q k (ad t Y)=(ρ t:Matrix (Fin n) (Fin n) F)*q k Y*
   ((↑((ρ t)⁻¹)):Matrix (Fin n) (Fin n) F)) →
 (∀ h:G, (∀ t∈T, Commute h t) → h∈T) →
 (∀ i, v i≠0 ∧ d i≠0) →
 (∀ i (t:T), ad t (v i)=(root i t:F) • v i) →
 (∀ i, A (ad g⁻¹ (v i)-v i)=d i • v i) →
 (∀ t∈T,Commute g t) ∧ ∃ h:T, (h:G)=g ∧ ∀ i, root i h≠1)) := by
  classical
  intro F E G _ _ _ _ T g X r n ρ q ad A root v d hρ hsum hx hq ht hv ha hA
  have hgt (t : G) (h : t ∈ T) : Commute g t := by
    let M := Matrix (Fin n) (Fin n) F
    have he (k : ℕ) : q k X * (ρ t : M) = (ρ t : M) * q k X := by
      have h' := hq t h k X
      rw [hx t h] at h'
      exact (congrArg (fun Z : M => Z * (ρ t : M)) h').trans
        (by simp only [mul_assoc,Units.inv_mul, mul_one])
    have hl := hsum.mul_right (ρ t : M)
    simp_rw [he] at hl
    apply hρ
    rw [map_mul, map_mul]
    exact Units.ext (hl.unique (hsum.mul_left (ρ t : M)))
  let u : T := ⟨g,ht g hgt⟩
  refine ⟨hgt,u,rfl,?_⟩
  intro i hi
  have ht' : ad g⁻¹ (v i) = v i := by
    have hh := ha i u⁻¹
    rw [map_inv,hi,inv_one,Units.val_one,one_smul] at hh
    exact hh
  have he := hA i
  rw [ht',sub_self,map_zero] at he
  exact smul_ne_zero (hv i).2 (hv i).1 he.symm
end

section
open scoped Classical in
private theorem hcc39p2 : (∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (Ω:Set E) (f g:E → ℂ) (T:Submodule ℂ (LocallyConstant E ℂ)),
 IsOpen Ω →
 (∀ b, b∈T ↔ HasCompactSupport (b:E → ℂ)) →
 (∀ X∈Ω, ∃ V:Set E, IsOpen V ∧ X∈V ∧
   ∀ Y∈V, f Y=f X ∧ g Y=g X) →
 (∀ b:T, tsupport (b.val:E → ℂ)⊆Ω →
   (∫ X, b.val X*f X ∂μ)=(∫ X, b.val X*g X ∂μ)) →
 ∀ X∈Ω, f X=g X) := by
  classical
  intro F E _ _ _ _ _ _ _ _ μ _ Ω f g T ho ht hl he X hx
  obtain ⟨V,hv,hxv,hc⟩ := hl X hx
  let e := (Module.finBasis F E).equivFun.toContinuousLinearEquiv.toHomeomorph
  have hn := ((ho.inter hv).preimage e.symm.continuous).mem_nhds
    (show e X ∈ e.symm ⁻¹' (Ω ∩ V) by simpa using And.intro hx hxv)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let U := e ⁻¹' Metric.closedBall (e X) r
  have hu : IsClopen U := (IsUltrametricDist.isClopen_closedBall (e X) hr.ne').preimage e.continuous
  have hk : IsCompact U := e.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hxu : X ∈ U := Metric.mem_closedBall_self hr.le
  have hs : U ⊆ Ω ∩ V := by
    intro y hy
    have h : e.symm (e y) ∈ Ω ∩ V := hsub hy
    rwa [e.symm_apply_apply] at h
  let b := LocallyConstant.charFn ℂ hu
  have hb : Function.support (b : E → ℂ) ⊆ U := by
    intro y hy
    exact Classical.byContradiction fun h => hy ((LocallyConstant.charFn_eq_zero ℂ y hu).mpr h)
  have bt : b ∈ T := (ht b).mpr (HasCompactSupport.of_support_subset_isCompact hk hb)
  have bs : tsupport (b:E → ℂ) ⊆ Ω :=
    (closure_minimal hb hu.1).trans (hs.trans Set.inter_subset_left)
  have eq : (∫ y, b y*f y ∂μ) = ∫ y, b y*g y ∂μ := he ⟨b,bt⟩ bs
  have aux (a : E → ℂ) (ha : ∀ y ∈ U, a y = a X) :
      (∫ y, b y*a y ∂μ) = μ.real U • a X := by
    have fe : (fun y => b y*a y) = U.indicator (fun _ => a X) := by
      funext y
      by_cases h : y ∈ U
      · rw [Set.indicator_of_mem h,(LocallyConstant.charFn_eq_one ℂ y hu).mpr h,one_mul,ha y h]
      rw [Set.indicator_of_notMem h,(LocallyConstant.charFn_eq_zero ℂ y hu).mpr h,zero_mul]
    rw [fe,MeasureTheory.integral_indicator hu.1.measurableSet,MeasureTheory.setIntegral_const]
  rw [aux f (fun y h => (hc y (hs h).2).1),aux g (fun y h => (hc y (hs h).2).2)] at eq
  exact smul_right_injective ℂ (ENNReal.toReal_pos
    (hu.2.measure_pos μ ⟨X,hxu⟩).ne' hk.measure_lt_top.ne).ne' eq
end

theorem Conjectures.EdgePublic.HcUniformNullconeExpansionAndValues : (by
  classical
  exact ((∀ (E G W J:Type) [TopologicalSpace E] [T2Space E] [Zero E] [Group G]
 (T:Submodule ℂ (LocallyConstant E ℂ)) (act:G → E → E)
 (pull:G → T ≃ₗ[ℂ] T) (ft:T ≃ₗ[ℂ] T)
 (U:ℕ → Set E) (N:Set E) (C:ℕ → Set E)
 (cut:ℕ → T →ₗ[ℂ] T) (TW:W → T →ₗ[ℂ] ℂ)
 (term:ℕ → J → T → T) (piece:ℕ → J → Set E) (K:ℕ),
 (∀ f, f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 Monotone U → (∀ k, IsOpen (U k) ∧ IsClosed (U k)) →
 (⋃ k,U k)=Set.univ →
 (∀ k g X, act g X∈U k ↔ X∈U k) →
 (∀ k f X, (X∈U k → (cut k f).val X=f.val X) ∧
   (X∉U k → (cut k f).val X=0)) →
 (∀ g f X, (pull g f).val X=f.val (act g X)) →
 (∀ w g f, TW w (pull g f)=TW w f) →
 (∀ a, C a⊆C 0 ∧ IsOpen (C a) ∧ IsCompact (C a) ∧ 0∈C a) →
 (∀ V:Set E, IsOpen V → 0∈V → ∃ a, C a⊆V) →
 (∀ k, LocallyFinite (piece k)) →
 (∀ (k:ℕ) (f:T), tsupport (f.val:E → ℂ)⊆C 0 → ∀ S:Finset J,
   (∀ j, ¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ)) → j∈S) →
   cut (k+1) (ft f)-cut k (ft f)=∑ j∈S,term k j f) →
 (∀ w k, K≤k → ∀ j f, tsupport (f.val:E → ℂ)⊆C 0 → TW w (term k j f)=0) →
 let inv:=fun D:T →ₗ[ℂ] ℂ => ∀ g f, D (pull g f)=D f
 let supp:=fun (S:Set E) (D:T →ₗ[ℂ] ℂ) => ∀ f:T,
   (∀ X∈S,f.val X=0) → D f=0
 let DN:={D:T →ₗ[ℂ] ℂ | inv D ∧ supp N D}
 (∀ k, ∃ a:ℕ, ∀ D:T →ₗ[ℂ] ℂ, inv D → supp (U k) D →
   ∃ V∈DN, ∀ f:T, tsupport (f.val:E → ℂ)⊆C a → V (ft f)=D (ft f)) →
 (∀ a (D H:DN), (∀ f:T, tsupport (f.val:E → ℂ)⊆C a →
   D.val (ft f)=H.val (ft f)) → D=H) →
 (∀ k (f:T), {j | ¬Disjoint (piece k j) (tsupport ((ft f).val:E → ℂ))}.Finite) ∧
 (∀ w k, K≤k → ∀ f:T, tsupport (f.val:E → ℂ)⊆C 0 →
   TW w (cut k (ft f))=TW w (ft f)) ∧
 (∀ f:T, ∃ k, ∀ l≥k, cut l f=f) ∧
 ∃ a:ℕ, ∀ w:W, ∃! D:DN,
   ∀ f:T, tsupport (f.val:E → ℂ)⊆C a → D.val (ft f)=TW w (ft f)) ∧
(∀ (F E G:Type) [NontriviallyNormedField F] [AddCommGroup E] [Module F E] [Group G]
 (T:Subgroup G) (g:G) (X:E) (r n:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (q:ℕ → E → Matrix (Fin n) (Fin n) F)
 (ad:G →* (E ≃ₗ[F] E)) (A:E ≃ₗ[F] E)
 (root:Fin r → T →* Fˣ) (v:Fin r → E) (d:Fin r → F),
 Function.Injective ρ →
 HasSum (fun k => q k X) (ρ g:Matrix (Fin n) (Fin n) F) →
 (∀ t∈T,ad t X=X) →
 (∀ t∈T,∀ k Y,q k (ad t Y)=(ρ t:Matrix (Fin n) (Fin n) F)*q k Y*
   ((↑((ρ t)⁻¹)):Matrix (Fin n) (Fin n) F)) →
 (∀ h:G, (∀ t∈T, Commute h t) → h∈T) →
 (∀ i, v i≠0 ∧ d i≠0) →
 (∀ i (t:T), ad t (v i)=(root i t:F) • v i) →
 (∀ i, A (ad g⁻¹ (v i)-v i)=d i • v i) →
 (∀ t∈T,Commute g t) ∧ ∃ h:T, (h:G)=g ∧ ∀ i, root i h≠1) ∧
∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (Ω:Set E) (f g:E → ℂ) (T:Submodule ℂ (LocallyConstant E ℂ)),
 IsOpen Ω →
 (∀ b, b∈T ↔ HasCompactSupport (b:E → ℂ)) →
 (∀ X∈Ω, ∃ V:Set E, IsOpen V ∧ X∈V ∧
   ∀ Y∈V, f Y=f X ∧ g Y=g X) →
 (∀ b:T, tsupport (b.val:E → ℂ)⊆Ω →
   (∫ X, b.val X*f X ∂μ)=(∫ X, b.val X*g X ∂μ)) →
 ∀ X∈Ω, f X=g X)) := by
  exact ⟨hcc39p0, hcc39p1, hcc39p2⟩
