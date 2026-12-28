import Mathlib

open MeasureTheory Metric TopologicalSpace Filter
-- Adapted from Conjectures.EdgePublic.HcVanishingAndConstantTorusDirection.
namespace EH9Aux
variable {T : Type} [NormedAddCommGroup T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T] (m : Measure T) [IsProbabilityMeasure m]
  [m.IsAddHaarMeasure]

omit [MeasurableSpace T] [BorelSpace T] in
lemma onto (φ : T → T) (h : Isometry φ) : Function.Surjective φ := by
  intro x
  have hc : IsClosed (Set.range φ) := (isCompact_range h.continuous).isClosed
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y, _, a, ha, hy⟩ := isCompact_univ.tendsto_subseq
    (x := fun n : ℕ => φ^[n] x) (fun _ => Set.mem_univ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε he
  have hh : dist (φ^[a N] x) (φ^[a (N+1)] x) < ε :=
    hN N le_rfl (N+1) (Nat.le_succ _)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (ha (Nat.lt_succ_self N))
  have hi (n : ℕ) : Isometry (φ^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  rw [hk, Nat.add_assoc, Function.iterate_add_apply, (hi _).dist_eq,
    Function.iterate_succ_apply'] at hh
  exact ⟨_, ⟨_,rfl⟩, hh⟩

lemma preserve [IsUltrametricDist T] (φ : T → T) (h : Isometry φ) :
    Function.Bijective φ ∧ MeasurePreserving φ m m := by
  have hs := onto φ h
  refine ⟨⟨h.injective,hs⟩, h.continuous.measurable, ?_⟩
  let S : Set (Set T) := {s | ∃ x r, s = ball x r}
  have hb : IsTopologicalBasis S := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x,r,rfl⟩
      exact isOpen_ball
    · intro a u ha hu
      obtain ⟨r,hr,hu'⟩ := Metric.isOpen_iff.mp hu a ha
      exact ⟨_,⟨a,r,rfl⟩,mem_ball_self hr,hu'⟩
  have hp : IsPiSystem S := by
    rintro _ ⟨a,r,rfl⟩ _ ⟨b,s,rfl⟩ ⟨x,hx,hy⟩
    rw [IsUltrametricDist.ball_eq_of_mem hx, IsUltrametricDist.ball_eq_of_mem hy]
    refine ⟨x,min r s,?_⟩
    ext
    simp [lt_min_iff]
  refine Measure.ext_of_generateFrom_of_iUnion S _ (BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom)
    hp (iUnion_ball_nat (0 : T)) (fun i => ⟨0,i,rfl⟩) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨a,r,rfl⟩
  obtain ⟨b,rfl⟩ := hs a
  rw [Measure.map_apply h.continuous.measurable isOpen_ball.measurableSet]
  have eq : φ ⁻¹' ball (φ b) r = (fun t => φ b - b + t) ⁻¹' ball (φ b) r := by
    ext t
    simp only [Set.mem_preimage, mem_ball, h.dist_eq, dist_eq_norm]
    rw [show φ b - b + t - φ b = t - b by abel]
  rw [eq, measure_preimage_add]

variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
  {ι : T →+ L} (hi : Isometry ι) (hrange : Set.range ι = {t : L | ‖t‖ ≤ 1})

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] in
include hi hrange in
lemma straighten (l : L) (R : T → L) (q : ℝ) (hl : l ≠ 0) (hz : R 0 = 0)
    (hq : q < 1) (hR : ∀ t y, ‖R t - R y‖ ≤ q * ‖l‖ * dist t y) :
    ∃ φ : T → T, Isometry φ ∧ ∀ t, l * ι (φ t) = l * ι t + R t := by
  have hb (t y : T) : ‖R t / l - R y / l‖ ≤ q * dist t y := by
    rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hl), mul_right_comm]
    exact hR t y
  have he (t : T) : ∃ z, ι z = ι t + R t / l := by
    change ι t + R t / l ∈ Set.range ι
    rw [hrange]
    have ht : ‖ι t‖ ≤ 1 := show ι t ∈ {a : L | ‖a‖ ≤ 1} from
      hrange ▸ (Set.mem_range_self t : ι t ∈ Set.range ι)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht ?_)
    have h := hb t 0
    rw [hz, zero_div, sub_zero, ← hi.dist_eq, map_zero, dist_zero_right] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans ht)
  choose φ hp using he
  refine ⟨φ, isometry_iff_dist_eq.mpr ?_, fun t => ?_⟩
  · intro t y
    by_cases h : t = y
    · simp [h]
    have hlt := (hb t y).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr h) hq)
    let a := ι t - ι y
    let b := R t / l - R y / l
    have ha : ‖a‖ = dist t y := by rw [← hi.dist_eq, dist_eq_norm]
    have hb' : ‖b‖ < ‖a‖ := ha.symm ▸ hlt
    rw [← hi.dist_eq (φ t), hp, hp, dist_eq_norm, add_sub_add_comm]
    change ‖a + b‖ = dist t y
    apply le_antisymm
    · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.le hlt.le)
    · have hh := IsUltrametricDist.norm_add_le_max (a+b) (-b)
      rw [add_neg_cancel_right, norm_neg] at hh
      exact ha.ge.trans ((le_max_iff.mp hh).resolve_right hb'.not_ge)
  · rw [hp,mul_add,mul_div_cancel₀ _ hl]

variable {ψ : L → ℂ} {π : L} (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1)
  (hc : Continuous ψ) (hm : ∀ t y, ψ (t+y) = ψ t * ψ y) (hn : ∃ t, ψ t ≠ 1)

include hi hrange hp hp' hc hm hn in
lemma vanish (A : ℝ) (hA : 0 < A) (r : ℕ) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ l : L, ‖l‖ = A → ∀ φ : T → T, Isometry φ →
      (∫ t, ψ (π^r * (l * ι (φ t)) / π^k) ∂m) = 0 := by
  obtain ⟨w, hw⟩ := hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').const_mul ‖w‖
  rw [mul_zero] at ht
  obtain ⟨n,hn'⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (show 0 < ‖π‖^r * A by positivity)))
  refine ⟨n,fun k hk l hl φ hφ => ?_⟩
  have hu : IsUltrametricDist T := ⟨fun a b c => by
    simpa only [hi.dist_eq] using IsUltrametricDist.dist_triangle_max (ι a) (ι b) (ι c)⟩
  have hpres := (preserve m φ hφ).2
  let F := fun t => ψ (π^r * (l * ι t) / π^k)
  have hF : Continuous F := hc.comp ((continuous_const.mul
    (continuous_const.mul hi.continuous)).div_const _)
  change (∫ t, F (φ t) ∂m) = 0
  rw [← integral_map hpres.measurable.aemeasurable hF.aestronglyMeasurable, hpres.map_eq]
  have hπ := norm_pos_iff.mp hp
  have hL := norm_pos_iff.mp (hl.symm ▸ hA : 0 < ‖l‖)
  have ha : w * π^k / (π^r * l) ∈ Set.range ι := by
    rw [hrange]
    change ‖_‖ ≤ 1
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hl, div_le_iff₀ (by positivity), one_mul]
    exact (hn' k hk).le
  obtain ⟨a,ha⟩ := ha
  have eq (t : T) : F (a+t) = ψ w * F t := by
    unfold F
    rw [map_add,ha,mul_add,mul_add,add_div,hm]
    congr 2
    field_simp
  have hh := integral_add_left_eq_self (μ := m) F a
  simp_rw [eq] at hh
  rw [integral_const_mul] at hh
  exact (mul_eq_zero.mp (show (ψ w - 1) * (∫ t, F t ∂m) = 0 by
    rw [sub_mul,hh,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hw)
end EH9Aux
theorem small {X : Type} [NormedAddCommGroup X] {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1)
    {p : X → Prop} (h : ∀ᶠ x in nhds (0:X), p x) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, ‖x‖ ≤ ρ^n → p x := by
  obtain ⟨ε,he,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).eventually (gt_mem_nhds he)]
    with n hn x hx
  exact hs (show x ∈ Metric.closedBall (0:X) ε by simpa using hx.trans (le_of_lt hn))


namespace EH9
lemma box (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    {x : E} {s : Set E} (hs : s ∈ nhds x) :
    ∃ U : Set E, IsOpen U ∧ IsCompact U ∧ x ∈ U ∧ U ⊆ s := by
  let e := (Module.finBasis F E).equivFunL.toHomeomorph
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.symm.continuous.continuousAt.preimage_mem_nhds (show s ∈ nhds (e.symm (e x)) by simpa))
  refine ⟨_, e.symm.isOpenMap _ (IsUltrametricDist.isOpen_closedBall (e x) hr.ne'),
    (isCompact_closedBall _ _).image e.symm.continuous, ⟨_,mem_closedBall_self hr.le,e.symm_apply_apply x⟩,
    Set.image_subset_iff.mpr h⟩

lemma estimate {F E : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]
    (f : F × E → F) (x : E) (l : F) (hl : l ≠ 0)
    (ha : AnalyticAt F f (0,x)) (hd : HasDerivAt (fun t => f (t,x)) l 0) :
    ∃ S ∈ nhds (0:F), ∃ P ∈ nhds x, ∀ z ∈ P, ∀ t ∈ S, ∀ u ∈ S,
      ‖f (t,z) - f (u,z) - (t-u)*l‖ ≤ 1/2 * ‖l‖ * ‖t-u‖ := by
  let D := fderiv F f (0,x)
  have hD : HasStrictFDerivAt f D (0,x) := ha.hasStrictFDerivAt
  have he : D (1,0) = l :=
    (hD.hasFDerivAt.comp_hasDerivAt (0:F)
      ((hasDerivAt_id' (0:F)).prodMk (hasDerivAt_const (0:F) x))).unique hd
  have hp : 0 < ‖l‖ := norm_pos_iff.mpr hl
  let c : NNReal := ⟨1/2 * ‖l‖, by positivity⟩
  obtain ⟨s,hs,h⟩ := hD.approximates_deriv_on_nhds (c := c)
    (Or.inr (show (0:ℝ) < 1/2 * ‖l‖ by positivity))
  obtain ⟨S,hS,P,hP,hsub⟩ := mem_nhds_prod_iff.mp hs
  refine ⟨S,hS,P,hP,fun z hz t ht u hu => ?_⟩
  have hh := h (t,z) (hsub ⟨ht,hz⟩) (u,z) (hsub ⟨hu,hz⟩)
  have eq : D (t-u,0) = (t-u)*l := by
    rw [show (t-u,(0:E)) = (t-u) • ((1:F),(0:E)) by simp, map_smul, he, smul_eq_mul]
  rw [show (t,z) - (u,z) = (t-u,0) by simp, eq, Prod.norm_def] at hh
  simp only [norm_zero, max_eq_left (norm_nonneg _)] at hh
  exact hh

set_option maxHeartbeats 6000000 in
theorem part0 :
 ∀ (F E G H:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [IsUltrametricDist F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
 [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [NormedAddCommGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
 (m:MeasureTheory.Measure H) [m.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure m]
 (ι:H →+ F) (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (ad:G →* (E ≃L[F] E)) (g:E → F → G) (K:Set E)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (pull:G → T ≃ₗ[ℂ] T)
 (avg:E → ℕ → T →ₗ[ℂ] T) (a:LocallyConstant E ℂ) (π:F) (ψ:F → ℂ)
 (phase:Set E → ℕ → E → T),
 Isometry ι → Set.range ι={t:F | ‖t‖≤1} →
 IsOpen K → IsCompact K → HasCompactSupport (a:E → ℂ) → tsupport (a:E → ℂ)⊆K →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∀ x,‖ψ x‖=1) → (∃ x,ψ x≠1) →
 (∀ z:E,(∀ Y,B Y z=0) → z=0) →
 (∀ A X ξ,B (br A X) ξ=B A (br X ξ)) →
 Continuous (fun p:G×E => ad p.1 p.2) →
 (∀ A,Continuous (g A) ∧ g A 0=1) →
 (∀ A X ξ,AnalyticAt F (fun p:F×(E×E) => B (ad (g A p.1) p.2.1) p.2.2) (0,(X,ξ))) →
 (∀ A X ξ,HasDerivAt (fun t:F => B (ad (g A t) X) ξ) (B (br A X) ξ) 0) →
 (∀ h f X,(pull h f).val X=f.val (ad h X)) →
 (∀ U:Set E,IsOpen U → IsCompact U → ∀ k ξ X,
   (X∈U → (phase U k ξ).val X=a X*ψ (π^(-(k:ℤ))*B X ξ)) ∧
   (X∉U → (phase U k ξ).val X=0)) →
 (∀ A r f X,(avg A r f).val X=∫ t,(pull (g A (π^r*ι t)) f).val X ∂m) →
 (∀ A r f,∃ (n:ℕ) (c:Fin n → ℂ) (t:Fin n → H),
   (∑ j,c j)=1 ∧ avg A r f=∑ j,c j • pull (g A (π^r*ι (t j))) f) →
 let van:=fun (U V:Set E) (k₀:ℕ) => ∀ k≥k₀,∀ ξ∈V,∀ W:T →ₗ[ℂ] ℂ,
   (∀ h f,W (pull h f)=W f) → W (phase U k ξ)=0
 (∀ X ξ,X∈K → br X ξ≠0 → ∃ A:E,B (br A X) ξ≠0) ∧
 (∀ A X ξ,X∈K → B (br A X) ξ≠0 →
   ∃ (U V:Set E) (r k₀:ℕ),IsOpen U ∧ IsCompact U ∧ X∈U ∧ U⊆K ∧
   IsOpen V ∧ IsCompact V ∧ ξ∈V ∧
   (∀ Z∈U,∀ η∈V,∃ (l:F) (φ:H → H),‖l‖=‖B (br A X) ξ‖ ∧
     Isometry φ ∧ Function.Bijective φ ∧ MeasureTheory.MeasurePreserving φ m m ∧
     ∀ t,B (ad (g A (π^r*ι t)) Z) η=B Z η+π^r*l*ι (φ t)) ∧
   (∀ k≥k₀,∀ η∈V,avg A r (phase U k η)=0) ∧ van U V k₀) ∧
 ∀ C:Set (E×E),IsCompact C → (∀ p∈C,p.1∈K ∧ br p.1 p.2≠0) →
 ∃ (n k₀:ℕ) (U V:Fin n → Set E),
 (∀ i,IsOpen (U i) ∧ IsCompact (U i) ∧ U i⊆K ∧ IsOpen (V i) ∧ IsCompact (V i)) ∧
 C⊆⋃ i,(U i ×ˢ V i) ∧ ∀ i,van (U i) (V i) k₀ := by
  classical
  intro F E G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ ι br B ad g K T pull avg a π ψ phase
    hi hrange ho _ _ _ _ hp hp' hc _ hm _ hn nd inv had hg ha hd pullEq ph av fin van
  let : CompleteSpace E := FiniteDimensional.completeSpace F E
  let : IsUltrametricDist H := ⟨fun a b c => by
    simpa only [hi.dist_eq] using IsUltrametricDist.dist_triangle_max (ι a) (ι b) (ι c)⟩
  have dir (X ξ : E) (_ : X ∈ K) (ne : br X ξ ≠ 0) : ∃ A:E,B (br A X) ξ ≠ 0 := by
    by_contra! h
    exact ne (nd _ fun Y => (inv Y X ξ).symm.trans (h Y))
  have loc : (∀ A X ξ,X∈K → B (br A X) ξ≠0 →
   ∃ (U V:Set E) (r k₀:ℕ),IsOpen U ∧ IsCompact U ∧ X∈U ∧ U⊆K ∧
   IsOpen V ∧ IsCompact V ∧ ξ∈V ∧
   (∀ Z∈U,∀ η∈V,∃ (l:F) (φ:H → H),‖l‖=‖B (br A X) ξ‖ ∧
     Isometry φ ∧ Function.Bijective φ ∧ MeasureTheory.MeasurePreserving φ m m ∧
     ∀ t,B (ad (g A (π^r*ι t)) Z) η=B Z η+π^r*l*ι (φ t)) ∧
   (∀ k≥k₀,∀ η∈V,avg A r (phase U k η)=0) ∧ van U V k₀) := by
    intro A X ξ hx hl
    let l := B (br A X) ξ
    let f := fun p : F × (E × E) => B (ad (g A p.1) p.2.1) p.2.2
    obtain ⟨S,hS,P,hP,est⟩ := estimate f (X,ξ) l hl (ha A X ξ) (hd A X ξ)
    obtain ⟨J,hJ,L,hL,sub⟩ := mem_nhds_prod_iff.mp hP
    obtain ⟨U,ou,cu,xu,su⟩ := box F
      (inter_mem (inter_mem hJ (ho.mem_nhds hx)) (a.isLocallyConstant.eventually_eq X))
    obtain ⟨V,ov,cv,xv,sv⟩ := box F hL
    have unit (y : E) : (1 : E ≃L[F] E) y = y := rfl
    obtain ⟨D,_,od,_,one,inc,tube⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (1:G))) cu (ou.preimage had)
      (by rintro ⟨b,y⟩ ⟨hb,hy⟩; change b = 1 at hb; simpa [hb,unit] using hy)
    have mem : ∀ᶠ t in nhds (0:F), t ∈ S ∧ g A t ∈ D ∧ (g A t)⁻¹ ∈ D := by
      have h1 : (1:G) ∈ D := one (Set.mem_singleton _)
      exact (show ∀ᶠ t in nhds (0:F), t ∈ S from hS).and
        (((hg A).1.continuousAt.eventually (od.eventually_mem (by rwa [(hg A).2]))).and
          ((hg A).1.inv.continuousAt.eventually (od.eventually_mem (by change (g A 0)⁻¹ ∈ D; rwa [(hg A).2,inv_one]))))
    obtain ⟨r,h⟩ := (small hp hp' mem).exists
    let b := π^r
    have hb : b ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hp)
    have ok (t : H) := h (b * ι t) (by
      have ht : ‖ι t‖ ≤ 1 := show ι t ∈ {z:F | ‖z‖ ≤ 1} from
        hrange ▸ (Set.mem_range_self t : ι t ∈ Set.range ι)
      rw [norm_mul,show ‖b‖ = ‖π‖^r from norm_pow _ _]
      exact mul_le_of_le_one_right (by positivity) ht)
    have st (Z) (hz : Z ∈ U) (η) (he : η ∈ V) :
        ∃ φ : H → H, Isometry φ ∧
          ∀ t, B (ad (g A (π^r*ι t)) Z) η = B Z η + π^r*l*ι (φ t) := by
      let R := fun t : H => f (b*ι t,(Z,η)) - B Z η - b*l*ι t
      have z : R 0 = 0 := by simp [R,f,(hg A).2,unit]
      have e (t u : H) : ‖R t - R u‖ ≤ 1/2 * ‖b*l‖ * dist t u := by
        have hh := est (Z,η) (sub ⟨(su hz).1.1,sv he⟩) _ (ok t).1 _ (ok u).1
        rw [show R t - R u = f (b*ι t,(Z,η)) - f (b*ι u,(Z,η)) -
          (b*ι t-b*ι u)*l by unfold R; ring]
        refine hh.trans (le_of_eq ?_)
        rw [← mul_sub,norm_mul,norm_mul,← hi.dist_eq,dist_eq_norm]
        ring
      obtain ⟨φ,hφ,eq⟩ := EH9Aux.straighten hi hrange (b*l) R (1/2)
        (mul_ne_zero hb hl) z (by norm_num) e
      refine ⟨φ,hφ,fun t => ?_⟩
      change f (b*ι t,(Z,η)) = B Z η + b*l*ι (φ t)
      rw [eq]
      unfold R
      ring
    obtain ⟨n,hn'⟩ := EH9Aux.vanish m hi hrange hp hp' hc.continuous hm hn ‖l‖
      (norm_pos_iff.mpr hl) r
    have zero (k) (hk : k ≥ n) (η) (he : η ∈ V) : avg A r (phase U k η) = 0 := by
      apply Subtype.ext
      apply LocallyConstant.ext
      intro Z
      rw [av]
      change (∫ t, _ ∂m) = (0:ℂ)
      simp_rw [pullEq]
      by_cases hz : Z ∈ U
      · obtain ⟨φ,hφ,eq⟩ := st Z hz η he
        have ev (t : H) : (phase U k η).val (ad (g A (π^r*ι t)) Z) =
            (a X * ψ (π^(-(k:ℤ)) * B Z η)) * ψ (π^r * (l * ι (φ t)) / π^k) := by
          have hin : ad (g A (π^r*ι t)) Z ∈ U :=
            tube (show (g A (b*ι t),Z) ∈ _ from ⟨(ok t).2.1,inc hz⟩)
          have amp : a (ad (g A (π^r*ι t)) Z) = a X := (su hin).2
          rw [(ph U ou cu k η _).1 hin,amp,eq,mul_add,hm,← mul_assoc]
          rw [zpow_neg,zpow_natCast, div_eq_mul_inv,mul_comm (π^k)⁻¹ (π^r*l*_),
            mul_assoc (π^r)]
        simp_rw [ev]
        rw [integral_const_mul,hn' k hk l rfl φ hφ,mul_zero]
      · have ev (t : H) : (phase U k η).val (ad (g A (π^r*ι t)) Z) = 0 := by
          apply (ph U ou cu k η _).2
          intro hin
          have hh : ad (g A (π^r*ι t))⁻¹ (ad (g A (π^r*ι t)) Z) ∈ U :=
            tube (show ((g A (b*ι t))⁻¹,ad (g A (π^r*ι t)) Z) ∈ _ from ⟨(ok t).2.2,inc hin⟩)
          apply hz
          rw [map_inv] at hh
          exact (ad (g A (π^r*ι t))).symm_apply_apply Z ▸ (show (ad (g A (π^r*ι t))).symm (ad (g A (π^r*ι t)) Z) ∈ U from hh)
        simp_rw [ev]
        exact integral_zero _ _
    refine ⟨U,V,r,n,ou,cu,xu,fun _ hz => (su hz).1.2,ov,cv,xv,?_,zero,?_⟩
    · intro Z hz η he
      obtain ⟨φ,hφ,eq⟩ := st Z hz η he
      exact ⟨l,φ,rfl,hφ,(EH9Aux.preserve m φ hφ).1,(EH9Aux.preserve m φ hφ).2,eq⟩
    · intro k hk η he W hw
      obtain ⟨j,c,t,hs,eq⟩ := fin A r (phase U k η)
      have hh := congrArg W (eq.symm.trans (zero k hk η he))
      simpa only [map_sum,map_smul,hw,smul_eq_mul,← Finset.sum_mul,hs,one_mul,map_zero] using hh
  refine ⟨dir,loc,?_⟩
  intro C cc hC
  have cover (p : C) : ∃ U V : Set E, ∃ n : ℕ,
      (IsOpen U ∧ IsCompact U ∧ U ⊆ K ∧ IsOpen V ∧ IsCompact V) ∧
      p.val ∈ U ×ˢ V ∧ van U V n := by
    obtain ⟨h1,h2⟩ := hC _ p.property
    obtain ⟨A,ha'⟩ := dir _ _ h1 h2
    obtain ⟨U,V,_,n,ou,cu,xu,su,ov,cv,xv,_,_,hv⟩ := loc _ _ _ h1 ha'
    exact ⟨U,V,n,⟨ou,cu,su,ov,cv⟩,⟨xu,xv⟩,hv⟩
  choose U V n props using cover
  obtain ⟨s,hs⟩ := cc.elim_finite_subcover (fun p => U p ×ˢ V p)
    (fun p => (props p).1.1.prod (props p).1.2.2.2.1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(props ⟨x,hx⟩).2.1⟩)
  let e := s.equivFin.symm
  refine ⟨s.card,s.sup n,fun i => U (e i),fun i => V (e i),fun i => (props _).1,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp'',hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
    obtain ⟨i,hi'⟩ := e.surjective ⟨p,hp''⟩
    exact Set.mem_iUnion.mpr ⟨i,by simpa only [hi'] using hx'⟩
  · intro i k hk
    exact (props (e i)).2.2 k ((Finset.le_sup (f := n) (e i).property).trans hk)

set_option maxHeartbeats 6000000 in
theorem part1 :
 ∀ (F E G:Type) [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [Group G] (n:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (ad:G →* (E ≃ₗ[F] E)) (D:E →ₗ[F] Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →ₗ[F] E) (br:E →ₗ[F] E →ₗ[F] E)
 (g:G) (A R:E →L[F] E) (At:E →ₗ[F] E) (γ:E → G) (f h:E → E),
 let B:=fun X Y:E => Matrix.trace (D X*D Y)
 (∀ Z:E,(∀ Y,B Y Z=0) → Z=0) →
 (∀ X Y,D (br X Y)=D X*D Y-D Y*D X) →
 (∀ M Y,Matrix.trace (D (p M)*D Y)=Matrix.trace (M*D Y)) →
 (∀ h Y,D (ad h Y)=(ρ h:Matrix (Fin n) (Fin n) F)*D Y*
   ((↑((ρ h)⁻¹)):Matrix (Fin n) (Fin n) F)) →
 (∀ Y,A Y=p ((ρ g:Matrix (Fin n) (Fin n) F)*D Y)) →
 (∀ Y Z,B (A Y) Z=B Y (At Z)) →
 let X:=p ((ρ g:Matrix (Fin n) (Fin n) F)-1)
 γ 0=1 → γ X=g →
 (∀ᶠ Y in nhds (0:E),f Y=p ((ρ (g*γ Y):Matrix (Fin n) (Fin n) F)-1)-X) →
 (∀ᶠ Y in nhds (0:E),h Y=p ((ρ (g⁻¹*γ (X+Y)):Matrix (Fin n) (Fin n) F)-1)) →
 f 0=0 → h 0=0 → HasFDerivAt f A 0 → HasFDerivAt h R 0 →
 (∀ᶠ Y in nhds (0:E),f (h Y)=Y) → (∀ᶠ Y in nhds (0:E),h (f Y)=Y) →
 A.comp R=ContinuousLinearMap.id F E ∧ R.comp A=ContinuousLinearMap.id F E ∧
 Function.Bijective A ∧
 (∀ Y,A (ad g⁻¹ Y-Y)=br Y X) ∧ Function.Bijective At ∧
 ∀ ξ:E,br X ξ=0 → ad g (At ξ)=At ξ := by
  classical
  intro F E G _ _ _ _ _ n ρ ad D p br g A R At γ f h B nd hb hp hd ha ht X
    _ _ _ _ f0 h0 df dh fh hf
  have ar : A.comp R = ContinuousLinearMap.id F E := by
    have d := (show HasFDerivAt f A (h 0) by rwa [h0]).comp 0 dh
    exact (d.congr_of_eventuallyEq (show id =ᶠ[nhds (0:E)] f ∘ h from
      EventuallyEq.symm fh)).unique (hasFDerivAt_id _)
  have ra : R.comp A = ContinuousLinearMap.id F E := by
    have d := (show HasFDerivAt h R (f 0) by rwa [f0]).comp 0 df
    exact (d.congr_of_eventuallyEq (show id =ᶠ[nhds (0:E)] h ∘ f from
      EventuallyEq.symm hf)).unique (hasFDerivAt_id _)
  have sur : Function.Surjective A := fun y => ⟨R y, DFunLike.congr_fun ar y⟩
  have sym (y z : E) : B y z = B z y := Matrix.trace_mul_comm _ _
  have extB (y z : E) (e : ∀ u, B u y = B u z) : y = z := by
    apply sub_eq_zero.mp
    apply nd
    intro u
    unfold B
    rw [map_sub,mul_sub,Matrix.trace_sub, sub_eq_zero]
    exact e u
  have inv (u v w : E) : B (br u v) w = B u (br v w) := by
    unfold B
    rw [hb,hb,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.mul_assoc,
      Matrix.trace_mul_cycle (D v) (D u) (D w)]
    rw [Matrix.trace_mul_cycle (D w) (D v) (D u),Matrix.mul_assoc]
  have act (Y : E) : A (ad g⁻¹ Y - Y) = br Y X := by
    apply extB
    intro u
    rw [sym u,← inv, sym (br u Y)]
    unfold B X
    rw [ha,hp,hp,hb,map_sub,hd,map_inv,inv_inv, mul_sub,
      ← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]
    rw [sub_mul,sub_mul,one_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (D u) (D Y),sub_self,sub_zero,
      Matrix.trace_mul_cycle (D Y) _ _, Matrix.trace_mul_cycle (D u) _ _]
    simp only [Matrix.mul_assoc]
  have inj : Function.Injective At := by
    intro y z e
    apply extB
    intro u
    obtain ⟨v,rfl⟩ := sur u
    rw [ht,ht,e]
  refine ⟨ar,ra,⟨Function.LeftInverse.injective (g := R) (fun y => DFunLike.congr_fun ra y),sur⟩,
    act, ⟨inj, (LinearMap.injective_iff_surjective.mp inj)⟩, ?_⟩
  intro ξ hξ
  apply extB
  intro y
  have eq : B (ad g⁻¹ y) (At ξ) = B y (At ξ) := by
    rw [← ht,← ht,← sub_eq_zero]
    have e : B (A (ad g⁻¹ y - y)) ξ = 0 := by
      rw [act,inv,hξ]
      simp [B]
    rw [map_sub] at e
    simpa only [B,map_sub,sub_mul,Matrix.trace_sub] using e
  rw [← eq]
  unfold B
  rw [hd,hd,map_inv,inv_inv,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle,← Matrix.mul_assoc]

set_option maxHeartbeats 6000000 in
theorem part2 :
 ∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
 (n:ℕ) (D:E →ₗ[F] Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →ₗ[F] E) (g:(Matrix (Fin n) (Fin n) F)ˣ)
 (A At ad:E ≃ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F) (N:Set E),
 (∀ Y,A Y=p ((g:Matrix (Fin n) (Fin n) F)*D Y)) →
 (∀ Y Z,B (A Y) Z=B Y (At Z)) →
 0∈N →
 let orth:=fun P:Submodule F E => {Y:E | ∀ Z∈P,B Z Y=0}
 let flag:=fun (w:Fin n → ℤ) (P:Submodule F E) =>
   (∀ Y:E,Y∈P ↔ (∀ i j,w i>w j → D Y i j=0)) ∧
   (∀ M:Matrix (Fin n) (Fin n) F,(∀ i j,w i>w j → M i j=0) → p M∈P) ∧
   ∀ i j,w i>w j → (g:Matrix (Fin n) (Fin n) F) i j=0
 (∀ ζ∈N,ζ≠0 → ad ζ=ζ →
   ∃ (w:Fin n → ℤ) (P:Submodule F E),flag w P ∧ ζ∈orth P ∧ orth P⊆N) →
 (∀ w P,flag w P → A '' (P:Set E)=(P:Set E) ∧
   At '' orth P=orth P ∧ At.symm '' orth P=orth P) ∧
 ∀ ξ:E,ξ∉N → ad (At ξ)=At ξ → At ξ∉N := by
  classical
  intro F E _ _ _ _ n D p g A At ad B N hA ht hN orth flag hw
  have main (w) (P : Submodule F E) (hf : flag w P) :
      A '' (P:Set E) = P ∧ At '' orth P = orth P ∧ At.symm '' orth P = orth P := by
    have hmem (Y : E) (hy : Y ∈ P) : A Y ∈ P := by
      rw [hA]
      apply hf.2.1
      intro i j hij
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : w i > w k
      · rw [hf.2.2 i k h, zero_mul]
      · rw [(hf.1 Y).mp hy k j (by omega), mul_zero]
    have eq : P.map A.toLinearMap = P :=
      Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.mpr
        (fun _ hy => hmem _ hy)) (LinearEquiv.finrank_map_eq A P).ge
    have im : A '' (P:Set E) = P := congrArg SetLike.coe eq
    have hiff (y : E) : At y ∈ orth P ↔ y ∈ orth P := by
      constructor
      · intro h z hz
        obtain ⟨u,hu,rfl⟩ := (show z ∈ A '' (P:Set E) by rwa [im])
        rw [ht]
        exact h u hu
      · intro h z hz
        rw [← ht]
        exact h _ (hmem z hz)
    refine ⟨im, Set.ext fun y => ⟨?_,?_⟩, Set.ext fun y => ⟨?_,?_⟩⟩
    · rintro ⟨u,hu,rfl⟩
      exact (hiff u).mpr hu
    · intro hy
      exact ⟨At.symm y,(hiff _).mp (by simpa using hy),At.apply_symm_apply _⟩
    · rintro ⟨u,hu,rfl⟩
      exact (hiff _).mp (by simpa using hu)
    · intro hy
      exact ⟨At y,(hiff _).mpr hy,At.symm_apply_apply _⟩
  refine ⟨main,fun ξ hx had hn => ?_⟩
  have ne : At ξ ≠ 0 := fun h => hx ((At.injective (h.trans (map_zero At).symm)) ▸ hN)
  obtain ⟨w,P,hf,hp,hs⟩ := hw _ hn ne had
  apply hx
  apply hs
  rw [← (main w P hf).2.2]
  exact ⟨_,hp,At.symm_apply_apply _⟩

set_option maxHeartbeats 6000000 in
theorem part3 :
 ∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] (N:Set E) (f:E×E → E) (O:Set (E×E)) (z:E×E),
 IsClosed N → IsOpen O → z∈O → ContinuousOn f O → f z∉N →
 ∃ U V L:Set E,IsOpen U ∧ IsCompact U ∧ z.1∈U ∧
 IsOpen V ∧ IsCompact V ∧ z.2∈V ∧ U×ˢ V⊆O ∧ IsCompact L ∧
 f '' (U×ˢ V)⊆L ∧ Disjoint L N := by
  intro F E _ _ _ _ _ _ N f O z hn ho hz hc hf
  have h : O ∩ f ⁻¹' Nᶜ ∈ nhds z :=
    inter_mem (ho.mem_nhds hz) ((hc.continuousAt (ho.mem_nhds hz)).preimage_mem_nhds
      (hn.isOpen_compl.mem_nhds hf))
  obtain ⟨S,hS,T,hT,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U,hu,cu,xu,su⟩ := box F hS
  obtain ⟨V,hv,cv,xv,sv⟩ := box F hT
  have sub := (Set.prod_mono su sv).trans hs
  have hO := sub.trans Set.inter_subset_left
  refine ⟨U,V,_,hu,cu,xu,hv,cv,xv,hO,(cu.prod cv).image_of_continuousOn (hc.mono hO),
    Set.Subset.rfl,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (sub hx).2

end EH9
theorem Conjectures.EdgePublic.HcStationaryTransposeAvoidsNullcone : (by
  classical
  exact ((∀ (F E G H:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [ProperSpace F] [IsUltrametricDist F] [NormedAddCommGroup E]
 [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
 [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [NormedAddCommGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
 (m:MeasureTheory.Measure H) [m.IsAddHaarMeasure] [MeasureTheory.IsProbabilityMeasure m]
 (ι:H →+ F) (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F)
 (ad:G →* (E ≃L[F] E)) (g:E → F → G) (K:Set E)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (pull:G → T ≃ₗ[ℂ] T)
 (avg:E → ℕ → T →ₗ[ℂ] T) (a:LocallyConstant E ℂ) (π:F) (ψ:F → ℂ)
 (phase:Set E → ℕ → E → T),
 Isometry ι → Set.range ι={t:F | ‖t‖≤1} →
 IsOpen K → IsCompact K → HasCompactSupport (a:E → ℂ) → tsupport (a:E → ℂ)⊆K →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∀ x,‖ψ x‖=1) → (∃ x,ψ x≠1) →
 (∀ z:E,(∀ Y,B Y z=0) → z=0) →
 (∀ A X ξ,B (br A X) ξ=B A (br X ξ)) →
 Continuous (fun p:G×E => ad p.1 p.2) →
 (∀ A,Continuous (g A) ∧ g A 0=1) →
 (∀ A X ξ,AnalyticAt F (fun p:F×(E×E) => B (ad (g A p.1) p.2.1) p.2.2) (0,(X,ξ))) →
 (∀ A X ξ,HasDerivAt (fun t:F => B (ad (g A t) X) ξ) (B (br A X) ξ) 0) →
 (∀ h f X,(pull h f).val X=f.val (ad h X)) →
 (∀ U:Set E,IsOpen U → IsCompact U → ∀ k ξ X,
   (X∈U → (phase U k ξ).val X=a X*ψ (π^(-(k:ℤ))*B X ξ)) ∧
   (X∉U → (phase U k ξ).val X=0)) →
 (∀ A r f X,(avg A r f).val X=∫ t,(pull (g A (π^r*ι t)) f).val X ∂m) →
 (∀ A r f,∃ (n:ℕ) (c:Fin n → ℂ) (t:Fin n → H),
   (∑ j,c j)=1 ∧ avg A r f=∑ j,c j • pull (g A (π^r*ι (t j))) f) →
 let van:=fun (U V:Set E) (k₀:ℕ) => ∀ k≥k₀,∀ ξ∈V,∀ W:T →ₗ[ℂ] ℂ,
   (∀ h f,W (pull h f)=W f) → W (phase U k ξ)=0
 (∀ X ξ,X∈K → br X ξ≠0 → ∃ A:E,B (br A X) ξ≠0) ∧
 (∀ A X ξ,X∈K → B (br A X) ξ≠0 →
   ∃ (U V:Set E) (r k₀:ℕ),IsOpen U ∧ IsCompact U ∧ X∈U ∧ U⊆K ∧
   IsOpen V ∧ IsCompact V ∧ ξ∈V ∧
   (∀ Z∈U,∀ η∈V,∃ (l:F) (φ:H → H),‖l‖=‖B (br A X) ξ‖ ∧
     Isometry φ ∧ Function.Bijective φ ∧ MeasureTheory.MeasurePreserving φ m m ∧
     ∀ t,B (ad (g A (π^r*ι t)) Z) η=B Z η+π^r*l*ι (φ t)) ∧
   (∀ k≥k₀,∀ η∈V,avg A r (phase U k η)=0) ∧ van U V k₀) ∧
 ∀ C:Set (E×E),IsCompact C → (∀ p∈C,p.1∈K ∧ br p.1 p.2≠0) →
 ∃ (n k₀:ℕ) (U V:Fin n → Set E),
 (∀ i,IsOpen (U i) ∧ IsCompact (U i) ∧ U i⊆K ∧ IsOpen (V i) ∧ IsCompact (V i)) ∧
 C⊆⋃ i,(U i ×ˢ V i) ∧ ∀ i,van (U i) (V i) k₀) ∧
(∀ (F E G:Type) [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [Group G] (n:ℕ)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ)
 (ad:G →* (E ≃ₗ[F] E)) (D:E →ₗ[F] Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →ₗ[F] E) (br:E →ₗ[F] E →ₗ[F] E)
 (g:G) (A R:E →L[F] E) (At:E →ₗ[F] E) (γ:E → G) (f h:E → E),
 let B:=fun X Y:E => Matrix.trace (D X*D Y)
 (∀ Z:E,(∀ Y,B Y Z=0) → Z=0) →
 (∀ X Y,D (br X Y)=D X*D Y-D Y*D X) →
 (∀ M Y,Matrix.trace (D (p M)*D Y)=Matrix.trace (M*D Y)) →
 (∀ h Y,D (ad h Y)=(ρ h:Matrix (Fin n) (Fin n) F)*D Y*
   ((↑((ρ h)⁻¹)):Matrix (Fin n) (Fin n) F)) →
 (∀ Y,A Y=p ((ρ g:Matrix (Fin n) (Fin n) F)*D Y)) →
 (∀ Y Z,B (A Y) Z=B Y (At Z)) →
 let X:=p ((ρ g:Matrix (Fin n) (Fin n) F)-1)
 γ 0=1 → γ X=g →
 (∀ᶠ Y in nhds (0:E),f Y=p ((ρ (g*γ Y):Matrix (Fin n) (Fin n) F)-1)-X) →
 (∀ᶠ Y in nhds (0:E),h Y=p ((ρ (g⁻¹*γ (X+Y)):Matrix (Fin n) (Fin n) F)-1)) →
 f 0=0 → h 0=0 → HasFDerivAt f A 0 → HasFDerivAt h R 0 →
 (∀ᶠ Y in nhds (0:E),f (h Y)=Y) → (∀ᶠ Y in nhds (0:E),h (f Y)=Y) →
 A.comp R=ContinuousLinearMap.id F E ∧ R.comp A=ContinuousLinearMap.id F E ∧
 Function.Bijective A ∧
 (∀ Y,A (ad g⁻¹ Y-Y)=br Y X) ∧ Function.Bijective At ∧
 ∀ ξ:E,br X ξ=0 → ad g (At ξ)=At ξ) ∧
(∀ (F E:Type) [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
 (n:ℕ) (D:E →ₗ[F] Matrix (Fin n) (Fin n) F)
 (p:Matrix (Fin n) (Fin n) F →ₗ[F] E) (g:(Matrix (Fin n) (Fin n) F)ˣ)
 (A At ad:E ≃ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F) (N:Set E),
 (∀ Y,A Y=p ((g:Matrix (Fin n) (Fin n) F)*D Y)) →
 (∀ Y Z,B (A Y) Z=B Y (At Z)) →
 0∈N →
 let orth:=fun P:Submodule F E => {Y:E | ∀ Z∈P,B Z Y=0}
 let flag:=fun (w:Fin n → ℤ) (P:Submodule F E) =>
   (∀ Y:E,Y∈P ↔ (∀ i j,w i>w j → D Y i j=0)) ∧
   (∀ M:Matrix (Fin n) (Fin n) F,(∀ i j,w i>w j → M i j=0) → p M∈P) ∧
   ∀ i j,w i>w j → (g:Matrix (Fin n) (Fin n) F) i j=0
 (∀ ζ∈N,ζ≠0 → ad ζ=ζ →
   ∃ (w:Fin n → ℤ) (P:Submodule F E),flag w P ∧ ζ∈orth P ∧ orth P⊆N) →
 (∀ w P,flag w P → A '' (P:Set E)=(P:Set E) ∧
   At '' orth P=orth P ∧ At.symm '' orth P=orth P) ∧
 ∀ ξ:E,ξ∉N → ad (At ξ)=At ξ → At ξ∉N) ∧
∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] (N:Set E) (f:E×E → E) (O:Set (E×E)) (z:E×E),
 IsClosed N → IsOpen O → z∈O → ContinuousOn f O → f z∉N →
 ∃ U V L:Set E,IsOpen U ∧ IsCompact U ∧ z.1∈U ∧
 IsOpen V ∧ IsCompact V ∧ z.2∈V ∧ U×ˢ V⊆O ∧ IsCompact L ∧
 f '' (U×ˢ V)⊆L ∧ Disjoint L N)) := by
  exact ⟨EH9.part0, EH9.part1, EH9.part2, EH9.part3⟩
