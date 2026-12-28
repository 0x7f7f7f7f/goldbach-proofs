import Mathlib

open MeasureTheory Metric TopologicalSpace Filter
namespace EH143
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

omit [BorelSpace T] in
lemma average {X : Type} [MeasurableSpace X] {ν : Measure X} [SigmaFinite ν]
    {c : X → ℂ} (hci : Integrable c ν) {p : X → ℂ} (hpm : Measurable p)
    (hpn : ∀ x, ‖p x‖ = 1) {g : T → X → X}
    (hg : Measurable (fun z : X × T => g z.2 z.1))
    (hgp : ∀ t, MeasurePreserving (g t) ν ν ∧ ∀ x, c (g t x) = c x)
    (hz : ∀ x, c x ≠ 0 → (∫ t, p (g t x) ∂m) = 0) :
    (∫ x, c x * p x ∂ν) = 0 := by
  let G := fun x t => c x * p (g t x)
  have hG : Integrable (Function.uncurry G) (ν.prod m) := by
    refine (hci.comp_fst m).norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hci.comp_fst m).aestronglyMeasurable.mul (hpm.comp hg).aestronglyMeasurable
    · simp [Function.uncurry,G,hpn]
  have he (t : T) : (∫ x, G x t ∂ν) = ∫ x, c x * p x ∂ν := by
    have ht := (hgp t).1
    have hm' : AEStronglyMeasurable (fun x => c x * p x) (ν.map (g t)) := by
      rw [ht.map_eq]
      exact hci.aestronglyMeasurable.mul hpm.aestronglyMeasurable
    have hh := integral_map ht.measurable.aemeasurable hm'
    rw [ht.map_eq] at hh
    simp_rw [(hgp t).2] at hh
    exact hh.symm
  have hh := integral_integral_swap (f := G) hG
  have he' (x : X) : (∫ t, G x t ∂m) = 0 := by
    unfold G
    rw [integral_const_mul]
    by_cases hx : c x = 0
    · rw [hx,zero_mul]
    · rw [hz x hx,mul_zero]
  simp_rw [he,he'] at hh
  simpa using hh.symm

set_option maxHeartbeats 800000 in
lemma dualEquiv {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (d : V →ₗ[K] V →ₗ[K] K) (hd : ∀ x, (∀ y, d x y = 0) → x = 0) :
    ∃ e : V ≃ₗ[K] Module.Dual K V, ∀ x, e x = d x := by
  have hi' : Function.Injective d := by
    intro x y h
    apply sub_eq_zero.mp
    apply hd
    intro z
    rw [map_sub, h, sub_self]
    rfl
  exact ⟨LinearEquiv.ofBijective d ⟨hi',
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).mp hi'⟩,fun _ => rfl⟩

end EH143

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcVanishingAndConstantTorusDirection : (by
  classical
  exact (∀ (L E O : Type) [NontriviallyNormedField L] [NormedAddCommGroup E]
      [NormedSpace L E] [FiniteDimensional L E] [MeasurableSpace E] [BorelSpace E] [Fintype O] (J H Z : Submodule L E)
      (B : E →ₗ[L] E →ₗ[L] L) (s : E → E) (P D C : E →ₗ[L] E),
    let F := J × H
    let add := fun d : F => d.1.val+d.2.val
    let outside := fun d : F => d.1 ≠ 0 ∨ s d.2.val ≠ 0
    let grad := fun (d : F) (g : E) => ∀ u, B g u=B (add d) (P u)
    Disjoint J H → (∀ x, x-P x ∈ Z) →
    (∀ v, (∀ u, B v u=0) → v=0) →
    (∀ v ∈ J ⊔ H, ∀ u ∈ Z, B v u=0) →
    (∀ x ∈ J, ∀ y ∈ H, s x ∈ J ∧ s y ∈ H ∧ s (x+y)=s x+s y) →
    (∀ v ∈ J, s v=0 → C v=0 → v=0) →
    (∀ v ∈ J, C v ∈ J) →
    (∀ v ∈ J, (∀ u ∈ J, B v u=0) → v=0) →
    (∀ x ∈ J, ∀ y ∈ H, ∀ u ∈ J, B (x+y) (D u)=B (C x) u) →
    ∀ (T X : Type) [NormedAddCommGroup T] [IsUltrametricDist L] [MeasurableSpace L] [BorelSpace L]
      [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace X]
      (m : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure m]
      [m.IsAddHaarMeasure] (ν : MeasureTheory.Measure X) [MeasureTheory.SigmaFinite ν]
      (W : (F → ℂ) →ₗ[ℂ] ℂ) (ψ : L → ℂ) (π : L) (ι : T →+ L)
      (μ : O → (F → ℂ) →ₗ[ℂ] ℂ) (ρ : O → (H → ℂ) →ₗ[ℂ] ℂ)
      (dy : MeasureTheory.Measure J),
    0 < ‖π‖ → ‖π‖ < 1 → Isometry ι → Set.range ι={t : L | ‖t‖ ≤ 1} →
    Continuous ψ → (∀ t, ‖ψ t‖=1) → (∀ t y, ψ (t+y)=ψ t*ψ y) → (∃ t, ψ t≠1) →
    let phase := fun (k : ℕ) t => ψ (t/π^k)
    let amp := fun (U : Set F) (a : F → ℂ) =>
      IsLocallyConstant a ∧ HasCompactSupport a ∧ Function.support a ⊆ U
    let osc := fun (a : F → ℂ) (d : F) (k : ℕ) =>
      W (fun v => a v * phase k (B (add d) (add v)))
    let van := fun d : F => ∃ U V : Set F,
      IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ d ∈ V ∧
      ∀ a, amp U a → ∃ n, ∀ k, n ≤ k → ∀ e ∈ V, osc a e k = 0
    (∀ d, outside d → s (add d) ≠ 0 → grad d (add d) → van d) →
    (∀ d, outside d → ∀ u ∈ J, B (add d) (D u) ≠ 0 →
      ∃ U V : Set F, IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ d ∈ V ∧
        (∀ e ∈ V, ‖B (add e) (D u)‖=‖B (add d) (D u)‖) ∧
        ∀ a, amp U a → ∃ r : ℕ, ∀ e ∈ V,
          ∃ (c : X → ℂ) (f : X → L) (g : T → X → X)
            (l : X → L) (R : X → T → L) (q : ℝ),
            MeasureTheory.Integrable c ν ∧ Measurable f ∧
            Measurable (fun p : X × T => g p.2 p.1) ∧
            (∀ t, MeasureTheory.MeasurePreserving (g t) ν ν ∧ ∀ x, c (g t x)=c x) ∧
            0 ≤ q ∧ q < 1 ∧
            (∀ x, c x ≠ 0 → ‖l x‖=‖B (add d) (D u)‖ ∧ R x 0=0 ∧
              (∀ t y, ‖R x t-R x y‖ ≤ q*‖l x‖*dist t y) ∧
              ∀ t, f (g t x)=f x+π^r*(l x*ι t+R x t)) ∧
            (∀ k, osc a e k = ∫ x, c x*phase k (f x) ∂ν)) →
    ((∀ d, outside d → van d) →
      ∃ (U : Set F) (b : O → ℂ), IsOpen U ∧ 0 ∈ U ∧
        ∀ a, amp U a → W a = ∑ o, b o*μ o a) →
    (∀ o, ∀ a : F → ℂ, amp Set.univ a →
      μ o a = ρ o (fun x => ∫ y, a (y,x) ∂dy)) →
    (∀ φ : T → T, Isometry φ → Function.Bijective φ ∧ MeasureTheory.MeasurePreserving φ m m) ∧
    (∀ (l : L) (R : T → L) (q : ℝ), l ≠ 0 → R 0=0 → 0 ≤ q → q < 1 →
      (∀ t y, ‖R t-R y‖ ≤ q*‖l‖*dist t y) →
      ∃ φ : T → T, Isometry φ ∧ (∀ t, l*ι (φ t)=l*ι t+R t) ∧
        ∀ r : ℕ, ∃ n : ℕ, ∀ k ≥ n, (∫ t, phase k (π^r*(l*ι t+R t)) ∂m)=0) ∧
    (∀ dot : J →ₗ[L] J →ₗ[L] L, (∀ x, (∀ y, dot x y=0) → x=0) →
      ∃ e : J ≃ₗ[L] J, ∀ x y : J, dot (e x) y = B x.val y.val) ∧
    (∀ d, ∃! g, grad d g) ∧ (∀ d, grad d (add d)) ∧
    (∀ d, outside d → s (add d)=0 →
      s d.1.val=0 ∧ s d.2.val=0 ∧ d.1 ≠ 0 ∧ C d.1.val ≠ 0 ∧
      ∃ u ∈ J, B (add d) (D u) ≠ 0) ∧
    (∀ d, outside d → van d) ∧
    ∃ (U : Set J) (V : Set H) (b : O → ℂ), IsOpen U ∧ 0 ∈ U ∧
      IsOpen V ∧ 0 ∈ V ∧
      (∀ a, amp (U ×ˢ V) a →
        W a = ∑ o, b o*ρ o (fun x => ∫ y, a (y,x) ∂dy)) ∧
      ∀ a c, amp (U ×ˢ V) a → amp (U ×ˢ V) c →
        (∀ x, (∫ y, a (y,x) ∂dy) = ∫ y, c (y,x) ∂dy) → W a=W c)) := by
  classical
  intro L E O _ _ _ _ _ _ _ J H Z B s P D C F add outside grad
    disj hP hB hZ hs hC hCJ hJ hD T X _ _ _ _ _ _ _ _ m _ _ ν _ W ψ π ι μ ρ dy
    hp hp' hi hrange hc hnorm hm hn phase amp osc van hreg hloc hrec hfac
  have hu : IsUltrametricDist T := ⟨fun a b c => by
    simpa only [hi.dist_eq] using IsUltrametricDist.dist_triangle_max (ι a) (ι b) (ι c)⟩
  have hv := EH143.vanish m hi hrange hp hp' hc hm hn
  have hg (d : F) : grad d (add d) := by
    intro u
    have ha : add d ∈ J ⊔ H := Submodule.add_mem_sup d.1.property d.2.property
    have h := hZ _ ha _ (hP u)
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have hsing (d : F) (hout : outside d) (hz : s (add d) = 0) :
      s d.1.val = 0 ∧ s d.2.val = 0 ∧ d.1 ≠ 0 ∧ C d.1.val ≠ 0 ∧
      ∃ u ∈ J, B (add d) (D u) ≠ 0 := by
    obtain ⟨hx,hy,he⟩ := hs _ d.1.property _ d.2.property
    have heq := he.symm.trans hz
    have hx0 := Submodule.disjoint_def.mp disj _ hx
      (show s d.1.val ∈ H by rw [eq_neg_of_add_eq_zero_left heq]; exact H.neg_mem hy)
    rw [hx0,zero_add] at heq
    have hd := Or.resolve_right hout (not_not.mpr heq)
    have hne : C d.1.val ≠ 0 := fun h => hd (Subtype.ext (hC _ d.1.property hx0 h))
    refine ⟨hx0,heq,hd,hne,?_⟩
    by_contra! h
    apply hne
    apply hJ _ (hCJ _ d.1.property)
    intro u hu'
    exact (hD _ d.1.property _ d.2.property u hu').symm.trans (h u hu')
  refine ⟨EH143.preserve m, ?_, ?_, ?_, hg, hsing, ?_⟩
  · intro l R q hl hz _ hq hR
    obtain ⟨φ,hφ,he⟩ := EH143.straighten hi hrange l R q hl hz hq hR
    refine ⟨φ,hφ,he,fun r => ?_⟩
    obtain ⟨n,h⟩ := hv _ (norm_pos_iff.mpr hl) r
    refine ⟨n,fun k hk => ?_⟩
    have ht := h k hk l rfl φ hφ
    simp_rw [he] at ht
    exact ht
  · intro dot hd
    let b : J →ₗ[L] J →ₗ[L] L := {
      toFun := fun x => (B x.val).domRestrict J
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    obtain ⟨e,he⟩ := EH143.dualEquiv dot hd
    obtain ⟨f,hf⟩ := EH143.dualEquiv b (by
      intro x hx
      exact Subtype.ext (hJ _ x.property (fun y hy => hx ⟨y,hy⟩)))
    refine ⟨f.trans e.symm,fun x y => ?_⟩
    change dot (e.symm (f x)) y = _
    rw [← he, e.apply_symm_apply, hf]
    rfl
  · intro d
    refine ⟨add d,hg d,fun g h => sub_eq_zero.mp (hB _ ?_)⟩
    intro u
    rw [map_sub, LinearMap.sub_apply, h u, hg d u, sub_self]
  · have hall (d : F) (hout : outside d) : van d := by
      by_cases hz : s (add d) = 0
      · obtain ⟨_,_,_,_,u,hu',hne⟩ := hsing d hout hz
        obtain ⟨U,V,hU,h0,hV,hd,_,ha⟩ := hloc d hout u hu' hne
        refine ⟨U,V,hU,h0,hV,hd,fun a h => ?_⟩
        obtain ⟨r,hr⟩ := ha a h
        obtain ⟨n,hk⟩ := hv _ (norm_pos_iff.mpr hne) r
        refine ⟨n,fun k hnk e he => ?_⟩
        obtain ⟨c,f,g,l,R,q,hci,hf,hg',hgp,_,hq,hx,ho⟩ := hr e he
        rw [ho k]
        have hcont : Continuous (phase k) := hc.comp (continuous_id.div_const _)
        refine EH143.average m hci (p := fun x => phase k (f x))
          (hcont.measurable.comp hf) (fun _ => hnorm _) hg' hgp ?_
        intro x hcx
        obtain ⟨hl,hz',hR,hf'⟩ := hx x hcx
        have hl' := norm_pos_iff.mp (hl.symm ▸ norm_pos_iff.mpr hne : 0 < ‖l x‖)
        obtain ⟨φ,hφ,hφ'⟩ := EH143.straighten hi hrange _ _ _ hl' hz' hq hR
        have ht := hk k hnk (l x) hl φ hφ
        simp_rw [hφ'] at ht
        unfold phase
        simp_rw [hf',add_div,hm]
        rw [integral_const_mul,ht,mul_zero]
      · exact hreg d hout hz (hg d)
    refine ⟨hall,?_⟩
    obtain ⟨S,b,hS,h0,hb⟩ := hrec hall
    obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp
      (show S ∈ nhds ((0 : J),(0 : H)) from hS.mem_nhds h0)
    let A := interior U
    let G := interior V
    have hAU : A ⊆ U := interior_subset
    have hGV : G ⊆ V := interior_subset
    have hA : IsOpen A := isOpen_interior
    have hG : IsOpen G := isOpen_interior
    have ha : (0 : J) ∈ A := mem_interior_iff_mem_nhds.mpr hU
    have hg0 : (0 : H) ∈ G := mem_interior_iff_mem_nhds.mpr hV
    have formula (a : F → ℂ) (h : amp (A ×ˢ G) a) :
        W a = ∑ o, b o * ρ o (fun x => ∫ y, a (y,x) ∂dy) := by
      rw [hb a ⟨h.1,h.2.1,h.2.2.trans ((Set.prod_mono hAU hGV).trans hsub)⟩]
      exact Finset.sum_congr rfl fun o _ => congrArg (b o * ·)
        (hfac o a ⟨h.1,h.2.1,Set.subset_univ _⟩)
    refine ⟨A,G,b,hA,ha,hG,hg0,formula,fun a c ha' hc' he => ?_⟩
    rw [formula a ha',formula c hc',funext he]
