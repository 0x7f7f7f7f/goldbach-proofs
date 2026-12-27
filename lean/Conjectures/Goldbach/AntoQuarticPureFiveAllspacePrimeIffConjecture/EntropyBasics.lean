import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EntropyWord
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RealSlices
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology

namespace Quartic5.Rank

structure Model (G X : Type) [CommGroup G] [AddCommGroup X] [TopologicalSpace X] where
  op : G → X ≃ₜ X
  op_one : ∀ x, op 1 x = x
  op_mul : ∀ (g h : G) x, op (g*h) x = op g (op h x)
  α : G → Space
  diag_one : α 1 = 1
  diag_mul : ∀ g h, α (g*h) = α g * α h
  π : Space →+ X
  cont : Continuous π
  isOpen : IsOpenMap π
  onto : Function.Surjective π
  gap : ℝ
  gap_pos : 0 < gap
  isolated : ∀ x : Space, π x = 0 → ‖x‖ < gap → x = 0
  equiv : ∀ g x, π (α g * x) = op g (π x)
  expand : ∀ i, ∃ g, Expands (α g) i
  separate : ∀ i j, i ≠ j → ∃ g : ℕ → G,
    Tendsto (fun n => (α (g n)).1 i) atTop (𝓝 1) ∧
    Tendsto (fun n => |(α (g n)).1 j|) atTop atTop

namespace Model

variable {G X : Type} [CommGroup G] [AddCommGroup X] [TopologicalSpace X]
  (M : Model G X)

abbrev r (g : G) : RayAxis → ℝ := (M.α g).1

lemma α_one (i : RayAxis) : M.r 1 i = 1 := by rw [r,M.diag_one]; rfl
lemma α_mul (g h : G) (i : RayAxis) : M.r (g*h) i = M.r g i * M.r h i := by
  rw [r,M.diag_mul]; rfl

lemma diag_pow (g : G) (n : ℕ) : M.α (g^n) = (M.α g)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,M.diag_one]
  | succ n ih => rw [pow_succ,M.diag_mul,ih,pow_succ]

@[simp] lemma α_ne (g : G) (i : RayAxis) : M.r g i ≠ 0 := by
  have h := M.α_mul g g⁻¹ i
  rw [mul_inv_cancel, M.α_one] at h
  exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)

@[simp] lemma α_inv (g : G) (i : RayAxis) : M.r g⁻¹ i = (M.r g i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← M.α_mul, inv_mul_cancel, M.α_one]

@[simp] lemma α_pow (g : G) (n : ℕ) (i : RayAxis) : M.r (g^n) i = (M.r g i)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,M.α_one]
  | succ n ih => rw [pow_succ, M.α_mul, ih, pow_succ]

@[simp] lemma α_zpow (g : G) (n : ℤ) (i : RayAxis) : M.r (g^n) i = (M.r g i)^n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp

lemma op_add (g : G) (x y : X) : M.op g (x+y) = M.op g x + M.op g y := by
  obtain ⟨x,rfl⟩ := M.onto x
  obtain ⟨y,rfl⟩ := M.onto y
  rw [← map_add, ← M.equiv, ← M.equiv, ← M.equiv, mul_add, map_add]

@[simp] lemma op_zero (g : G) : M.op g 0 = 0 := by
  simpa using (M.equiv g 0).symm

lemma op_commute (g h : G) : Function.Commute (M.op g) (M.op h) := by
  intro x
  rw [← M.op_mul, mul_comm, M.op_mul]

@[simp] lemma op_inv (g : G) (x : X) : M.op g⁻¹ (M.op g x) = x := by
  rw [← M.op_mul, inv_mul_cancel, M.op_one]

@[simp] lemma op_inv' (g : G) (x : X) : M.op g (M.op g⁻¹ x) = x := by
  rw [← M.op_mul, mul_inv_cancel, M.op_one]

lemma op_iterate (g : G) (n : ℕ) (x : X) : (M.op g)^[n] x = M.op (g^n) x := by
  induction n with
  | zero => simp [M.op_one]
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', M.op_mul]

lemma mul_along (g : G) (i : RayAxis) (t : ℝ) :
    M.α g * along i t = along i (M.r g i * t) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [along,glue,h,r]
  · simp [along,glue]

lemma op_along (g : G) (i : RayAxis) (t : ℝ) (x : X) :
    M.op g (x + M.π (along i t)) =
      M.op g x + M.π (along i (M.r g i * t)) := by
  rw [M.op_add, ← M.equiv, M.mul_along]

lemma pi_inj {x y : Space} (h : M.π x = M.π y) (hd : ‖x-y‖ < M.gap) :
    x = y := sub_eq_zero.mp (M.isolated _ (by rw [map_sub, h, sub_self]) hd)

lemma along_injective (i : RayAxis) : Function.Injective (fun t => M.π (along i t)) := by
  intro s t h
  obtain ⟨g,hg⟩ := M.expand i
  have hsmall : |M.r g⁻¹ i| < 1 := by
    rw [M.α_inv, abs_inv]
    exact inv_lt_one_of_one_lt₀ hg.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hsmall).mul_const |s-t|
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds M.gap_pos)).exists
  have hp : M.π (along i (s-t)) = 0 := by
    have he : along i (s-t) + along i t = along i s := by
      rw [← along_add, sub_add_cancel]
    exact add_right_cancel (b := M.π (along i t))
      (by rw [← map_add, he, zero_add]; exact h)
  have hz := M.isolated (M.α (g⁻¹^n) * along i (s-t))
    (by rw [M.equiv, hp, M.op_zero]) (by
      rw [M.mul_along, norm_along, abs_mul, M.α_pow, abs_pow]
      exact hn)
  rw [M.mul_along] at hz
  have hz' := congrArg (fun u : Space => u.1 i) hz
  change (along i _).1 i = (0:ℝ) at hz'
  rw [along_at] at hz'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (M.α_ne _ _))

variable [MeasurableSpace X]

def Invariant (μ : Measure X) : Prop :=
  ∀ g, MeasurePreserving (M.op g) μ μ

def LineInvariant (i : RayAxis) (μ : Measure X) : Prop :=
  ∀ t, MeasurePreserving (fun x => x + M.π (along i t)) μ μ

end Model
end Quartic5.Rank

end
end

section

/-! Small local lifts with summable boundary errors. A radius is chosen by
integrating the masses of its dyadic annuli, for each of finitely many centres. -/

noncomputable section
open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Quartic5.Rank

variable {X A : Type} [MeasurableSpace X]

lemma annuli_ae (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    ∀ᵐ r : ℝ, (∑' n : ℕ, μ {x | |f x - r| ≤ (1/2 : ℝ)^n}) < ⊤ := by
  let E (n : ℕ) := {p : ℝ × X | |f p.2 - p.1| ≤ (1/2 : ℝ)^n}
  have he (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le ((hf.comp measurable_snd).sub measurable_fst).abs measurable_const
  have hE (n : ℕ) (x : X) :
      (fun r => (r,x)) ⁻¹' E n = Set.Icc (f x - (1/2 : ℝ)^n) (f x + (1/2 : ℝ)^n) := by
    ext r
    simp only [E, Set.mem_preimage, Set.mem_ofPred, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hF (n : ℕ) : (volume.prod μ) (E n) = ENNReal.ofReal (2*(1/2 : ℝ)^n) := by
    rw [Measure.prod_apply_symm (he n)]
    have hw (x : X) : (volume : Measure ℝ) ((fun r => (r,x)) ⁻¹' E n) =
        ENNReal.ofReal (2*(1/2 : ℝ)^n) := by
      rw [hE, Real.volume_Icc]
      congr 1
      ring
    simp_rw [hw, lintegral_const, measure_univ, mul_one]
  have hm (n : ℕ) : Measurable (fun r => μ (Prod.mk r ⁻¹' E n)) :=
    measurable_measure_prodMk_left (he n)
  refine ae_lt_top (Measurable.tsum hm) ?_
  change (∫⁻ r : ℝ, ∑' n : ℕ, μ (Prod.mk r ⁻¹' E n)) ≠ ⊤
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp_rw [← Measure.prod_apply (he _), hF]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).mul_left 2)]
  exact ENNReal.ofReal_ne_top

lemma finite_union_summable (μ : Measure X) (s : Finset A) (E : A → ℕ → Set X)
    (h : ∀ a, ∑' n, μ (E a n) ≠ ⊤) :
    ∑' n, μ (⋃ a ∈ s, E a n) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hb : (∑' n, (μ (E a n) + μ (⋃ b ∈ s, E b n))) ≠ ⊤ := by
      rw [tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨h a, ih⟩
    refine ne_top_of_le_ne_top hb (tsum_le_tsum ?_)
    intro n
    simp only [mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact measure_union_le _ _

lemma finite_tag [Fintype A] (U : A → Set X) (hU : ∀ a, MeasurableSet (U a))
    (hc : ∀ x, ∃ a, x ∈ U a) :
    ∃ q : X → A, Label q ∧ (∀ x, x ∈ U (q x)) ∧
      ∀ x y, (∀ a, x ∈ U a ↔ y ∈ U a) → q x = q y := by
  classical
  by_cases h : IsEmpty X
  · exact ⟨isEmptyElim, fun a => by
      have he : ∀ s : Set X, s = ∅ := fun _ => Set.eq_empty_of_isEmpty _
      rw [he {x | isEmptyElim x = a}]
      exact MeasurableSet.empty,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have ⟨x⟩ := not_isEmpty_iff.mp h
  obtain ⟨a,_⟩ := hc x
  let V (x : X) (a : A) := decide (x ∈ U a)
  have hv : Label V := by
    intro p
    have he : {x | V x = p} = ⋂ a, {x | V x a = p a} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_iInter, funext_iff]
    rw [he]
    refine MeasurableSet.iInter fun b => ?_
    cases p b
    · simp only [V, decide_eq_false_iff_not]
      exact (hU b).compl
    · simpa [V] using hU b
  let g (p : A → Bool) := if e : ∃ a, p a = true then e.choose else a
  refine ⟨g ∘ V,hv.post g,fun y => ?_,fun y z h => ?_⟩
  · have hy : ∃ b, V y b = true := by simpa [V] using hc y
    simp only [g, Function.comp_apply, dite_eq_left hy]
    exact of_decide_eq_true hy.choose_spec
  · have he : V y = V z := by funext b; simp [V, h b]
    exact congrArg g he

lemma compact_decoder [MetricSpace X] [BorelSpace X] [PolishSpace X]
    [Fintype A] [Nonempty A] (μ : Measure X) [IsProbabilityMeasure μ]
    {P : X → A} (hP : Label P) {ε : ℝ} (he : 0 < ε) :
    ∃ (δ : ℝ) (E : Set X) (Q : X → A), 0 < δ ∧ MeasurableSet E ∧ μ.real E < ε ∧
      Label Q ∧ ∀ x ∉ E, ∀ y, dist y x < δ → P x = Q y := by
  classical
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  let η := ε / (2 * (Fintype.card A : ℝ))
  have hη : 0 < η := by unfold η; positivity
  choose K hsub hK hlt using fun a => (hP a).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hη).ne'
  let E := ⋃ a ∈ (univ : Finset A), ({x | P x = a} \ K a)
  have hE : MeasurableSet E :=
    MeasurableSet.biUnion (Set.to_countable _) fun a _ => (hP a).diff (hK a).isClosed.measurableSet
  have hE' : μ.real E < ε := by
    have hm (a : A) : μ.real ({x | P x = a} \ K a) ≤ η := by
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mpr
        (hlt a)).le.trans_eq (ENNReal.toReal_ofReal hη.le)
    have h := (measureReal_biUnion_finset_le (μ := μ) univ
      (fun a => {x | P x = a} \ K a)).trans (sum_le_sum (fun a _ => hm a))
    refine h.trans_lt ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold η
    field_simp
    linarith
  have hs (p : A × A) : ∃ r : ℝ, 0 < r ∧
      (p.1 ≠ p.2 → Disjoint (Metric.thickening r (K p.1)) (Metric.thickening r (K p.2))) := by
    by_cases h : p.1 = p.2
    · exact ⟨1, one_pos, fun e => (e h).elim⟩
    have h' : Disjoint (K p.1) (K p.2) := Set.disjoint_left.mpr fun x hx hy =>
      h ((hsub _ hx : P x = p.1).symm.trans (hsub _ hy))
    obtain ⟨r,hr,hd⟩ := h'.exists_thickenings (hK _) (hK _).isClosed
    exact ⟨r,hr,fun _ => hd⟩
  choose r hr hd using hs
  obtain ⟨p,_,hp⟩ := exists_min_image univ r univ_nonempty
  let U (a : A) := Metric.thickening (r p) (K a)
  let V := (⋃ a, U a)ᶜ
  have hv : MeasurableSet V := (MeasurableSet.iUnion fun _ => Metric.isOpen_thickening.measurableSet).compl
  have hc (x : X) : ∃ a, x ∈ U a ∪ V := by
    by_cases hx : x ∈ ⋃ a, U a
    · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      exact ⟨a,Or.inl ha⟩
    exact ⟨Classical.arbitrary A,Or.inr hx⟩
  obtain ⟨Q,hQ,hq,_⟩ := finite_tag (fun a => U a ∪ V)
    (fun _ => Metric.isOpen_thickening.measurableSet.union hv) hc
  refine ⟨r p,E,Q,hr _,hE,hE',hQ,fun x hx y hy => ?_⟩
  have hkx : x ∈ K (P x) := by
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨P x,mem_univ _,rfl,hn⟩)
  have hu : y ∈ U (P x) := by
    unfold U
    rw [Metric.mem_thickening_iff_exists_edist_lt]
    refine ⟨x,hkx,?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff (hr p) |>.mpr hy
  have hu' : y ∈ U (Q y) :=
    (hq y).resolve_right fun h => h (Set.mem_iUnion.mpr ⟨P x,hu⟩)
  by_contra h
  have hle := hp (P x,Q y) (mem_univ _)
  exact Set.disjoint_left.mp (hd (P x,Q y) h) (Metric.thickening_mono hle _ hu)
    (Metric.thickening_mono hle _ hu')

namespace Model

variable {G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [BorelSpace X] (M : Model G X)

lemma small_inverse {r : ℝ} (hr : 0 < r) (hgap : 2*r < M.gap) :
    ∃ f : X → Space, Measurable f ∧ ∀ v : Space, ‖v‖ ≤ r → f (M.π v) = v := by
  let K := Metric.closedBall (0 : Space) r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : Nonempty K := ⟨⟨0, Metric.mem_closedBall_self hr.le⟩⟩
  let p (x : K) := M.π x.val
  have hp : Function.Injective p := by
    intro x y h
    have hx : ‖x.val‖ ≤ r := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using x.property
    have hy : ‖y.val‖ ≤ r := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using y.property
    exact Subtype.ext (M.pi_inj h ((norm_sub_le _ _).trans_lt (by linarith)))
  have he : MeasurableEmbedding p :=
    (M.cont.comp continuous_subtype_val).measurableEmbedding hp
  refine ⟨fun x => (he.invFun x).val, measurable_subtype_coe.comp he.measurable_invFun, ?_⟩
  intro v hv
  exact congrArg Subtype.val (he.leftInverse_invFun
    (⟨v, by simpa [K,Metric.mem_closedBall] using hv⟩ : K))

structure Grid (μ : Measure X) where
  k : ℕ
  tag : X → Fin k
  label : Label tag
  lift : X → Space
  meas : Measurable lift
  proj : ∀ x, M.π (lift x) = x
  B : ℝ
  Bpos : 0 < B
  bound : ∀ x, ‖lift x‖ ≤ B
  D : ℝ
  Dpos : 0 < D
  diam : ∀ x y, tag x = tag y → ‖lift x - lift y‖ ≤ D
  bad : ℕ → Set X
  bad_meas : ∀ n, MeasurableSet (bad n)
  bad_sum : ∑' n, μ (bad n) ≠ ⊤
  regular : ∀ n x, x ∉ bad n → ∀ v : Space, ‖v‖ ≤ (1/2 : ℝ)^n → ‖v‖ ≤ D/4 →
    tag (x + M.π v) = tag x ∧ lift (x + M.π v) = lift x + v

variable [CompactSpace X] [IsTopologicalAddGroup X]

omit [MeasurableSpace X] [BorelSpace X] in
lemma finite_centres {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (c : Fin k → Space), ∀ x, ∃ i, x - M.π (c i) ∈ M.π '' Metric.ball 0 r := by
  let U (u : Space) := {x | x - M.π u ∈ M.π '' Metric.ball 0 r}
  have ho (u : Space) : IsOpen (U u) :=
    (M.isOpen _ Metric.isOpen_ball).preimage (continuous_id.sub continuous_const)
  have hc : Set.univ ⊆ ⋃ u, U u := by
    intro x _
    obtain ⟨u,rfl⟩ := M.onto x
    exact Set.mem_iUnion.mpr ⟨u,0,Metric.mem_ball_self hr, by simp⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let e := Fintype.equivFin (↥s)
  refine ⟨_,fun i => (e.symm i).val, fun x => ?_⟩
  obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨e ⟨u,hu⟩, by simpa only [U, Set.mem_ofPred, Equiv.symm_apply_apply] using hx⟩

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] in
lemma chart_stable {r t δ : ℝ} {f : X → Space}
    (hf : ∀ v : Space, ‖v‖ ≤ 4*r → f (M.π v) = v)
    (hr : 0 < r) (ht : t < 2*r)
    {x : X} {v : Space} (hv : ‖v‖ ≤ r) (hδ : ‖v‖ ≤ δ)
    (he : δ < |‖f x‖ - t|) :
    x + M.π v ∈ M.π '' Metric.ball 0 t ↔ x ∈ M.π '' Metric.ball 0 t := by
  constructor
  · rintro ⟨u,hu,hu'⟩
    rw [Metric.mem_ball,dist_zero_right] at hu
    have hx : M.π (u-v) = x := by rw [map_sub, hu', add_sub_cancel_right]
    have hl := norm_sub_le u v
    have hq : f x = u-v := by rw [← hx, hf _ (by linarith)]
    refine ⟨u-v, ?_,hx⟩
    rw [Metric.mem_ball, dist_zero_right]
    rw [hq, lt_abs] at he
    rcases he with he|he <;> linarith
  · rintro ⟨u,hu,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at hu
    rw [hf _ (by linarith), lt_abs] at he
    refine ⟨u+v,?_,map_add _ _ _⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_add_le u v).trans_lt (by rcases he with he|he <;> linarith)

lemma grid_exists (μ : Measure X) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 < d) :
    ∃ H : M.Grid μ, H.D < d := by
  classical
  let r := min (d/8) (M.gap/10)
  have hr : 0 < r := lt_min (by positivity) (by have := M.gap_pos; positivity)
  have hr1 : r ≤ d/8 := min_le_left _ _
  have hr2 : r ≤ M.gap/10 := min_le_right _ _
  obtain ⟨f,hf,hfi⟩ := M.small_inverse (r := 4*r) (by positivity) (by linarith)
  obtain ⟨k,c,hc⟩ := M.finite_centres hr
  let l (i : Fin k) (x : X) := f (x - M.π (c i))
  have hl (i) : Measurable (l i) := hf.comp (measurable_id.sub measurable_const)
  have ht : ∀ᵐ t : ℝ, ∀ i : Fin k,
      (∑' n : ℕ, μ {x | |‖l i x‖ - t| ≤ (1/2 : ℝ)^n}) < ⊤ :=
    ae_all_iff.mpr fun i => annuli_ae μ (hl i).norm
  have ht' : (volume : Measure ℝ) (Set.Ioo r (2*r)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t,⟨ht1,ht2⟩,ht3⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ht'
    (ae_restrict_of_ae ht)
  let U (i : Fin k) := {x | x - M.π (c i) ∈ M.π '' Metric.ball 0 t}
  have hm (i : Fin k) : MeasurableSet (U i) :=
    ((M.isOpen _ Metric.isOpen_ball).preimage (continuous_id.sub continuous_const)).measurableSet
  have hcov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨i, Set.image_mono (Metric.ball_subset_ball ht1.le) hi⟩
  obtain ⟨q,hq,hqu,hqt⟩ := finite_tag U hm hcov
  let lift (x : X) := c (q x) + l (q x) x
  have hmeas : Measurable lift := by
    have hb : Measurable (fun p : Fin k × X => c p.1 + l p.1 p.2) :=
      measurable_from_prod_countable_right fun i =>
        (measurable_const (a := c i)).add (hl i)
    exact hb.comp (hq.measurable.prodMk measurable_id)
  have hsmall (x : X) : ‖l (q x) x‖ < t ∧ M.π (lift x) = x := by
    obtain ⟨u,hu,hu'⟩ := hqu x
    rw [Metric.mem_ball,dist_zero_right] at hu
    have he : l (q x) x = u := by unfold l; rw [← hu', hfi _ (by linarith)]
    unfold lift
    rw [he, map_add, hu', add_sub_cancel]
    exact ⟨hu,rfl⟩
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖c i‖)).bddAbove
  let bad (n : ℕ) := ⋃ i ∈ (univ : Finset (Fin k)), {x | |‖l i x‖ - t| ≤ (1/2 : ℝ)^n}
  refine ⟨⟨k, q, hq, lift, hmeas, fun x => (hsmall x).2, |C|+2*r, by positivity, ?_,
    4*r, by positivity, ?_, bad, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    have hh : ‖c (q x)‖ ≤ C := hC (Set.mem_range_self (q x))
    exact (norm_add_le _ _).trans (add_le_add (hh.trans (le_abs_self C))
      ((hsmall x).1.le.trans ht2.le))
  · intro x y he
    unfold lift
    rw [he, add_sub_add_left_eq_sub]
    have hx := (hsmall x).1
    rw [he] at hx
    exact (norm_sub_le _ _).trans (by linarith [(hsmall y).1])
  · intro n
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      measurableSet_le (((hl i).norm.sub measurable_const).abs) measurable_const
  · exact finite_union_summable μ univ
      (fun i n => {x | |‖l i x‖ - t| ≤ (1/2 : ℝ)^n}) fun i => (ht3 i).ne
  · intro n x hx v hv hv'
    have hv1 : ‖v‖ ≤ r := by linarith
    have he : q (x + M.π v) = q x := by
      apply hqt
      intro i
      have hh : (1/2 : ℝ)^n < |‖l i x‖ - t| := by
        exact lt_of_not_ge fun e => hx (Set.mem_iUnion₂.mpr ⟨i, mem_univ i,e⟩)
      simp only [U, Set.mem_ofPred, add_sub_right_comm x (M.π v)]
      exact M.chart_stable hfi hr ht2 hv1 hv hh
    refine ⟨he,?_⟩
    obtain ⟨u,hu,hu'⟩ := hqu x
    rw [Metric.mem_ball,dist_zero_right] at hu
    unfold lift l
    rw [he, add_sub_right_comm x (M.π v), ← hu', ← map_add, hfi u (by linarith),
      hfi (u+v) ((norm_add_le _ _).trans (by linarith)), add_assoc]
  · linarith

end Model
end Quartic5.Rank

end
end

section

/-! Reading local one-dimensional leaves from very expanding times and from
the past. The tail of the boundary error is uniform over all word lengths. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank.Model

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]
  (M : Model G X)

omit [MeasurableSpace X] [BorelSpace X] in
lemma uniform_shift {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x v, ‖v‖ ≤ r → dist (x + M.π v) x < δ := by
  let K : Set (X × Space) := Set.univ ×ˢ Metric.closedBall 0 1
  have hk : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have hc : Continuous (fun p : X × Space => p.1 + M.π p.2) :=
    continuous_fst.add (M.cont.comp continuous_snd)
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  refine ⟨min 1 (r/2), lt_min one_pos (half_pos hr), fun x v hv => ?_⟩
  have h1 : (x,v) ∈ K := ⟨Set.mem_univ _, by simpa [Metric.mem_closedBall] using
    (le_min_iff.mp hv).1⟩
  have h2 : (x,0) ∈ K := ⟨Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
  have hd : dist (x,v) (x,(0:Space)) < r := by
    simp only [Prod.dist_eq, dist_self, dist_zero_right, max_lt_iff]
    exact ⟨hr, (le_min_iff.mp hv).2.trans_lt (half_lt_self hr)⟩
  simpa using h _ h1 _ h2 hd

namespace Grid

variable {M} {μ : Measure X} (H : M.Grid μ)

def key (i : RayAxis) (x : X) : ℕ × Cross i := ((H.tag x).val, cut i (H.lift x))

def centre (M : Model G X) (i : RayAxis) (z : ℕ × Cross i) : X := M.π (glue i z.2 0)

omit [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] in
lemma key_meas (i : RayAxis) : Measurable (H.key i) :=
  (measurable_of_countable (Fin.val : Fin H.k → ℕ) |>.comp H.label.measurable).prodMk
    ((continuous_cut i).measurable.comp H.meas)

omit [CompactSpace X] [IsTopologicalAddGroup X] in
lemma centre_meas (M : Model G X) (i : RayAxis) : Measurable (centre M i) :=
  M.cont.measurable.comp ((continuous_glue i).measurable.comp
    (measurable_snd.prodMk measurable_const))

section
omit [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]
lemma centre_key (i : RayAxis) (x : X) :
    centre M i (H.key i x) = x + M.π (along i (-((H.lift x).1 i))) := by
  have h := congrArg M.π (add_along i (H.lift x) (-((H.lift x).1 i)))
  rw [map_add, H.proj, add_neg_cancel] at h
  exact h.symm

lemma back_centre (g : G) (i : RayAxis) (n : ℕ) (x : X) :
    M.op (g⁻¹^n) (centre M i (H.key i ((M.op g)^[n] x))) =
      x + M.π (along i ((M.r g⁻¹ i)^n * (-((H.lift ((M.op g)^[n] x)).1 i)))) := by
  rw [H.centre_key, M.op_along, M.α_pow, M.op_iterate, ← M.op_mul,
    inv_pow, inv_mul_cancel, M.op_one]

lemma norm_bound (i : RayAxis) (x : X) : |(H.lift x).1 i| ≤ H.B :=
  (real_le_norm (H.lift x) i).trans (H.bound x)

lemma key_shift (i : RayAxis) (n : ℕ) (x : X) (hx : x ∉ H.bad n)
    {t : ℝ} (ht : |t| ≤ (1/2 : ℝ)^n) (ht' : |t| ≤ H.D/4) :
    H.key i (x + M.π (along i t)) = H.key i x := by
  obtain ⟨he,hf⟩ := H.regular n x hx (along i t) (by rwa [norm_along])
    (by rwa [norm_along])
  simp only [key, he, hf, cut_add_along]

end

variable [IsProbabilityMeasure μ] {A : Type} [Fintype A] [Nonempty A]

lemma forward (i : RayAxis) {g : ℕ → G} (hg : Tendsto (fun n => |M.r (g n) i|) atTop atTop)
    {P : X → A} (hP : Label P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ D : ℕ × Cross i → A, Label D ∧
      μ.real {x | P x ≠ D (H.key i (M.op (g n) x))} < ε := by
  obtain ⟨δ,E,Q,hδ,_,hE,hQ,hdec⟩ := compact_decoder μ hP he
  obtain ⟨r,hr,hv⟩ := M.uniform_shift hδ
  have ht : Tendsto (fun n => |M.r (g n)⁻¹ i| * H.B) atTop (𝓝 0) := by
    simpa only [M.α_inv, abs_inv, Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp hg).mul_const H.B
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  let D := Q ∘ (M.op (g n)⁻¹) ∘ centre M i
  have hD : Label D :=
    hQ.pre ((M.op (g n)⁻¹).continuous.measurable.comp (centre_meas M i))
  refine ⟨D,hD,lt_of_le_of_lt (measureReal_mono ?_) hE⟩
  intro x hx
  by_contra hx'
  apply hx
  apply hdec x hx'
  have h := H.back_centre (g n) i 1 x
  rw [pow_one, pow_one, Function.iterate_one] at h
  simp only [Function.comp_apply, h]
  apply hv
  rw [norm_along,abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left (H.norm_bound _ _) (abs_nonneg _)).trans hn.le

omit [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] [IsProbabilityMeasure μ] in
lemma backward_one (g : G) (i : RayAxis) (N : ℕ)
    (hs : |M.r g⁻¹ i| ≤ 1/2) (ht : |M.r g⁻¹ i| * H.B ≤ (1/2 : ℝ)^N)
    (hu : |M.r g⁻¹ i| * H.B ≤ H.D/4) (k : ℕ) (x : X) (hx : x ∉ H.bad (k+N)) :
    H.key i (M.op (g⁻¹^(k+1)) (centre M i (H.key i ((M.op g)^[k+1] x)))) =
      H.key i x := by
  rw [H.back_centre]
  apply H.key_shift i _ x hx
  · rw [abs_mul,abs_pow,abs_neg,pow_succ,mul_assoc,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs k)
      ((mul_le_mul_of_nonneg_left (H.norm_bound _ _) (abs_nonneg _)).trans ht)
      (by positivity) (by positivity)
  · rw [abs_mul,abs_pow,abs_neg,pow_succ,mul_assoc]
    refine le_trans ?_ hu
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (abs_nonneg _) (by linarith)) |>.trans
      (mul_le_mul_of_nonneg_left (H.norm_bound _ _) (abs_nonneg _))

omit [Nonempty A] [Fintype A] [CompactSpace X] [IsTopologicalAddGroup X] [IsProbabilityMeasure μ] in
lemma backward (hμ : M.Invariant μ) (i : RayAxis)
    {g : ℕ → G} (hg : Tendsto (fun n => |M.r (g n) i|) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ D : ℕ × Cross i → A, Label D →
      ∀ n : ℕ, ∃ V : ℕ × Cross i → Fin (n+1) → A, Label V ∧
        μ.real {x | word (M.op (g j)) (D ∘ H.key i) (n+1) x ≠
          V (H.key i ((M.op (g j))^[n] x))} < ε := by
  obtain ⟨N,hN⟩ := ((ENNReal.tendsto_sum_nat_add (fun n => μ (H.bad n)) H.bad_sum).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  have ht : Tendsto (fun n => |M.r (g n)⁻¹ i|) atTop (𝓝 0) := by
    simpa only [M.α_inv, abs_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hg
  have hu := ht.mul_const H.B
  rw [zero_mul] at hu
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hu.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(1/2:ℝ)^N)),
    hu.eventually (gt_mem_nhds (div_pos H.Dpos (by norm_num : (0:ℝ)<4)))] with j hj hj' hj''
  intro D hD n
  let T := M.op (g j)
  let V (l : ℕ) (z : ℕ × Cross i) := if l = n then D z
    else D (H.key i (M.op ((g j)⁻¹^(n-l)) (centre M i z)))
  have hl (l : ℕ) : Label (V l) := by
    by_cases h : l = n
    · simpa [V,h] using hD
    simp only [V,h,↓reduceIte]
    exact hD.pre ((H.key_meas i).comp
      ((M.op ((g j)⁻¹^(n-l))).continuous.measurable.comp (centre_meas M i)))
  let F (k : ℕ) := T^[n-(k+1)] ⁻¹' H.bad (k+N)
  have hf : μ (⋃ k, F k) < ENNReal.ofReal ε := by
    refine (measure_iUnion_le F).trans_lt ?_
    refine lt_of_le_of_lt (tsum_le_tsum ?_) hN
    intro k
    exact le_of_eq (((hμ (g j)).iterate (n-(k+1))).measure_preimage
      (H.bad_meas (k+N)).nullMeasurableSet)
  refine ⟨block V (n+1),label_block (fun l _ => hl l),ENNReal.toReal_lt_of_lt_ofReal
    (lt_of_le_of_lt (measure_mono ?_) hf)⟩
  intro x hx
  by_contra hbad
  apply hx
  funext l
  change D (H.key i (T^[l.val] x)) = V l.val (H.key i (T^[n] x))
  by_cases h : l.val = n
  · simp [V,h]
  have hl' : l.val < n := by omega
  let k := n-l.val-1
  have hk : k+1 = n-l.val := by unfold k; omega
  have hkl : n-(k+1) = l.val := by omega
  have hx' : T^[l.val] x ∉ H.bad (k+N) := by
    rw [← hkl]
    exact fun hh => hbad (Set.mem_iUnion.mpr ⟨k,hh⟩)
  have hback := H.backward_one (g j) i N hj.le hj'.le hj''.le k (T^[l.val] x) hx'
  have he' : (M.op (g j))^[k+1] (T^[l.val] x) = T^[n] x := by
    change T^[k+1] (T^[l.val] x) = T^[n] x
    rw [← Function.iterate_add_apply,show k+1+l.val = n by omega]
  rw [he',hk] at hback
  simp only [V,h,↓reduceIte,hback]

lemma decodes (hμ : M.Invariant μ) (i : RayAxis)
    {g : ℕ → G} (hg : Tendsto (fun n => |M.r (g n) i|) atTop atTop)
    {P : X → A} (hP : Label P)
    (hr : Tendsto (fun n => rate μ (M.op (g n)) P) atTop (𝓝 0)) :
    Decodes μ P (H.key i) :=
  decodes_of_rate (fun n => hμ (g n)) hP (H.key_meas i) hr
    (fun _ he => H.forward i hg hP he) (fun _ he => H.backward hμ i hg he)

def Fine (g : G) : Prop := (‖M.α g⁻¹‖ + 1) * H.D < M.gap

lemma fine_exists (M : Model G X) (μ : Measure X) [IsProbabilityMeasure μ] (g : G) :
    ∃ R : M.Grid μ, R.Fine g := by
  have hd := div_pos M.gap_pos (show 0 < ‖M.α g⁻¹‖ + 1 by positivity)
  obtain ⟨H,hH⟩ := M.grid_exists μ hd
  exact ⟨H,(mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp hH)⟩

section
omit [IsProbabilityMeasure μ] [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]

lemma unroll_one {g : G} (hf : H.Fine g) {x y : X} (h : H.tag x = H.tag y)
    (h' : H.tag (M.op g x) = H.tag (M.op g y)) :
    H.lift (M.op g x) - H.lift (M.op g y) = M.α g * (H.lift x - H.lift y) := by
  let dx := H.lift x - H.lift y
  let dy := H.lift (M.op g x) - H.lift (M.op g y)
  have hm : M.π (M.α g⁻¹ * dy) = M.π dx := by
    unfold dy dx
    rw [M.equiv, map_sub M.π, map_sub M.π, H.proj, H.proj, H.proj, H.proj]
    have hsub : M.op g (x-y) = M.op g x - M.op g y := by
      rw [eq_sub_iff_add_eq, ← M.op_add, sub_add_cancel]
    rw [← hsub, M.op_inv]
  have hsub : ‖M.α g⁻¹ * dy - dx‖ < M.gap := by
    refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hf)
    rw [add_mul,one_mul]
    exact add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (H.diam _ _ h') (norm_nonneg _))) (H.diam _ _ h)
  have he := M.pi_inj hm hsub
  change dy = M.α g * dx
  rw [← he, ← mul_assoc]
  have hi : M.α g * M.α g⁻¹ = 1 := by
    rw [← M.diag_mul,mul_inv_cancel,M.diag_one]
  rw [hi,one_mul]

lemma unroll {g : G} (hf : H.Fine g) {x y : X} (n : ℕ)
    (h : word (M.op g) H.tag (n+1) x = word (M.op g) H.tag (n+1) y) :
    H.lift ((M.op g)^[n] x) - H.lift ((M.op g)^[n] y) =
      M.α (g^n) * (H.lift x - H.lift y) := by
  induction n with
  | zero =>
    have hu : M.α 1 = 1 := M.diag_one
    rw [pow_zero,hu,one_mul,Function.iterate_zero_apply,Function.iterate_zero_apply]
  | succ n ih =>
    have h1 := word_reads (M.op g) H.tag (show n < n+1+1 by omega) h
    have h2 := word_reads (M.op g) H.tag (show n+1 < n+1+1 by omega) h
    have h0 := word_reads_word (M.op g) H.tag (show n+1 ≤ n+1+1 by omega) h
    simp only [Function.comp_apply,Function.iterate_succ_apply'] at h2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      H.unroll_one hf h1 h2,ih h0,← mul_assoc,pow_succ']
    have he : M.α (g*g^n) = M.α g * M.α (g^n) := M.diag_mul g (g^n)
    rw [he]

lemma transverse_small {g : G} {i : RayAxis} (hf : H.Fine g)
    (hg : Expands (M.α g) i) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x y, word (M.op g) H.tag (n+1) x = word (M.op g) H.tag (n+1) y →
      dist (H.key i ((M.op g)^[n] x)) (H.key i ((M.op g)^[n] y)) < δ := by
  have ht : ∀ᶠ n : ℕ in atTop, ‖cut i (M.α g)‖^n * H.D < δ := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hg.2).mul_const H.D
    rw [zero_mul] at h
    exact h.eventually (gt_mem_nhds hd)
  filter_upwards [ht] with n hn x y hxy
  have hx : H.tag x = H.tag y := congrFun hxy ⟨0,Nat.succ_pos _⟩
  have hy : H.tag ((M.op g)^[n] x) = H.tag ((M.op g)^[n] y) :=
    congrFun hxy ⟨n,n.lt_succ_self⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨by simp only [key,hy,dist_self]; exact hd, ?_⟩
  rw [dist_eq_norm]
  change ‖cut i (H.lift ((M.op g)^[n] x) - H.lift ((M.op g)^[n] y))‖ < δ
  rw [H.unroll hf n hxy, M.diag_pow, cut_mul, cut_pow]
  exact (norm_mul_le _ _).trans_lt ((mul_le_mul (norm_pow_le _ _)
    ((cut_le_norm i _).trans (H.diam _ _ hx)) (norm_nonneg _) (by positivity)).trans_lt hn)

end

omit [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] in
lemma recover {g : G} {i : RayAxis} (hμ : M.Invariant μ) (hf : H.Fine g)
    (hg : Expands (M.α g) i) {D : ℕ × Cross i → A} (hD : Label D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (f : (Fin (m+1) → Fin H.k) → A),
      μ.real {x | D (H.key i ((M.op g)^[m] x)) ≠ f (word (M.op g) H.tag (m+1) x)} < ε := by
  classical
  let ρ := μ.map (H.key i)
  have hZ := H.key_meas i
  have hρ : IsProbabilityMeasure ρ :=
    ⟨by unfold ρ; rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨δ,E,Q,hδ,hm,hE,_,hdec⟩ := compact_decoder ρ hD he
  obtain ⟨m,h⟩ := (H.transverse_small hf hg hδ).exists
  let W := word (M.op g) H.tag (m+1)
  let R (w : Fin (m+1) → Fin H.k) := if e : ∃ x, W x = w then e.choose else 0
  have hr (x : X) : W (R (W x)) = W x := by
    have h' : ∃ y, W y = W x := ⟨x,rfl⟩
    simp only [R,dite_eq_left h']
    exact h'.choose_spec
  let f := Q ∘ H.key i ∘ (M.op g)^[m] ∘ R
  refine ⟨m,f,lt_of_le_of_lt ?_ hE⟩
  unfold ρ
  rw [map_measureReal_apply hZ hm,← ((hμ g).iterate m).measureReal_preimage (hZ hm).nullMeasurableSet]
  refine measureReal_mono ?_
  intro x hx
  by_contra hh
  exact hx (hdec _ hh _ (h (R (W x)) x (hr x)))

omit [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] in
lemma zero_rate {g : G} {i : RayAxis} (hμ : M.Invariant μ) (hf : H.Fine g)
    (hg : Expands (M.α g) i) {P : X → A} (hP : Label P)
    (hd : ∀ n : ℕ, Decodes μ (P ∘ (M.op g)^[n]) (H.key i)) :
    rate μ (M.op g) P = 0 :=
  rate_zero_of_leaf (hμ g) hP H.label (H.key_meas i) hd
    (fun _ hD _ he => H.recover hμ hf hg hD he)

end Grid
end Quartic5.Rank.Model

end
end
