import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EntropyBasics
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Transfer of zero entropy between diagonal speeds. Finite nets are taken
inside the actual set of speeds, including their signs. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Quartic5.Rank

lemma bounded_net {a : ℕ → ℝ} {C δ : ℝ} (ha : ∀ i, |a i| ≤ C) (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ j < N, |a i - a j| < δ := by
  have hh : closure (Set.range a) ⊆ Set.Icc (-C) C := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨n,rfl⟩
    exact abs_le.mp (ha n)
  have hk := isCompact_Icc.of_isClosed_subset isClosed_closure hh
  have hc : closure (Set.range a) ⊆ ⋃ n, Metric.ball (a n) δ := by
    intro x hx
    obtain ⟨_,⟨n,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx δ hd
    exact Set.mem_iUnion.mpr ⟨n,h⟩
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hc
  refine ⟨t.sup id + 1,Nat.succ_pos _,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp (ht (subset_closure (Set.mem_range_self i)))
  exact ⟨j,Nat.lt_succ_of_le (Finset.le_sup (f := id) hj),by
    simpa only [Metric.mem_ball, Real.dist_eq] using h⟩

namespace Model

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] {M : Model G X}

def Passive (M : Model G X) (μ : Measure X) (i : RayAxis) {A : Type} (P : X → A) : Prop :=
  ∀ g : ℕ → G, Tendsto (fun n => M.r (g n) i) atTop (𝓝 1) →
    Tendsto (fun n => μ.real {x | P (M.op (g n) x) ≠ P x}) atTop (𝓝 0)

variable {μ : Measure X} {A : Type} {P : X → A} {i : RayAxis}

lemma Passive.uniform (h : M.Passive μ i P) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, |M.r g i - 1| < δ →
      μ.real {x | P (M.op g x) ≠ P x} < ε := by
  by_contra! hn
  choose g hg hh using fun n : ℕ => hn ((1/2 : ℝ)^n) (by positivity)
  have ht : Tendsto (fun n => M.r (g n) i) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds hd)] with n hn
    rw [Real.dist_eq]
    exact (hg n).trans hn
  obtain ⟨n,hn⟩ := ((h g ht).eventually (gt_mem_nhds he)).exists
  exact (hh n).not_gt hn

omit [MeasurableSpace X] in
lemma speed_net {b v : G} (hb : 1 < |M.r b i|) (hv : 1 < |M.r v i|)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (C N : ℕ) (r : ℕ → G), 0 < C ∧ 0 < N ∧
      ∀ n : ℕ, ∃ j < N, ∃ q ≤ C*n, |M.r (v^n * (r j * b^q)⁻¹) i - 1| < δ := by
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt |M.r v i| hb
  have hC' : 0 < C := Nat.pos_of_ne_zero fun h => by
    subst C
    rw [pow_zero] at hC
    exact hv.not_gt hC
  choose q hq hq' using fun n : ℕ => exists_nat_pow_near (one_le_pow₀ hv.le (n := n)) hb
  let r := fun n => v^n * (b^(q n))⁻¹
  have hr (n) : |M.r (r n) i| = |M.r v i|^n / |M.r b i|^(q n) := by
    simp only [r,M.α_mul,M.α_inv,M.α_pow,abs_mul,abs_inv,abs_pow,div_eq_mul_inv]
  have hs (n) : 1 ≤ |M.r (r n) i| := by
    rw [hr,one_le_div (by positivity)]
    exact hq n
  have hu (n) : |M.r (r n) i| ≤ |M.r b i| := by
    rw [hr,div_le_iff₀ (by positivity),← pow_succ']
    exact (hq' n).le
  obtain ⟨N,hN,hnet⟩ := bounded_net hu hd
  refine ⟨C,N,r,hC',hN,fun n => ?_⟩
  obtain ⟨j,hj,he⟩ := hnet n
  have hqC : q n ≤ C*n := by
    rw [← pow_le_pow_iff_right₀ hb,pow_mul]
    exact (hq n).trans (pow_le_pow_left₀ (abs_nonneg _) hC.le _)
  refine ⟨j,hj,q n,hqC,?_⟩
  have he' : v^n * (r j * b^q n)⁻¹ = r n * (r j)⁻¹ := by
    rw [mul_inv_rev,← mul_assoc]
  rw [he', M.α_mul, M.α_inv, ← div_eq_mul_inv, div_sub_one (M.α_ne _ _), abs_div]
  exact (div_le_self (abs_nonneg _) (hs j)).trans_lt he

variable [Fintype A] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma Passive.shift (h : M.Passive μ i P) (hμ : M.Invariant μ) (hP : Label P) (v : G) :
    M.Passive μ i (P ∘ M.op v) := by
  intro g hg
  refine (h g hg).congr fun n => ?_
  have he := (hμ v).measureReal_preimage
    (label_ne (hP.pre (hμ (g n)).measurable) hP).nullMeasurableSet
  simpa only [Set.preimage_ofPred_eq, Function.comp_apply, M.op_commute (g n) v _] using he.symm

lemma rate_inverse (hμ : M.Invariant μ) (hP : Label P) (g : G) :
    rate μ (M.op g⁻¹) P ≤ rate μ (M.op g) P := by
  refine le_of_tendsto_of_tendsto (rate_tendsto (hμ _) hP) (rate_tendsto (hμ _) hP)
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  let s := M.op (g^(n-1))
  have hs : MeasurePreserving s μ μ := hμ _
  have he : Reads (word (M.op g) P n) (word (M.op g⁻¹) P n ∘ s) := by
    intro x y hx
    funext j
    have e (x : X) :
        (M.op g⁻¹)^[j.val] (s x) = (M.op g)^[n-1-j.val] x := by
      unfold s
      have he' : g^(n-1) = g^(n-1-j.val) * g^j.val := by
        rw [← pow_add, Nat.sub_add_cancel (show j.val ≤ n-1 by omega)]
      rw [M.op_iterate, M.op_iterate, ← M.op_mul, inv_pow, mul_comm, he', mul_inv_cancel_right]
    change P ((M.op g⁻¹)^[j.val] (s x)) = P ((M.op g⁻¹)^[j.val] (s y))
    rw [e,e]
    exact congrFun hx ⟨n-1-j.val,by omega⟩
  have hh := hP.word (hμ g⁻¹).measurable n
  rw [← entropy_pre hs hh]
  exact entropy_le_of_reads (hP.word (hμ g).measurable n) (hh.pre hs.measurable) he

lemma speed_cost (hμ : M.Invariant μ) (hP : Label P)
    (h : M.Passive μ i P) {b v : G} (hb : 1 < |M.r b i|) (hv : 1 < |M.r v i|)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ,
      entropy μ (word (M.op v) P n) ≤
        N * entropy μ (word (M.op b) P (C*n)) + n * ε := by
  obtain ⟨η,hη,he'⟩ := errCost_small A he
  obtain ⟨δ,hδ,hδ'⟩ := h.uniform hη
  obtain ⟨C,N,r,hC,_,hr⟩ := speed_net hb hv hδ
  refine ⟨C,N,hC,fun n => ?_⟩
  let F (j : ℕ) := word (M.op b) P (C*n) ∘ M.op (r j)
  have ht := hP.word (hμ b).measurable (C*n)
  have hF (j : ℕ) : Label (F j) := ht.pre (hμ (r j)).measurable
  have hN : Label (block F N) := label_block fun j _ => hF j
  have hlen : entropy μ (block F N) ≤ N * entropy μ (word (M.op b) P (C*n)) := by
    have hh := entropy_block_le (μ := μ) (n := N) (fun j _ => hF j)
    simpa only [F, entropy_pre (hμ _) ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh
  refine le_trans (word_bound_by_approximants (hμ v) hP hN ?_) (add_le_add_left hlen _)
  intro l hl
  obtain ⟨j,hj,q,hq,ha⟩ := hr l
  let u := r j * b^q
  let w := v^l * u⁻¹
  have hu : Reads (block F N) (P ∘ M.op u) := by
    refine (block_reads F hj).trans ?_
    intro x y hx
    have hq' : q < C*n := hq.trans_lt (Nat.mul_lt_mul_of_pos_left hl hC)
    have hh := congrFun hx ⟨q,hq'⟩
    change P ((M.op b)^[q] (M.op (r j) x)) = P ((M.op b)^[q] (M.op (r j) y)) at hh
    rw [M.op_iterate, M.op_iterate, ← M.op_mul, ← M.op_mul, mul_comm] at hh
    exact hh
  refine ⟨P ∘ M.op u, hP.pre (hμ u).measurable, hu, (he' _ measureReal_nonneg ?_).le⟩
  have hh : μ.real {x | P (M.op w x) ≠ P x} < η := hδ' w ha
  have hmeas : MeasurableSet {x | P (M.op w x) ≠ P x} :=
    label_ne (hP.pre (hμ w).measurable) hP
  rw [← (hμ u).measureReal_preimage hmeas.nullMeasurableSet] at hh
  simpa only [Set.preimage_ofPred_eq, Function.comp_apply, M.op_iterate, ← M.op_mul,
    w, inv_mul_cancel_right] using hh

lemma speed_zero (hμ : M.Invariant μ) (hP : Label P)
    (h : M.Passive μ i P) {b v : G} (hb : 1 < |M.r b i|) (hv : 1 < |M.r v i|)
    (hz : rate μ (M.op b) P = 0) : rate μ (M.op v) P = 0 := by
  refine le_antisymm ?_ (rate_nonneg (hμ _) hP)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨C,N,hC,hcost⟩ := speed_cost hμ hP h hb hv he
  have ht : Tendsto (fun n : ℕ => C*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hC) tendsto_id
  have hlim := (((rate_tendsto (hμ b) hP).comp ht).const_mul (C : ℝ)).const_mul (N : ℝ)
  rw [hz,mul_zero,mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (rate_tendsto (hμ v) hP) (hlim.add_const ε) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := div_le_div_of_nonneg_right (hcost n) (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)] at hh
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul,mul_comm (C : ℝ) n,← div_div,mul_div_cancel₀ _ (by positivity : (C : ℝ) ≠ 0)]
  exact hh

variable [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X] [Nonempty A]

lemma Passive.cross (h : M.Passive μ i P) (hμ : M.Invariant μ) (hP : Label P)
    {j : RayAxis} (hij : i ≠ j) {v : G} (hv : Expands (M.α v) j) :
    rate μ (M.op v) P = 0 := by
  obtain ⟨g,hg,hg'⟩ := M.separate i j hij
  obtain ⟨H,hH⟩ := Grid.fine_exists M μ v
  refine H.zero_rate hμ hH hv hP (fun n => ?_)
  have he : P ∘ (M.op v)^[n] = P ∘ M.op (v^n) :=
    funext fun x => congrArg P (M.op_iterate v n x)
  rw [he]
  have ht := h.shift hμ hP (v^n)
  have hq := hP.pre (hμ (v^n)).measurable
  exact H.decodes hμ j hg' hq
    (rate_tendsto_zero_of_near (fun n => hμ (g n)) hq (ht g hg))

lemma Passive.parallel (h : M.Passive μ i P) (hμ : M.Invariant μ) (hP : Label P)
    {v : G} (hv : 1 < |M.r v i|) :
    rate μ (M.op v) P = 0 := by
  have haxis : ∃ j : RayAxis, i ≠ j := exists_ne i |>.imp fun _ h => Ne.symm h
  obtain ⟨j,hij⟩ := haxis
  obtain ⟨b,hb⟩ := M.expand j
  have hz := h.cross hμ hP hij hb
  have hz' : rate μ (M.op b⁻¹) P = 0 :=
    ((rate_inverse hμ hP b).trans_eq hz).antisymm (rate_nonneg (hμ _) hP)
  have hb' : 1 < |M.r b⁻¹ i| := by
    rw [M.α_inv,abs_inv]
    exact one_lt_inv₀ (abs_pos.mpr (M.α_ne b i)) |>.mpr (hb.other i hij)
  exact speed_zero hμ hP h hb' hv hz'

lemma Passive.decodes (h : M.Passive μ i P) (hμ : M.Invariant μ) (hP : Label P)
    (H : M.Grid μ) : Decodes μ P (H.key i) := by
  obtain ⟨b,hb⟩ := M.expand i
  have ht : Tendsto (fun n : ℕ => |M.r (b^n) i|) atTop atTop := by
    simpa only [M.α_pow,abs_pow] using tendsto_pow_atTop_atTop_of_one_lt hb.1
  refine H.decodes hμ i ht hP ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (h.parallel hμ hP (v := b^n) (by
    rw [M.α_pow,abs_pow]
    exact one_lt_pow₀ hb.1 hn.ne')).symm

lemma Passive.full (h : M.Passive μ i P) (hμ : M.Invariant μ) (hP : Label P)
    (H : M.Grid μ) :
    ∃ E : Set X, E ∈ ae μ ∧ ∀ ⦃x y⦄, x ∈ E → y ∈ E → H.key i x = H.key i y → P x = P y :=
  (h.decodes hμ hP H).full

end Model
end Quartic5.Rank

end
end

section

/-! Lifting a probability to the whole vector space. Each fibre carries
counting measure, so the lift commutes with every bijection of fibres. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace Quartic5.Rank.Model

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X] (M : Model G X)

abbrev Deck := ↥M.π.ker

lemma deck_zero (u : M.Deck) : M.π u.val = 0 := u.property

instance deck_discrete : DiscreteTopology M.Deck := by
  refine DiscreteTopology.of_forall_le_dist M.gap_pos fun u v huv => le_of_not_gt ?_
  intro hh
  apply huv
  refine Subtype.ext (M.pi_inj ((M.deck_zero u).trans (M.deck_zero v).symm) ?_)
  rwa [← dist_eq_norm]

instance deck_countable : Countable M.Deck :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

lemma deck_finite (K : Set Space) (hk : IsCompact K) :
    {u : M.Deck | u.val ∈ K}.Finite := by
  have hclosed : IsClosed (M.π.ker : Set Space) :=
    isClosed_eq M.cont (continuous_const (y := (0 : X)))
  let _ : DiscreteTopology (↥(M.π.ker : Set Space)) := M.deck_discrete
  exact (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hk).finite_of_discrete

variable [MeasurableSpace X]

namespace Grid

variable {M} {μ : Measure X} (H : M.Grid μ)

def branch (k : M.Deck) (x : X) : Space := H.lift x + k.val

@[simp] lemma proj_branch (k : M.Deck) (x : X) : M.π (H.branch k x) = x := by
  rw [branch,map_add,H.proj,M.deck_zero,add_zero]

lemma branch_meas (k : M.Deck) : Measurable (H.branch k) :=
  H.meas.add measurable_const

lemma branch_injective (k : M.Deck) : Function.Injective (H.branch k) := by
  intro x y h
  simpa only [H.proj_branch] using congrArg M.π h

lemma branch_unique (x : X) : Function.Injective (fun k => H.branch k x) := by
  intro k l h
  exact Subtype.ext (add_left_cancel h)

lemma branch_cover (x : X) (u : Space) (h : M.π u = x) :
    ∃ k, H.branch k x = u := by
  refine ⟨⟨u-H.lift x,?_⟩,?_⟩
  · change M.π (u - H.lift x) = 0
    rw [map_sub,h,H.proj,sub_self]
  · change H.lift x + (u - H.lift x) = u
    abel

def up (ν : Measure X) : Measure Space := Measure.sum fun k => ν.map (H.branch k)

def sliced (i : RayAxis) (ν : Measure X) : Measure (Cross i × ℝ) :=
  (H.up ν).map (slice i)

lemma up_finite (ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasureOnCompacts (H.up ν) := by
  classical
  constructor
  intro K hk
  let W := (fun p : Space × Space => p.1 - p.2) '' (K ×ˢ Metric.closedBall (0 : Space) H.B)
  have hw : IsCompact W := (hk.prod (isCompact_closedBall _ _)).image continuous_sub
  let T := M.deck_finite W hw
  have hz (k : M.Deck) (hk' : k ∉ T.toFinset) : ν.map (H.branch k) K = 0 := by
    rw [Measure.map_apply (H.branch_meas k) hk.measurableSet]
    have he : H.branch k ⁻¹' K = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      apply hk'
      rw [Set.Finite.mem_toFinset]
      change k.val ∈ W
      exact ⟨(H.branch k x,H.lift x),⟨hx,by simpa [Metric.mem_closedBall] using H.bound x⟩,
        by simp only [branch,add_sub_cancel_left]⟩
    rw [he, measure_empty]
  rw [up, Measure.sum_apply_of_countable, tsum_eq_sum hz]
  exact ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top _ _

lemma sliced_finite (i : RayAxis) (ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasureOnCompacts (H.sliced i ν) := by
  have h := H.up_finite ν
  constructor
  intro K hk
  rw [sliced, Measure.map_apply (slice i).measurable hk.measurableSet]
  exact ((slice i).isClosedEmbedding.isCompact_preimage hk).measure_lt_top

lemma up_apply (ν : Measure X) {s : Set Space} (hs : MeasurableSet s) :
    H.up ν s = ∫⁻ x, ∑' k, s.indicator (fun _ => (1 : ℝ≥0∞)) (H.branch k x) ∂ν := by
  have hm (k : M.Deck) : Measurable
      (fun x => s.indicator (fun _ => (1 : ℝ≥0∞)) (H.branch k x)) :=
    (measurable_const.indicator hs).comp (H.branch_meas k)
  rw [up,Measure.sum_apply _ hs,lintegral_tsum (fun k => (hm k).aemeasurable)]
  refine tsum_congr fun k => ?_
  rw [← lintegral_map _ (H.branch_meas k),lintegral_indicator hs, setLIntegral_const,one_mul]
  exact measurable_const.indicator hs

lemma branch_equiv {F : Space → Space} {g : X → X} (hF : Function.Bijective F)
    (hg : Function.Injective g) (hf : ∀ v, M.π (F v) = g (M.π v)) (x : X) :
    ∃ e : M.Deck ≃ M.Deck, ∀ k, F (H.branch k x) = H.branch (e k) (g x) := by
  choose p hp using fun k => H.branch_cover (g x) (F (H.branch k x))
    (by rw [hf,H.proj_branch])
  have hi : Function.Injective p := by
    intro k l h
    apply H.branch_unique x
    apply hF.1
    rw [← hp, ← hp,h]
  have ho : Function.Surjective p := by
    intro j
    obtain ⟨v,hv⟩ := hF.2 (H.branch j (g x))
    obtain ⟨k,hk⟩ := H.branch_cover x v
      (hg (by rw [← hf,hv,H.proj_branch]))
    exact ⟨k,H.branch_unique (g x) (by dsimp only; rw [hp,hk,hv])⟩
  exact ⟨Equiv.ofBijective p ⟨hi,ho⟩,fun k => (hp k).symm⟩

lemma up_map (ν : Measure X) {F : Space → Space} {g : X → X}
    (hF : Function.Bijective F) (hFm : Measurable F)
    (hg : Function.Injective g) (hgm : Measurable g)
    (hf : ∀ v, M.π (F v) = g (M.π v)) :
    (H.up ν).map F = H.up (ν.map g) := by
  ext s hs
  rw [Measure.map_apply hFm hs,H.up_apply _ (hFm hs),H.up_apply _ hs,
    lintegral_map _ hgm]
  · refine lintegral_congr fun x => ?_
    obtain ⟨e,he⟩ := H.branch_equiv hF hg hf x
    rw [← e.tsum_eq (fun k => s.indicator (fun _ => (1 : ℝ≥0∞)) (H.branch k (g x)))]
    refine tsum_congr fun k => ?_
    rw [← he]
    by_cases h : F (H.branch k x) ∈ s
    · exact (Set.indicator_of_mem (show H.branch k x ∈ F ⁻¹' s from h) _).trans
        (Set.indicator_of_mem h (fun _ => (1 : ℝ≥0∞))).symm
    exact (Set.indicator_of_notMem (show H.branch k x ∉ F ⁻¹' s from h) _).trans
      (Set.indicator_of_notMem h _).symm
  · exact Measurable.tsum fun k => (measurable_const.indicator hs).comp (H.branch_meas k)

variable [BorelSpace X] [CompactSpace X]

lemma branch_embedding (k : M.Deck) : MeasurableEmbedding (H.branch k) :=
  (H.branch_meas k).measurableEmbedding (H.branch_injective k)

lemma up_ae (ν : Measure X) {p : Space → Prop} :
    (∀ᵐ u ∂H.up ν, p u) ↔ ∀ᵐ x ∂ν, ∀ u, M.π u = x → p u := by
  rw [up,Measure.ae_sum_iff]
  simp_rw [(H.branch_embedding _).ae_map_iff]
  rw [← ae_all_iff]
  constructor
  · intro h
    filter_upwards [h] with x hx u hu
    obtain ⟨k,rfl⟩ := H.branch_cover x u hu
    exact hx k
  · intro h
    filter_upwards [h] with x hx k
    exact hx _ (H.proj_branch k x)

lemma up_lift_ae (ν : Measure X) {p : Space → Prop} (h : ∀ᵐ u ∂H.up ν, p u) :
    ∀ᵐ x ∂ν, p (H.lift x) := by
  filter_upwards [(H.up_ae _).mp h] with x hx
  exact hx _ (H.proj x)

lemma up_proj_ae (ν : Measure X) {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ u ∂H.up ν, p (M.π u) := by
  refine (H.up_ae _).mpr ?_
  filter_upwards [h] with x hx u hu
  rwa [hu]

lemma sliced_ae (i : RayAxis) (ν : Measure X) {p : Cross i × ℝ → Prop} :
    (∀ᵐ u ∂H.sliced i ν, p u) ↔ ∀ᵐ x ∂ν, ∀ u, M.π u = x → p (slice i u) := by
  rw [sliced,((slice i).continuous.measurableEmbedding (slice i).injective).ae_map_iff]
  exact H.up_ae _

lemma up_base (ν : Measure X) {s : Set X} (hs : MeasurableSet s) :
    H.up ν (H.branch 0 '' s) = ν s := by
  have he := H.branch_embedding 0
  have hm := he.measurableSet_image.mpr hs
  rw [up,Measure.sum_apply _ hm,tsum_eq_single 0]
  · rw [Measure.map_apply (H.branch_meas _) hm, Set.preimage_image_eq _ he.injective]
  intro k hk
  rw [Measure.map_apply (H.branch_meas _) hm]
  have h0 : H.branch k ⁻¹' (H.branch 0 '' s) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨y,_,hy⟩
    have hxy : y = x := by simpa only [H.proj_branch] using congrArg M.π hy
    subst y
    exact hk (H.branch_unique _ hy.symm)
  rw [h0,measure_empty]

lemma up_injective : Function.Injective H.up := by
  intro ν ν' he
  ext s hs
  rw [← H.up_base ν hs, ← H.up_base ν' hs, he]

omit [CompactSpace X] in
lemma up_restrict (ν : Measure X) {s : Set X} (hs : MeasurableSet s) :
    H.up (ν.restrict s) = (H.up ν).restrict (M.π ⁻¹' s) := by
  ext t ht
  rw [Measure.restrict_apply ht,up,up,Measure.sum_apply _ ht,
    Measure.sum_apply _ (ht.inter (M.cont.measurable hs))]
  refine tsum_congr fun k => ?_
  rw [Measure.map_apply (H.branch_meas _) ht, Measure.restrict_apply (H.branch_meas _ ht),
    Measure.map_apply (H.branch_meas _) (ht.inter (M.cont.measurable hs)),Set.preimage_inter]
  have he : H.branch k ⁻¹' (M.π ⁻¹' s) = s := by
    ext x
    simp only [Set.mem_preimage,H.proj_branch]
  rw [he]

end Grid

def aff (g : G) (k : M.Deck) (u : Space) := M.α g * u + k.val

omit [MeasurableSpace X] in
lemma aff_bijective (g : G) (k : M.Deck) : Function.Bijective (M.aff g k) := by
  have h1 : M.α g * M.α g⁻¹ = 1 := by
    rw [← M.diag_mul,mul_inv_cancel,M.diag_one]
  have h2 : M.α g⁻¹ * M.α g = 1 := by rw [mul_comm,h1]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun v => M.α g⁻¹ * (v - k.val),fun v => ?_,fun v => ?_⟩
  · dsimp only
    rw [aff,add_sub_cancel_right,← mul_assoc,h2,one_mul]
  · rw [aff,← mul_assoc,h1,one_mul,sub_add_cancel]

omit [MeasurableSpace X] in
lemma aff_proj (g : G) (k : M.Deck) (u : Space) :
    M.π (M.aff g k u) = M.op g (M.π u) := by
  rw [aff,map_add,M.deck_zero,add_zero,M.equiv]

def crossMap (i : RayAxis) (g : G) (k : M.Deck) : Cross i ≃ᵐ Cross i where
  toFun z := cut i (M.α g) * z + cut i k.val
  invFun z := cut i (M.α g⁻¹) * (z - cut i k.val)
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_right,← mul_assoc,← cut_mul,← M.diag_mul, inv_mul_cancel,M.diag_one]
    exact one_mul _
  right_inv z := by
    dsimp only
    rw [← mul_assoc,← cut_mul,← M.diag_mul,mul_inv_cancel,M.diag_one]
    change 1 * _ + _ = _
    rw [one_mul,sub_add_cancel]
  measurable_toFun := by
    change Measurable (fun z => cut i (M.α g) * z + cut i k.val)
    fun_prop
  measurable_invFun := by
    change Measurable (fun z => cut i (M.α g⁻¹) * (z - cut i k.val))
    fun_prop

def lineMap (i : RayAxis) (g : G) (k : M.Deck) : ℝ ≃ᵐ ℝ where
  toFun t := M.r g i * t + k.val.1 i
  invFun t := M.r g⁻¹ i * (t - k.val.1 i)
  left_inv t := by simp [M.α_ne]
  right_inv t := by simp [M.α_ne]
  measurable_toFun := by
    change Measurable (fun t => M.r g i * t + k.val.1 i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun t => M.r g⁻¹ i * (t - k.val.1 i))
    fun_prop

namespace Grid

variable {M} {μ : Measure X} (H : M.Grid μ)

lemma sliced_invariant (hμ : M.Invariant μ) (i : RayAxis) (g : G) (k : M.Deck) :
    MeasurePreserving (Prod.map (M.crossMap i g k) (M.lineMap i g k))
      (H.sliced i μ) (H.sliced i μ) := by
  have hf : Measurable (M.aff g k) := by unfold aff; fun_prop
  have hp : Measurable (Prod.map (M.crossMap i g k) (M.lineMap i g k)) :=
    (M.crossMap i g k).measurable.prodMap (M.lineMap i g k).measurable
  have he : Prod.map (M.crossMap i g k) (M.lineMap i g k) ∘ slice i = slice i ∘ M.aff g k := rfl
  refine ⟨hp,?_⟩
  rw [sliced,Measure.map_map hp (slice i).measurable,he,
    ← Measure.map_map (slice i).measurable hf,H.up_map μ (M.aff_bijective g k) hf
    (M.op g).injective (hμ g).measurable (M.aff_proj g k),(hμ g).map_eq]

variable [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]

lemma sliced_down (i : RayAxis) (ν : Measure X)
    (h : ∀ t : ℝ, MeasurePreserving (fun z : Cross i × ℝ => (z.1,z.2+t))
      (H.sliced i ν) (H.sliced i ν)) : M.LineInvariant i ν := by
  intro t
  let F (v : Space) := v + along i t
  let g (x : X) := x + M.π (along i t)
  have hf : Measurable F := measurable_id.add_const _
  have hg : Measurable g := measurable_id.add_const _
  have hF : Function.Bijective F := (Equiv.addRight _).bijective
  have hG : Function.Injective g := (Equiv.addRight _).injective
  have he : (fun z : Cross i × ℝ => (z.1,z.2+t)) ∘ slice i = slice i ∘ F := by
    funext v
    simp [slice,F]
  have hu := (h t).map_eq
  rw [sliced, Measure.map_map (h t).measurable (slice i).measurable, he,
    ← Measure.map_map (slice i).measurable hf, H.up_map ν hF hf hG hg (fun v => map_add _ _ _)]
    at hu
  have hinj := ((slice i).continuous.measurableEmbedding (slice i).injective).map_injective
  exact ⟨hg,H.up_injective (hinj hu)⟩

end Grid
end Quartic5.Rank.Model

end
end

section

/-! Disintegrating locally finite measures on a product with a real line.
The horizontal marginal may be infinite on every non-null set. We replace it
by an equivalent finite measure, leaving the conditional measures unnormalised.
The change of variables formula is up to a positive finite scalar. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank

lemma ext_rat_Ioo (μ ν : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (h : ∀ a b : ℚ, μ (Set.Ioo a b) = ν (Set.Ioo a b)) :
    μ = ν := by
  let r (n : ℕ) := (n : ℚ) + 1
  let B (n : ℕ) := Set.Ioo (↑(-r n) : ℝ) (↑(r n) : ℝ)
  refine Measure.ext_of_generateFrom_of_iUnion _ B Real.borel_eq_generateFrom_Ioo_rat
    Real.isPiSystem_Ioo_rat ?_ ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n,?_⟩
    simp only [B,r,Rat.cast_neg,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Set.mem_Ioo]
    exact abs_lt.mp (by linarith)
  · intro n
    refine Set.mem_iUnion.mpr ⟨-r n,Set.mem_iUnion.mpr ⟨r n, Set.mem_iUnion.mpr ⟨?_,rfl⟩⟩⟩
    unfold r
    linarith [Nat.cast_nonneg (α := ℚ) n]
  · intro n
    exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Set.Ioo_subset_Icc_self)
  · intro s hs
    simp only [Set.mem_iUnion,Set.mem_singleton_iff] at hs
    obtain ⟨a,b,_,rfl⟩ := hs
    exact h a b

variable {Z : Type} [MeasurableSpace Z]

structure Vertical (ρ : Measure (Z × ℝ)) where
  base : Measure Z
  [fin : IsFiniteMeasure base]
  κ : Kernel Z ℝ
  [sf : IsSFiniteKernel κ]
  decomp : base ⊗ₘ κ = ρ
  down : ρ.fst ≪ base
  up : base ≪ ρ.fst

namespace Vertical

lemma exists_of_sigma (ρ : Measure (Z × ℝ)) [SigmaFinite ρ] : Nonempty (Vertical ρ) := by
  obtain ⟨ν,hν,hρν,hνρ⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  let f (z : Z) (t : ℝ) : ℝ≥0∞ := (ρ.rnDeriv ν (z,t)).toNNReal
  have hf : Measurable (Function.uncurry f) :=
    (Measure.measurable_rnDeriv ρ ν).ennreal_toNNReal.coe_nnreal_ennreal
  have hsf : IsSFiniteKernel (ν.condKernel.withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity ν.condKernel (fun _ _ => ENNReal.coe_ne_top)
  refine ⟨⟨ν.fst,ν.condKernel.withDensity f,?_,hρν.map measurable_fst,hνρ.map measurable_fst⟩⟩
  rw [Measure.compProd_withDensity hf,Measure.disintegrate ν ν.condKernel]
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq ρ ν hρν)
  filter_upwards [ρ.rnDeriv_lt_top ν] with p hp
  exact ENNReal.coe_toNNReal hp.ne

variable {ρ : Measure (Z × ℝ)} (V : Vertical ρ)

instance base_finite : IsFiniteMeasure V.base := V.fin
instance fibre_sfinite : IsSFiniteKernel V.κ := V.sf

lemma ae_base {p : Z → Prop} (h : ∀ᵐ z ∂V.base, p z) : ∀ᵐ v ∂ρ, p v.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (V.down.ae_le h)

lemma ae_fibre {p : Z × ℝ → Prop} (h : ∀ᵐ v ∂ρ, p v) :
    ∀ᵐ z ∂V.base, ∀ᵐ t ∂V.κ z, p (z,t) := by
  apply Measure.ae_ae_of_ae_compProd
  rwa [V.decomp]

lemma ae_of_fibre {p : Z × ℝ → Prop} (hp : MeasurableSet {v | p v})
    (h : ∀ᵐ z ∂V.base, ∀ᵐ t ∂V.κ z, p (z,t)) : ∀ᵐ v ∂ρ, p v := by
  have ht := Measure.ae_compProd_of_ae_ae hp h
  rwa [V.decomp] at ht

lemma value {s : Set (Z × ℝ)} (hs : MeasurableSet s) :
    ρ s = ∫⁻ z, V.κ z (Prod.mk z ⁻¹' s) ∂V.base :=
  (congrArg (fun m : Measure (Z × ℝ) => m s) V.decomp.symm).trans
    (Measure.compProd_apply hs)

lemma rect {s : Set Z} {t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ρ (s ×ˢ t) = ∫⁻ z in s, V.κ z t ∂V.base :=
  (congrArg (fun m : Measure (Z × ℝ) => m (s ×ˢ t)) V.decomp.symm).trans
    (Measure.compProd_apply_prod hs ht)

lemma fst_preserving {a : Z ≃ᵐ Z} {b : ℝ ≃ᵐ ℝ}
    (h : MeasurePreserving (Prod.map a b) ρ ρ) :
    MeasurePreserving a ρ.fst ρ.fst := by
  refine ⟨a.measurable,?_⟩
  ext s hs
  rw [a.map_apply,Measure.fst_apply (a.measurable hs), Measure.fst_apply hs]
  exact h.measure_preimage (measurable_fst hs).nullMeasurableSet

lemma base_biac {a : Z ≃ᵐ Z} {b : ℝ ≃ᵐ ℝ}
    (h : MeasurePreserving (Prod.map a b) ρ ρ) :
    V.base.map a.symm ≪ V.base ∧ V.base ≪ V.base.map a.symm := by
  have he := (MeasurePreserving.symm a (fst_preserving h)).map_eq
  have hu := V.up.map a.symm.measurable
  have hd := V.down.map a.symm.measurable
  rw [he] at hu hd
  exact ⟨hu.trans V.down,V.up.trans hd⟩

lemma covariant_set {a : Z ≃ᵐ Z} {b : ℝ ≃ᵐ ℝ}
    (h : MeasurePreserving (Prod.map a b) ρ ρ) {t : Set ℝ} (ht : MeasurableSet t) :
    ∀ᵐ z ∂V.base, (V.κ z).map b t =
      (V.base.map a.symm).rnDeriv V.base z * V.κ (a z) t := by
  let ν := V.base.map a.symm
  have hm : Measurable (fun z => (V.κ z).map b t) := by
    simp_rw [b.map_apply]
    exact V.κ.measurable_coe (b.measurable ht)
  have hk : Measurable (fun z => V.κ (a z) t) := (V.κ.measurable_coe ht).comp a.measurable
  have hd := Measure.measurable_rnDeriv ν V.base
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm (hd.mul hk) ?_
  intro s hs _
  have he : ρ (s ×ˢ (b ⁻¹' t)) = ρ ((a.symm ⁻¹' s) ×ˢ t) := by
    have hpre : Prod.map a b ⁻¹' ((a.symm ⁻¹' s) ×ˢ t) = s ×ˢ (b ⁻¹' t) := by
      ext p
      simp
    rw [← hpre]
    exact h.measure_preimage ((a.symm.measurable hs).prod ht).nullMeasurableSet
  have h1 : (∫⁻ z in s, (V.κ z).map b t ∂V.base) =
      ∫⁻ z in s, V.κ (a z) t ∂ν := by
    simp_rw [b.map_apply]
    unfold ν
    rw [setLIntegral_map hs hk a.symm.measurable,← V.rect hs (b.measurable ht),he,
      V.rect (a.symm.measurable hs) ht]
    simp
  rw [h1]
  have hw := Measure.withDensity_rnDeriv_eq ν V.base (V.base_biac h).1
  have h2 := lintegral_withDensity_eq_lintegral_mul V.base hd (hk.indicator hs)
  rw [hw,lintegral_indicator hs] at h2
  rw [h2,← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s <;> simp [hz,ν]

variable [NormedAddCommGroup Z] [BorelSpace Z] [ProperSpace Z] [IsFiniteMeasureOnCompacts ρ]

lemma local_ae : ∀ᵐ z ∂V.base, IsLocallyFiniteMeasure (V.κ z) := by
  let K (n : ℕ) := Metric.closedBall (0 : Z) (n : ℝ)
  let B (n : ℕ) := Metric.closedBall (0 : ℝ) (n : ℝ)
  have hk (n : ℕ) : ∀ᵐ z ∂V.base, z ∈ K n → V.κ z (B n) < ⊤ := by
    have hs : MeasurableSet (K n) := Metric.isClosed_closedBall.measurableSet
    have ht : MeasurableSet (B n) := Metric.isClosed_closedBall.measurableSet
    have hf : ρ (K n ×ˢ B n) < ⊤ :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top
    rw [V.rect hs ht] at hf
    exact (ae_restrict_iff' hs).mp (ae_lt_top (V.κ.measurable_coe ht) hf.ne)
  filter_upwards [ae_all_iff.mpr hk] with z hz
  constructor
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖z‖ ‖t‖)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  refine ⟨B n, Metric.closedBall_mem_nhds_of_mem ?_,hz n ?_⟩
  · simpa [Metric.mem_ball] using h2
  · simpa [K, Metric.mem_closedBall] using h1.le

lemma covariant {a : Z ≃ᵐ Z} {b : ℝ ≃ᵐ ℝ}
    (h : MeasurePreserving (Prod.map a b) ρ ρ) :
    ∀ᵐ z ∂V.base, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      (V.κ z).map b = c • V.κ (a z) := by
  let ν := V.base.map a.symm
  have hh : ∀ᵐ z ∂V.base, ∀ r s : ℚ, (V.κ z).map b (Set.Ioo r s) =
      ν.rnDeriv V.base z * V.κ (a z) (Set.Ioo r s) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => V.covariant_set h measurableSet_Ioo
  have hc : ∀ᵐ z ∂V.base, IsLocallyFiniteMeasure (V.κ (a z)) := by
    have h' : ∀ᵐ z ∂ν, IsLocallyFiniteMeasure (V.κ (a z)) := by
      rw [show ν = _ from rfl,a.symm.measurableEmbedding.ae_map_iff]
      simpa using V.local_ae
    exact (V.base_biac h).2.ae_le h'
  filter_upwards [hh,hc, Measure.rnDeriv_pos' (V.base_biac h).2,
    ν.rnDeriv_lt_top V.base] with z hz hl hp hf
  refine ⟨ν.rnDeriv V.base z,hp,hf,Eq.symm ?_⟩
  have hc' : IsLocallyFiniteMeasure (ν.rnDeriv V.base z • V.κ (a z)) := by
    constructor
    intro t
    obtain ⟨s,hs,hf'⟩ := hl.finiteAtNhds t
    refine ⟨s,hs,?_⟩
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hf hf'
  exact ext_rat_Ioo _ _ fun r s => (hz r s).symm

end Vertical
end Quartic5.Rank

end
end

section

/-! A countable set of continuous, compactly supported real tests. The observations
are ratios of their integrals. No restriction on the total mass is imposed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank.Ray

abbrev Test := ℚ × ℚ × ℕ

def origin : Test := (-1,1,0)

def shape (u : Test) (x : ℝ) : ℝ :=
  max 0 (min (1 / ((u.2.2 : ℝ) + 1)) (min (x - u.1) (u.2.1 - x)))

theorem shape_nn (u : Test) (x : ℝ) : 0 ≤ shape u x := le_max_left _ _

theorem shape_height (u : Test) (x : ℝ) : shape u x ≤ 1 / ((u.2.2 : ℝ)+1) :=
  max_le (by positivity) (min_le_left _ _)

theorem shape_pos (u : Test) (x : ℝ) :
    0 < shape u x ↔ x ∈ Set.Ioo (u.1:ℝ) (u.2.1:ℝ) := by
  have h : 0 < ((u.2.2 : ℝ)+1) := by positivity
  simp [shape, lt_min_iff, h]

theorem shape_zero (u : Test) {x : ℝ} (h : x ∉ Set.Ioo (u.1:ℝ) (u.2.1:ℝ)) :
    shape u x = 0 :=
  le_antisymm (le_of_not_gt (mt (shape_pos _ _).mp h)) (shape_nn _ _)

theorem shape_lip (u : Test) (x y : ℝ) : |shape u x - shape u y| ≤ |x-y| := by
  have hl : LipschitzWith 1 (fun z : ℝ => z - (u.1:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Real.dist_eq]
  have hr : LipschitzWith 1 (fun z : ℝ => (u.2.1:ℝ) - z) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one,one_mul,
      show (u.2.1:ℝ) - a - ((u.2.1:ℝ)-b) = b-a by ring,abs_sub_comm]
  have hs : LipschitzWith 1 (shape u) := by
    unfold shape
    simpa only [max_self,max_eq_right (show (0:NNReal) ≤ 1 by norm_num)]
      using (LipschitzWith.const (0:ℝ)).max
        ((LipschitzWith.const (1 / ((u.2.2 : ℝ)+1))).min (hl.min hr))
  simpa [Real.norm_eq_abs] using hs.norm_sub_le x y

theorem shape_cont (u : Test) : Continuous (shape u) := by
  unfold shape
  fun_prop

theorem shape_compact (u : Test) : HasCompactSupport (shape u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (u.1:ℝ)) (b := (u.2.1:ℝ))) ?_
  intro x hx
  exact Set.Ioo_subset_Icc_self <| (shape_pos _ _).mp <|
    lt_of_le_of_ne (shape_nn _ _) (Ne.symm hx)

theorem shape_integrable (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (u : Test) :
    Integrable (shape u) η :=
  (shape_cont u).integrable_of_hasCompactSupport (shape_compact u)

def value (η : Measure ℝ) (u : Test) : ℝ := ∫ x, shape u x ∂η

def obs (η : Measure ℝ) (u : Test) : ℝ := value η u / value η origin

theorem value_nn (η : Measure ℝ) (u : Test) : 0 ≤ value η u :=
  integral_nonneg (shape_nn u)

theorem value_map (η : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) (u : Test) :
    value (η.map f) u = ∫ x, shape u (f x) ∂η :=
  integral_map hf.aemeasurable (shape_cont u).aestronglyMeasurable

theorem value_smul (η : Measure ℝ) (c : ℝ≥0∞) (u : Test) :
    value (c • η) u = c.toReal * value η u := by
  simp [value, integral_smul_measure]

theorem obs_smul (η : Measure ℝ) {c : ℝ≥0∞} (hc : 0<c) (hc' : c<⊤) :
    obs (c • η) = obs η := by
  funext u
  rw [obs, value_smul, value_smul, mul_div_mul_left _ _
    (ENNReal.toReal_pos hc.ne' hc'.ne).ne', obs]

theorem value_tendsto (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (a b : ℚ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * value η (a,b,n)) atTop
      (𝓝 (η.real (Set.Ioo (a:ℝ) (b:ℝ)))) := by
  let S := Set.Ioo (a:ℝ) (b:ℝ)
  let f (n : ℕ) (x : ℝ) := ((n:ℝ)+1) * shape (a,b,n) x
  have hm : MeasurableSet S := measurableSet_Ioo
  have hb : Integrable (S.indicator (1 : ℝ → ℝ)) η := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
      (measure_mono Set.Ioo_subset_Icc_self))
  have he : ∀ n, (∫ x, f n x ∂η) = ((n:ℝ)+1) * value η (a,b,n) := by
    intro n
    rw [value,← integral_const_mul]
  simp_rw [← he]
  rw [← integral_indicator_one hm]
  refine tendsto_integral_of_dominated_convergence (F := f) _
    (fun n => ((shape_cont (a,b,n)).const_mul _).aestronglyMeasurable) hb ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (shape_nn _ _))]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx,Pi.one_apply]
      exact (le_div_iff₀' (by positivity : 0 < (n:ℝ)+1)).mp (shape_height _ _)
    · rw [Set.indicator_of_notMem hx,shape_zero (a,b,n) hx,mul_zero]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · have hp : 0 < min (x - (a:ℝ)) ((b:ℝ) - x) :=
        lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      rw [Set.indicator_of_mem hx,Pi.one_apply]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hp)] with n hn
      have hn' : 0 < (n:ℝ)+1 := by positivity
      change 1 = ((n:ℝ)+1) * shape (a,b,n) x
      have hnn : 1 / ((n:ℝ)+1) ≤ min (x - (a:ℝ)) ((b:ℝ) - x) := le_of_lt hn
      simp only [shape,min_eq_left hnn,max_eq_right (one_div_nonneg.mpr hn'.le)]
      exact (mul_one_div_cancel hn'.ne').symm
    · rw [Set.indicator_of_notMem hx]
      simp only [f,shape_zero (a,b,_) hx,mul_zero]
      exact tendsto_const_nhds

theorem value_ext {η ξ : Measure ℝ} [IsFiniteMeasureOnCompacts η]
    [IsFiniteMeasureOnCompacts ξ] (h : ∀ u, value η u = value ξ u) : η = ξ := by
  refine ext_rat_Ioo _ _ fun a b => ?_
  apply (measureReal_eq_measureReal_iff
    (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.Ioo_subset_Icc_self))
    (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.Ioo_subset_Icc_self))).mp
  have ht := value_tendsto η a b
  simp_rw [h] at ht
  exact tendsto_nhds_unique ht (value_tendsto ξ a b)

theorem obs_ext {η ξ : Measure ℝ} [IsFiniteMeasureOnCompacts η]
    [IsFiniteMeasureOnCompacts ξ] (hη : 0 < value η origin) (hξ : 0 < value ξ origin)
    (h : obs η = obs ξ) : ∃ c : ℝ≥0∞, 0<c ∧ c<⊤ ∧ η = c • ξ := by
  let c := ENNReal.ofReal (value η origin / value ξ origin)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (div_pos hη hξ)
  have hf : c < ⊤ := ENNReal.ofReal_lt_top
  have := IsFiniteMeasureOnCompacts.smul ξ hf.ne
  refine ⟨c,hc,hf,value_ext (fun u => ?_)⟩
  have hu := congrFun h u
  rw [obs,obs,div_eq_div_iff hη.ne' hξ.ne'] at hu
  rw [value_smul,ENNReal.toReal_ofReal (div_pos hη hξ).le,div_mul_eq_mul_div,
    eq_div_iff hξ.ne',hu,mul_comm]

def zoom (η : Measure ℝ) (t a : ℝ) : Measure ℝ := η.map (fun x => a*(x-t))

def shift (η : Measure ℝ) (s : ℝ) : Measure ℝ := η.map (fun x => x+s)

theorem zoom_finite (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (t : ℝ)
    {a : ℝ} (ha : a ≠ 0) : IsFiniteMeasureOnCompacts (zoom η t a) := by
  let f := (Homeomorph.subRight t).trans (Homeomorph.mulLeft₀ a ha)
  refine ⟨fun S hS => ?_⟩
  change η.map f S < ⊤
  rw [Measure.map_apply f.measurable hS.measurableSet]
  exact (f.isCompact_preimage.mpr hS).measure_lt_top

theorem zoom_injective (t : ℝ) {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (fun η => zoom η t a) :=
  ((Homeomorph.subRight t).trans (Homeomorph.mulLeft₀ a ha)).measurableEmbedding.map_injective

theorem shift_finite (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (s : ℝ) :
    IsFiniteMeasureOnCompacts (shift η s) := by
  refine ⟨fun S hS => ?_⟩
  change η.map (Homeomorph.addRight s) S < ⊤
  rw [Measure.map_apply (Homeomorph.addRight s).measurable hS.measurableSet]
  exact ((Homeomorph.addRight s).isCompact_preimage.mpr hS).measure_lt_top

theorem zoom_pos {η : Measure ℝ} [IsFiniteMeasureOnCompacts η] {t a : ℝ}
    (ht : t ∈ η.support) (ha : a ≠ 0) : 0 < value (zoom η t a) origin := by
  have := zoom_finite η t ha
  have h : IsOpen (Function.support (shape origin)) :=
    isOpen_ne_fun (shape_cont origin) continuous_const
  rw [value, integral_pos_iff_support_of_nonneg (shape_nn origin) (shape_integrable _ _),
    zoom, Measure.map_apply (by fun_prop) h.measurableSet]
  apply (Measure.mem_support_iff_forall t).mp ht
  apply (h.preimage (by fun_prop : Continuous (fun x : ℝ => a * (x-t)))).mem_nhds
  change shape origin (a*(t-t)) ≠ 0
  exact ((shape_pos origin _).mpr (by norm_num [origin])).ne'

@[simp] theorem zoom_smul (η : Measure ℝ) (t a : ℝ) (c : ℝ≥0∞) :
    zoom (c • η) t a = c • zoom η t a := Measure.map_smul c (by fun_prop)

@[simp] theorem shift_zero (η : Measure ℝ) : shift η 0 = η := by simp [shift]

theorem shift_add (η : Measure ℝ) (s t : ℝ) :
    shift η (s+t) = shift (shift η s) t := by
  simp only [shift,Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x+t))
    (by fun_prop : Measurable (fun x : ℝ => x+s)),Function.comp_def,add_assoc]

theorem zoom_shift (η : Measure ℝ) (t s a : ℝ) :
    zoom (shift η s) t a = shift (zoom η t a) (a*s) := by
  unfold zoom shift
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem zoom_affine (η : Measure ℝ) (t a b : ℝ) :
    zoom (η.map (fun x => a*x+b)) (a*t+b) 1 = zoom η t a := by
  unfold zoom
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem zoom_shift_center (η : Measure ℝ) (t s a : ℝ) :
    zoom (shift η (t-s)) t a = zoom η s a := by
  unfold zoom shift
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem obs_shift {η : Measure ℝ} [IsFiniteMeasureOnCompacts η] {t s a : ℝ}
    (ht : t ∈ η.support) (hs : s ∈ η.support) (ha : a ≠ 0)
    (h : obs (zoom η t a) = obs (zoom η s a)) :
    ∃ c : ℝ≥0∞, 0<c ∧ c<⊤ ∧ shift η (t-s) = c • η := by
  have := zoom_finite η t ha
  have := zoom_finite η s ha
  obtain ⟨c,hc,hf,he⟩ := obs_ext (zoom_pos hs ha) (zoom_pos ht ha) h.symm
  refine ⟨c,hc,hf,zoom_injective t ha ?_⟩
  simp only [zoom_shift_center,zoom_smul,he]

theorem measurable_zoom_value {Z : Type} [MeasurableSpace Z] (κ : Kernel Z ℝ)
    [IsSFiniteKernel κ] (a : ℝ) (u : Test) :
    Measurable (fun p : Z × ℝ => value (zoom (κ p.1) p.2 a) u) := by
  let f (p : (Z × ℝ) × ℝ) := shape u (a * (p.2 - p.1.2))
  have hf : Measurable f := (shape_cont u).measurable.comp
    (measurable_const.mul (measurable_snd.sub measurable_fst.snd))
  have hk := hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst)
  have hm (t : ℝ) : Measurable (fun x : ℝ => a * (x-t)) := by fun_prop
  simpa only [zoom,value_map _ (hm _) _,
    Kernel.comap_apply,f] using hk.measurable

theorem measurable_zoom_obs {Z : Type} [MeasurableSpace Z] (κ : Kernel Z ℝ)
    [IsSFiniteKernel κ] (a : ℝ) :
    Measurable (fun p : Z × ℝ => obs (zoom (κ p.1) p.2 a)) := by
  exact measurable_pi_iff.mpr fun u =>
    (measurable_zoom_value κ a u).div (measurable_zoom_value κ a origin)

theorem shape_bound (u : Test) (b : ℝ) :
    ∃ (w : Test) (R : ℝ), 0 ≤ R ∧ ∀ a s x : ℝ, 1/2 ≤ a → |s-b| ≤ 1 →
    |shape u (a*x+s) - shape u (x+b)| ≤ (R * |a-1| + |s-b|) * shape w x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(|(u.1:ℝ)|+|(u.2.1:ℝ)|+|b|+2))
  let w : Test := (-(n:ℚ)-1,(n:ℚ)+1,0)
  refine ⟨w,n,by positivity,fun a s x ha hs => ?_⟩
  by_cases hx : |x| ≤ n
  · have hw : shape w x = 1 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      simp only [shape,w,Rat.cast_sub,Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,Rat.cast_add,
        Nat.cast_zero,zero_add,div_one]
      rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
    rw [hw,mul_one]
    refine (shape_lip _ _ _).trans ?_
    rw [show a*x+s-(x+b) = x*(a-1)+(s-b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) _
  · have hzero : ∀ c t : ℝ, 1/2 ≤ c → |t-b| ≤ 1 → shape u (c*x+t) = 0 := by
      intro c t hc ht
      apply shape_zero
      intro h
      have htc : |t| ≤ 1 + |b| := by
        calc
          |t| = |t-b+b| := by rw [sub_add_cancel]
          _ ≤ |t-b| + |b| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hxc : |c*x+t| ≤ |(u.1:ℝ)|+|(u.2.1:ℝ)| :=
        abs_le.mpr ⟨by linarith [h.1,neg_le_abs (u.1:ℝ),abs_nonneg (u.2.1:ℝ)],
          by linarith [h.2,le_abs_self (u.2.1:ℝ),abs_nonneg (u.1:ℝ)]⟩
      have he := abs_sub_le (c*x+t) 0 t
      rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (by linarith : 0 ≤ c),
        sub_zero,zero_sub,abs_neg] at he
      nlinarith [abs_nonneg x,not_le.mp hx]
    have hb := hzero 1 b (by norm_num) (by simp)
    rw [one_mul] at hb
    rw [hzero a s ha hs,hb,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (shape_nn _ _)

theorem value_bound (u : Test) (b : ℝ) :
    ∃ (w : Test) (R : ℝ), ∀ (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (a s : ℝ),
    1/2 ≤ a → |s-b| ≤ 1 →
    |value (shift (zoom η 0 a) s) u - value (shift η b) u| ≤
      (R * |a-1| + |s-b|) * value η w := by
  obtain ⟨w,R,_,hw⟩ := shape_bound u b
  refine ⟨w,R,fun η _ a s ha hs => ?_⟩
  have ha' : a ≠ 0 := by linarith
  have hi : Integrable (fun x => shape u (a*x+s)) η :=
    ((shape_cont u).comp
      ((Homeomorph.mulLeft₀ a ha').trans (Homeomorph.addRight s)).continuous
    ).integrable_of_hasCompactSupport
      ((shape_compact u).comp_homeomorph
       ((Homeomorph.mulLeft₀ a ha').trans (Homeomorph.addRight s)))
  have hj : Integrable (fun x => shape u (x+b)) η :=
    ((shape_cont u).comp (Homeomorph.addRight b).continuous
    ).integrable_of_hasCompactSupport
      ((shape_compact u).comp_homeomorph (Homeomorph.addRight b))
  unfold shift zoom
  rw [Measure.map_map (by fun_prop) (by fun_prop), value_map _ (by fun_prop),
    value_map _ (by fun_prop)]
  simp only [Function.comp_apply,sub_zero]
  rw [← integral_sub hi hj, ← Real.norm_eq_abs, value,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((shape_integrable η w).const_mul _) ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hw a s x ha hs

theorem value_tendsto_zoom (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (t : ℝ)
    (u : Test) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => value (zoom η t (a n)) u) atTop
      (𝓝 (value (zoom η t 1) u)) := by
  let ξ := zoom η t 1
  have hh := zoom_finite η t one_ne_zero
  obtain ⟨w,R,hw⟩ := value_bound u 0
  have h := (((ha.sub_const 1).abs.const_mul R).add_const |(0:ℝ)-0|).mul_const (value ξ w)
  simp only [sub_self,abs_zero,mul_zero,add_zero,zero_mul] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ha.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn
  have he : zoom ξ 0 (a n) = zoom η t (a n) := by
    unfold ξ zoom
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hk := hw ξ (a n) 0 (le_of_lt hn) (by simp)
  simpa only [shift_zero,he,Real.norm_eq_abs,sub_self,abs_zero,add_zero] using hk

theorem obs_tendsto_zoom {η : Measure ℝ} [IsFiniteMeasureOnCompacts η] {t : ℝ}
    (ht : t ∈ η.support) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => obs (zoom η t (a n))) atTop (𝓝 (obs (zoom η t 1))) :=
  tendsto_pi_nhds.mpr fun u => (value_tendsto_zoom η t u ha).div
    (value_tendsto_zoom η t origin ha) (zoom_pos ht one_ne_zero).ne'

def data (η : Measure ℝ) (s : ℝ) (u : Test) : ℝ := value (shift η s) u / value η origin

theorem data_rat (η : Measure ℝ) (s : ℚ) (u : Test) :
    data η s u = obs η (u.1-s,u.2.1-s,u.2.2) := by
  rw [data,obs,shift,value_map _ (by fun_prop),value]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [shape,Rat.cast_sub]
  rw [show x+(s:ℝ)-u.1=x-((u.1:ℝ)-s) by ring,
    show (u.2.1:ℝ)-(x+s)=(u.2.1:ℝ)-s-x by ring]

theorem data_bound (u : Test) (b : ℝ) :
    ∃ (w : Test), ∀ (η : Measure ℝ) [IsFiniteMeasureOnCompacts η] (s : ℝ),
    |s-b| ≤ 1 → |data η s u - data η b u| ≤ |s-b| * obs η w := by
  obtain ⟨w,R,hw⟩ := value_bound u b
  refine ⟨w, fun η _ s hs => ?_⟩
  have h := hw η 1 s (by norm_num) hs
  have he : zoom η 0 1 = η := by simp [zoom]
  rw [he,sub_self,abs_zero,mul_zero,zero_add] at h
  rw [data,data,obs,← sub_div,abs_div,abs_of_nonneg (value_nn _ _),← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (value_nn _ _)

theorem data_tendsto {η : Measure ℝ} {ξ : ℕ → Measure ℝ}
    (hξ : ∀ n, IsFiniteMeasureOnCompacts (ξ n))
    (ho : Tendsto (fun n => obs (ξ n)) atTop (𝓝 (obs η)))
    {s : ℕ → ℝ} {b : ℝ} (hs : Tendsto s atTop (𝓝 b)) (u : Test)
    (hb : Tendsto (fun n => data (ξ n) b u) atTop (𝓝 (data η b u))) :
    Tendsto (fun n => data (ξ n) (s n) u) atTop (𝓝 (data η b u)) := by
  obtain ⟨w,hw⟩ := data_bound u b
  have h := ((hs.sub_const b).abs.mul (tendsto_pi_nhds.mp ho w))
  simp only [sub_self,abs_zero,zero_mul] at h
  have hz : Tendsto (fun n => data (ξ n) (s n) u - data (ξ n) b u) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [(hs.sub_const b).abs.eventually
      (gt_mem_nhds (show |b-b|<1 by simp))] with n hn
    have := hξ n
    exact hw _ _ (le_of_lt hn)
  simpa only [sub_add_cancel,zero_add] using hz.add hb

theorem data_tendsto_rat {η : Measure ℝ} {ξ : ℕ → Measure ℝ}
    (hξ : ∀ n, IsFiniteMeasureOnCompacts (ξ n))
    (ho : Tendsto (fun n => obs (ξ n)) atTop (𝓝 (obs η)))
    {s : ℕ → ℝ} (b : ℚ) (hs : Tendsto s atTop (𝓝 (b:ℝ))) (u : Test) :
    Tendsto (fun n => data (ξ n) (s n) u) atTop (𝓝 (data η b u)) := by
  refine data_tendsto hξ ho hs u ?_
  simp only [data_rat]
  exact tendsto_pi_nhds.mp ho _

theorem data_ext {η : Measure ℝ} [IsFiniteMeasureOnCompacts η]
    (hη : 0 < value η origin) (h : ∀ (q : ℚ) u, data η q u = obs η u) (r : ℝ) :
    shift η r = η := by
  have := shift_finite η r
  refine value_ext fun u => ?_
  have hx (n : ℕ) : ∃ q : ℚ, r < q ∧ (q:ℝ) < r + 1 / ((n:ℝ)+1) :=
    exists_rat_btwn (by simpa only [lt_add_iff_pos_right] using
      (by positivity : 0 < 1 / ((n:ℝ)+1)))
  choose q hq hq' using hx
  have hr : Tendsto (fun n => (q n:ℝ)) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hq n).le) (fun n => (hq' n).le)
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add r
  have hd := data_tendsto (ξ := fun _ => η) (η := η) (fun _ => inferInstance)
    tendsto_const_nhds hr u tendsto_const_nhds
  simp_rw [h] at hd
  exact (div_left_inj₀ hη.ne').mp (tendsto_nhds_unique hd tendsto_const_nhds)

theorem shift_zmul {η : Measure ℝ} {p : ℝ} (hp : shift η p = η) (k : ℤ) :
    shift η ((k:ℝ)*p) = η := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,shift_add,ih,hp]
  | pred k ih =>
    have he : shift η (-p) = η := by
      rw [← hp,← shift_add,add_neg_cancel,shift_zero,hp]
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_add_neg,shift_add,ih,he]

theorem round_tendsto {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0))
    (hn : ∀ n, p n ≠ 0) (r : ℝ) :
    ∃ k : ℕ → ℤ, Tendsto (fun n => (k n:ℝ)*p n) atTop (𝓝 r) := by
  refine ⟨fun n => ⌊r / p n⌋,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hp.abs
  rw [abs_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs,show (⌊r/p n⌋:ℝ)*p n - r =
    ((⌊r/p n⌋:ℝ)-r/p n)*p n by rw [sub_mul,div_mul_cancel₀ _ (hn n)],abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
  · linarith [Int.lt_floor_add_one (r/p n)]
  · linarith [Int.floor_le (r/p n)]

theorem rigid {η : Measure ℝ} [IsFiniteMeasureOnCompacts η] {t p : ℝ}
    (ht : t ∈ η.support) (hp : p ≠ 0) {c : ℝ≥0∞} (hf : c < ⊤)
    (he : shift η p = c • η)
    {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (ha' : Tendsto a atTop (𝓝 0))
    (ho : Tendsto (fun n => obs (zoom η t (a n))) atTop (𝓝 (obs (zoom η t 1)))) :
    ∀ r, shift η r = η := by
  let ξ (n : ℕ) := zoom η t (a n)
  let ζ := zoom η t 1
  have := zoom_finite η t one_ne_zero
  have hz : 0 < value ζ origin := zoom_pos ht one_ne_zero
  have hξ : ∀ n, IsFiniteMeasureOnCompacts (ξ n) := fun n => zoom_finite η t (ha n)
  have hξ' : ∀ n, 0 < value (ξ n) origin := fun n => zoom_pos ht (ha n)
  have ht' : Tendsto (fun n => a n * p) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha'.mul_const p
  have hshift (n : ℕ) : shift (ξ n) (a n*p) = c • ξ n := by
    rw [show ξ n = zoom η t (a n) from rfl,← zoom_shift,he,zoom_smul]
  have hcone : c = 1 := by
    have hd := data_tendsto_rat hξ ho 0 (by simpa only [Rat.cast_zero] using ht') origin
    have hd' : data ζ 0 origin = 1 := by
      rw [data,shift_zero,div_self hz.ne']
    have hdn (n : ℕ) : data (ξ n) (a n*p) origin = c.toReal := by
      rw [data,hshift,value_smul,mul_div_cancel_right₀ _ (hξ' n).ne']
    change Tendsto (fun n => data (ξ n) (a n*p) origin) _ (𝓝 (data ζ (↑(0:ℚ)) origin)) at hd
    simp only [hdn,Rat.cast_zero,hd'] at hd
    have hc : c.toReal = 1 := tendsto_nhds_unique tendsto_const_nhds hd
    rw [← ENNReal.ofReal_toReal hf.ne,hc,ENNReal.ofReal_one]
  simp only [hcone,one_smul] at hshift
  have hconst (r : ℚ) (u : Test) : data ζ r u = obs ζ u := by
    obtain ⟨k,hk⟩ := round_tendsto ht' (fun n => mul_ne_zero (ha n) hp) (r:ℝ)
    have hr := data_tendsto_rat hξ ho r hk u
    have hn (n : ℕ) : data (ξ n) ((k n:ℝ)*(a n*p)) u = obs (ξ n) u := by
      rw [data,shift_zmul (hshift n),obs]
    simp_rw [hn] at hr
    exact tendsto_nhds_unique hr (tendsto_pi_nhds.mp ho u)
  intro r
  apply zoom_injective t one_ne_zero
  simp only [zoom_shift,one_mul]
  exact data_ext hz hconst r

end Quartic5.Rank.Ray

end
end

section

/-! Measurable observations returning along a contraction and constant on the
transverse fibres of the grid. The one-sided argument for a strict inequality
uses invariance to handle levels with an atom. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology ENNReal symmDiff

namespace Quartic5.Rank

theorem observed_returns {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [FirstCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {S : X → X} (hS : MeasurePreserving S μ μ)
    {F : X → Y} (hF : Measurable F) :
    ∀ᵐ x ∂μ, ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => F (S^[m n] x)) atTop (𝓝 (F x)) := by
  have hr : ∀ s ∈ countableBasis Y, ∀ᵐ x ∂μ,
      F x ∈ s → ∃ᶠ n in atTop, F (S^[n] x) ∈ s := fun _ hs =>
    hS.conservative.ae_mem_imp_frequently_image_mem
      (hF (isOpen_of_mem_countableBasis hs).measurableSet).nullMeasurableSet
  filter_upwards [(ae_ball_iff (countable_countableBasis Y)).mpr hr] with x hx
  have hc : MapClusterPt (F x) atTop (fun n : ℕ => F (S^[n] x)) := by
    refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
    obtain ⟨t,ht,hm,hst⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hs
    exact (hx t ht hm).mono fun n hn => hst hn
  obtain ⟨m,hm,hm'⟩ := hc.exists_seq_tendsto
  exact ⟨m,hm',hm⟩

theorem small_sdiff {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : ℕ → X → X} (hS : ∀ n, MeasurePreserving (S n) μ μ) {U : Set X}
    (hU : MeasurableSet U) (he : ∀ᵐ x ∂μ, x ∈ U → ∀ᶠ n in atTop, S n x ∈ U) :
    Tendsto (fun n => μ.real (U ∆ (S n ⁻¹' U))) atTop (𝓝 0) := by
  let D (n : ℕ) := U \ (S n ⁻¹' U)
  have hm (n : ℕ) : MeasurableSet (D n) := hU.diff ((hS n).measurable hU)
  have ht : Tendsto (fun n => μ.real (D n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∫ x, (D n).indicator (1 : X → ℝ) x ∂μ)
        atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (measurable_const.indicator (hm n)).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
      · by_cases hx : x ∈ D n <;> simp [hx]
      filter_upwards [he] with x hx
      refine tendsto_const_nhds.congr' ?_
      by_cases h : x ∈ U
      · filter_upwards [hx h] with n hn
        exact (Set.indicator_of_notMem (show x ∉ D n from fun hh => hh.2 hn) _).symm
      exact Eventually.of_forall fun n =>
        (Set.indicator_of_notMem (show x ∉ D n from fun hh => h hh.1) _).symm
    simpa only [integral_indicator_one (hm _),integral_zero] using hh
  have heq (n : ℕ) : μ.real (U ∆ (S n ⁻¹' U)) = μ.real (D n) + μ.real (D n) := by
    have h := (hS n).measurable hU
    rw [measureReal_symmDiff_eq hU h]
    have h₁ := measureReal_inter_add_sdiff (μ:=μ) (s:=U) h
    have h₂ := measureReal_inter_add_sdiff (μ:=μ) (s:=S n ⁻¹' U) hU
    rw [Set.inter_comm,(hS n).measureReal_preimage hU.nullMeasurableSet] at h₂
    exact congrArg (_ + ·) (add_left_cancel (h₂.trans h₁.symm))
  simp_rw [heq]
  simpa only [zero_add] using ht.add ht

namespace Model

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] {M : Model G X} {μ : Measure X} {i : RayAxis}

def band (f : X → ℝ) (r : ℚ) : X → Bool := fun x => decide (f x < r)

omit [AddCommGroup X] [MetricSpace X] in
lemma label_band {f : X → ℝ} (hf : Measurable f) (r : ℚ) : Label (band f r) := by
  intro a
  cases a
  · simpa [band] using measurableSet_le measurable_const (hf) (f := fun _ => (r:ℝ))
  · simpa [band] using measurableSet_lt hf (measurable_const (a := (r:ℝ)))

variable [IsProbabilityMeasure μ]

lemma passive_band (hμ : M.Invariant μ) {f : X → ℝ} (hf : Measurable f)
    (hc : ∀ g : ℕ → G, Tendsto (fun n => M.r (g n) i) atTop (𝓝 1) →
      ∀ᵐ x ∂μ, Tendsto (fun n => f (M.op (g n) x)) atTop (𝓝 (f x))) (r : ℚ) :
    M.Passive μ i (band f r) := by
  intro g hg
  let U := {x | f x < r}
  have hh : MeasurableSet U := measurableSet_lt hf measurable_const
  have he (n : ℕ) : {x | band f r (M.op (g n) x) ≠ band f r x} =
      U ∆ (M.op (g n) ⁻¹' U) := by
    ext x
    simp only [symmDiff_def,Set.mem_union,Set.mem_sdiff,Set.mem_preimage,
      Set.mem_ofPred_eq,U,band]
    by_cases h : f x < r <;> by_cases h' : f (M.op (g n) x) < r <;> simp [h,h']
  simp_rw [he]
  refine small_sdiff (fun n => hμ (g n)) hh ?_
  filter_upwards [hc g hg] with x hx
  exact fun hm => hx.eventually (gt_mem_nhds hm)

variable [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]

lemma observed_full (hμ : M.Invariant μ) (H : M.Grid μ)
    {F : X → Ray.Test → ℝ} (hF : Measurable F)
    (hc : ∀ g : ℕ → G, Tendsto (fun n => M.r (g n) i) atTop (𝓝 1) →
      ∀ᵐ x ∂μ, Tendsto (fun n => F (M.op (g n) x)) atTop (𝓝 (F x))) :
    ∃ E : Set X, E ∈ ae μ ∧ ∀ ⦃x y⦄, x ∈ E → y ∈ E → H.key i x = H.key i y → F x = F y := by
  let f (u : Ray.Test) (x : X) := F x u
  have hm (u : Ray.Test) : Measurable (f u) := (measurable_pi_iff.mp hF) u
  have hp (u : Ray.Test) (r : ℚ) : M.Passive μ i (band (f u) r) := by
    refine passive_band hμ (hm u) (fun g hg => ?_) r
    filter_upwards [hc g hg] with x hx
    exact tendsto_pi_nhds.mp hx u
  choose E hE hd using fun u r => (hp u r).full hμ (label_band (hm u) r) H
  let A := {x | ∀ u r, x ∈ E u r}
  have ht : A ∈ ae μ := ae_all_iff.mpr fun u => ae_all_iff.mpr fun r => hE u r
  have hle : ∀ ⦃x y⦄, x ∈ A → y ∈ A → H.key i x = H.key i y → ∀ u, F x u ≤ F y u := by
    intro x y hx hy hxy u
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    have he := hd u r (hx u r) (hy u r) hxy
    simp [band,f,hr,not_lt.mpr hr'.le] at he
  exact ⟨A,ht,fun _ _ hx hy hxy => funext fun u =>
    (hle hx hy hxy u).antisymm (hle hy hx hxy.symm u)⟩

end Model

namespace Vertical

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure (Z × ℝ)} (V : Vertical ρ)

lemma ae_support : ∀ᵐ p ∂ρ, p.2 ∈ (V.κ p.1).support := by
  have he : ∀ s ∈ countableBasis ℝ, ∀ᵐ p ∂ρ,
      p.2 ∈ s → 0 < V.κ p.1 s := by
    intro s hs
    have hm := (isOpen_of_mem_countableBasis hs).measurableSet
    refine V.ae_of_fibre ?_ ?_
    · simp_rw [imp_iff_not_or]
      exact (measurable_snd hm).compl.union (measurableSet_lt measurable_const
        ((V.κ.measurable_coe hm).comp measurable_fst))
    refine Eventually.of_forall fun z => ?_
    rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0∞) ≤ V.κ z s) with h|h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.symm] with t ht
      exact fun hh => (ht hh).elim
    exact Eventually.of_forall fun _ _ => h
  filter_upwards [(ae_ball_iff (countable_countableBasis ℝ)).mpr he] with p hp
  refine (Measure.mem_support_iff_forall _).mpr fun s hs => ?_
  obtain ⟨t,ht,hm,hst⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hs
  exact (hp t ht hm).trans_le (measure_mono hst)

end Vertical

namespace Ray

def Mixed (η : Measure ℝ) : Prop :=
  ∃ q : ℚ, 0 < η (Set.Iio (q:ℝ)) ∧ 0 < η (Set.Ioi (q:ℝ))

theorem mixed_meas {Z : Type} [MeasurableSpace Z] (κ : Kernel Z ℝ) :
    MeasurableSet {z | Mixed (κ z)} := by
  simp only [Mixed,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_lt measurable_const (κ.measurable_coe measurableSet_Iio)).inter
    (measurableSet_lt measurable_const (κ.measurable_coe measurableSet_Ioi))

lemma Mixed.near {η : Measure ℝ} (h : Mixed η) (x : ℝ) {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂η, P t) : ∃ t, P t ∧ x ≠ t := by
  obtain ⟨q,hq,hq'⟩ := h
  by_contra! he
  by_cases hx : x < q
  · refine hq'.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [hp] with t ht
    rw [← he t ht]
    exact not_lt_of_ge hx.le
  · refine hq.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [hp] with t ht
    rw [← he t ht]
    exact hx

lemma mixed_of_lt {η : Measure ℝ} {x y : ℝ} (hx : x ∈ η.support) (hy : y ∈ η.support)
    (h : x < y) : Mixed η := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨q,(Measure.mem_support_iff_forall _).mp hx _ (gt_mem_nhds hq),
    (Measure.mem_support_iff_forall _).mp hy _ (lt_mem_nhds hq')⟩

lemma pure_eq {η : Measure ℝ} (h : ¬Mixed η) {x y : ℝ}
    (hx : x ∈ η.support) (hy : y ∈ η.support) : x = y :=
  le_antisymm (not_lt.mp fun ht => h (mixed_of_lt hy hx ht))
    (not_lt.mp fun ht => h (mixed_of_lt hx hy ht))

lemma pure_of_ae {η : Measure ℝ} (h : ¬Mixed η) :
    ∃ x, ∀ᵐ t ∂η, t=x := by
  by_cases hn : η=0
  · exact ⟨0,by simp [hn]⟩
  obtain ⟨x,hx⟩ := Measure.nonempty_support hn
  refine ⟨x,?_⟩
  filter_upwards [Measure.support_mem_ae (μ := η)] with t ht
  exact pure_eq h ht hx

lemma mixed_map {η ξ : Measure ℝ} {b : ℝ ≃ᵐ ℝ} {c : ℝ≥0∞} (hc : 0 < c)
    (he : η.map b = c • ξ) : Mixed η ↔ Mixed ξ := by
  have ha (x : ℝ) : (∀ᵐ t ∂η, t=x) ↔ ∀ᵐ t ∂ξ, t=b x := by
    have h : η (({x}:Set ℝ)ᶜ) = c * ξ (({b x}:Set ℝ)ᶜ) := by
      rw [← smul_eq_mul,← smul_apply,← he,b.map_apply,Set.preimage_compl]
      congr 2
      ext t
      simp
    simp only [ae_iff,show (fun t : ℝ => t ≠ x)=(fun t => t ∉ ({x}:Set ℝ)) from rfl]
    change η (({x}:Set ℝ)ᶜ) = 0 ↔ ξ (({b x}:Set ℝ)ᶜ) = 0
    rw [h,mul_eq_zero,or_iff_right hc.ne']
  constructor
  · intro h
    by_contra h'
    obtain ⟨x,hx⟩ := pure_of_ae h'
    rw [← b.apply_symm_apply x] at hx
    obtain ⟨t,ht,hne⟩ := h.near _ ((ha _).mpr hx)
    exact hne ht.symm
  · intro h
    by_contra h'
    obtain ⟨x,hx⟩ := pure_of_ae h'
    obtain ⟨t,ht,hne⟩ := h.near _ ((ha _).mp hx)
    exact hne ht.symm

end Ray

namespace Model.Grid
open Ray

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] {M : Model G X} {μ : Measure X} {i : RayAxis}
  (H : M.Grid μ) (V : Vertical (H.sliced i μ))

def spot (x : X) : Cross i × ℝ := (cut i (H.lift x),(H.lift x).1 i)

def view : X → Test → ℝ :=
  (fun p : Cross i × ℝ => obs (zoom (V.κ p.1) p.2 1)) ∘ H.spot (i := i)

def rich : Set X := {x | Mixed (V.κ (cut i (H.lift x)))}

lemma spot_meas (i : RayAxis) : Measurable (H.spot (i := i)) :=
  ((continuous_cut i).measurable.comp H.meas).prodMk
    ((measurable_pi_apply i).comp (measurable_fst.comp H.meas))

lemma view_meas : Measurable (H.view V) :=
  (measurable_zoom_obs V.κ 1).comp (H.spot_meas i)

lemma rich_meas : MeasurableSet (H.rich V) :=
  ((continuous_cut i).measurable.comp H.meas) (mixed_meas V.κ)

def Valid (x : X) : Prop :=
  ∀ u : Space, M.π u = x →
    IsLocallyFiniteMeasure (V.κ (cut i u)) ∧ u.1 i ∈ (V.κ (cut i u)).support ∧
    ∀ g, (M.op g x ∈ H.rich V ↔ Mixed (V.κ (cut i u))) ∧
      H.view V (M.op g x) = obs (zoom (V.κ (cut i u)) (u.1 i) (M.r g i))

variable [Countable G] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

lemma valid_ae (hμ : M.Invariant μ) : ∀ᵐ x ∂μ, H.Valid V x := by
  have := H.sliced_finite i μ
  have hp : ∀ᵐ z ∂V.base, ∀ (g : G) (k : M.Deck),
      ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ (V.κ z).map (M.lineMap i g k) =
        c • V.κ (M.crossMap i g k z) :=
    ae_all_iff.mpr fun g => ae_all_iff.mpr fun k =>
      V.covariant (H.sliced_invariant hμ i g k)
  have ht := (V.ae_base V.local_ae).and (V.ae_support.and (V.ae_base hp))
  filter_upwards [(H.sliced_ae i μ).mp ht] with x hx
  intro u hu
  obtain ⟨hl,hs,h⟩ := hx u hu
  refine ⟨hl,hs,fun g => ?_⟩
  let k : M.Deck := ⟨H.lift (M.op g x) - M.α g * u,by
    change M.π _ = 0
    rw [map_sub,M.equiv,hu,H.proj,sub_self]⟩
  have he : H.lift (M.op g x) = M.aff g k u := by
    change _ = M.α g * u + (H.lift (M.op g x) - M.α g * u)
    rw [add_sub_cancel]
  obtain ⟨c,hc,hf,hc'⟩ := h g k
  constructor
  · change Mixed (V.κ (cut i (H.lift (M.op g x)))) ↔ _
    rw [he]
    exact (mixed_map hc hc').symm
  · simp only [view,Function.comp_apply,spot]
    rw [he,← obs_smul _ hc hf,← zoom_smul]
    change obs (zoom (c • V.κ (M.crossMap i g k ((slice i) u).1))
      (M.r g i * (u.1 i) + k.val.1 i) 1) = _
    rw [← hc']
    exact congrArg obs (zoom_affine (V.κ (cut i u)) (u.1 i) (M.r g i) (k.val.1 i))

omit [Countable G] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma valid_identity {x : X} (h : H.Valid V x) {u : Space} (hu : M.π u = x) :
    (x ∈ H.rich V ↔ Mixed (V.κ (cut i u))) ∧
      H.view V x = obs (zoom (V.κ (cut i u)) (u.1 i) 1) := by
  have he := (h u hu).2.2 1
  rw [M.op_one,M.α_one] at he
  exact he

lemma rich_invariant (hμ : M.Invariant μ) (g : G) :
    (M.op g ⁻¹' H.rich V) =ᵐ[μ] H.rich V := by
  filter_upwards [H.valid_ae V hμ] with x hx
  exact ((hx (H.lift x) (H.proj x)).2.2 g).1.trans
    (H.valid_identity V hx (H.proj x)).1.symm

lemma view_tendsto (hμ : M.Invariant μ) (g : ℕ → G)
    (hg : Tendsto (fun n => M.r (g n) i) atTop (𝓝 1)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => H.view V (M.op (g n) x)) atTop (𝓝 (H.view V x)) := by
  filter_upwards [H.valid_ae V hμ] with x hx
  obtain ⟨hl,ht,ho⟩ := hx (H.lift x) (H.proj x)
  rw [(H.valid_identity V hx (H.proj x)).2]
  simp_rw [fun n => (ho (g n)).2]
  exact obs_tendsto_zoom ht hg

end Model.Grid
end Quartic5.Rank

end
end

section

/-! A recurrent observation on an expanding leaf. If one vertical fibre
contains two different typical points, its conditional measure is invariant
under every translation. This gives the line-invariant part on the quotient. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank.Model

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] {M : Model G X} {μ : Measure X} {i : RayAxis}

omit [MeasurableSpace X] in
lemma contraction (M : Model G X) (i : RayAxis) :
    ∃ g, |M.r g i| < 1/2 := by
  obtain ⟨v,hv⟩ := M.expand i
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hv.1).eventually
    (eventually_gt_atTop 2)).exists
  refine ⟨(v^n)⁻¹,?_⟩
  rw [M.α_inv,abs_inv,M.α_pow,abs_pow,one_div]
  exact inv_lt_inv₀ (by positivity) (by positivity) |>.mpr hn

namespace Grid
open Ray
variable (H : M.Grid μ) (V : Vertical (H.sliced i μ))

lemma safe_ae (hμ : M.Invariant μ) (g : G) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, M.op (g^n) x ∉ H.bad n := by
  refine ae_eventually_notMem (μ := μ) (s := fun n : ℕ => M.op (g^n) ⁻¹' H.bad n) ?_
  simp_rw [fun n => (hμ (g^n)).measure_preimage (H.bad_meas n).nullMeasurableSet]
  exact H.bad_sum

omit [MeasurableSpace X] in
lemma small_step {a : ℝ} (ha : |a| < 1/2) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, |a^n * p| ≤ (1/2 : ℝ)^n := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ |a| / (1/2:ℝ) by positivity)
    ((div_lt_one (by norm_num : (0:ℝ)<1/2)).mpr ha)).mul_const |p|
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [abs_mul,abs_pow,← div_le_one (by positivity : (0:ℝ) < (1/2:ℝ)^n),
    mul_div_right_comm,← div_pow]
  exact le_of_lt hn

lemma safe_shift {g : G} (hg : |M.r g i| < 1/2) {x : X}
    (hx : ∀ᶠ n : ℕ in atTop, M.op (g^n) x ∉ H.bad n) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, H.key i (M.op (g^n) (x + M.π (along i p))) =
      H.key i (M.op (g^n) x) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  filter_upwards [hx,small_step hg p,ht.eventually (gt_mem_nhds (div_pos H.Dpos
    (by norm_num : (0:ℝ)<4)))] with n hn hp hd
  rw [M.op_along,M.α_pow]
  exact H.key_shift i n _ hn hp (hp.trans (le_of_lt hd))

def Typical (g : G) (A : Set X) (x : X) : Prop :=
  H.Valid V x ∧ (∀ n : ℕ, M.op (g^n) x ∈ A) ∧
    (∀ᶠ n : ℕ in atTop, M.op (g^n) x ∉ H.bad n) ∧
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => H.view V (M.op (g^(m n)) x)) atTop (𝓝 (H.view V x))

lemma typical_shift {g : G} (hg : |M.r g i| < 1/2) {A : Set X}
    (hA : ∀ ⦃x y⦄, x ∈ A → y ∈ A → H.key i x = H.key i y → H.view V x = H.view V y)
    {x : X} {p : ℝ} (hx : H.Typical V g A x) (hy : H.Typical V g A (x + M.π (along i p))) :
    ∃ n : ℕ, H.view V (M.op (g^n) x) = H.view V (M.op (g^n) (x + M.π (along i p))) := by
  obtain ⟨n,hn⟩ := (H.safe_shift hg hx.2.2.1 p).exists
  exact ⟨n,hA (hx.2.1 n) (hy.2.1 n) hn.symm⟩

lemma typical_pair {g : G} (hg : |M.r g i| < 1/2) {A : Set X}
    (hA : ∀ ⦃x y⦄, x ∈ A → y ∈ A → H.key i x = H.key i y → H.view V x = H.view V y)
    {z : Cross i} {t s : ℝ}
    (hx : H.Typical V g A (M.π (glue i z t))) (hy : H.Typical V g A (M.π (glue i z s)))
    (hne : t ≠ s) :
    ∀ r, shift (V.κ z) r = V.κ z := by
  have he : M.π (glue i z s) = M.π (glue i z t) + M.π (along i (s-t)) := by
    rw [← map_add,add_along,cut_glue,glue_at,add_sub_cancel]
  have hy' := hy
  rw [he] at hy'
  obtain ⟨n,hn⟩ := H.typical_shift V hg hA hx hy'
  rw [← he] at hn
  obtain ⟨hl,ht,hf⟩ := hx.1 (glue i z t) rfl
  obtain ⟨_,hs,hf'⟩ := hy.1 (glue i z s) rfl
  simp only [glue_at,cut_glue] at hl ht hs hf hf'
  rw [(hf _).2,(hf' _).2] at hn
  obtain ⟨c,_,hc,he'⟩ := obs_shift ht hs (M.α_ne _ _) hn
  obtain ⟨m,hm,hm'⟩ := hx.2.2.2
  have h0 := (hf 1).2
  rw [M.op_one,M.α_one] at h0
  have ha : Tendsto (fun k => M.r (g^(m k)) i) atTop (𝓝 0) := by
    simp only [M.α_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := M.r g i)
      (by rw [Real.norm_eq_abs]; linarith)).comp hm
  refine rigid ht (sub_ne_zero.mpr hne) hc he' (fun _ => M.α_ne _ _) ha ?_
  rw [h0] at hm'
  simp_rw [fun k => (hf (g^(m k))).2] at hm'
  exact hm'

variable [Countable G] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

lemma typical_ae (hμ : M.Invariant μ) (g : G) {A : Set X} (hA : A ∈ ae μ) :
    ∀ᵐ x ∂μ, H.Typical V g A x := by
  have ha : ∀ᵐ x ∂μ, ∀ n : ℕ, M.op (g^n) x ∈ A :=
    ae_all_iff.mpr fun n => (hμ _).quasiMeasurePreserving.ae hA
  filter_upwards [H.valid_ae V hμ,ha,H.safe_ae hμ g,
    observed_returns (hμ g) (H.view_meas V)] with x hx hf hs hr
  refine ⟨hx,hf,hs,?_⟩
  simpa only [M.op_iterate] using hr

variable [IsTopologicalAddGroup X]

lemma mixed_shift (hμ : M.Invariant μ) :
    ∀ᵐ z ∂V.base, Mixed (V.κ z) → ∀ r, shift (V.κ z) r = V.κ z := by
  obtain ⟨g,hg⟩ := M.contraction i
  obtain ⟨A,hA,hF⟩ := observed_full hμ H (H.view_meas V) (H.view_tendsto V hμ)
  have hp : ∀ᵐ p ∂H.sliced i μ, H.Typical V g A (M.π (glue i p.1 p.2)) := by
    refine (H.sliced_ae i μ).mpr ?_
    filter_upwards [H.typical_ae V hμ g hA] with x hx u hu
    change H.Typical V g A (M.π (glue i (cut i u) (u.1 i)))
    rwa [glue_cut,hu]
  filter_upwards [V.ae_fibre hp] with z hz hm
  obtain ⟨t,ht,_⟩ := hm.near 0 hz
  obtain ⟨s,hs,hne⟩ := hm.near t hz
  exact H.typical_pair V hg hF ht hs hne

omit [IsTopologicalAddGroup X] in
lemma sliced_rich (hμ : M.Invariant μ) :
    H.sliced i (μ.restrict (H.rich V)) = (H.sliced i μ).restrict
      {p | Mixed (V.κ p.1)} := by
  have hm : MeasurableSet {p : Cross i × ℝ | Mixed (V.κ p.1)} :=
    measurable_fst (mixed_meas V.κ)
  have h : (M.π ⁻¹' H.rich V) =ᵐ[H.up μ] (slice i) ⁻¹' {p | Mixed (V.κ p.1)} := by
    refine (H.up_ae _).mpr ?_
    filter_upwards [H.valid_ae V hμ] with x hx u hu
    change M.π u ∈ H.rich V ↔ Mixed (V.κ (cut i u))
    rw [hu]
    exact (H.valid_identity V hx hu).1
  rw [sliced,H.up_restrict μ (H.rich_meas V),
    Measure.restrict_congr_set h,← Measure.restrict_map (slice i).measurable hm]
  rfl

lemma line_rich (hμ : M.Invariant μ) : M.LineInvariant i (μ.restrict (H.rich V)) := by
  refine H.sliced_down _ _ fun r => ?_
  let f (p : Cross i × ℝ) := (p.1,p.2+r)
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.add_const _)
  have hm : MeasurableSet {p : Cross i × ℝ | Mixed (V.κ p.1)} :=
    measurable_fst (mixed_meas V.κ)
  refine ⟨hf,?_⟩
  ext s hs
  rw [H.sliced_rich V hμ,Measure.map_apply hf hs,Measure.restrict_apply (hf hs),
    Measure.restrict_apply hs,V.value ((hf hs).inter hm),V.value (hs.inter hm)]
  refine lintegral_congr_ae ?_
  filter_upwards [H.mixed_shift V hμ] with z hz
  by_cases h : Mixed (V.κ z)
  · have he := congrArg (fun η : Measure ℝ => η (Prod.mk z ⁻¹' s)) (hz h r)
    change shift (V.κ z) r (Prod.mk z ⁻¹' s) = _ at he
    rw [shift,Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)] at he
    simpa only [f,Set.preimage_ofPred_eq,Set.preimage_inter,Set.preimage_preimage,
      Function.comp_def, h,Set.ofPred_true,Set.inter_univ] using he
  · simp [Set.preimage,h]

end Grid
end Quartic5.Rank.Model

end
end

section

/-! The line-invariant part and its complement. The complement has zero rate
for every finite Borel labelling and every invariant probability absolutely
continuous with respect to the complement. The partition used to lift such a
probability may differ from the partition for the ambient measure. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Quartic5.Rank

lemma Ray.pure_pos {η : Measure ℝ} (h : ¬Mixed η) {x : ℝ}
    (hx : x ∈ η.support) (s : Set ℝ) : 0 < η s ↔ x ∈ s := by
  have hfull : ∀ᵐ t ∂η, t = x := by
    filter_upwards [Measure.support_mem_ae (μ := η)] with t ht
    exact pure_eq h ht hx
  constructor
  · intro hpos
    by_contra hn
    apply hpos.ne'
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hfull] with t ht
    exact ht.symm ▸ hn
  · intro hxs
    have he : s =ᵐ[η] Set.univ := by
      filter_upwards [hfull] with t ht
      simp only [ht, Set.mem_univ, iff_true]
      exact hxs
    rw [measure_congr he]
    exact (Measure.mem_support_iff_forall _).mp hx _ univ_mem

namespace Model
variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace X] {M : Model G X} {μ : Measure X} {i : RayAxis} {g : G}

namespace Grid
open Ray
variable (H : M.Grid μ) (V : Vertical (H.sliced i μ))
  [Countable G] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

lemma pure_decodes (hμ : M.Invariant μ) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν ≪ μ.restrict (H.rich V)ᶜ) (K : M.Grid ν)
    {A : Type} [Fintype A] {P : X → A} (hP : Label P) :
    Decodes ν P (K.key i) := by
  classical
  have := V.sf
  let S : A → Set (Cross i × ℝ) := fun a => {p | P (M.π (glue i p.1 p.2)) = a}
  let U : A → Set (Cross i) := fun a => {z | 0 < V.κ z (Prod.mk z ⁻¹' S a)}
  have hU : ∀ a, MeasurableSet (U a) := by
    intro a
    have hs : MeasurableSet (S a) := (M.cont.comp (continuous_glue i)).measurable (hP a)
    exact measurableSet_lt measurable_const (Kernel.measurable_kernel_prodMk_left hs)
  let Z := (⋃ a, U a)ᶜ
  have hZ : MeasurableSet Z := (MeasurableSet.iUnion hU).compl
  obtain ⟨D,hD,hDU,_⟩ := finite_tag (fun a => U a ∪ Z) (fun a => (hU a).union hZ)
    (fun z => by
      by_cases hz : ∃ a, z ∈ U a
      · obtain ⟨a,ha⟩ := hz
        exact ⟨a,Or.inl ha⟩
      · exact ⟨P 0,Or.inr (fun h => hz (Set.mem_iUnion.mp h))⟩)
  intro ε hε
  refine ⟨D ∘ Prod.snd, hD.pre measurable_snd, ?_⟩
  refine lt_of_eq_of_lt ((measureReal_eq_zero_iff (measure_ne_top ν _)).mpr
    (measure_eq_zero_iff_ae_notMem.mpr ?_)) hε
  apply hν.ae_le
  filter_upwards [Measure.absolutelyContinuous_restrict.ae_le (H.valid_ae V hμ),
    ae_restrict_mem (H.rich_meas V).compl] with x hx hx'
  have hp := (H.valid_identity V hx (K.proj x)).1.not.mp hx'
  have hs := (hx (K.lift x) (K.proj x)).2.1
  have he : ∀ a, cut i (K.lift x) ∈ U a ↔ P x = a := by
    intro a
    change 0 < V.κ (cut i (K.lift x)) (Prod.mk _ ⁻¹' S a) ↔ _
    rw [pure_pos hp hs]
    change P (M.π (glue i (cut i (K.lift x)) ((K.lift x).1 i))) = a ↔ _
    rw [glue_cut,K.proj]
  have hne : cut i (K.lift x) ∉ Z := fun hn =>
    hn (Set.mem_iUnion.mpr ⟨P x,(he _).mpr rfl⟩)
  exact fun h => h ((he _).mp ((hDU _).resolve_right hne))

lemma pure_rate [IsTopologicalAddGroup X] (hμ : M.Invariant μ) (hg : Expands (M.α g) i)
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : ν ≪ μ.restrict (H.rich V)ᶜ)
    (hv : M.Invariant ν) {A : Type} [Fintype A] {P : X → A} (hP : Label P) :
    rate ν (M.op g) P = 0 := by
  have : Nonempty A := ⟨P 0⟩
  obtain ⟨K,hK⟩ := fine_exists M ν g
  exact K.zero_rate hv hK hg hP fun n =>
    H.pure_decodes V hμ hν K (hP.pre ((hv g).measurable.iterate n))

end Grid

structure Splitting (M : Model G X) (μ : Measure X) (g : G) (i : RayAxis) (E : Set X) : Prop where
  measurable : MeasurableSet E
  stable : ∀ u, M.op u ⁻¹' E =ᵐ[μ] E
  inv : M.Invariant (μ.restrict E)
  line : M.LineInvariant i (μ.restrict E)
  inv_compl : M.Invariant (μ.restrict Eᶜ)
  zero : ∀ (ν : Measure X) [IsProbabilityMeasure ν], ν ≪ μ.restrict Eᶜ → M.Invariant ν →
    ∀ {A : Type} [Fintype A] {P : X → A}, Label P → rate ν (M.op g) P = 0

theorem split [Countable G] [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]
    (M : Model G X) [IsProbabilityMeasure μ] (hμ : M.Invariant μ) (hg : Expands (M.α g) i) :
    ∃ E, M.Splitting μ g i E := by
  obtain ⟨H,_⟩ := Grid.fine_exists M μ g
  have := H.sliced_finite i μ
  obtain ⟨V⟩ := Vertical.exists_of_sigma (H.sliced i μ)
  have hE := H.rich_meas V
  have hs := H.rich_invariant V hμ
  refine ⟨H.rich V,hE,hs,?_,H.line_rich V hμ,?_,?_⟩
  · intro u
    have he := (hμ u).restrict_preimage hE
    rwa [Measure.restrict_congr_set (hs u)] at he
  · intro u
    have he := (hμ u).restrict_preimage hE.compl
    rw [Set.preimage_compl,Measure.restrict_congr_set (hs u).compl] at he
    exact he
  · intro ν hν hν' hv A hA P hP
    exact H.pure_rate V hμ hg ν hν' hv hP

theorem Splitting.normalized [IsProbabilityMeasure μ] {E : Set X} (h : M.Splitting μ g i E)
    {d : ℝ} (hdpos : 0 < d) (hdm : d = μ.real Eᶜ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ M.Invariant ν ∧
      (∀ {A : Type} [Fintype A] {P : X → A}, Label P → rate ν (M.op g) P = 0) ∧
      ∀ s, MeasurableSet s → d * ν.real s ≤ μ.real s := by
  have hm : μ Eᶜ ≠ 0 := fun he => hdpos.ne' (hdm.trans
    ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr he))
  let ν := (μ Eᶜ)⁻¹ • μ.restrict Eᶜ
  have hprob : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [smul_apply,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm (measure_ne_top μ _)
  have hν : M.Invariant ν := fun u => (h.inv_compl u).smul_measure _
  refine ⟨ν,hprob,hν,h.zero ν Measure.smul_absolutelyContinuous hν,?_⟩
  intro s hs
  have he : ν.real s = d⁻¹ * μ.real (s ∩ Eᶜ) := by
    rw [hdm]
    simp only [ν,Measure.real,smul_apply,smul_eq_mul,Measure.restrict_apply hs,
      ENNReal.toReal_mul,ENNReal.toReal_inv]
  rw [he,← mul_assoc,mul_inv_cancel₀ hdpos.ne',one_mul]
  exact measureReal_mono Set.inter_subset_left

end Model
end Quartic5.Rank

end
end
