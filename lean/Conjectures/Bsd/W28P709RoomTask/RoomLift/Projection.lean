import Conjectures.Bsd.W28P709RoomTask.RoomLift.Phase

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/Three.lean (cells to integrals). -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomMegaC04C06 (SlotTheory)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory)
open Set MeasureTheory Filter Topology

namespace RankLowerIndependentRational.Collision
open SeedC07.PhaseRF

/-- A finitely additive goal on a measurable domain can be proved locally
over a compact range. -/
lemma patch {X : Type*} [MeasurableSpace X] {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y} (hf : Measurable f)
    {K : Set Y} (hK : IsCompact K) (h : s ⊆ f ⁻¹' K)
    {p : Set X → Prop} (emp : p ∅)
    (add : ∀ u v : Set X, MeasurableSet u → MeasurableSet v →
      u ⊆ s → v ⊆ s → Disjoint u v → p u → p v → p (u ∪ v))
    (loc : ∀ y ∈ K, ∃ t ∈ 𝓝 y, ∀ u, MeasurableSet u → u ⊆ s → u ⊆ f ⁻¹' t → p u) :
    p s := by
  have : ∃ o, IsOpen o ∧ K ⊆ o ∧ ∀ u, MeasurableSet u → u ⊆ s → u ⊆ f ⁻¹' o → p u := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl,
        fun _ _ _ h => (subset_empty_iff.mp h).symm ▸ emp⟩
    · rintro _ _ hst ⟨o, ho, hto, h⟩
      exact ⟨o, ho, hst.trans hto, h⟩
    · rintro _ _ ⟨o, ho, hso, h⟩ ⟨o', ho', hto', h'⟩
      refine ⟨o ∪ o', ho.union ho', union_subset_union hso hto', fun u hu hus hf' => ?_⟩
      have m := hu.inter (hf ho.measurableSet)
      have n := hu.diff (hf ho.measurableSet)
      have ms := (inter_subset_left (t := f ⁻¹' o)).trans hus
      have ns := (sdiff_subset (t := f ⁻¹' o)).trans hus
      rw [← inter_union_sdiff u (f ⁻¹' o)]
      exact add _ _ m n ms ns (disjoint_sdiff_right.mono_left inter_subset_right)
        (h _ m ms inter_subset_right)
        (h' _ n ns (fun x hx => (hf' hx.1).resolve_left hx.2))
    · intro y hy
      obtain ⟨t, ht, H⟩ := loc y hy
      obtain ⟨o, hot, ho, hy⟩ := mem_nhds_iff.mp ht
      exact ⟨o, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy), o, ho, Subset.rfl,
        fun u hu hus h => H u hu hus (h.trans (preimage_mono hot))⟩
  obtain ⟨o, _, hKo, H⟩ := this
  exact H s hs Subset.rfl (h.trans (preimage_mono hKo))

lemma corner {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    {y m : ℝ × ℝ × ℝ} (hy : y ∈ Icc 0 m) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Icc 0 m, ∀ᶠ z in 𝓝 y, 0 ≤ z → c ≤ z ∧ g z < g c + ε := by
  let c (t : ℝ) := (0 : ℝ × ℝ × ℝ) ⊔ (y - (t, t, t))
  have hc : Continuous c := by
    change Continuous (fun t => (max 0 (y.1-t), max 0 (y.2.1-t), max 0 (y.2.2-t)))
    fun_prop
  have c0 : c 0 = y := by
    change 0 ⊔ (y - 0) = y
    rw [sub_zero, sup_eq_right.mpr hy.1]
  obtain ⟨t, gt, ht⟩ : ∃ t, g y - ε < g (c t) ∧ 0 < t := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g y - ε < g (c t) :=
      ((hg.comp hc).continuousWithinAt).eventually
        (lt_mem_nhds (by simpa [c0] using sub_lt_self (g y) hε))
    exact (h.and self_mem_nhdsWithin).exists
  refine ⟨c t, ⟨le_sup_left, sup_le (hy.1.trans hy.2)
    (le_trans ⟨sub_le_self _ ht.le, sub_le_self _ ht.le, sub_le_self _ ht.le⟩ hy.2)⟩, ?_⟩
  have near (p : ℝ × ℝ × ℝ → ℝ) (hp : Continuous p) :
      ∀ᶠ z in 𝓝 y, p y - t ≤ p z :=
    (hp.tendsto y).eventually (le_mem_nhds (sub_lt_self _ ht))
  filter_upwards [near _ continuous_fst, near _ continuous_snd.fst, near _ continuous_snd.snd,
    (hg.tendsto y).eventually (gt_mem_nhds (sub_lt_iff_lt_add.mp gt))]
    with z h1 h2 h3 h4 hz
  exact ⟨sup_le hz ⟨h1,h2,h3⟩, h4⟩

/-- Integrate a continuous function of three bounded measurable heights
against a nonnegative weight. If a superadditive functional dominates
every lower-corner rectangle contribution, it dominates the integral. -/
lemma cell_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ × ℝ × ℝ} (hf : Measurable f) {m} (h : ∀ x, f x ∈ Icc 0 m)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hi : IntegrableOn w s μ)
    {v : Set X → ℝ} (emp : 0 ≤ v ∅)
    (add : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
      v s + v t ≤ v (s ∪ t))
    (rect : ∀ u, MeasurableSet u → u ⊆ s → ∀ c ∈ Icc 0 m, (∀ x ∈ u, c ≤ f x) →
      (∫ x in u, w x ∂μ) * g c ≤ v u) :
    ∫ x in s, w x * g (f x) ∂μ ≤ v s := by
  have hk : IsCompact (Icc 0 m) := isCompact_Icc
  have hj : IntegrableOn (fun x => w x * g (f x)) s μ := by
    obtain ⟨_, bd⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
    exact hi.integrable.mul_bdd (hg.measurable.comp hf).aestronglyMeasurable
      (.of_forall fun x => bd _ (h x))
  have bound (ε : ℝ) (hε : 0 < ε) :
      ∫ x in s, w x * g (f x) ∂μ ≤ v s + (∫ x in s, w x ∂μ) * ε := by
    refine patch hs hf hk (fun x _ => h x)
      (p := fun u => ∫ x in u, w x * g (f x) ∂μ ≤ v u + (∫ x in u, w x ∂μ) * ε)
      (by simpa using emp) ?_ ?_
    · intro s t ms mt ss ts d a b
      rw [setIntegral_union d mt (hj.mono_set ss) (hj.mono_set ts),
        setIntegral_union d mt (hi.mono_set ss) (hi.mono_set ts), add_mul]
      linarith only [a, b, add s t ms mt d]
    · intro y hy
      obtain ⟨c,hc,hz⟩ := corner hg hy hε
      refine ⟨_, hz, fun u hu us hs => ?_⟩
      apply le_trans _ (add_le_add (rect u hu us c hc (fun x hx => ((hs hx) (h x).1).1)) le_rfl)
      rw [← mul_add, ← integral_mul_const]
      exact setIntegral_mono_on (hj.mono_set us)
        ((hi.mono_set us).integrable.mul_const _) hu (fun x hx =>
          mul_le_mul_of_nonneg_left ((hs hx) (h x).1).2.le (hw x))
  have := ge_of_tendsto
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)))
    ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).mono bound)
  simpa using this

variable {G : QGroup}

lemma union_piece (P : Profile G) {s t : Set (Z G)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.piece s ⊔ P.piece t = P.piece (s ∪ t) := by
  refine Profile.ext fun z => ?_
  rw [Profile.sup_apply, Profile.piece_apply _ hs, Profile.piece_apply _ ht,
    Profile.piece_apply _ (hs.union ht)]
  by_cases a : z ∈ s <;> by_cases b : z ∈ t <;> simp [a, b, P.nonneg]

lemma inf_piece (P : Profile G) {s t : Set (Z G)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (d : Disjoint s t) :
    P.piece s ⊓ P.piece t = 0 := by
  refine Profile.ext fun z => ?_
  rw [Profile.inf_apply, Profile.piece_apply _ hs, Profile.piece_apply _ ht]
  by_cases a : z ∈ s <;> by_cases b : z ∈ t
  · exact (disjoint_left.mp d a b).elim
  all_goals simp [a, b, P.nonneg]

section Integral

variable [EvalTheory] [KernelTheory] [LocalTheory] [SlotTheory]
variable {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {p : S} (ω : (W.place p.val).Ev) (w : ℝ)

include h

/-- Local collision bound in low coordinates. -/
theorem integral_le_stain (I : Band) {A : Box}
    (high : A.band = I.translate (2 * logPrime p.val)) (P : Profile G)
    {Q : Profile G} (hq : Q ≤ A.profile)
    {D} (hD : 0 ≤ D)
    (dur : (P.height + P.height + A.h) *
      (logPrime p.val * (I.translate (logPrime p.val)).nuHi) ≤ D) :
    (∫ z in I.strip, z.R *
        (logPrime p.val * F.fam.ρ * (P z + p.val.val * P (z * R.α (Sigma.mk p ω))) *
          Q (z * R.α (Sigma.mk p ω) ^ 2)) ∂kappa G) ≤
      stain F p ω w D (F.specKer p w D P) A Q := by
  let f (z : Z G) : ℝ × ℝ × ℝ :=
    (P z, P (z * R.α (Sigma.mk p ω)), Q (z * R.α (Sigma.mk p ω) ^ 2))
  let g (t : ℝ × ℝ × ℝ) := logPrime p.val * F.fam.ρ * (t.1 + p.val.val * t.2.1) * t.2.2
  let v (u : Set (Z G)) :=
    stain F p ω w D (F.specKer p w D P) A (Q.piece (back (R.α (Sigma.mk p ω)) (-2) u))
  let m : ℝ × ℝ × ℝ := (P.height, P.height, A.h)
  apply le_trans (b := v I.strip) _ (stain_mono ω w h hD _ _ Q.piece_le)
  have hf (z) : f z ∈ Icc 0 m :=
    ⟨⟨P.nonneg _, P.nonneg _, Q.nonneg _⟩,
      P.le_height _, P.le_height _, (hq _).trans (A.profile_le _)⟩
  have emp : 0 ≤ v ∅ :=
    ω.len.gap_nonneg (F.localLS w ω hD A) _
  have hmul : Measurable (fun z : Z G => z * R.α (Sigma.mk p ω)) := by fun_prop
  have hmul2 : Measurable (fun z : Z G => z * R.α (Sigma.mk p ω) ^ 2) := by fun_prop
  refine cell_integral_le I.measurableSet_strip
    (w := Z.R) (f := f) (g := g) (v := v)
    ?_ hf (by unfold g; fun_prop)
    (fun z => (Real.exp_pos _).le) (on_strip I Z.continuous_R) emp ?_ ?_
  · exact P.measurable.prodMk ((P.measurable.comp hmul).prodMk (Q.measurable.comp hmul2))
  · intro s t hs ht dst
    apply (stain_supermod ω w h hD _ _ _ _).trans
    have ms := measurableSet_back (R.α (Sigma.mk p ω)) (-2) hs
    have mt := measurableSet_back (R.α (Sigma.mk p ω)) (-2) ht
    rw [union_piece _ ms mt, inf_piece _ ms mt (dst.preimage _),
      stain_zero ω w h hD, add_zero]
    rfl
  · rintro u hu us ⟨a,b,c⟩ ⟨⟨ha,hb,hc⟩,a',b',c'⟩ hu'
    apply le_trans _ (three h ω w hD I dur hu high ha hb hc c'
      ((add_le_add (add_le_add a' b') c'))
      (fun z hz => (hu' z hz).1)
      (fun z hz => (hu' z hz).2.1)
      (fun z hz => (hu' z hz).2.2))
    rw [inter_eq_left.mpr us]
    dsimp [g]
    exact le_of_eq (by ring)

end Integral

end RankLowerIndependentRational.Collision
end Conjectures.Bsd
end

/- SPDX-License-Identifier: Apache-2.0
   Port of openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C07/E/CollisionLoss.lean, closing the
   C07/E/Collision class consumed by S3_46_C09SpineEnergy. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomMegaC04C06 (SlotTheory)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomProviders2.PhaseRF (KernelTheory PrSlotTheory locSlotKer)
open LowerWaveFV1 (overlap savings CollisionLaw)
open Set MeasureTheory Filter Topology

namespace RankLowerIndependentRational.Collision
open SeedC07.PhaseRF

variable {G : QGroup}

lemma overlap_pair (I : Band) (x : Z G) {A : Box}
    (high : A.band = I.translate (2 * x.t))
    (P : Profile G) {Q : Profile G} (hq : Q ≤ A.profile) (c : ℝ) :
    c * (overlap P Q x + overlap P Q (x^2)) =
      ∫ z in I.strip, z.R * (c * (P z + x.R * P (z*x)) * Q (z*x^2)) ∂kappa G := by
  let f z := Z.R z * P z * Q (z*x)
  have e : overlap P Q x = ∫ z, f (z*x) ∂kappa G :=
    (integral_mul_right_eq_self f x).symm
  have hf : Integrable (fun z => f (z*x)) (kappa G) :=
    (measurePreserving_mul_right _ x).integrable_comp_of_integrable
      (Energy.overlap_integrable P Q x)
  rw [e, overlap, ← integral_add hf (Energy.overlap_integrable ..), ← integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with z
    dsimp [f]
    rw [Z.R_mul, sq, mul_assoc z]
    ring
  · intro z hz
    have hz' : z * x^2 ∉ A.strip := by
      rw [high, show 2 * x.t = (x^2).t by simp [sq, two_mul],
        Band.mem_strip_translate, mul_inv_cancel_right]
      exact hz
    rw [show Q (z * x^2) = 0 from le_antisymm
        ((hq _).trans (A.profile_of_notMem hz').le) (Q.nonneg _),
      mul_zero, mul_zero]

section Loss

variable [EvalTheory] [KernelTheory]
variable {W : Coh} [W.Here] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)
  {P Q : Profile G} {A : Box} {w : ℝ}

include h

lemma ker_of_le_box (hb : Q ≤ A.profile) (w : ℝ) :
    F.ker w Q = (W.η.arr (F.fam.eval A w)).comap (F.slotKer A w Q) := by
  rw [← (KernelTheory.law h.toValid).ker_clip, inf_eq_left.mpr hb]

lemma gap_eval_map (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w) :
    gap ((W.η.arr (F.fam.eval A w)).map (F.ker w P)) (F.slotKer A w Q) =
      F.fam.ρ * Q.mass := by
  have k := KernelTheory.law h.toValid
  have m := ClosureStCosetService.KernelBase.profile_mass_sup_add_mass_inf P Q
  rw [hd, Profile.mass_zero, add_zero] at m
  rw [Arr.gap_map, ← ker_of_le_box h hq, gap, ← k.ker_sup,
    h.interpolates, h.interpolates, m, max_eq_left (sub_nonneg.mpr hw),
    max_eq_left (sub_nonneg.mpr ((le_add_of_nonneg_right Q.mass_nonneg).trans hw))]
  · ring
  · rw [W.η.src_arr, (h.rf.valid.eval ..).1]
    exact (k.host_ker ..).le

lemma span (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w) :
    (W.η.arr (F.fam.eval A w)).map (F.ker w P) ⊔ F.slotKer A w Q =
      (W.η.ob (F.fam.S A w)).full := by
  have k := KernelTheory.law h.toValid
  apply eq_of_len_eq
  · refine sup_le ((Arr.map_le_full _ _).trans ?_) (k.host_slotKer ..).le
    rw [W.η.tgt_arr, (h.rf.valid.eval ..).2]
  · have g := gap_eval_map h hq hd hw
    rw [gap_eq_sup, k.len_slotKer, inf_eq_left.mpr hq,
      show F.intensity = _ from h.haar, Intensity.m_haar] at g
    change _ = W.r _
    rw [h.rf.rank_S]
    linear_combination g

lemma integral_stain (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (p : S) {D} (hD : 0 ≤ D) :
    let f ω := stain F p ω w D (F.specKer p w D P) A Q
    Integrable f ((W.evalBase S).μ p) ∧
    ∫ ω, f ω ∂(W.evalBase S).μ p =
      ClosureC07PrslotTheoryAux.placeCutDefect (W.place (some p.val)) D (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
  let v := W.place (some p.val)
  have weight : v.weight = 1 := W.place_weight _
  let C := (F.eva p w D A).map (F.specKer p w D P)
  let S' := locSlotKer F p.val D A w Q
  rw [ClosureC07PrslotTheoryAux.cutDefect_eq v D (h.rf.valid.eval ..), weight, one_mul, gap_eval_map h hq hd hw]
  simp only [stain_eq _ w h hD _ hq, LocLen.gap]
  have i (X) : Integrable (fun ω : v.Ev => ω.len X) v.law :=
    (v.continuous_len X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(integrable_const _).sub ((i C).sub (i (C ⊓ S'))), ?_⟩
  have hx := v.local_red hD (F.fam.S A w)
  have hc : C ≤ _ := h.toValid.eva_le w D A _
  change ∫ ω, D * (F.fam.ρ * Q.mass) - (ω.len C - ω.len (C ⊓ S')) ∂v.law =
    _ - W.charge.gap C S'
  rw [integral_sub (integrable_const _) ((i C).sub' (i (C ⊓ S'))),
    integral_const, probReal_univ, one_smul, integral_sub (i C) (i (C ⊓ S')),
    v.integral_len hx hc, v.integral_len hx (inf_le_left.trans hc),
    weight, div_one, div_one]
  rfl

variable [LocalTheory] [SlotTheory] [W.TorComplete]

lemma exists_savings_le (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (p : S) :
    ∃ D, 0 ≤ D ∧ F.fam.ρ * savings R P Q p ≤
      ClosureC07PrslotTheoryAux.placeCutDefect (W.place (some p.val)) D (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
  let I := A.band.translate (-(2 * logPrime p.val))
  have high : A.band = I.translate (2 * logPrime p.val) :=
    by simp [I, Band.translate_translate]
  let D := max 0 ((P.height + P.height + A.h) *
    (logPrime p.val * (I.translate (logPrime p.val)).nuHi))
  have hD : 0 ≤ D := le_max_left ..
  refine ⟨D, hD, ?_⟩
  obtain ⟨hi,e⟩ := integral_stain h hq hd hw p hD
  have i1 := Energy.integrable_overlap R P Q p 1
  have i2 := Energy.integrable_overlap R P Q p 2
  rw [← e, savings, show Finset.Icc 1 (2 : ℕ) = {1,2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, ← integral_add i1 i2,
    ← mul_assoc, mul_comm F.fam.ρ, ← integral_const_mul]
  apply integral_mono ((i1.add i2).const_mul _) hi
  intro ω
  let x := R.α ⟨p,ω⟩
  change logPrime p.val * F.fam.ρ * (overlap P Q (x^1) + overlap P Q (x^2)) ≤ _
  rw [pow_one, overlap_pair I x high P hq, show x.R = _ from exp_logPrime p.val]
  exact integral_le_stain h ω w I high P hq hD (le_max_right ..)

/-- Collision bound. No fullness or lsc needed. -/
theorem collision_le (hq : Q ≤ A.profile) (hd : P ⊓ Q = 0)
    (hw : P.mass + Q.mass ≤ w)
    (s : Finset S) :
    F.h w (P ⊔ Q) ≤
      F.h w P + F.charge A w Q - ↑(∑ p ∈ s, savings R P Q p) := by
  by_cases t : F.h w P = ⊤
  · rw [t, EReal.top_add_of_ne_bot (F.charge_ne_bot _ _ _), EReal.top_sub_coe]
    exact le_top
  by_cases t' : F.charge A w Q = ⊤
  · rw [t', EReal.add_top_of_ne_bot (F.h_ne_bot _ _), EReal.top_sub_coe]
    exact le_top
  have hp := F.h_ne_top.mp t
  have hq' := F.charge_ne_top.mp t'
  have k := KernelTheory.law h.toValid
  have hf := h.rf.valid.eval A w
  have hr : W.Reg (F.fam.T w) (F.ker w (P ⊔ Q)) := by
    rw [k.ker_sup, ker_of_le_box h hq]
    exact ClosureC07PrslotTheoryAux.reg_inf hp (ClosureC07PrslotTheoryAux.reg_comap hq' hp.bundle hf)
  choose D hD le using exists_savings_le h hq hd hw
  have loss : F.fam.ρ * ∑ p ∈ s, savings R P Q p ≤
      ClosureC07PrslotTheoryAux.cohCutLoss W (F.fam.eval A w) (F.ker w P) (F.slotKer A w Q) := by
    rw [Finset.mul_sum]
    apply le_trans _ (ClosureC07PrslotTheoryAux.sum_cutDefect_le s (fun p => W.place (some p.val)) D
      (fun _ _ _ _ hn => W.coprime (fun e => hn (Subtype.ext (Option.some.inj e))))
      (fun p _ => hD p) hf hp hq')
    exact Finset.sum_le_sum fun p _ => le p
  rw [ClosureC07PrslotTheoryAux.cutLoss_eq hf, span h hq hd hw, ClosureStCosetService.LocalAux.deg_full W, ← ker_of_le_box h hq, ← k.ker_sup] at loss
  rw [k.h_eq hr, k.h_eq hp, F.charge_of_reg hq', ← EReal.coe_add,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, ← add_div, le_sub_comm, ← sub_div,
    le_div_iff₀' h.ρ_pos]
  linear_combination loss

end Loss

section Law

variable [EvalTheory] {W : Coh} [W.Here] {S : GoodSet}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}

lemma seeded_bump (h : F.Seeded R) {U : Set (Z G)} (hU : U ∈ 𝓝 (1 : Z G)) :
    ∃ P : Profile G, P.Lsc ∧ P.support ⊆ U ∧ 0 < P 1 ∧
      ∃ A : Box, P ≤ A.profile ∧ F.charge A 0 P ≠ ⊤ := by
  obtain ⟨p, hp, ha, _, C, _, hc⟩ :=
    UpgradeApprox.small_patch h.separates hU (ok := fun _ => True) (by simp)
  let A : Box := ⟨p.I, 1, zero_le_one⟩
  obtain ⟨P, L, l, u, le⟩ := hc A rfl
  refine ⟨P, L, ?_, ?_, A, u.trans (A.sector_le_profile _),
    (le.trans_lt (EReal.coe_lt_top _)).ne⟩
  · intro z hz
    apply ha
    by_contra hn
    have pos := (P.mem_support.mp hz).trans_le (u z)
    change z ∉ A.strip ∩ Z.g ⁻¹' p.U at hn
    rw [A.sector_apply p.isOpen.measurableSet, Set.indicator_of_notMem hn] at pos
    exact lt_irrefl _ pos
  · apply lt_of_lt_of_le _ (l 1)
    have hn : 1 ∈ A.strip ∩ Z.g ⁻¹' p.F := ⟨hp.1, show Z.g 1 ∈ p.F from interior_subset hp.2⟩
    rw [A.sector_apply p.compact.measurableSet, Set.indicator_of_mem hn]
    exact zero_lt_one

theorem collision_aux [W.TorComplete]
    [KernelTheory] [PrSlotTheory] [LocalTheory] [SlotTheory] (h : F.Ready R) :
    CollisionLaw R F.h (fun B => F.charge B 0) where
  ae {P Q} heq {w} _ := by
    have e : F.intensity.δ P Q = 0 := by
      rw [show F.intensity = _ from h.haar, Intensity.δ_haar, Profile.dist_eq_zero_iff]
      exact heq
    rw [PhaseRF.h, PhaseRF.h, (KernelTheory.law h.toValid).ker_congr w e]
  zero _ := (KernelTheory.law h.toValid).h_zero _
  limit _ _ ha := by
    simpa only [sub_zero, show F.intensity = _ from h.haar, Intensity.M_haar] using
      (PrSlotTheory.law h.toValid).recover h.isRF ha 0
  lsc A := by
    have lip : LipschitzWith ⟨F.fam.ρ, h.ρ_pos.le⟩ (F.slotKer A 0) := by
      refine LipschitzWith.of_dist_le_mul fun P Q => ?_
      rw [(KernelTheory.law h.toValid).dist_slotKer, show F.intensity = _ from h.haar,
        Intensity.δ_haar]
      exact mul_le_mul_of_nonneg_left (P.dist_inf_right_le ..) h.ρ_pos.le
    exact ((KernelTheory.law h.toValid).cutCost_lsc (h.rf.bundle_S A 0)).comp lip.continuous
  lattice A := (KernelTheory.law h.toValid).charge_submod A 0
  box A := by
    rw [(KernelTheory.law h.toValid).charge_box]
    exact EReal.coe_ne_top _
  bump := seeded_bump h.toSeeded
  collision {P Q} _ _ hd {A} ha _ {w} hw _ s := by
    have c := (PrSlotTheory.law h.toValid).charge_add A Q 0 w
    rw [zero_add, inf_eq_left.mpr ha, show F.intensity = _ from h.haar,
      Intensity.M_haar] at c
    have pq : P + Q = P ⊔ Q := by
      refine Profile.ext fun z => ?_
      rw [Profile.add_apply, Profile.sup_apply, ← min_add_max, ← Profile.inf_apply, hd]
      exact zero_add _
    rw [Profile.mass_add] at hw
    rw [pq, add_assoc, add_comm _ (F.charge A 0 Q), ← c]
    exact collision_le h.toPrefull ha hd hw.le s

end Law

end RankLowerIndependentRational.Collision

end Conjectures.Bsd
end

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

open SeedC04 (EvalTheory)
open RadcomProviders2.PhaseRF (KernelTheory PrSlotTheory)
open RadcomProviders1.PhaseRF (LocalTheory)
open RadcomMegaC04C06 (SlotTheory)

theorem collision [EvalTheory] : SpineP677.Phase.CollisionThm := by
  have : KernelTheory := ClosureC07KernelTheory
  have : PrSlotTheory := ClosureC07PrslotTheory
  have : LocalTheory := ClosureC07LocalTheory
  have : SlotTheory := ClosureC04SlotTheory
  exact ⟨fun ready => Collision.collision_aux ready⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

/- A regression test for the legacy projection law on unoriented profiles.
   The projection at a single vertex determines a lower bound for the first
   moment of the layer. The return edge of the augmented profile accounts
   for the coefficient of the newly added width in this bound. -/

noncomputable section

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

open Filter MeasureTheory Topology Set
open SeedC07 (QGroup)
open SeedC08 (Profile)
open LowerWaveFV1

/-- Removing a large positive translation after truncation at zero
recovers the first moment. There is no sign hypothesis on the layer. -/
theorem translatedMoment (μ : Measure ℝ) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Tendsto (fun n : ℕ => (∫ x : ℝ, max ((n : ℝ) + x) 0 ∂μ) - μ.real univ * n)
      atTop (𝓝 (∫ x : ℝ, x ∂μ)) := by
  let f : ℕ → ℝ → ℝ := fun n x => max ((n : ℝ) + x) 0 - n
  have hpos (n : ℕ) : Integrable (fun x : ℝ => max ((n : ℝ) + x) 0) μ :=
    ((integrable_const (n : ℝ)).add hi).pos_part
  have hlim : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => ‖x‖)
      (fun n => ((hpos n).sub (integrable_const _)).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with x
      simp only [f, Real.norm_eq_abs]
      rcases le_total 0 ((n : ℝ) + x) with h|h
      · rw [max_eq_left h, add_sub_cancel_left]
      · rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
        linarith [neg_le_abs x]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (-x))] with n hn
      dsimp [f]
      rw [max_eq_left (by linarith : 0 ≤ (n : ℝ) + x), add_sub_cancel_left]
  apply hlim.congr'
  filter_upwards with n
  dsimp only [f]
  rw [integral_sub (hpos n) (integrable_const _), integral_const, smul_eq_mul]

variable {G : QGroup} {a : ℕ}

private theorem profileEdgesExt {ι : Type} {A B : ProfileEdges ι G}
    (h : ∀ i j, A i j = B i j) : A = B := by
  cases A
  cases B
  exact ProfileEdges.mk.injEq _ _ _ _ |>.mpr (funext fun i => funext (h i))

private theorem zeroCost {ι : Type} (i : ι) :
    (ProfileEdges.zeroEdge : ProfileEdges ι G).cost i = 0 := by
  simp [ProfileEdges.cost, ProfileEdges.zeroEdge, Profile.mass_zero]

private theorem zeroPlusZero :
    (ProfileEdges.zeroEdge : ProfileEdges Unit G).addEdge ProfileEdges.zeroEdge =
      ProfileEdges.zeroEdge := by
  apply profileEdgesExt
  intro i j
  exact zero_add (0 : Profile G)

private theorem zeroAugZero :
    (ProfileEdges.zeroEdge : ProfileEdges Unit G).aug (fun _ => 0) =
      ProfileEdges.zeroEdge := by
  apply profileEdgesExt
  rintro (i|i) (j|j) <;> rfl

/-- The stored profile augmentation copies the profile in both directions. -/
theorem returnCost (P : Profile G) :
    ((ProfileEdges.zeroEdge : ProfileEdges Unit G).aug (fun _ => P)).cost
      (.inl ()) = P.mass := by
  simp [ProfileEdges.cost, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    ProfileEdges.aug, ProfileEdges.zeroEdge, Profile.mass_zero]

theorem forwardCost (P : Profile G) :
    ((ProfileEdges.zeroEdge : ProfileEdges Unit G).aug (fun _ => P)).cost
      (.inr ()) = P.mass := by
  simp [ProfileEdges.cost, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    ProfileEdges.aug, ProfileEdges.zeroEdge, Profile.mass_zero]

variable (S : Sky G a) [S.Basic]

private theorem rawZero {ι : Type} [Fintype ι] (w : ι → ℝ) :
    S.raw ProfileEdges.zeroEdge w = ∏ i, max (w i) 0 := by
  rw [Sky.raw, Sky.Basic.zero]
  simp only [Pi.sub_apply, zeroCost, sub_zero]

private theorem rawPair (P : Profile G) (hp : P.Lsc) (u W : ℝ) :
    S.raw ((ProfileEdges.zeroEdge : ProfileEdges Unit G).aug (fun _ => P))
      (vaug (fun _ => u) W) ≤ max (u - P.mass) 0 * max (W - P.mass) 0 := by
  have hz : (0 : Profile G).Lsc := by
    change LowerSemicontinuous (fun _ : SeedC07.Z G => (0 : ℝ))
    exact lowerSemicontinuous_const
  have h : ((ProfileEdges.zeroEdge : ProfileEdges Unit G).aug (fun _ => P)).Lsc := by
    rintro (i|i) (j|j)
    · exact hz
    · exact hp
    · exact hp
    · exact hz
  refine (Sky.Basic.bound (S := S) h _).trans_eq ?_
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique, Pi.sub_apply, show (default : Unit) = () from rfl, returnCost, forwardCost]
  rfl

private theorem regularZero : S.regular 0 := by
  simpa only [Packet.profile_zero] using Sky.Basic.regular_profile (S := S) 0

/-- Projection with a single old vertex and no background edges. -/
theorem projectedPair [S.Layered] {P : Profile G} (hp : S.regular P)
    {u W : ℝ} (hu : P.mass ≤ u) (hW : P.mass < W) :
    u * W - (u - P.mass) * (W - P.mass) ≤
      ∫ x : ℝ, max (u + x) 0 ∂S.layer W 0 P := by
  have hz := regularZero S
  have hz' := Sky.Basic.regular_lsc (S := S) hz
  have hp' := Sky.Basic.regular_lsc (S := S) hp
  have h := Sky.Layered.project (S := S) ()
    (ProfileEdges.zeroEdge : ProfileEdges Unit G) ProfileEdges.zeroEdge
    (fun _ _ => hz) (fun _ _ => hz') (by rw [zeroPlusZero]; exact fun _ _ => hz)
    rfl (fun _ => 0) (fun _ => P) (fun _ => hz) hp
    (fun j h => (h (Subsingleton.elim _ _)).elim) (fun z => P.nonneg z)
    (fun j h => (h (Subsingleton.elim _ _)).elim) (fun _ => u) hW
  have pu := P.mass_nonneg.trans hu
  have pw := P.mass_nonneg.trans hW.le
  rw [zeroPlusZero, zeroAugZero, rawZero, Fintype.prod_sum_type] at h
  have eq (x : ℝ) :
      S.raw ProfileEdges.zeroEdge ((fun _ : Unit => u) + atOne () x) = max (u+x) 0 := by
    rw [rawZero, Fintype.prod_unique]
    simp [atOne]
  simp only [Fintype.prod_unique, vaug, Sum.elim_inl, Sum.elim_inr,
    max_eq_left pu, max_eq_left pw, eq] at h
  have bound := rawPair S P hp' u W
  rw [max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hW.le)] at bound
  exact (sub_le_sub_left bound _).trans h

/-- The coefficient of the new width is forced by the stored return cost.
The layer can put mass on the negative half-line, so the limiting argument
is needed even when the old width is arbitrarily large. -/
theorem projectionPrice [S.Layered] {P : Profile G} (hp : S.regular P)
    {W : ℝ} (hW : P.mass < W) :
    P.mass * (W - P.mass) ≤ S.price W P - S.price W 0 := by
  obtain ⟨hfin, hm, hi, hmoment⟩ := Sky.Basic.layer_law (S := S) (regularZero S) hp
    (show (0 : Profile G) ≤ P from fun z => P.nonneg z) hW
  rw [Profile.mass_zero, sub_zero] at hm
  rw [← hmoment]
  apply ge_of_tendsto (translatedMoment _ hi)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop P.mass)] with n hn
  rw [hm]
  have h := projectedPair S hp hn hW
  linarith only [h]

theorem priceZero {W : ℝ} (hw : 0 < W) : S.price W 0 = 0 := by
  have h := Sky.Basic.energy_est (S := S) (0 : Packet) hw
  simp only [Sky.energy, Packet.mass_zero, Packet.comass_zero, Packet.profile_zero,
    Packet.δ_zero, Packet.q_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, add_zero] at h
  exact le_antisymm h.2 h.1

/-- A single directed packet therefore forces mass at most comass.
The error in the energy estimate is independent of the added width. -/
theorem mass_le_comass [S.Layered] (p : Packet) : p.mass ≤ p.comass := by
  have bound (t : ℝ) (ht : 0 < t) :
      t * (p.mass - p.comass) ≤ S.C * p.δ ^ 2 + a * ‖p.q‖ ^ 2 := by
    have hm := p.mass_profile (Sky.Basic.full' (S := S))
    have hw : (p.profile G).mass < t + p.mass := by rw [hm]; linarith
    have h := projectionPrice S (Sky.Basic.regular_profile p) hw
    rw [hm, priceZero S (add_pos_of_pos_of_nonneg ht p.mass_nonneg)] at h
    have u := (Sky.Basic.energy_est (S := S) p ht).2
    unfold Sky.energy at u
    linarith only [h, u]
  by_contra! h
  let C := S.C * p.δ ^ 2 + a * ‖p.q‖ ^ 2
  have hd := sub_pos.mpr h
  let t := max 0 (C / (p.mass - p.comass)) + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos (le_max_left ..) zero_lt_one
  have lt : C / (p.mass - p.comass) < t :=
    lt_add_of_le_of_pos (le_max_right ..) zero_lt_one
  exact (not_lt_of_ge (bound t ht)) ((div_lt_iff₀ hd).mp lt)

/-- A concrete legal open wave supported at negative times. -/
def negativeWave : Wave where
  q := 0
  b := 1
  left := -2
  right := 0
  amp := by norm_num
  len := by norm_num

theorem negativeWave_asymmetric :
    negativeWave.packet.comass < negativeWave.packet.mass := by
  rw [Packet.comass_packet, Packet.mass_packet, Wave.comass_eq, Wave.mass]
  norm_num [negativeWave, Wave.L]
  have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  linarith [Real.exp_pos (-1)]

/-- This contradiction concerns the two raw fields alone, independently
of centering, expansion, or the positive definite determinant. -/
theorem noLayeredOfBasic : ¬ S.Layered := by
  intro h
  exact negativeWave_asymmetric.not_ge (mass_le_comass S negativeWave.packet)

theorem noSkyLaws (T : Sky G a) : ¬ T.Laws := by
  intro h
  exact @noLayeredOfBasic G a T h.toBasic h.toLayered

open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory)
open RadcomC06Faithful (Monster)
open RadcomC08Spine (Rotor HasTapes price)

/-- Characterize the failure of commutation between the two existing
augmentation operations. All three other blocks agree entry by entry. -/
theorem profile_aug_iff {ι : Type} (B : Edges ι Packet) (p : ι → Packet) :
    ProfileEdges.ofPackets (B.aug p) G =
        (ProfileEdges.ofPackets B G).aug (fun i => (p i).profile G) ↔
      ∀ i, ((p i).profile G).rev = (p i).profile G := by
  constructor
  · intro h i
    have e := congrArg (fun F : ProfileEdges (ι ⊕ Unit) G => F (.inr ()) (.inl i)) h
    change (star (p i)).profile G = (p i).profile G at e
    rwa [Packet.profile_star] at e
  · intro h
    apply profileEdgesExt
    rintro (i|⟨⟩) (j|⟨⟩)
    · rfl
    · rfl
    · exact (Packet.profile_star G (p j)).trans (h j)
    · exact Packet.profile_zero G

/-- On the packet route, the returning edge contributes comass. -/
theorem directedReturnCost (full : G.Full) (p : Packet) :
    (ProfileEdges.ofPackets ((Edges.zeroEdge : Edges Unit Packet).aug (fun _ => p)) G).cost
      (.inl ()) = p.comass := by
  simp only [ProfileEdges.cost, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    Fintype.sum_unique, show (default : Unit) = () from rfl]
  change ((0 : Packet).profile G).mass + ((star p).profile G).mass = _
  rw [Packet.profile_zero, Profile.mass_zero, zero_add, Packet.mass_profile _ full,
    Packet.mass_star]

/-- One vertex distinguishes the two operations even before a sky is chosen. -/
theorem incompatibleAugmentations (full : G.Full) :
    ProfileEdges.ofPackets ((Edges.zeroEdge : Edges Unit Packet).aug
      (fun _ => negativeWave.packet)) G ≠
      (ProfileEdges.zeroEdge : ProfileEdges Unit G).aug
        (fun _ => negativeWave.packet.profile G) := by
  intro h
  have eq := congrArg (fun F : ProfileEdges (Unit ⊕ Unit) G => F.cost (.inl ())) h
  rw [directedReturnCost full, returnCost, Packet.mass_profile _ full] at eq
  exact negativeWave_asymmetric.ne eq

/-- With the reverse cost supplied by the packet, the scalar inequality
obtained by bounding the two-vertex volume already follows from Basic.
This checks the sign, the coefficient, and the width normalization.
It makes no assertion about the full projection law for a different sky. -/
theorem directedScalarBound (T : Sky G a) [T.Basic] (p : Packet) (u : ℝ)
    {W : ℝ} (hw : p.mass < W) :
    u * W - (u - p.comass) * (W - p.mass) ≤
      ∫ x : ℝ, max (u + x) 0 ∂T.layer W 0 (p.profile G) := by
  have hm := p.mass_profile (Sky.Basic.full' (S := T))
  have hw' : (p.profile G).mass < W := hm.trans_lt hw
  obtain ⟨hfin, hmass, hi, hprice⟩ := Sky.Basic.layer_law (S := T)
    (regularZero T) (Sky.Basic.regular_profile p)
    (show (0 : Profile G) ≤ p.profile G from fun z => (p.profile G).nonneg z) hw'
  rw [Profile.mass_zero, sub_zero, hm] at hmass
  rw [priceZero T (p.mass_nonneg.trans_lt hw)] at hprice
  have he := (Sky.Basic.energy_est (S := T) p (sub_pos.mpr hw)).1
  rw [Sky.energy, sub_add_cancel] at he
  have hn : 0 ≤ (a : ℝ) * ‖p.q‖ ^ 2 := by positivity
  have hu : Integrable (fun x : ℝ => u + x) (T.layer W 0 (p.profile G)) :=
    (integrable_const u).add hi
  refine le_trans ?_ (integral_mono hu hu.pos_part (fun x => le_max_left _ _))
  have hi' : Integrable (fun x : ℝ => x) (T.layer W 0 (p.profile G)) := hi
  rw [integral_add (integrable_const u) hi', integral_const, smul_eq_mul, hmass, hprice]
  linarith only [he, hn]

/-- The first two components are independent of the actual-room provider.
The same two instance binders are kept on both sides. -/
theorem roomTask_iff_lift :
    SpineP677.RoomTask ↔ ∀ [EvalTheory] [UPTheory], SpineP677.RoomLift := by
  constructor
  · intro task ev up
    exact (@task ev up).2.2
  · intro lift ev up
    exact ⟨collision, energy, @lift ev up⟩

open SeedC04 (GoodSet)
open SeedC07 (Rotation PhaseRF)
open RadcomC08Spine (rotor PhasePriceTheory)
open RadcomMegaC07C08 (PriceTheory KernelPriceBasic curveTr)

/-- The price transfer in the upstream caller can be performed without
assuming the room task. It uses the actual ramp and the ready rotation. -/
theorem packetOfReady [EvalTheory] [PhasePriceTheory] [PriceTheory]
    {t : Nat.Primes → ℤ} (ramp : SpineP677.RampLaw t a)
    {W : Coh} [W.Here] [W.Scaled] [W.TorComplete] {P : GoodSet}
    (full : G.Full) {R : Rotation (W.evalBase P) G} (trace : R.Trace t)
    {F : PhaseRF W P G} (ready : F.Ready R) :
    HasTapes (rotor R) ∧ PacketBound a (price (rotor R)).cost := by
  obtain ⟨tapes, eq, _⟩ := PhasePriceTheory.bridge ready.toPrefull
  have : (rotor R).Law := ClosureC08PersistenceAux.rotor_law ready.rotation_haar
  have : KernelPriceBasic (price (rotor R)) := (PriceTheory.spec (rotor R)).basic
  have : SpineP677.Phase.CollisionThm := collision
  exact ⟨tapes, SpineP677.Phase.transfer (price (rotor R)) eq
    (energy ramp full trace (SpineP677.Phase.CollisionThm.collision ready))⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
end

noncomputable section
namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

open SeedC07 (QGroup)
open SeedC08 (Profile)
open LowerWaveFV1 (Packet)
open SpineP677.C09.Raw (Edges Sky vaug)

variable {G : QGroup} {a : ℕ}

/-- On the repaired graph, converting to profiles and adding a vertex commute. -/
theorem directedProfileAug {ι : Type} (B : Edges ι Packet) (p : ι → Packet) :
    (B.aug p).profile G = (B.profile G).aug (fun i => (p i).profile G) := by
  apply Edges.ext
  rintro (i|⟨⟩) (j|⟨⟩)
  · rfl
  · rfl
  · exact Packet.profile_star G (p j)
  · exact Packet.profile_zero G

/-- The new incoming edge at the old vertex has precisely the packet comass. -/
theorem repairedReturnCost (full : G.Full) (p : Packet) :
    ((0 : Edges Unit (Profile G)).aug (fun _ => p.profile G)).cost (.inl ()) =
      p.comass := by
  rw [Edges.cost, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique]
  change (0 : Profile G).mass + (p.profile G).rev.mass = _
  rw [Profile.mass_zero, zero_add, Profile.mass_rev, Packet.comass_profile _ full]

/-- With one old vertex the effective widths subtract different orientations. -/
theorem repairedRawPair (S : Sky G a) (full : G.Full) (p : Packet) (u W : ℝ) :
    S.raw ((0 : Edges Unit (Profile G)).aug (fun _ => p.profile G))
        (vaug (fun _ => u) W) =
      S.vol ((0 : Edges Unit (Profile G)).aug (fun _ => p.profile G))
        (vaug (fun _ => u - p.comass) (W - p.mass)) := by
  unfold Sky.raw
  congr 1
  funext i
  cases i with
  | inl j =>
    cases j
    rw [Pi.sub_apply, repairedReturnCost full]
    rfl
  | inr j =>
    rw [Pi.sub_apply, Edges.cost, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_unique]
    change W - ((p.profile G).mass + (0 : Profile G).mass) = _
    rw [Profile.mass_zero, add_zero, Packet.mass_profile _ full]
    rfl

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
end
