import Conjectures.Bsd.PortNeutralUnitary.A10

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Pressure.Optimizer.lean
section
section
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology DistRank
variable {L ι : Type*} [Fintype ι] {D : Deg L ℝ}
section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma Weak.sortable (h : D.Weak) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Weak.relativeLaw (h : D.Weak) : D.RelativeLaw :=
  ⟨h.sortable, h.usc⟩
end
variable [ValLat L] {p : Pens ι L} {x y : L} {s t : ℝ}

@[simp] lemma PHi_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PHi .empty t = D.hi (-t) := by simp [PHi]

@[simp] lemma PLo_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PLo .empty t = D.lo (-t) := by simp [PLo]

@[simp] lemma POpt_empty (D : Deg L ℝ) (t : ℝ) :
    D.POpt .empty t = D.Opt (-t) := by ext; simp [popt_iff_opt]

lemma POpt.toOpt (hx : D.POpt p t x) : (D.penalize p).Opt (-t) x :=
  (popt_iff_opt ..).mp hx

lemma POpt.reg (hx : D.POpt p t x) : D.Reg x := hx.1

lemma POpt.eq (hx : D.POpt p t x) : D.pObj p t x = D.P p t := hx.2

lemma Sortable.penalize (h : D.Sortable) (hp : p.Nonneg) :
    (D.penalize p).Sortable :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩
section
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma ClosedLaw.penalize (h : D.ClosedLaw) (hp : p.Nonneg) :
    (D.penalize p).ClosedLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (Pens.continuous_loss continuous_const continuous_id).neg ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

lemma RelativeLaw.penalize (h : D.RelativeLaw) (hp : p.Nonneg) :
    (D.penalize p).RelativeLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (Pens.continuous_loss continuous_const continuous_id).neg ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩
end
variable [OrderBot L] [LenZero L]

lemma Feasible.pObj_le_of_popt (h : D.Feasible) (hx : D.POpt p t x) (hy : D.Reg y) :
    D.pObj p t y ≤ D.pObj p t x :=
  (h.popt_iff.mp hx).2 _ hy

lemma Feasible.tangent_pObj (h : D.Feasible) (hx : D.Reg x) (p : Pens ι L) (s t : ℝ) :
    D.pObj p s x + (t-s) * len x ≤ D.P p t := by
  apply le_trans _ (h.pObj_le_P p t hx)
  exact le_of_eq (by unfold pObj; ring)

lemma Feasible.tangent_popt (h : D.Feasible) (hx : D.POpt p s x) (t : ℝ) :
    D.P p s + (t-s) * len x ≤ D.P p t :=
  hx.eq ▸ h.tangent_pObj hx.reg p s t
namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

lemma d1_le_P (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.P p (t+a) + D.P p (t-a) - (D.pObj p t x + D.pObj p t y) := by
  rw [add_comm (D.P ..), P, P, pObj_eq_score, pObj_eq_score,
    show -(t-a) = -t+a by ring, show -(t+a) = -t-a by ring]
  exact (h.penalize hp).d1_le hx hy (-t) a

lemma stable_P (hd : DifferentiableAt ℝ (D.P p) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y⦄, D.Reg x → D.Reg y →
      D.P p t - D.pObj p t x ≤ δ → D.P p t - D.pObj p t y ≤ δ → d1 x y < ε := by
  simp only [P, pObj_eq_score]
  exact (h.penalize hp).stable (differentiableAt_comp_neg.mp hd) hε

lemma popt_unique [Strict L] (hd : DifferentiableAt ℝ (D.P p) t)
    (hx : D.POpt p t x) (hy : D.POpt p t y) : x = y :=
  (h.penalize hp).opt_unique (differentiableAt_comp_neg.mp hd) hx.toOpt hy.toOpt

lemma P_le_of_mod {κ : Type*} [Fintype κ] {q : Pens κ L} {a : ℝ}
    (hx : D.Reg x)
    (lip : ∀ y, D.Reg y →
      D.pObj q s y - D.pObj p t y ≤ D.pObj q s x - D.pObj p t x + a * d1 x y) :
    D.P q s - D.pObj q s x ≤ D.P p (t+a) + D.P p (t-a) - 2 * D.pObj p t x := by
  rw [sub_le_iff_le_add, h.P_le_iff]
  intro y hy
  linear_combination lip y hy + h.d1_le_P hp hx hy t a

lemma P_append_approx {κ : Type*} [Fintype κ] {q : Pens κ L}
    (hx : D.POpt p t x) (hq : q.Nonneg) :
    |D.P (p.append q) t - (D.P p t - q.loss x)| ≤
      D.P p (t+q.mass) + D.P p (t-q.mass) - 2 * D.P p t := by
  rw [← hx.eq, ← pObj_append,
    abs_of_nonneg (sub_nonneg.mpr (h.pObj_le_P _ _ hx.reg))]
  refine h.P_le_of_mod hp hx.reg fun y _ => ?_
  rw [pObj_append, pObj_append]
  linear_combination (hq.loss_sub_le x y).trans
    (mul_le_mul_of_nonneg_left (gap_le_d1 ..) hq.mass_nonneg)

lemma P_push_approx (hx : D.POpt p t x) {w : ℝ} (hw : 0 ≤ w) (z : L) :
    |D.P (p.push w z) t - (D.P p t - w * gap x z)| ≤
      D.P p (t+w) + D.P p (t-w) - 2 * D.P p t := by
  simpa only [Pens.push, Pens.loss_single, Pens.mass_single] using
    h.P_append_approx hp hx ((Pens.single_nonneg w z).mpr hw)

lemma P_push_small (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ z,
      |D.P (p.push w z) t - (D.P p t - w * gap x z)| < ε * w := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_second_diff hd).eventually (gt_mem_nhds hε)] with w hw he z
  replace hw : 0 < w := hw
  exact lt_of_le_of_lt (h.P_push_approx hp hx hw.le z) ((div_lt_iff₀ hw).mp he)

lemma P_push_deriv (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) (z : L) :
    Tendsto (fun w => (D.P p t - D.P (p.push w z) t) / w) (𝓝[>] (0 : ℝ)) (𝓝 (gap x z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, h.P_push_small hp hd hx hε] with w hw he
  replace hw : 0 < w := hw
  rw [Real.dist_eq, abs_sub_comm, sub_div' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  rw [show gap x z * w - (D.P p t - D.P (p.push w z) t) =
      D.P (p.push w z) t - (D.P p t - w * gap x z) by ring]
  exact he z
end Sortable
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {ι' : Type*} {l : Filter ι'} {z : ι' → ℝ} {w : ι' → L}

private lemma reflect_deriv {f : ℝ → ℝ} {v t : ℝ} {s s' : Set ℝ}
    (h : HasDerivWithinAt f (-v) s' (-t)) (hm : MapsTo Neg.neg s s') :
    HasDerivWithinAt (fun x => f (-x)) v s t := by
  simpa only [neg_mul_neg, mul_one] using!
    h.comp t (hasDerivAt_id' t).neg.hasDerivWithinAt hm
namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

lemma PHi_opt (t : ℝ) : D.POpt p t (D.PHi p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).hi_opt _)

lemma PHi_reg (t : ℝ) : D.Reg (D.PHi p t) :=
  (h.PHi_opt hp t).reg

lemma le_PHi (hx : D.POpt p t x) : x ≤ D.PHi p t :=
  (h.penalize hp).le_hi hx.toOpt

lemma monotone_PHi : Monotone (D.PHi p) :=
  fun _ _ le => (h.penalize hp).antitone_hi (neg_le_neg le)

lemma popt_right (tz : Tendsto z l (𝓝[>] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PHi p t)) :=
  (h.penalize hp).opt_left (tendsto_neg_nhdsGT.comp tz) (hw.mono fun _ hi => hi.toOpt)

lemma hasDerivWithinAt_P_right (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PHi p t)) (Ioi t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_left (-t)) fun y hy => neg_lt_neg (show t < y from hy)

lemma PLo_opt (t : ℝ) : D.POpt p t (D.PLo p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).lo_opt _)

lemma PLo_reg (t : ℝ) : D.Reg (D.PLo p t) :=
  (h.PLo_opt hp t).reg

lemma PLo_le (hx : D.POpt p t x) : D.PLo p t ≤ x :=
  (h.penalize hp).lo_le hx.toOpt

lemma monotone_PLo : Monotone (D.PLo p) :=
  fun _ _ le => (h.penalize hp).antitone_lo (neg_le_neg le)

lemma popt_left (tz : Tendsto z l (𝓝[<] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PLo p t)) :=
  (h.penalize hp).opt_right (tendsto_neg_nhdsLT.comp tz) (hw.mono fun _ lo => lo.toOpt)

lemma hasDerivWithinAt_P_left (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PLo p t)) (Iio t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_right (-t)) fun y hy => neg_lt_neg (show y < t from hy)

lemma PLo_le_PHi (t : ℝ) : D.PLo p t ≤ D.PHi p t := h.PLo_le hp (h.PHi_opt hp t)

lemma differentiableAt_P_iff :
    DifferentiableAt ℝ (D.P p) t ↔ D.PHi p t = D.PLo p t :=
  differentiableAt_comp_neg.trans (h.penalize hp).differentiableAt_H_iff

lemma hasDerivAt_P (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) :
    HasDerivAt (D.P p) (len x) t := by
  rw [← hasDerivWithinAt_univ]
  refine reflect_deriv (s' := univ) ?_ (mapsTo_univ ..)
  exact ((h.penalize hp).hasDerivAt_H (differentiableAt_comp_neg.mp hd) hx.toOpt).hasDerivWithinAt

lemma near_popt (hd : DifferentiableAt ℝ (D.P p) t)
    (hw : ∀ᶠ i in l, D.Reg (w i))
    (ht : Tendsto (fun i => D.pObj p t (w i)) l (𝓝 (D.P p t))) :
    Tendsto w l (𝓝 (D.PHi p t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := h.stable_P hp hd hε
  filter_upwards [hw, ht.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with i hi ho
  rw [DistRank.eq]
  exact near hi (h.PHi_reg hp t) (sub_le_comm.mp ho.le) (by rw [(h.PHi_opt hp t).eq]; simpa using hδ.le)

lemma popt_mem (c : Set L) (hc : IsClosed c)
    (hd : ∀ t, DifferentiableAt ℝ (D.P p) t → D.PHi p t ∈ c)
    (t : ℝ) : D.PHi p t ∈ c ∧ D.PLo p t ∈ c := by
  have d := dense_diff (h.convexOn_P p)
  constructor
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_right hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show t < u from hu)
    exact hu' hx (hd x dx)
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_left hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show u < t from hu)
    exact hu' hx (hd x dx)
end ClosedLaw
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- Cat.Slice.Lattice.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
namespace Slice

theorem pull_mono (s : C.Slice) (h : U ≤ V) : s.pull U ≤ s.pull V :=
  s.i.map_mono (s.p.comap_mono h)

theorem push_mono (s : C.Slice) (h : U ≤ V) : s.push U ≤ s.push V :=
  s.p.map_mono (s.i.comap_mono h)

@[simp] theorem pull_bot (s : C.Slice) : s.pull ⊥ = s.lo := rfl

theorem lo_le_pull (s : C.Slice) (U : C.Cut) : s.lo ≤ s.pull U := s.pull_mono bot_le

theorem pull_le_hi (s : C.Slice) (U : C.Cut) : s.pull U ≤ s.hi := s.i.map_le_im _

theorem lo_le_hi (s : C.Slice) : s.lo ≤ s.hi := s.pull_le_hi ⊥

theorem lo_eq (s : C.Slice) : s.lo = s.i.map s.p.ker := rfl

theorem hi_eq (s : C.Slice) : s.hi = s.i.im := rfl

theorem push_sup (s : C.Slice) (hV : V ≤ s.hi) (U : C.Cut) : s.push (U ⊔ V) = s.push U ⊔ s.push V := by
  rw [push, s.i.comap_sup hV, Arr.map_sup]; rfl

theorem Rel.hi (h : s.Rel x y) : x ∈ s.hi := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact s.i.apply_mem_im _

theorem rel_zero (s : C.Slice) : s.Rel 0 0 :=
  ⟨0, Cut.zero_mem _, map_zero _, map_zero _⟩

theorem Rel.add {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x + x') (y + y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z + z'), Cut.add_mem _ hz hz', map_add _ _ _, map_add _ _ _⟩

theorem Rel.neg (h : s.Rel x y) :
    s.Rel (-x) (-y) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(-z), Cut.neg_mem _ hz, map_neg _ _, map_neg _ _⟩

theorem Rel.sub {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x - x') (y - y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z - z'), Cut.sub_mem _ hz hz', map_sub _ _ _, map_sub _ _ _⟩

theorem rel_of_mem (hz : x ∈ s.mid.full) : s.Rel (s.i x) (s.p x) :=
  ⟨x, hz, rfl, rfl⟩
namespace Valid
variable (h : s.Valid)
include h

theorem hi_le : s.hi ≤ s.host.full := by
  rw [← h.i.tgt]
  exact s.i.im_le_full

theorem lo_le : s.lo ≤ s.host.full := s.lo_le_hi.trans h.hi_le

theorem pull_le (U : C.Cut) : s.pull U ≤ s.host.full := (s.pull_le_hi _).trans h.hi_le

theorem push_le (U : C.Cut) : s.push U ≤ s.obj.full := by
  rw [← h.p.tgt]
  exact s.p.map_le_full _

theorem p_src : s.p.src = s.i.src := h.p.src.trans h.i.src.symm

theorem pull_full : s.pull s.obj.full = s.hi := by
  rw [pull, Arr.comap_full h.p.tgt, h.p_src]; rfl

theorem pull_inf_full (U : C.Cut) : s.pull (U ⊓ s.obj.full) = s.pull U := by
  rw [pull, ← h.p.tgt, Arr.comap_inf_tgt]; rfl

theorem pull_inf (U V : C.Cut) : s.pull (U ⊓ V) = s.pull U ⊓ s.pull V := by
  rw [pull, Arr.comap_inf, h.mono.map_inf]; rfl

theorem pull_sup (U V : C.Cut) : s.pull (U ⊔ V) = s.pull U ⊔ s.pull V := by
  rw [pull, h.epi.comap_sup, Arr.map_sup]; rfl

theorem push_inf_hi (U : C.Cut) : s.push (U ⊓ s.hi) = s.push U := by
  rw [push, Arr.comap_inf, hi, Arr.comap_im, ← h.p_src, Arr.map_inf_src]; rfl

theorem comap_pull (U : C.Cut) : s.i.comap (s.pull U) = s.p.comap U := by
  apply h.mono.comap_map
  rw [← h.p_src]; exact s.p.comap_le_full _

theorem comap_lo : s.i.comap s.lo = s.p.ker := h.comap_pull ⊥

theorem push_inf (hV : s.lo ≤ V) (U : C.Cut) : s.push (U ⊓ V) = s.push U ⊓ s.push V := by
  have hl : s.p.ker ≤ s.i.comap V := h.comap_lo ▸ s.i.comap_mono hV
  rw [push, Arr.comap_inf, Arr.map_inf hl]; rfl

theorem pull_push' (U : C.Cut) : s.pull (s.push U) = U ⊓ s.hi ⊔ s.lo := by
  rw [pull, push, Arr.comap_map, Arr.map_sup, h.p_src, Arr.map_inf_src, Arr.map_comap,
    inf_comm, sup_comm]; rfl

theorem pull_push (hl : s.lo ≤ U) (hu : U ≤ s.hi) : s.pull (s.push U) = U := by
  rw [h.pull_push', inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_pull' (U : C.Cut) : s.push (s.pull U) = U ⊓ s.obj.full := by
  rw [push, h.comap_pull, Arr.map_comap, h.epi.im, h.p.tgt, inf_comm]

theorem push_pull (hu : U ≤ s.obj.full) : s.push (s.pull U) = U := by
  rw [h.push_pull', inf_eq_left.mpr hu]

theorem pull_le_pull_iff (hu : U ≤ s.obj.full) : s.pull U ≤ s.pull V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, s.pull_mono⟩
  have H := s.push_mono hle
  rwa [h.push_pull hu, h.push_pull', le_inf_iff, and_iff_left hu] at H

theorem pull_inj (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    s.pull U = s.pull V ↔ U = V := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hu, h.pull_le_pull_iff hv, ← le_antisymm_iff]

theorem push_lo : s.push s.lo = ⊥ := h.push_pull bot_le

theorem push_bot : s.push ⊥ = ⊥ :=
  bot_unique ((s.push_mono bot_le).trans h.push_lo.le)

theorem push_hi : s.push s.hi = s.obj.full := h.pull_full ▸ h.push_pull le_rfl

theorem push_full : s.push s.host.full = s.obj.full := by
  rw [← h.push_inf_hi, inf_eq_right.mpr h.hi_le, h.push_hi]

theorem push_sup_lo (U : C.Cut) : s.push (U ⊔ s.lo) = s.push U := by
  rw [s.push_sup s.lo_le_hi, h.push_lo, sup_bot_eq]

theorem push_le_iff (hu : U ≤ s.hi) : s.push U ≤ V ↔ U ≤ s.pull V := by
  rw [← h.pull_le_pull_iff (h.push_le _), h.pull_push', inf_eq_left.mpr hu, sup_le_iff,
      and_iff_left (s.lo_le_pull V)]

theorem push_eq_bot_iff (hu : U ≤ s.hi) : s.push U = ⊥ ↔ U ≤ s.lo := by
  rw [← le_bot_iff, h.push_le_iff hu, pull_bot]

theorem push_le_push_iff (hu : U ≤ s.hi) (hl : s.lo ≤ V) :
    s.push U ≤ s.push V ↔ U ≤ V := by
  rw [h.push_le_iff hu, h.pull_push',
      sup_eq_left.mpr (le_inf hl s.lo_le_hi), le_inf_iff, and_iff_left hu]

theorem push_inj (lu : s.lo ≤ U) (hu : U ≤ s.hi) (lv : s.lo ≤ V) (hv : V ≤ s.hi) :
    s.push U = s.push V ↔ U = V := by
  rw [le_antisymm_iff, h.push_le_push_iff hu lv, h.push_le_push_iff hv lu, ← le_antisymm_iff]

theorem rel (z : C.El) : s.Rel (s.i z) (s.p z) :=
  ⟨s.mid.id z, Ob.id_mem _ _, Arr.apply_id h.i.src z, Arr.apply_id h.p.src z⟩

theorem host_mem (r : s.Rel x y) : x ∈ s.host.full := h.hi_le r.hi

theorem obj_mem (r : s.Rel x y) : y ∈ s.obj.full := by
  obtain ⟨_, _, _, rfl⟩ := r
  exact h.p.apply_mem _

theorem mem_hi : x ∈ s.hi ↔ ∃ y, s.Rel x y := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, h.rel z⟩
  · rintro ⟨_, r⟩
    exact r.hi

theorem exists_rel (hy : y ∈ s.obj.full) : ∃ x, s.Rel x y := by
  obtain ⟨z, _, rfl⟩ := h.epi.surj (by rw [h.p.tgt]; exact hy)
  exact ⟨_, h.rel z⟩

theorem unique {z : C.El} (r : s.Rel x y) (r' : s.Rel x z) : y = z := by
  unfold Rel at *
  rw [← h.i.src] at r r'
  obtain ⟨_, ha, rfl, rfl⟩ := r
  obtain ⟨_, hb, e, rfl⟩ := r'
  rw [h.mono.inj hb ha e]

theorem mem_pull : x ∈ s.pull U ↔ ∃ y ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hy, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.p.src]; exact hz, hy⟩, rfl⟩

theorem mem_push : y ∈ s.push U ↔ ∃ x ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hx, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.i.src]; exact hz, hx⟩, rfl⟩

theorem mem_lo : x ∈ s.lo ↔ s.Rel x 0 := by
  simp only [lo, h.mem_pull, Cut.mem_bot, exists_eq_left]

theorem mem_pull_iff (r : s.Rel x y) : x ∈ s.pull U ↔ y ∈ U := by
  rw [h.mem_pull]
  refine ⟨?_, fun hy => ⟨_, hy, r⟩⟩
  rintro ⟨z, hz, r'⟩
  rwa [h.unique r r']

theorem mem_push_iff (r : s.Rel x y) (hlo : s.lo ≤ U) : y ∈ s.push U ↔ x ∈ U := by
  rw [← h.mem_pull_iff r, h.pull_push', sup_eq_left.mpr (le_inf hlo s.lo_le_hi),
    Cut.mem_inf, and_iff_left r.hi]

theorem mem_lo_iff (r : s.Rel x y) : x ∈ s.lo ↔ y = 0 := h.mem_pull_iff r

theorem sub_mem_lo_iff {x' y' : C.El} (r : s.Rel x y) (r' : s.Rel x' y') :
    x - x' ∈ s.lo ↔ y = y' := by
  rw [h.mem_lo_iff (r.sub r'), Base.sub_eq_zero]
end Valid
end Slice
namespace Ob
open Slice

@[simp] theorem host_whole (X : C.Ob) :
    (X.whole).host = X := rfl

@[simp] theorem mid_whole (X : C.Ob) :
    (X.whole).mid = X := rfl

@[simp] theorem obj_whole (X : C.Ob) :
    (X.whole).obj = X := rfl

@[simp] theorem i_whole (X : C.Ob) :
    (X.whole).i = X.id := rfl

@[simp] theorem p_whole (X : C.Ob) :
    (X.whole).p = X.id := rfl

@[simp] theorem valid_whole (X : C.Ob) : X.whole.Valid :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, X.mono_id, X.epi_id⟩

theorem rel_whole_iff : X.whole.Rel x y ↔ x = y ∧ x ∈ X.full := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    exact ⟨rfl, id_mem _ _⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, id_apply hx, id_apply hx⟩

theorem pull_whole (X : C.Ob) (U : C.Cut) : X.whole.pull U = U ⊓ X.full := by
  rw [pull, i_whole, p_whole, Arr.map_comap, im_id, inf_comm]

theorem push_whole (X : C.Ob) (U : C.Cut) : X.whole.push U = U ⊓ X.full :=
  pull_whole X U

@[simp] theorem lo_whole (X : C.Ob) : X.whole.lo = ⊥ := by rw [lo, pull_whole, bot_inf_eq]

@[simp] theorem hi_whole (X : C.Ob) : X.whole.hi = X.full := im_id X
section
variable [C.Reg]

@[simp] theorem host_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).host = X := rfl

@[simp] theorem mid_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).mid = X.sub U := rfl

@[simp] theorem obj_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).obj = X.sub U := rfl

@[simp] theorem i_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).i = X.incl U := rfl

@[simp] theorem p_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).p = (X.sub U).id := rfl

@[simp] theorem valid_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).Valid :=
  ⟨incl_on X U, ⟨rfl,rfl⟩, mono_incl X U, epi_id (X.sub U)⟩

theorem pull_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).pull V = (X.incl U).map V := by
  rw [pull, i_subSlice, p_subSlice, comap_id]
  exact Arr.map_inf_src _ _

theorem push_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).push V = (X.incl U).comap V := by
  rw [push, i_subSlice, p_subSlice, map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

@[simp] theorem lo_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).lo = ⊥ := by
  rw [lo, pull_subSlice, Arr.map_bot]

theorem hi_subSlice (h : U ≤ X.full) : (X.subSlice U).hi = U := im_incl h
end
section
variable [C.Coker]

@[simp] theorem host_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).host = X := rfl

@[simp] theorem mid_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).mid = X := rfl

@[simp] theorem obj_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).obj = X.quot U := rfl

@[simp] theorem i_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).i = X.id := rfl

@[simp] theorem p_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).p = X.proj U := rfl

@[simp] theorem valid_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).Valid :=
  ⟨⟨rfl,rfl⟩, proj_on X U, mono_id X, epi_proj X U⟩

theorem pull_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).pull V = (X.proj U).comap V := by
  rw [pull, i_quotSlice, p_quotSlice, map_id, ← show (X.proj U).src.full = X.full by simp]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem push_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).push V = (X.proj U).map V := by
  rw [push, i_quotSlice, p_quotSlice, comap_id]
  simpa only [src_proj] using Arr.map_inf_src (X.proj U) V

theorem lo_quotSlice (h : U ≤ X.full) : (X.quotSlice U).lo = U := by
  rw [lo, pull_quotSlice, Arr.comap_bot, ker_proj h]

@[simp] theorem hi_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).hi = X.full := im_id X
end
section
variable [C.Ab]

@[simp] theorem host_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).host = X := rfl

@[simp] theorem mid_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).mid = X.sub V := rfl

@[simp] theorem obj_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).obj = X.cell U V := rfl

@[simp] theorem i_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).i = X.incl V := rfl

@[simp] theorem p_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).p = X.cls U V := rfl

@[simp] theorem valid_slice (X : C.Ob) (U V : C.Cut) : (X.slice U V).Valid :=
  ⟨incl_on X V, ⟨src_cls X U V, tgt_cls X U V⟩, mono_incl X V, epi_cls X U V⟩

theorem lo_slice (h : U ≤ V) (hv : V ≤ X.full) : (X.slice U V).lo = U :=
  map_ker_cls h hv

theorem hi_slice (hv : V ≤ X.full) : (X.slice U V).hi = V := im_incl hv
end
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Slice.Basic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr}

theorem Span.exists_mid (h : Span s t f) :
    ∃ a, ((Sheet.Arr.On a s.mid t.mid)) ∧ (Sheet.Arr.comp f s.i) = (Sheet.Arr.comp t.i a) := by
  have hi : ((Sheet.Arr.comp f s.i)).im ≤ t.i.im := by rw [Arr.im_comp]; exact h.hi
  have ht : ((Sheet.Arr.comp f s.i)).tgt = t.i.tgt := h.arr.tgt.trans h.tgt.i.tgt.symm
  obtain ⟨a, ha, e⟩ := (Arr.exists_comp_eq_iff h.tgt.mono ht).mpr hi
  rw [Arr.src_comp, h.src.i.src, h.tgt.i.src] at ha
  exact ⟨a, ha, e.symm⟩

theorem Span.exists_over (h : Span s t f) : ∃ g, Over s t f g := by
  obtain ⟨a, ha, e⟩ := h.exists_mid
  have hs : ((Sheet.Arr.comp t.p a)).src = s.p.src := ha.src.trans h.src.p.src.symm
  have hv : a.map s.p.ker ≤ t.p.ker := by
    rw [← h.tgt.mono.map_le_map_iff, ← Arr.map_comp, ← e, Arr.map_comp]
    · exact h.lo
    rw [h.tgt.i.src, ← ha.tgt]
    exact Arr.map_le_full _ _
  have hk : s.p.ker ≤ ((Sheet.Arr.comp t.p a)).ker := by
    rw [Arr.ker_comp (ha.tgt.trans h.tgt.p.src.symm), ← Arr.map_le_iff_le_comap]
    · exact hv
    rw [ha.src, ← h.src.p.src]
    exact s.p.ker_le_full
  obtain ⟨g, hg, r⟩ := (Arr.exists_eq_comp_iff h.src.epi hs).mpr hk
  rw [h.src.p.tgt, Arr.tgt_comp, h.tgt.p.tgt] at hg
  exact ⟨g, h.src, h.tgt, h.arr, hg, a, ha, e, r⟩

theorem Span.passesOver (h : Span s t f) : Over s t f (s.act t f) :=
  (actChoice s t f).2 h.exists_over
namespace Over

theorem rel (h : Over s t f g) (r : s.Rel x y) : t.Rel (f x) (g y) := by
  obtain ⟨a, ha, e₁, e₂⟩ := h.sq
  obtain ⟨z, _, rfl, rfl⟩ := r
  exact ⟨a z, ha.apply_mem _, Arr.congr_apply e₁.symm z, Arr.congr_apply e₂.symm z⟩

theorem unique (h : Over s t f g) (h' : Over s t f g') : g = g' := by
  apply h.obj.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := h.src.exists_rel hy
  exact h.tgt.unique (h.rel r) (h'.rel r)
end Over

private theorem span_of_rel (hs : s.Valid) (ht : t.Valid) (hf : (Sheet.Arr.On f s.host t.host))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Span s t f := by
  refine ⟨hs, ht, hf, Arr.map_le_iff.mpr ?_, Arr.map_le_iff.mpr ?_⟩
  · intro x hx
    rw [ht.mem_lo, ← map_zero g.run]
    exact h _ _ (hs.mem_lo.mp hx)
  · intro x hx
    obtain ⟨_, r⟩ := hs.mem_hi.mp hx
    exact (h _ _ r).hi

theorem Over.span (h : Over s t f g) : Span s t f :=
  span_of_rel (g := g) h.src h.tgt h.arr fun _ _ => h.rel

theorem Over.act (h : Over s t f g) : s.act t f = g := h.span.passesOver.unique h

theorem Valid.passesOver (hs : s.Valid) (ht : t.Valid) (hf : (Sheet.Arr.On f s.host t.host))
    (hg : (Sheet.Arr.On g s.obj t.obj))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Over s t f g := by
  obtain ⟨g', h'⟩ := (span_of_rel hs ht hf h).exists_over
  suffices g = g' by rwa [this]
  apply hg.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := hs.exists_rel hy
  exact ht.unique (h _ _ r) (h'.rel r)

theorem Valid.over_id (hs : s.Valid) : Over s s s.host.id s.obj.id :=
  hs.passesOver hs ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x y r => by
    rwa [Ob.id_apply (hs.host_mem r), Ob.id_apply (hs.obj_mem r)]

theorem Valid.over_zero (hs : s.Valid) (ht : t.Valid) :
    Over s t (s.host.zero t.host) (s.obj.zero t.obj) :=
  hs.passesOver ht ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ _ => t.rel_zero

theorem Over.comp (h' : Over t u f' g') (h : Over s t f g) : Over s u ((Sheet.Arr.comp f' f)) ((Sheet.Arr.comp g' g)) :=
  h.src.passesOver h'.tgt (h'.arr.comp h.arr) (h'.obj.comp h.obj) fun _ _ r => h'.rel (h.rel r)

theorem Over.neg (h : Over s t f g) : Over s t (-f) (-g) :=
  h.src.passesOver h.tgt h.arr.neg h.obj.neg fun _ _ r => (h.rel r).neg

theorem Over.add (h : Over s t f g) (h' : Over s t f' g') : Over s t (f+f') (g+g') := by
  refine h.src.passesOver h.tgt ⟨h.arr.src,h.arr.tgt⟩ ⟨h.obj.src,h.obj.tgt⟩ fun _ _ r => ?_
  rw [Arr.add_apply (h.arr.par h'.arr), Arr.add_apply (h.obj.par h'.obj)]
  exact (h.rel r).add (h'.rel r)

theorem Over.sub (h : Over s t f g) (h' : Over s t f' g') : Over s t (f-f') (g-g') :=
  h.add h'.neg

theorem over_whole (h : (Sheet.Arr.On f X Y)) : Over X.whole Y.whole f f := by
  refine X.valid_whole.passesOver Y.valid_whole h h fun _ _ r => ?_
  rw [Ob.rel_whole_iff] at *
  exact ⟨by rw [r.1], h.apply_mem _⟩

theorem Valid.over_mid (h : s.Valid) : Over s.mid.whole s s.i s.p := by
  refine s.mid.valid_whole.passesOver h h.i h.p fun _ _ r => ?_
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  exact h.rel _
namespace Over
variable (h : Over s t f g)
include h

theorem map_push (hu : U ≤ s.hi) : g.map (s.push U) = t.push (f.map U) := by
  apply Cut.ext
  intro y
  rw [Arr.mem_map, h.tgt.mem_push]
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, hx, r⟩ := h.src.mem_push.mp hx
    exact ⟨f x, f.mem_map_of_mem hx, h.rel r⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, r⟩
    obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hu hx)
    exact ⟨z, h.src.mem_push.mpr ⟨x, hx, rz⟩, h.tgt.unique (h.rel rz) r⟩

theorem map_eq_push (U : C.Cut) : g.map U = t.push (f.map (s.pull U)) := by
  rw [← h.map_push (s.pull_le_hi _), h.src.push_pull', ← h.obj.src, Arr.map_inf_src]

theorem map_le_iff : g.map U ≤ V ↔ f.map (s.pull U) ≤ t.pull V := by
  rw [h.map_eq_push, h.tgt.push_le_iff ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem im : g.im = t.push (f.map s.hi) := by
  rw [Arr.im, h.map_eq_push, h.obj.src, h.src.pull_full]

theorem pull_map (U : C.Cut) : t.pull (g.map U) = f.map (s.pull U) ⊔ t.lo := by
  rw [h.map_eq_push, h.tgt.pull_push',
    inf_eq_left.mpr ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem pull_im : t.pull g.im = f.map s.hi ⊔ t.lo := by
  rw [h.im, h.tgt.pull_push', inf_eq_left.mpr h.span.hi]

theorem pull_comap (V : C.Cut) :
    s.pull (g.comap V) = f.comap (t.pull V) ⊓ s.hi := by
  apply Cut.ext
  intro x
  rw [h.src.mem_pull, Cut.mem_inf, Arr.mem_comap, h.arr.src]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, r⟩
    exact ⟨⟨h.src.host_mem r, (h.tgt.mem_pull_iff (h.rel r)).mpr hy⟩, r.hi⟩
  · rintro ⟨⟨_, hx⟩, hi⟩
    obtain ⟨y, r⟩ := h.src.mem_hi.mp hi
    have hy : y ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem r
    exact ⟨y, ⟨hy, (h.tgt.mem_pull_iff (h.rel r)).mp hx⟩, r⟩

theorem comap_eq_push (V : C.Cut) : g.comap V = s.push (f.comap (t.pull V)) := by
  have hu : g.comap V ≤ s.obj.full := by rw [← h.obj.src]; exact g.comap_le_full V
  rw [← h.src.push_pull hu, h.pull_comap, h.src.push_inf_hi]

theorem pull_ker : s.pull g.ker = f.comap t.lo ⊓ s.hi := h.pull_comap ⊥

theorem ker : g.ker = s.push (f.comap t.lo) := h.comap_eq_push ⊥

theorem mono_iff : g.Mono ↔ f.comap t.lo ⊓ s.hi ≤ s.lo := by
  have hu : g.ker ≤ s.obj.full := by rw [← h.obj.src]; exact g.ker_le_full
  rw [Arr.Mono, ← le_bot_iff, ← h.src.pull_le_pull_iff hu, h.pull_ker, pull_bot]

theorem epi_iff : g.Epi ↔ t.hi ≤ f.map s.hi ⊔ t.lo := by
  rw [Arr.Epi, le_antisymm_iff, and_iff_right g.im_le_full, h.obj.tgt,
    ← h.tgt.pull_le_pull_iff le_rfl, h.pull_im, h.tgt.pull_full]

theorem zero_iff : g = s.obj.zero t.obj ↔ f.map s.hi ≤ t.lo := by
  rw [Arr.eq_zero_iff_im h.obj, h.im, h.tgt.push_eq_bot_iff h.span.hi]

theorem iso (m : f.Mono) (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    g.Iso := by
  constructor
  · rw [h.mono_iff, ← lo, m.comap_map]
    · exact inf_le_left
    rw [h.arr.src]; exact h.src.lo_le
  · rw [h.epi_iff, hi]
    exact le_sup_left
end Over

theorem Valid.span_id (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo ≤ t.lo) (hi : s.hi ≤ t.hi) : Span s t s.host.id := by
  refine ⟨hs, ht, ⟨rfl,e⟩, ?_, ?_⟩
  · rwa [Ob.map_id, inf_eq_left.mpr hs.lo_le]
  · rwa [Ob.map_id, inf_eq_left.mpr hs.hi_le]
namespace Over
variable (h : Over s t X.id g)
include h

theorem host_src : X = s.host := h.arr.src

theorem host_tgt : X = t.host := h.arr.tgt

theorem lo : s.lo ≤ t.lo := by
  have e := h.span.lo
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.lo_le] at e

theorem hi : s.hi ≤ t.hi := by
  have e := h.span.hi
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le] at e

theorem pull_map_id (U : C.Cut) : t.pull (g.map U) = s.pull U ⊔ t.lo := by
  rw [h.pull_map, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem pull_comap_id (U : C.Cut) : s.pull (g.comap U) = t.pull U ⊓ s.hi := by
  rw [h.pull_comap, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem map_eq_push_id (U : C.Cut) : g.map U = t.push (s.pull U) := by
  rw [h.map_eq_push, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem comap_eq_push_id (U : C.Cut) : g.comap U = s.push (t.pull U) := by
  rw [h.comap_eq_push, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem im_id : g.im = t.push s.hi := by
  rw [h.im, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem ker_id : g.ker = s.push t.lo := h.comap_eq_push_id ⊥

theorem mono_id_iff : g.Mono ↔ t.lo ⊓ s.hi ≤ s.lo := by
  rw [h.mono_iff, h.host_tgt, Ob.comap_id, inf_eq_left.mpr h.tgt.lo_le]

theorem epi_id_iff : g.Epi ↔ t.hi ≤ s.hi ⊔ t.lo := by
  rw [h.epi_iff, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem mono_id (lo : s.lo = t.lo) : g.Mono :=
  h.mono_id_iff.mpr (inf_le_left.trans lo.ge)

theorem epi_id (hi : s.hi = t.hi) : g.Epi :=
  h.epi_id_iff.mpr (hi.ge.trans le_sup_left)

theorem iso_id (lo : s.lo = t.lo) (hi : s.hi = t.hi) : g.Iso :=
  ⟨h.mono_id lo, h.epi_id hi⟩

theorem exact (k : Over t u Y.id g') (mid : s.hi = u.lo) : Exact g g' := by
  refine ⟨h.obj.tgt.trans k.obj.src.symm, ?_⟩
  rw [h.im_id, k.ker_id, mid]

theorem shortExact (k : Over t u Y.id g') (lo : s.lo = t.lo) (mid : s.hi = u.lo)
    (hi : t.hi = u.hi) : ShortExact g g' :=
  ⟨h.exact k mid, h.mono_id lo, k.epi_id hi⟩

theorem id_comp (h' : Over u s f g') : Over u t f ((Sheet.Arr.comp g g')) := by
  have e := h.comp h'
  rwa [Arr.id_comp (h'.arr.tgt.trans h.host_src.symm)] at e
end Over

theorem Over.comp_id (h : Over t u f g) (h' : Over s t X.id g') :
    Over s u f ((Sheet.Arr.comp g g')) := by
  have e := h.comp h'
  rwa [Arr.comp_id (h.arr.src.trans h'.host_tgt.symm)] at e

theorem Valid.exists_over_iso (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo = t.lo) (hi : s.hi = t.hi) : ∃ g, Over s t s.host.id g ∧ g.Iso := by
  obtain ⟨g, hg⟩ := (hs.span_id ht e lo.le hi.le).exists_over
  exact ⟨g, hg, hg.iso_id lo hi⟩

theorem Valid.over_slice [C.Ab] (hs : s.Valid) :
    ∃ g, Over s (s.host.slice s.lo s.hi) s.host.id g ∧ g.Iso :=
  hs.exists_over_iso (Ob.valid_slice _ _ _) rfl
    (Ob.lo_slice s.lo_le_hi hs.hi_le).symm (Ob.hi_slice hs.hi_le).symm

theorem Span.comp (h' : Span t u f') (h : Span s t f) : Span s u ((Sheet.Arr.comp f' f)) :=
  (h'.passesOver.comp h.passesOver).span

theorem Span.act_comp (h' : Span t u f') (h : Span s t f) :
    s.act u ((Sheet.Arr.comp f' f)) = (Sheet.Arr.comp (t.act u f') (s.act t f)) :=
  (h'.passesOver.comp h.passesOver).act

theorem Valid.same (h : s.Valid) : Same s s := ⟨h,h,rfl,rfl,rfl⟩
namespace Same

theorem symm (h : Same s t) : Same t s :=
  ⟨h.tgt,h.src,h.host.symm,h.obj.symm,h.rel.symm⟩

theorem trans (h : Same s t) (k : Same t u) : Same s u :=
  ⟨h.src,k.tgt,h.host.trans k.host,h.obj.trans k.obj,h.rel.trans k.rel⟩

theorem pull (h : Same s t) (U : C.Cut) : s.pull U = t.pull U := by
  exact Cut.ext fun x => by rw [h.src.mem_pull, h.tgt.mem_pull, h.rel]

theorem push (h : Same s t) (U : C.Cut) : s.push U = t.push U := by
  exact Cut.ext fun x => by rw [h.src.mem_push, h.tgt.mem_push, h.rel]

theorem lo (h : Same s t) : s.lo = t.lo := h.pull ⊥

theorem hi (h : Same s t) : s.hi = t.hi := by
  rw [← h.src.pull_full, ← h.tgt.pull_full, h.pull, h.obj]

theorem passesOver (h : Same s t) : Over s t s.host.id s.obj.id := by
  refine h.src.passesOver h.tgt ⟨rfl,h.host⟩ ⟨rfl,h.obj⟩ fun x y r => ?_
  rwa [Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r), ← h.rel]
end Same

theorem Over.replace_src (h : Over s t f g) (k : Same s u) : Over u t f g := by
  have e := h.comp_id k.symm.passesOver
  rwa [Arr.comp_id (h.obj.src.trans k.obj)] at e

theorem Over.replace_tgt (h : Over s t f g) (k : Same t u) : Over s u f g := by
  have e := k.passesOver.id_comp h
  rwa [Arr.id_comp h.obj.tgt] at e

theorem Over.same (h : Over s t X.id Y.id) (hi : s.hi = t.hi) : Same s t := by
  have yo : Y = s.obj := h.obj.src
  refine ⟨h.src, h.tgt, h.host_src.symm.trans h.host_tgt,
    h.obj.src.symm.trans h.obj.tgt, ?_⟩
  have fwd {x y} (r : s.Rel x y) : t.Rel x y := by
    have e := h.rel r
    rwa [h.host_src, yo, Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r)] at e
  funext x y
  apply propext
  refine ⟨fwd, fun r => ?_⟩
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hi.ge r.hi)
  exact (h.tgt.unique (fwd rz) r) ▸ rz

theorem Over.inv (h : Over s t f g) (hf : f.Iso) (hg : g.Iso)
    (hi : f.map s.hi = t.hi) : Over t s f.inv g.inv := by
  refine h.tgt.passesOver h.src (by simp [h.arr.src,h.arr.tgt])
    (by simp [h.obj.src,h.obj.tgt]) ?_
  intro x y r
  obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp (hi.ge r.hi)
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp hx
  have hx : x ∈ f.src.full := by rw [h.arr.src]; exact h.src.host_mem rz
  have hz : z ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem rz
  rwa [hf.inv_apply_apply hx, h.tgt.unique r (h.rel rz), hg.inv_apply_apply hz]

theorem Over.inv_id (h : Over s t X.id g) (hg : g.Iso)
    (hi : s.hi = t.hi) : Over t s X.id g.inv := by
  have e : X.id.inv = X.id :=
    X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  rw [← e]
  apply h.inv X.iso_id hg
  rwa [Ob.map_id, h.host_src, inf_eq_left.mpr h.src.hi_le]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- Cat.Slice.Length.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
namespace Valid
variable (h : s.Valid) (q : C.Charge)
include h

theorem charge_pull (hu : U ≤ s.obj.full) : q (s.pull U) = q U + q s.lo := by
  rw [pull, lo_eq, q.map_mono_arr h.mono, q.map_mono_arr h.mono, q.comap, h.epi.im,
      h.p.tgt, inf_eq_right.mpr hu]
  · rw [← h.p_src]; exact s.p.ker_le_full
  · rw [← h.p_src]; exact s.p.comap_le_full _

theorem charge_obj : q.obj s.obj = q s.hi - q s.lo := by
  rw [← h.pull_full,h.charge_pull q le_rfl,add_sub_cancel_right,q.full]

theorem charge_mid : q.obj s.mid = q s.hi := by
  rw [hi,q.im,q.arr_mono h.mono,h.i.src]

theorem charge_gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    q.gap (s.pull U) (s.pull V) = q.gap U V := by
  rw [Charge.gap,Charge.gap,← h.pull_inf,h.charge_pull q hu,
    h.charge_pull q (inf_le_left.trans hu), add_sub_add_right_eq_sub]

theorem charge_push (hu : U ≤ s.hi) : q (s.push U) = q.gap U s.lo := by
  rw [q.gap_eq_sup, ← inf_eq_left.mpr hu, ← h.pull_push',
    h.charge_pull q (h.push_le _), add_sub_cancel_right, inf_eq_left.mpr hu]

theorem charge_gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    q.gap (s.push U) V = q.gap U (s.pull V) := by
  rw [← h.charge_gap_pull q (h.push_le _), h.pull_push', inf_eq_left.mpr hu,
    q.gap_eq_sup,q.gap_eq_sup,sup_assoc,sup_eq_right.mpr (s.lo_le_pull _)]
variable [C.Length]

theorem rk_obj : s.obj.rk = len s.hi - len s.lo :=
  h.charge_obj (Length.charge C)

theorem rk_mid : s.mid.rk = len s.hi := h.charge_mid (Length.charge C)

theorem rk_mid_le : s.mid.rk ≤ s.host.rk := h.rk_mid ▸ len_mono h.hi_le

theorem rk_obj_le : s.obj.rk ≤ s.host.rk := by
  rw [h.rk_obj]
  exact (sub_le_self _ s.lo.len_nonneg).trans (len_mono h.hi_le)

theorem len_pull (hu : U ≤ s.obj.full) : len (s.pull U) = len U + len s.lo :=
  h.charge_pull (Length.charge C) hu

theorem gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    gap (s.pull U) (s.pull V) = gap U V :=
  h.charge_gap_pull (Length.charge C) hu V

theorem dist_pull (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    dist (s.pull U) (s.pull V) = dist U V := by
  rw [Cut.dist_eq, Cut.dist_eq, d1,d1,h.gap_pull hu,h.gap_pull hv]

theorem len_push (hu : U ≤ s.hi) : len (s.push U) = gap U s.lo :=
  h.charge_push (Length.charge C) hu

theorem gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    gap (s.push U) V = gap U (s.pull V) :=
  h.charge_gap_push (Length.charge C) hu V
end Valid
variable [C.Length]

theorem gap_pull_le (s : C.Slice) (U V : C.Cut) :
    gap (s.pull U) (s.pull V) ≤ gap U V :=
  (s.i.gap_map_le _ _).trans (s.p.gap_comap_le U V)

theorem dist_pull_le (s : C.Slice) (U V : C.Cut) :
    dist (s.pull U) (s.pull V) ≤ dist U V :=
  (s.i.dist_map_le _ _).trans (s.p.dist_comap_le U V)

theorem lipschitz_pull (s : C.Slice) : LipschitzWith 1 s.pull :=
  .of_dist_le_mul fun x y => by simpa using s.dist_pull_le x y

theorem continuous_pull (s : C.Slice) : Continuous s.pull := s.lipschitz_pull.continuous

theorem gap_push_le (s : C.Slice) (U V : C.Cut) :
    gap (s.push U) (s.push V) ≤ gap U V :=
  (s.p.gap_map_le _ _).trans (s.i.gap_comap_le U V)

theorem dist_push_le (s : C.Slice) (U V : C.Cut) :
    dist (s.push U) (s.push V) ≤ dist U V :=
  (s.p.dist_map_le _ _).trans (s.i.dist_comap_le U V)

theorem lipschitz_push (s : C.Slice) : LipschitzWith 1 s.push :=
  .of_dist_le_mul fun x y => by simpa using s.dist_push_le x y

theorem continuous_push (s : C.Slice) : Continuous s.push := s.lipschitz_push.continuous

theorem Over.len_eq (h : Over s t f g) : len g = gap (f.map s.hi) t.lo := by
  rw [← Arr.len_im,h.im,h.tgt.len_push h.span.hi]

theorem Over.len_id (h : Over s t X.id g) : len g = gap s.hi t.lo := by
  rw [h.len_eq,h.host_src,Ob.map_id,inf_eq_left.mpr h.src.hi_le]

theorem Over.src_sub_len (h : Over s t X.id g) :
    s.obj.rk - len g ≤ gap t.lo s.lo := by
  rw [h.src.rk_obj, ← gap_of_ge s.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

theorem Over.tgt_sub_len (h : Over s t X.id g) :
    t.obj.rk - len g ≤ gap t.hi s.hi := by
  rw [h.tgt.rk_obj, ← gap_of_ge t.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add.mpr (gap_triangle ..)

theorem Valid.rk_sub (hs : s.Valid) (ht : t.Valid) :
    s.obj.rk - t.obj.rk ≤ gap s.hi t.hi + gap t.lo s.lo := by
  rw [hs.rk_obj,ht.rk_obj,sub_sub_sub_comm]
  rw [sub_eq_add_neg,neg_sub]
  exact add_le_add (sub_le_gap _ _) (sub_le_gap _ _)

theorem Valid.dist_rk (hs : s.Valid) (ht : t.Valid) :
    dist s.obj.rk t.obj.rk ≤ dist s.hi t.hi + dist s.lo t.lo := by
  rw [hs.rk_obj,ht.rk_obj]
  rw [Real.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (abs_sub_le_d1 ..) (abs_sub_le_d1 ..))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- Pressure.Sliced.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {s : C.Slice} {x y : C.Cut}
namespace Sheet.Slice.Valid
variable [C.Length] (h : s.Valid)
include h

lemma gap_pull_sub (hx : x ≤ s.obj.full) (y : C.Cut) :
    gap (s.pull x) y - gap s.lo y = gap x (s.push y) := by
  have hly : y ⊓ s.pull x ≤ s.hi := inf_le_right.trans (s.pull_le_hi _)
  have e := h.len_push hly
  rw [h.push_inf (s.lo_le_pull x), h.push_pull hx, gap,
    inf_assoc, inf_eq_right.mpr (s.lo_le_pull x)] at e
  rw [gap, gap, gap, h.len_pull hx, inf_comm x, e, inf_comm y, inf_comm s.lo]
  ring

lemma loss_pull_sub {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    p.loss (s.pull x) - p.loss s.lo = (p.map s.push).loss x := by
  rw [Pens.loss_eq, Pens.loss_eq, Pens.loss_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, h.gap_pull_sub hx]
  rfl

lemma loss_map_pull {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    (p.map s.pull).loss (s.pull x) = p.loss x := by
  simp [Pens.loss_eq, h.gap_pull hx]
end Sheet.Slice.Valid
namespace Deg.Sliced
section
variable {V : Type*} [Sub V] {D E : Deg C.Cut V}
variable (h : D.Sliced s E)
include h

lemma le (hx : E.Reg x) : x ≤ s.obj.full := ((h.reg _).mp hx).1

lemma pull (hx : E.Reg x) : D.Reg (s.pull x) := ((h.reg _).mp hx).2

lemma push (hy : D.Reg y) (hlo : s.lo ≤ y) (hhi : y ≤ s.hi) : E.Reg (s.push y) :=
  (h.reg _).mpr ⟨h.valid.push_le _, by rwa [h.valid.pull_push hlo hhi]⟩

lemma bot : E.Reg ⊥ := (h.reg _).mpr ⟨bot_le,h.lo⟩

lemma full : E.Reg s.obj.full :=
  (h.reg _).mpr ⟨le_rfl, by rw [h.valid.pull_full]; exact h.hi⟩

lemma deg_full : E.deg s.obj.full = D.deg s.hi - D.deg s.lo := by
  rw [h.deg h.full, h.valid.pull_full]

lemma same : E.Same (D.slice s) :=
  ⟨h.reg, fun hx => h.deg hx⟩
end
section Law
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D E : Deg C.Cut V} (h : D.Sliced s E)
include h

omit [PartialOrder V] [IsOrderedAddMonoid V] in
lemma deg_bot : E.deg ⊥ = 0 := by rw [h.deg h.bot, Slice.pull_bot, sub_self]

lemma law_of_sort
    (inf : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊓ y))
    (sup : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊔ y))
    (supermod : ∀ {x y}, D.Reg x → D.Reg y →
      D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)) :
    E.Law := by
  have hi {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊓ y) :=
    (h.reg _).mpr ⟨inf_le_left.trans (h.le hx), h.valid.pull_inf x y ▸ inf (h.pull hx) (h.pull hy)⟩
  have hs {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊔ y) :=
    (h.reg _).mpr ⟨sup_le (h.le hx) (h.le hy), h.valid.pull_sup x y ▸ sup (h.pull hx) (h.pull hy)⟩
  refine ⟨hs, hi, h.bot, h.deg_bot, fun hx hy => ?_⟩
  rw [h.deg hx, h.deg hy, h.deg (hi hx hy), h.deg (hs hx hy),
    h.valid.pull_inf, h.valid.pull_sup, ← add_sub_add_comm,
    ← add_sub_add_comm]
  exact sub_le_sub (supermod (h.pull hx) (h.pull hy)) le_rfl

lemma law (hd : D.Law) : E.Law := h.law_of_sort hd.inf hd.sup hd.supermod
end Law
variable {D E : Deg C.Cut ℝ} (h : D.Sliced s E)
include h

lemma feasible (hd : D.Feasible) : E.Feasible where
  nonempty := ⟨_, h.bot⟩
  bdd := by
    obtain ⟨c, hc⟩ := hd.bdd
    refine ⟨c - D.deg s.lo, fun _ hx => ?_⟩
    rw [h.deg hx]
    exact sub_le_sub_right (hc (h.pull hx)) _
  host := ⟨_, fun _ hx => h.le hx⟩
variable [C.Length]

lemma weak (hd : D.RelativeLaw) : E.Weak where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  usc := by
    intro x hx c hc
    rw [h.deg hx, sub_lt_iff_lt_add] at hc
    filter_upwards [self_mem_nhdsWithin,
      (s.continuous_pull.continuousWithinAt.tendsto_nhdsWithin
        (show MapsTo s.pull {x | E.Reg x} {x | D.Reg x} from fun _ hx => h.pull hx)).eventually
        (hd.usc _ (h.pull hx) _ hc)]
      with y hy hy'
    rwa [h.deg hy, sub_lt_iff_lt_add]
section
variable [C.Ranked]

lemma good (hd : D.ClosedLaw) : E.Good where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  closed := by
    have hi : IsClosed {p : C.Cut × ℝ | p.1 ≤ s.obj.full} :=
      isClosed_le continuous_fst continuous_const
    have hc := hi.inter (hd.usc.preimage ((s.continuous_pull.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_const (y := D.deg s.lo)))))
    convert hc using 1
    ext ⟨x, t⟩
    change (E.Reg x ∧ t ≤ E.deg x) ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x) ∧ _
    rw [← and_assoc, ← h.reg]
    exact and_congr_right fun hx => by rw [h.deg hx, le_sub_iff_add_le]; rfl

lemma fullOn (hd : D.ClosedLaw) : E.FullOn s.obj.full where
  toGood := h.good hd
  top := h.full
  le := h.le
end
variable {ι : Type*} [Fintype ι]

lemma penalize (p : Pens ι C.Cut) :
    (D.penalize p).Sliced s (E.penalize (p.map s.push)) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize,
      h.deg hx, ← h.valid.loss_pull_sub (h.le hx)]
    abel

lemma penalize_pull (q : Pens ι C.Cut) :
    (D.penalize (q.map s.pull)).Sliced s (E.penalize q) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize, h.deg hx,
      h.valid.loss_map_pull (h.le hx), ← s.pull_bot,
      h.valid.loss_map_pull bot_le, Pens.loss_bot]
    abel

lemma shift (c : ℝ) : (D.shift c).Sliced s (E.shift c) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    simp only [Deg.shift, Deg.plus, h.deg hx, h.valid.len_pull (h.le hx)]
    ring

lemma score (hx : E.Reg x) (t : ℝ) :
    E.score t x = D.score t (s.pull x) - D.score t s.lo := by
  simp only [Deg.score, h.deg hx, h.valid.len_pull (h.le hx)]
  ring

private lemma cover_of {D' E' : Deg C.Cut ℝ}
    (push : ∀ x, D'.Reg x →
      D.Reg x ∧ x ∈ Icc s.lo s.hi ∧ E'.Reg (s.push x))
    (pull : ∀ y, E'.Reg y → E.Reg y ∧ D'.Reg (s.pull y))
    (dd : D'.deg = D.deg) (de : E'.deg = E.deg) (t : ℝ) :
    D'.ScoreCover E' s.push t t 1 (-D.score t s.lo) where
  pos := one_pos
  reg hx := (push _ hx).2.2
  onto {y} hy := ⟨_,(pull _ hy).2,h.valid.push_pull (h.le (pull _ hy).1)⟩
  score {x} hx := by
    have ⟨_, ⟨hl,hu⟩,hx⟩ := push x hx
    have e := h.score (pull _ hx).1 t
    rw [h.valid.pull_push hl hu] at e
    simpa [Deg.score, dd, de, sub_eq_add_neg] using e

lemma cover (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo s.hi)).ScoreCover E s.push t t 1 (-D.score t s.lo) :=
  h.cover_of (D' := D.restrict (· ∈ Icc s.lo s.hi)) (E' := E)
    (fun _ hx => ⟨hx.1,hx.2,h.push hx.1 hx.2.1 hx.2.2⟩)
    (fun _ hy => ⟨hy,h.pull hy,s.lo_le_pull _,s.pull_le_hi _⟩)
    rfl rfl t

lemma cover_Icc {a : C.Cut} (ha : a ≤ s.obj.full) (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ScoreCover
      (E.restrict (· ∈ Icc a b)) s.push t t 1 (-D.score t s.lo) := by
  refine h.cover_of (D' := D.restrict (· ∈ Icc (s.pull a) (s.pull b)))
    (E' := E.restrict (· ∈ Icc a b))
    ?_ (fun _ hy => ⟨hy.1,h.pull hy.1,s.pull_mono hy.2.1,s.pull_mono hy.2.2⟩)
    rfl rfl t
  rintro x ⟨hx,hl,hu⟩
  have lx := (s.lo_le_pull _).trans hl
  have ux := hu.trans (s.pull_le_hi _)
  exact ⟨hx,⟨lx,ux⟩,h.push hx lx ux,
    (h.valid.push_pull ha).ge.trans (s.push_mono hl), (h.valid.push_le_iff ux).mpr hu⟩

lemma cover_le (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo (s.pull b))).ScoreCover
      (E.restrict (· ≤ b)) s.push t t 1 (-D.score t s.lo) := by
  simpa using h.cover_Icc bot_le b t
section
variable (hd : D.Feasible)
include hd

lemma H (t : ℝ) :
    E.H t =
      (D.restrict (· ∈ Icc s.lo s.hi)).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)

lemma H_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).H t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_le b t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)

lemma H_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).H t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_Icc (h.le ha) b t).H (hd.restrict ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)

lemma P (p : Pens ι C.Cut) (t : ℝ) :
    E.P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H (hd.penalize _) (-t)

lemma P_pull (p : Pens ι C.Cut) (t : ℝ) :
    E.P p t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H (hd.penalize _) (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_le (hd.penalize _) b (-t)

lemma P_pull_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P p t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_le (hd.penalize _) b (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_Icc (hd.penalize _) ha hab (-t)

lemma P_pull_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P p t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_Icc (hd.penalize _) ha hab (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e
end
section
variable [C.Complete] (hd : D.ClosedLaw)
include hd

lemma hi_push (t : ℝ) :
    E.hi t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).hi t) :=
  (h.cover t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi (t : ℝ) :
    s.pull (E.hi t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).hi t := by
  rw [h.hi_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l u

lemma lo_push (t : ℝ) :
    E.lo t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).lo t) :=
  (h.cover t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo (t : ℝ) :
    s.pull (E.lo t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).lo t := by
  rw [h.lo_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l u

lemma hi_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).hi t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).hi t) :=
  (h.cover_le b t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).hi t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).hi t := by
  rw [h.hi_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma lo_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).lo t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).lo t) :=
  (h.cover_le b t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).lo t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).lo t := by
  rw [h.lo_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma hi_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).hi t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t) :=
  (h.cover_Icc (h.le ha) b t).hi (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).hi t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t := by
  rw [h.hi_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))

lemma lo_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).lo t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t) :=
  (h.cover_Icc (h.le ha) b t).lo (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).lo t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t := by
  rw [h.lo_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))
end
end Deg.Sliced
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- Pressure.CapDefs.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

def Deg.cap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

abbrev Coh.cap (W : Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  (W.D A).cap
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.Slice.Flatten.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {s' t' u' v : C.Slice} {k : C.Arr}

@[simp] theorem host_thenDo (s t : C.Slice) : (s.thenDo t).host = s.host := rfl

@[simp] theorem obj_thenDo (s t : C.Slice) : (s.thenDo t).obj = t.obj := rfl
namespace Flatten
variable (h : Flatten s t u)
include h

theorem pull (U : C.Cut) : u.pull U = s.pull (t.pull U) := by
  apply Cut.ext
  intro x
  simp only [h.tot.mem_pull, h.fst.mem_pull, h.snd.mem_pull, h.rel]
  constructor
  · rintro ⟨z, hz, y, r, r'⟩; exact ⟨y, ⟨z, hz, r'⟩, r⟩
  · rintro ⟨y, ⟨z,hz,r'⟩, r⟩; exact ⟨z, hz, y, r, r'⟩

theorem push (U : C.Cut) : u.push U = t.push (s.push U) := by
  apply Cut.ext
  intro z
  simp only [h.tot.mem_push, h.fst.mem_push, h.snd.mem_push, h.rel]
  constructor
  · rintro ⟨x,hx,y,r,r'⟩; exact ⟨y, ⟨x,hx,r⟩, r'⟩
  · rintro ⟨y,⟨x,hx,r⟩,r'⟩; exact ⟨x,hx,y,r,r'⟩

theorem lo : u.lo = s.pull t.lo := h.pull ⊥

theorem hi : u.hi = s.pull t.hi := by
  rw [← h.tot.pull_full, h.pull, h.obj, h.snd.pull_full]

theorem lo_le : s.lo ≤ u.lo := h.lo.symm ▸ s.lo_le_pull _

theorem hi_le : u.hi ≤ s.hi := h.hi.symm ▸ s.pull_le_hi _

theorem same (h' : Flatten s t u') : Same u u' := by
  refine ⟨h.tot,h'.tot,h.host.trans h'.host.symm,h.obj.trans h'.obj.symm,?_⟩
  funext x z
  exact propext ((h.rel _ _).trans (h'.rel _ _).symm)

theorem passesOver (h' : Flatten s' t' u') (l : Over s s' f g) (r : Over t t' g k) :
    Over u u' f k := by
  refine h.tot.passesOver h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro x z
  rw [h.rel, h'.rel]
  rintro ⟨y, h₁, h₂⟩
  exact ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_right (h' : Flatten s' t' u') (l : Over s s' f g) (tot : Over u u' f k) :
    Over t t' g k := by
  refine h.snd.passesOver h'.snd (by rw [← h.mid, ← h'.mid]; exact l.obj)
    (by rw [← h.obj, ← h'.obj]; exact tot.obj) ?_
  intro y z r
  obtain ⟨x, rx⟩ := h.fst.exists_rel (y := y) (by rw [h.mid]; exact h.snd.host_mem r)
  have rt := tot.rel ((h.rel _ _).mpr ⟨_, rx, r⟩)
  obtain ⟨_, ry, rz⟩ := (h'.rel _ _).mp rt
  exact h'.fst.unique ry (l.rel rx) ▸ rz

theorem replace (l : Same s s') (r : Same t t') (tot : Same u u') : Flatten s' t' u' := by
  exact ⟨l.tgt, r.tgt, tot.tgt, tot.host.symm.trans (h.host.trans l.host),
    l.obj.symm.trans (h.mid.trans r.host), tot.obj.symm.trans (h.obj.trans r.obj),
    fun x z => by rw [← tot.rel, h.rel, l.rel, r.rel]⟩
end Flatten

structure SubFlat (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel {x z} : u.Rel x z → ∃ y, s.Rel x y ∧ t.Rel y z

theorem Flatten.sub (h : Flatten s t u) : SubFlat s t u :=
  ⟨h.fst, h.snd, h.tot, h.host, h.mid, h.obj, fun {_ _} => (h.rel _ _).mp⟩
namespace SubFlat

theorem hi (h : SubFlat s t u) : u.hi ≤ s.pull t.hi := by
  intro x hx
  obtain ⟨z, r⟩ := h.tot.mem_hi.mp hx
  obtain ⟨y, ry, rz⟩ := h.rel r
  exact h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩

theorem flat (h : SubFlat s t u) (hi : s.pull t.hi ≤ u.hi) : Flatten s t u := by
  refine ⟨h.fst,h.snd,h.tot,h.host,h.mid,h.obj, fun x z => ⟨h.rel, ?_⟩⟩
  rintro ⟨y, ry, rz⟩
  obtain ⟨z', r⟩ := h.tot.mem_hi.mp (hi (h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩))
  obtain ⟨_, ry', rz'⟩ := h.rel r
  cases h.fst.unique ry ry'
  exact h.snd.unique rz' rz ▸ r

theorem passesOver (h : SubFlat s t u) (h' : Flatten s' t' u') (l : Over s s' f g)
    (r : Over t t' g k) : Over u u' f k := by
  refine h.tot.passesOver h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro _ _ hx
  obtain ⟨y, h₁, h₂⟩ := h.rel hx
  exact (h'.rel _ _).mpr ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_id (h : SubFlat s t u) (h' : Flatten s t u') :
    Over u u' u.host.id u.obj.id := by
  rw [h.host,h.obj]
  refine h.passesOver h' h.fst.over_id ?_
  rw [h.mid]; exact h.snd.over_id

theorem of_witness (hu : u.Valid)
    (l : Over u.mid.whole s u.i g) (r : Over u.mid.whole t g u.p) :
    SubFlat s t u := by
  refine ⟨l.tgt, r.tgt, hu, hu.i.tgt.symm.trans l.arr.tgt,
    l.obj.tgt.symm.trans r.arr.tgt, hu.p.tgt.symm.trans r.obj.tgt, ?_⟩
  rintro _ _ ⟨x, hx, rfl, rfl⟩
  have rx := Ob.rel_whole_iff.mpr ⟨rfl,hx⟩
  exact ⟨g x, l.rel rx, r.rel rx⟩

theorem witness (h : SubFlat s t u) :
    ∃ g, Over u.mid.whole s u.i g ∧ Over u.mid.whole t g u.p := by
  have sp : Span u.mid.whole s u.i := by
    refine ⟨u.mid.valid_whole,h.fst,⟨h.tot.i.src,h.tot.i.tgt.trans h.host⟩,?_,?_⟩
    · simp
    · exact (Arr.map_le_im _ _).trans (h.hi.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := sp.exists_over
  refine ⟨g,l,u.mid.valid_whole.passesOver h.snd
    ⟨l.obj.src,l.obj.tgt.trans h.mid⟩ ⟨h.tot.p.src,h.tot.p.tgt.trans h.obj⟩ ?_⟩
  intro x y r
  have rx := l.rel r
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  obtain ⟨_,ry,rz⟩ := h.rel (h.tot.rel x)
  exact h.fst.unique ry rx ▸ rz
end SubFlat

theorem Valid.flatten [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    Flatten s t (s.thenDo t) := by
  apply flatten_thenDo_of_exists
  let X := s.host.sub (s.pull t.hi)
  let i := s.host.incl (s.pull t.hi)
  have ii : (Sheet.Arr.On i X s.host) := Ob.incl_on _ _
  have hi : i.im = s.pull t.hi := Ob.im_incl (hs.pull_le _)
  have l : Span X.whole s i := by
    refine ⟨X.valid_whole,hs,ii,by simp,?_⟩
    exact (i.map_le_im _).trans (hi.le.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := l.exists_over
  have hg : g.im = t.hi := by
    rw [l.im, Ob.hi_whole, Arr.map_full ii.src, hi, hs.push_pull]
    rw [mid]; exact ht.hi_le
  have r : Span X.whole t g :=
    ⟨X.valid_whole, ht, ⟨l.obj.src,l.obj.tgt.trans mid⟩, by simp,
      (g.map_le_im _).trans hg.le⟩
  obtain ⟨p,r⟩ := r.exists_over
  let u : C.Slice := ⟨s.host,X,t.obj,i,p⟩
  have epi : p.Epi := by
    rw [r.epi_iff, Ob.hi_whole, Arr.map_full (show g.src = X from r.arr.src),hg]
    exact le_sup_left
  have hu : u.Valid := ⟨ii,r.obj,Ob.mono_incl _ _,epi⟩
  exact ⟨u, (SubFlat.of_witness hu l r).flat hi.ge⟩

theorem Over.thenDo [C.Reg] (l : Over s s' f g) (r : Over t t' g k) :
    Over (s.thenDo t) (s'.thenDo t') f k :=
  (l.src.flatten r.src (l.obj.src.symm.trans r.arr.src)).passesOver
    (l.tgt.flatten r.tgt (l.obj.tgt.symm.trans r.arr.tgt)) l r

theorem Valid.whole_flatten (h : s.Valid) : Flatten s.host.whole s s := by
  refine ⟨Ob.valid_whole _, h, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨x, ⟨rfl,h.host_mem r⟩, r⟩, by rintro ⟨_,⟨rfl,_⟩,r⟩; exact r⟩

theorem Valid.flatten_whole (h : s.Valid) : Flatten s s.obj.whole s := by
  refine ⟨h, Ob.valid_whole _, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨z, r, rfl, h.obj_mem r⟩, by rintro ⟨_,r,rfl,_⟩; exact r⟩

theorem Flatten.assoc (l : Flatten s t s') (r : Flatten t u t') :
    Flatten s' u v ↔ Flatten s t' v := by
  constructor
  · intro h
    refine ⟨l.fst,r.tot,h.tot,h.host.trans l.host,l.mid.trans r.host.symm,
      h.obj.trans r.obj.symm, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
  · intro h
    refine ⟨l.tot,r.snd,h.tot,h.host.trans l.host.symm,l.obj.trans r.mid,
      h.obj.trans r.obj, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩

theorem Valid.exists_flatten [C.Reg] (hs : s.Valid) (hu : u.Valid)
    (e : u.host = s.host) (lo : s.lo ≤ u.lo) (hi : u.hi ≤ s.hi) :
    ∃ t, Flatten s t u := by
  have sp : Span u.mid.whole s u.i :=
    ⟨Ob.valid_whole _, hs, ⟨hu.i.src,hu.i.tgt.trans e⟩, by simp,
      (u.i.map_le_im _).trans hi⟩
  obtain ⟨g,hg⟩ := sp.exists_over
  have kg : g.ker ≤ u.p.ker := by
    rw [hg.ker, Ob.push_whole, ← hu.comap_lo]
    exact inf_le_left.trans (u.i.comap_mono lo)
  let j := s.obj.incl g.im
  have jmono : j.Mono := Ob.mono_incl _ _
  have ji : j.im = g.im := Ob.im_incl (by rw [← hg.obj.tgt]; exact g.im_le_full)
  have jt : j.tgt = s.obj := Ob.tgt_incl _ _
  obtain ⟨b,hb,bg⟩ := (Arr.exists_comp_eq_iff jmono (hg.obj.tgt.trans jt.symm)).mpr ji.ge
  have bs : b.src = u.mid := hb.src.trans hg.obj.src
  have epi : b.Epi := by
    have he : j.map b.im = j.im := by rw [← Arr.im_comp, bg, ji]
    rw [Arr.Epi, hb.tgt, ← jmono.map_inj _ le_rfl]
    · exact he
    rw [← hb.tgt]; exact b.im_le_full
  have kb : b.ker ≤ u.p.ker := by
    rw [← jmono.ker_comp hb.tgt, bg]
    exact kg
  obtain ⟨p,hp,bp⟩ := (Arr.exists_eq_comp_iff epi (hu.p.src.trans bs.symm)).mpr kb
  have pe : p.Epi := Arr.Epi.of_comp (f := b) (by rw [bp]; exact hu.epi)
  let t : C.Slice := ⟨s.obj,j.src,u.obj,j,p⟩
  have ht : t.Valid :=
    ⟨⟨rfl,jt⟩,⟨hp.src.trans hb.tgt,hp.tgt.trans hu.p.tgt⟩,jmono,pe⟩
  have r : Over u.mid.whole t g u.p :=
    ⟨Ob.valid_whole _, ht, hg.obj, hu.p, b, ⟨bs,hb.tgt⟩,
      (Arr.comp_id (show g.src = u.mid from hg.obj.src)).trans bg.symm,
      (Arr.comp_id hu.p.src).trans bp.symm⟩
  refine ⟨t, (SubFlat.of_witness hu hg r).flat ?_⟩
  change s.pull j.im ≤ u.hi
  rw [ji, hg.pull_im]
  exact sup_le (u.i.map_le_im _) (lo.trans u.lo_le_hi)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- Cat.Slice.Plus.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr} {s' t' u' : C.Slice}

@[simp] theorem host_plus (s t : C.Slice) :
    ((Sheet.HasPlus.plus s t)).host = (Sheet.HasPlus.plus s.host t.host) := rfl

@[simp] theorem mid_plus (s t : C.Slice) :
    ((Sheet.HasPlus.plus s t)).mid = (Sheet.HasPlus.plus s.mid t.mid) := rfl

@[simp] theorem obj_plusP (s t : C.Slice) :
    ((Sheet.HasPlus.plus s t)).obj = (Sheet.HasPlus.plus s.obj t.obj) := rfl

@[simp] theorem i_plus (s t : C.Slice) :
    ((Sheet.HasPlus.plus s t)).i = (Sheet.HasPlus.plus s.i t.i) := rfl

@[simp] theorem p_plus (s t : C.Slice) :
    ((Sheet.HasPlus.plus s t)).p = (Sheet.HasPlus.plus s.p t.p) := rfl

theorem ext {a b : C.Slice} (hh : a.host = b.host) (hm : a.mid = b.mid)
    (ho : a.obj = b.obj) (hi : a.i = b.i) (hp : a.p = b.p) : a = b := by
  cases a
  cases b
  congr

theorem whole_plus (X Y : C.Ob) : ((Sheet.HasPlus.plus X Y)).whole = (Sheet.HasPlus.plus X.whole Y.whole) := by
  apply Slice.ext <;> simp
namespace Valid
variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem plus : ((Sheet.HasPlus.plus s t)).Valid :=
  ⟨hs.i.plus ht.i, hs.p.plus ht.p, hs.mono.plus ht.mono, hs.epi.plus ht.epi⟩

theorem pull_box (U V : C.Cut) :
    ((Sheet.HasPlus.plus s t)).pull (s.obj.box t.obj U V) =
      s.host.box t.host (s.pull U) (t.pull V) := by
  rw [pull,p_plus,hs.p.comap_plus_boxP ht.p,i_plus,hs.i.map_plus_boxP ht.i]
  rfl

theorem push_box (U V : C.Cut) :
    ((Sheet.HasPlus.plus s t)).push (s.host.box t.host U V) =
      s.obj.box t.obj (s.push U) (t.push V) := by
  rw [push,i_plus,hs.i.comap_plus_boxP ht.i,p_plus,hs.p.map_plus_boxP ht.p]
  rfl

theorem lo_plus : ((Sheet.HasPlus.plus s t)).lo = s.host.box t.host s.lo t.lo := by
  simpa only [Ob.box_bot_botP,pull_bot] using hs.pull_box ht ⊥ ⊥

theorem hi_plus : ((Sheet.HasPlus.plus s t)).hi = s.host.box t.host s.hi t.hi := by
  rw [hi,i_plus,Arr.im_plusP,hs.i.tgt,ht.i.tgt]; rfl

theorem over_fst : Over ((Sheet.HasPlus.plus s t)) s (s.host.fst t.host) (s.obj.fst t.obj) := by
  refine ⟨hs.plus ht, hs, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.fst t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.fst_plusP hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.fst_plusP hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem over_snd : Over ((Sheet.HasPlus.plus s t)) t (s.host.snd t.host) (s.obj.snd t.obj) := by
  refine ⟨hs.plus ht, ht, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.snd t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.snd_plusP hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.snd_plusP hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem rel_zip {x' y' : C.El} (r : s.Rel x y) (r' : t.Rel x' y') :
    ((Sheet.HasPlus.plus s t)).Rel (s.host.zip t.host x x') (s.obj.zip t.obj y y') := by
  obtain ⟨z,_,rfl,rfl⟩ := r
  obtain ⟨z',_,rfl,rfl⟩ := r'
  exact ⟨s.mid.zip t.mid z z', Ob.zip_memP ..,
    hs.i.plus_zip ht.i _ _, hs.p.plus_zip ht.p _ _⟩

theorem rel_plus_iff : ((Sheet.HasPlus.plus s t)).Rel x y ↔
    ∃ a b c d, s.Rel a c ∧ t.Rel b d ∧ s.host.zip t.host a b = x ∧
      s.obj.zip t.obj c d = y := by
  constructor
  · intro r
    exact ⟨_,_,_,_,(hs.over_fst ht).rel r, (hs.over_snd ht).rel r,
      Ob.unzipP ((hs.plus ht).host_mem r), Ob.unzipP ((hs.plus ht).obj_mem r)⟩
  · rintro ⟨_,_,_,_,rs,rt,rfl,rfl⟩
    exact hs.rel_zip ht rs rt

theorem over_inl : Over s ((Sheet.HasPlus.plus s t)) (s.host.inl t.host) (s.obj.inl t.obj) := by
  refine hs.passesOver (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_right] using hs.rel_zip ht r t.rel_zero

theorem over_inr : Over t ((Sheet.HasPlus.plus s t)) (s.host.inr t.host) (s.obj.inr t.obj) := by
  refine ht.passesOver (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_left] using hs.rel_zip ht s.rel_zero r
end Valid

theorem Over.pair (l : Over s t f g) (r : Over s u f' g') :
    Over s ((Sheet.HasPlus.plus t u)) (f.pair f') (g.pair g') := by
  refine l.src.passesOver (l.tgt.plus r.tgt) (l.arr.pair r.arr) (l.obj.pair r.obj) fun _ _ h => ?_
  rw [l.arr.pair_apply r.arr, l.obj.pair_apply r.obj]
  exact l.tgt.rel_zip r.tgt (l.rel h) (r.rel h)

theorem Over.copair (l : Over s u f g) (r : Over t u f' g') :
    Over ((Sheet.HasPlus.plus s t)) u (f.copair f') (g.copair g') := by
  rw [Arr.copair, Arr.copair, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).add (r.comp (l.src.over_snd r.src))

theorem Over.plus (l : Over s t f g) (r : Over s' t' f' g') :
    Over ((Sheet.HasPlus.plus s s')) ((Sheet.HasPlus.plus t t')) ((Sheet.HasPlus.plus f f')) ((Sheet.HasPlus.plus g g')) := by
  rw [Arr.plus_eq_pair, Arr.plus_eq_pair g, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).pair (r.comp (l.src.over_snd r.src))

theorem Span.plus (l : Span s t f) (r : Span s' t' f') :
    Span ((Sheet.HasPlus.plus s s')) ((Sheet.HasPlus.plus t t')) ((Sheet.HasPlus.plus f f')) :=
  (l.passesOver.plus r.passesOver).span

theorem Same.plus (l : Same s t) (r : Same s' t') : Same ((Sheet.HasPlus.plus s s')) ((Sheet.HasPlus.plus t t')) := by
  have h := l.passesOver.plus r.passesOver
  rw [Arr.id_plus_id, Arr.id_plus_id] at h
  apply h.same
  rw [l.src.hi_plus r.src, l.tgt.hi_plus r.tgt,l.host,r.host,l.hi,r.hi]

theorem SubFlat.plus (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat ((Sheet.HasPlus.plus s s')) ((Sheet.HasPlus.plus t t')) ((Sheet.HasPlus.plus u u')) := by
  obtain ⟨g,g₁,g₂⟩ := l.witness
  obtain ⟨h,h₁,h₂⟩ := r.witness
  apply SubFlat.of_witness (g := (Sheet.HasPlus.plus g h)) (l.tot.plus r.tot) <;> rw [mid_plus,whole_plus]
  · exact g₁.plus h₁
  · exact g₂.plus h₂

theorem Flatten.plus (l : Flatten s t u) (r : Flatten s' t' u') :
    Flatten ((Sheet.HasPlus.plus s s')) ((Sheet.HasPlus.plus t t')) ((Sheet.HasPlus.plus u u')) := by
  apply (l.sub.plus r.sub).flat
  rw [l.tot.hi_plus r.tot, l.snd.hi_plus r.snd, ← l.mid, ← r.mid,
    l.fst.pull_box r.fst,l.host,r.host,l.hi,r.hi]

theorem Over.push_graph (h : Over s t f g) : ((Sheet.HasPlus.plus s t)).push f.graph = g.graph := by
  have v := h.src.plus h.tgt
  apply le_antisymm
  · intro z hz
    obtain ⟨x,hx,r⟩ := v.mem_push.mp hz
    have e := (h.arr.mem_graph.mp hx).2
    have l := h.rel ((h.src.over_fst h.tgt).rel r)
    rw [e] at l
    exact h.obj.mem_graph.mpr ⟨v.obj_mem r, h.tgt.unique l ((h.src.over_snd h.tgt).rel r)⟩
  · apply Cut.le_of_zip h.obj.graph_le_full
    intro x hx y hy hz
    obtain rfl := (h.obj.zip_mem_graph hy).mp hz
    obtain ⟨a,r⟩ := h.src.exists_rel hx
    exact v.mem_push.mpr ⟨_, h.arr.mem_graph_apply a, h.src.rel_zip h.tgt r (h.rel r)⟩

theorem Over.pull_graph (h : Over s t f g) :
    ((Sheet.HasPlus.plus s t)).pull g.graph = f.graph ⊓ ((Sheet.HasPlus.plus s t)).hi ⊔ ((Sheet.HasPlus.plus s t)).lo := by
  rw [← h.push_graph, (h.src.plus h.tgt).pull_push']
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
end

-- Cat.Slice.Wt.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
namespace Valid

theorem src_i (h : s.Valid) : s.i.src = s.mid := h.i.src

theorem tgt_i (h : s.Valid) : s.i.tgt = s.host := h.i.tgt

theorem src_p (h : s.Valid) : s.p.src = s.mid := h.p.src

theorem tgt_p (h : s.Valid) : s.p.tgt = s.obj := h.p.tgt

theorem thenDo_valid [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    (s.thenDo t).Valid := (hs.flatten ht mid).tot
end Valid

theorem span_iff :
    Span s t f ↔ s.Valid ∧ t.Valid ∧ ((Sheet.Arr.On f s.host t.host)) ∧
      f.map s.lo ≤ t.lo ∧ f.map s.hi ≤ t.hi := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩

theorem over_iff :
    Over s t f g ↔ (s.Valid ∧ t.Valid) ∧
      (((Sheet.Arr.On f s.host t.host)) ∧ ((Sheet.Arr.On g s.obj t.obj))) ∧
      ∃ h : C.Arr, ((Sheet.Arr.On h s.mid t.mid)) ∧ (Sheet.Arr.comp f s.i) = (Sheet.Arr.comp t.i h) ∧ (Sheet.Arr.comp g s.p) = (Sheet.Arr.comp t.p h) := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  · exact fun ⟨⟨a,b⟩,⟨c,d⟩,e⟩ => ⟨a,b,c,d,e⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Slice
end
end
