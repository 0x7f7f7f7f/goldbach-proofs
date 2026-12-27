import Conjectures.Bsd.PortNeutralUnitary.A17

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C04.Lift.ValConeAPI.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {ι : Type*} {U : Ultrafilter ι}
variable {L : ι → Type*} {M : Type*}
variable {R : (∀ i, L i) → M → Prop}
section Metric
variable [FreeUl U] [PseudoMetricSpace M]
variable {good : ∀ i, L i → Prop}
variable (hsrc : ∀ ⦃xs x⦄, R xs x → ∀ᶠ i in U, good i (xs i))
variable (hex : ∀ ⦃xs⦄, (∀ᶠ i in U, good i (xs i)) → ∃ x, R xs x)
variable {d : ∀ i, L i → L i → ℝ}
variable (hdist : ∀ ⦃xs x ys y⦄, R xs x → R ys y →
    Tendsto (fun i => d i (xs i) (ys i)) U (𝓝 (dist x y)))
include hsrc hex hdist

lemma cauchy_rep_diagonal {x : ℕ → M} {xs : ℕ → ∀ i, L i} {P : ℕ → ι → Prop}
    (hx : CauchySeq x) (hxs : ∀ n, R (xs n) (x n)) (hP : ∀ n, ∀ᶠ i in U, P n i) :
    ∃ (k : ι → ℕ), Tendsto k U atTop ∧ (∀ᶠ i in U, P (k i) i) ∧
      ∃ y, R (fun i => xs (k i) i) y ∧ Tendsto x atTop (𝓝 y) := by
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h⟩ := FreeUl.diagonal (U := U) (P := fun n i =>
    P n i ∧ good i (xs n i) ∧ ∀ j ∈ Finset.Iic n,
      d i (xs j i) (xs n i) < dist (x j) (x n) + ε n) fun n =>
        (hP n).and <| (hsrc (hxs n)).and <| (Finset.eventually_all _).mpr fun j _ =>
          (hdist (hxs j) (hxs n)).eventually_lt_const (lt_add_of_pos_right _ (hε n))
  obtain ⟨y, hy⟩ := hex (xs := fun i => xs (k i) i) (h.mono fun i hi => hi.2.1)
  refine ⟨k, hk, h.mono (fun _ hi => hi.1), y, hy, Metric.tendsto_nhds.mpr fun e he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (e / 2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with j hj
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [← sub_zero (dist ..)]
  refine le_of_tendsto ((hdist (hxs j) hy).sub (hε'.comp hk)) ?_
  filter_upwards [hk.eventually (eventually_ge_atTop j), h] with i hi h'
  exact (sub_le_iff_le_add.mpr (h'.2.2 j (Finset.mem_Iic.mpr hi)).le).trans
    (hN _ hj _ (hj.trans hi)).le

lemma isComplete_represented : IsComplete {x | ∃ xs, R xs x} := by
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have hx' : CauchySeq (fun n => (x n).val) := Metric.cauchySeq_iff.mpr
    ((Metric.cauchySeq_iff (u := x)).mp hx)
  choose xs hxs using (show ∀ n, ∃ xs, R xs (x n).val from fun n => (x n).property)
  obtain ⟨_, _, _, y, h, hy⟩ := cauchy_rep_diagonal hsrc hex hdist hx' hxs (fun n => hsrc (hxs n))
  exact ⟨⟨y, _, h⟩, tendsto_subtype_rng.mpr hy⟩

lemma isClosed_graph_represented [T2Space M] {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨x, hx, h⟩ := exists_seq_forall_of_frequently (mem_closure_iff_frequently.mp hp)
  have hfst : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hsnd : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hx
  simp only [Set.mem_ofPred_eq] at h ⊢
  choose xs hxs hok hobs using h
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h, y, hy, hy'⟩ := cauchy_rep_diagonal hsrc hex hdist hfst.cauchySeq hxs
    (P := fun n i => ok i (xs n i) ∧ dist (obs i (xs n i)) (x n).2 < ε n)
    (fun n => (hok n).and (Metric.tendsto_nhds.mp (hobs n) _ (hε n)))
  rw [tendsto_nhds_unique hfst hy']
  refine ⟨_, hy, h.mono fun _ hi => hi.1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h' : Tendsto (fun i => ε (k i) + dist (x (k i)).2 p.2) U (𝓝 0) := by
    simpa using (hε'.comp hk).add (tendsto_iff_dist_tendsto_zero.mp (hsnd.comp hk))
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ h'
  exact h.mono fun i hi => (dist_triangle _ _ _).trans (add_le_add_left hi.2.le _)
end Metric
namespace ValCone
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {s : ∀ i, L i} {t : M} {r : ι → ℝ}
section
variable {l : Filter ι}
variable (h : ValCone l s t R r) {xs ys : ∀ i, L i} {x y : M}
include h

theorem tendsto_gap (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 (gap x y)) := by
  simp_rw [gap, mul_sub]
  exact (h.tendsto_len hx).sub (h.tendsto_len (h.inf hx hy))

theorem tendsto_d1 (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 (d1 x y)) := by
  simp_rw [d1, mul_add]
  exact (h.tendsto_gap hx hy).add (h.tendsto_gap hy hx)
variable [l.NeBot] [Strict M]

theorem le_iff (hx : R xs x) (hy : R ys y) :
    x ≤ y ↔ Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_gap hx hy,
    tendsto_nhds_unique (h.tendsto_gap hx hy)⟩

theorem eq_iff (hx : R xs x) (hy : R ys y) :
    x = y ↔ Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_d1 hx hy,
    tendsto_nhds_unique (h.tendsto_d1 hx hy)⟩

theorem le (hx : R xs x) (hy : R ys y) (hle : ∀ᶠ i in l, xs i ≤ ys i) : x ≤ y := by
  refine (h.le_iff hx hy).mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hle] with i hi
  rw [gap, inf_eq_left.mpr hi, sub_self, mul_zero]

theorem eq (hx : R xs x) (hy : R ys y) (he : ∀ᶠ i in l, xs i = ys i) : x = y :=
  le_antisymm (h.le hx hy (he.mono fun _ hi => hi.le)) (h.le hy hx (he.mono fun _ hi => hi.ge))

theorem congr (hx : R xs x) (he : ∀ᶠ i in l, xs i = ys i) : R ys x := by
  obtain ⟨y, hy⟩ := h.exists_rep (xs := ys)
    ((he.and (h.src hx)).mono fun _ hi => hi.1 ▸ hi.2)
  rwa [h.eq hx hy he]
end
variable [FreeUl U] [MetricSpace M]
variable (h : ValCone U s t R r) (hd : ∀ x y : M, dist x y = d1 x y)
include h hd

theorem isComplete : IsComplete {x | ∃ xs, R xs x} :=
  isComplete_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy)

theorem isClosed_graph {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} :=
  isClosed_graph_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy) ok obs
end ValCone
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C09.Relax.ValCone.lean
section
section
noncomputable section
section
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg
variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable {rep : (∀ i, L i) → X → Prop}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat X] [OrderBot X]
  {s : ∀ i, L i} {t : X} {r : ι → ℝ}
lemma PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ValCone.repLat {l : Filter ι} (hc : ValCone l s t rep r) :
    RepLat rep := ⟨hc.sup, hc.inf⟩
end
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable {rep : (∀ i, L i) → X → Prop}
  {d : ∀ i, Deg (L i) ℝ} {D : Deg X ℝ}
section
variable {l : Filter ι}

lemma Relax.restrict (h : Relax l rep d D)
    {p : ∀ i, L i → Prop} {P : X → Prop}
    (closed : ∀ {xs x}, rep xs x → (∀ᶠ i in l, p i (xs i)) → P x)
    (lift : ∀ {x}, D.Reg x → P x →
      ∃ xs, Recover l rep d D xs x ∧ ∀ᶠ i in l, p i (xs i)) :
    Relax l rep (fun i => (d i).restrict (p i)) (D.restrict P) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    exact ⟨c, hc.mono fun _ hi _ hx => hi hx.1⟩
  lower r ev lim := by
    have H := h.lower r (ev.mono fun _ hi => hi.1) lim
    exact ⟨⟨H.1, closed r (ev.mono fun _ hi => hi.2)⟩, H.2⟩
  upper hx := by
    obtain ⟨xs, s, e⟩ := lift hx.1 hx.2
    exact ⟨xs, s.rep, hx, s.ev.and e, s.lim⟩

lemma Relax.rep_congr (h : Relax l rep d D)
    {rep' : (∀ i, L i) → X → Prop}
    (he : ∀ xs x, (∀ᶠ i in l, (d i).Reg (xs i)) → (rep xs x ↔ rep' xs x)) :
    Relax l rep' d D where
  bdd := h.bdd
  lower r ev lim := h.lower ((he _ _ ev).mpr r) ev lim
  upper hx := by
    obtain ⟨xs, s⟩ := h.upper hx
    exact ⟨xs, (he _ _ s.ev).mp s.rep, hx, s.ev, s.lim⟩

lemma Relax.plus (h : Relax l rep d D)
    {f : ∀ i, L i → ℝ} {F : X → ℝ}
    (bdd : ∃ c, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, rep xs x → Tendsto (fun i => f i (xs i)) l (𝓝 (F x))) :
    Relax l rep (fun i => (d i).plus (f i)) (D.plus F) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    obtain ⟨b, hb⟩ := bdd
    exact ⟨c + b, (hc.and hb).mono fun _ hi _ hx => add_le_add (hi.1 hx) (hi.2 hx)⟩
  lower r ev lim := by
    have H := h.lower r ev <| (lim.sub (cont r)).congr' <|
      .of_forall fun _ => add_sub_cancel_right _ _
    exact ⟨H.1, sub_le_iff_le_add.mp H.2⟩
  upper hx := by
    obtain ⟨xs, s⟩ := h.upper hx
    exact ⟨xs, s.rep, hx, s.ev, s.lim.add (cont s.rep)⟩
end
variable {u : Ultrafilter ι}
section
variable [∀ i, Lattice (L i)] [Lattice X] [∀ i, Bot (L i)]
  {as' bs : ∀ i, L i} {a b : X}

lemma Relax.restrict_Icc
    (h : Relax u rep d D) (hl : RepLat rep)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (hord : ∀ {xs ys x y}, rep xs x → rep ys y → (∀ᶠ i in u, xs i ≤ ys i) → x ≤ y)
    (ha : Recover u rep d D as' a) (hb : Recover u rep d D bs b)
    (le : ∀ᶠ i in u, as' i ≤ bs i) :
    Relax u rep (fun i => (d i).restrict (· ∈ Icc (as' i) (bs i)))
      (D.restrict (· ∈ Icc a b)) := by
  refine h.restrict ?_ ?_
  · exact fun r ev =>
      ⟨hord ha.rep r (ev.mono fun _ hi => hi.1), hord r hb.rep (ev.mono fun _ hi => hi.2)⟩
  · intro x hx he
    obtain ⟨xs, s, hw⟩ := h.recover_between hl hlaw ha hb hx he.1 he.2
    exact ⟨xs, s, le.mono hw⟩

lemma Relax.interval
    (h : Relax u rep d D) (hl : RepLat rep)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (ha : Recover u rep d D as' a) (hb : Recover u rep d D bs b)
    (le : ∀ i, as' i ≤ bs i) :
    Relax u (fun xs x => rep (fun i => Subtype.val (xs i)) x.val)
      (fun i => (d i).interval (as' i) (bs i)) (D.interval a b) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    refine ⟨c - (D.deg a - 1), ?_⟩
    filter_upwards [hc, ha.lim.eventually_const_lt (sub_one_lt _)] with i hi hl'
    exact fun _ hx => sub_le_sub (hi hx) hl'.le
  lower r ev lim := by
    have H := h.lower r ev <| (lim.add ha.lim).congr' <|
      .of_forall fun _ => sub_add_cancel _ _
    exact ⟨H.1, le_sub_iff_add_le.mpr H.2⟩
  upper {x} hx := by
    obtain ⟨xs, s, hw⟩ := h.recover_between hl hlaw ha hb hx x.2.1 x.2.2
    exact ⟨fun i => ⟨_, hw i (le i)⟩, s.rep, hx, s.ev, s.lim.sub ha.lim⟩
end
section Closed

lemma Relax.closed_of_graph [PseudoMetricSpace X] {l : Filter ι} [l.NeBot]
    (h : Relax l rep d D)
    (hg : IsClosed {p : X × ℝ | p.2 ∈ realizable l rep d p.1}) :
    IsClosed {p : X × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} := by
  refine IsSeqClosed.isClosed ?_
  intro x p hx lim
  rw [nhds_prod_eq] at lim
  obtain ⟨C, hC⟩ := h.bounded
  let y n := D.deg (x n).1
  have hy : ∀ᶠ n in atTop, y n ∈ Icc (p.2 - 1) C :=
    (lim.snd.eventually_const_lt (sub_one_lt _)).mono fun n hn =>
      ⟨hn.le.trans (hx n).2, hC (hx n).1⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq' hy.frequently
  have hpt : p.2 ≤ t :=
    le_of_tendsto_of_tendsto (lim.snd.comp hφ.tendsto_atTop) ht
      (.of_forall fun n => (hx (φ n)).2)
  have hm : t ∈ realizable l rep d p.1 :=
    hg.mem_of_tendsto ((lim.fst.comp hφ.tendsto_atTop).prodMk_nhds ht)
      (.of_forall fun n => (h.greatest (hx (φ n)).1).1)
  exact ⟨(h.lower' hm).1, hpt.trans (h.lower' hm).2⟩
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat X] [OrderBot X]
  {s : ∀ i, L i} {t : X} {r : ι → ℝ}

variable [MetricSpace X] [FreeUl u]

lemma closed_graph (d : ∀ i, Deg (L i) ℝ)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    IsClosed {p : X × ℝ | p.2 ∈ realizable u rep d p.1} :=
  hc.isClosed_graph hd (fun i => (d i).Reg) (fun i => (d i).deg)

lemma RelaxBdd.relax (h : RelaxBdd u d)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    Relax u rep d (Deg.relax u rep d) :=
  h.relax_of_closed fun x => (closed_graph d hc hd).preimage <|
    (continuous_const (y := x)).prodMk continuous_id

lemma Relax.closed (h : Relax u rep d D)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    IsClosed {p : X × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} :=
  h.closed_of_graph (closed_graph d hc hd)

lemma Relax.good (h : Relax u rep d D)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (hb : Recover u rep d D ⊥ ⊥) :
    D.Good where
  toLaw := h.law hc.repLat hlaw hb
  closed := h.closed hc hd
  bdd := h.bounded
  host := by
    refine ⟨t, ?_⟩
    intro x hx
    obtain ⟨_, hxs⟩ := h.upper hx
    exact hc.tgt hxs.rep
end Closed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
end

-- C09.Relax.Transform.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set
variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}
namespace ValCone

theorem tendsto_len_one {l : Filter ι} (h : ValCone l us u R) (hx : R xs x) :
    Tendsto (fun i => len (xs i)) l (𝓝 (len x)) := by
  simpa only [one_mul] using h.tendsto_len hx

theorem bounded_obs [FreeUl U] {r : ι → ℝ} (h : ValCone U us u R r)
    {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    ∃ c : ℝ, ∀ᶠ i in U, ∀ x, x ≤ us i → |f i x| ≤ c := by
  by_contra! hc
  obtain ⟨n, hn, large⟩ := FreeUl.diagonal (U := U)
    (P := fun n i => ∃ x, x ≤ us i ∧ (n:ℝ) < |f i x|)
    (by
      intro n
      have he : ¬∀ᶠ i in U, ∀ x, x ≤ us i → |f i x| ≤ n := by simpa using hc n
      simpa using Ultrafilter.eventually_not.mpr he)
  let xs i := Classical.epsilon fun x => x ≤ us i ∧ (n i:ℝ) < |f i x|
  have large' : ∀ᶠ i in U, xs i ≤ us i ∧ (n i:ℝ) < |f i (xs i)| :=
    large.mono fun _ hi => Classical.epsilon_spec hi
  obtain ⟨x, hx⟩ := h.exists_rep (large'.mono fun _ hi => hi.1)
  obtain ⟨k,hk⟩ := exists_nat_gt |F x|
  obtain ⟨i, hi, hk', hn'⟩ := (large'.and (((cont hx).abs.eventually_lt_const hk).and
    (hn.eventually (eventually_ge_atTop k)))).exists
  exact (hi.2.trans hk').not_ge (Nat.cast_le.mpr hn')
end ValCone
namespace Deg

structure Relaxed (U : Ultrafilter ι) (us : ∀ i, L i) (u : M)
    (R : (∀ i, L i) → M → Prop)
    (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop where
  relax : Relax U R d D
  cone : ValCone U us u R
  host : ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → x ≤ us i
  nonempty : ∃ x, D.Reg x
namespace Relaxed
variable (h : Relaxed U us u R d D)
include h

theorem exists_rep (ev : ∀ᶠ i in U, (d i).Reg (xs i)) : ∃ x, R xs x :=
  h.cone.exists_rep ((h.host.and ev).mono fun _ hi => hi.1 hi.2)

theorem le (hx : D.Reg x) : x ≤ u := by
  obtain ⟨xs, hxs⟩ := h.relax.upper hx
  exact h.cone.tgt hxs.rep

theorem feasible : D.Feasible :=
  ⟨h.nonempty, h.relax.bounded, u, fun _ => h.le⟩

theorem feasible_src : ∀ᶠ i in U, (d i).Feasible := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨xs, hxs⟩ := h.relax.upper hx
  obtain ⟨C, hC⟩ := h.relax.bdd
  filter_upwards [h.host, hxs.ev, hC] with i hi hx hc
  exact ⟨⟨xs i, hx⟩, ⟨C, hc⟩, us i, hi⟩

theorem congr {d' : ∀ i, Deg (L i) ℝ} {D' : Deg M ℝ}
    (e : ∀ᶠ i in U, (d i).Same (d' i)) (E : D.Same D') :
    Relaxed U us u R d' D' where
  relax := h.relax.congr e E
  cone := h.cone
  host := (h.host.and e).mono fun _ hi _ hx => hi.1 ((hi.2.iff _).mpr hx)
  nonempty := h.nonempty.imp fun _ => (E.iff _).mp
section Plus
variable {f : ∀ i, L i → ℝ} {F : M → ℝ}

theorem plus
    (bdd : ∃ c : ℝ, ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    Relaxed U us u R (fun i => (d i).plus (f i)) (D.plus F) :=
  ⟨h.relax.plus bdd cont, h.cone, h.host, h.nonempty⟩

theorem plus' [FreeUl U]
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x))) :
    Relaxed U us u R (fun i => (d i).plus (f i)) (D.plus F) := by
  obtain ⟨c, hc⟩ := h.cone.bounded_obs cont
  exact h.plus ⟨c, (h.host.and hc).mono fun _ hi _ hx =>
    le_of_abs_le (hi.2 _ (hi.1 hx))⟩ cont
end Plus

theorem restrict {p : ∀ i, L i → Prop} {P : M → Prop}
    (relax : Relax U R (fun i => (d i).restrict (p i)) (D.restrict P))
    (ne : ∃ x, D.Reg x ∧ P x) :
    Relaxed U us u R (fun i => (d i).restrict (p i)) (D.restrict P) :=
  ⟨relax, h.cone, h.host.mono fun _ hi _ hx => hi hx.1, ne⟩

theorem restrict_Icc [Strict M] (hlaw : ∀ᶠ i in U, (d i).Law)
    {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Relaxed U us u R (fun i => (d i).restrict (· ∈ Icc (ls i) (rs i)))
      (D.restrict (· ∈ Icc l r)) :=
  h.restrict (h.relax.restrict_Icc h.cone.repLat hlaw h.cone.le hl hr le)
    ⟨l, hl.reg, le_rfl, h.cone.le hl.rep hr.rep le⟩

theorem tendsto_score (hx : Recover U R d D xs x) (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).score (ts i) (xs i)) U (𝓝 (D.score t x)) :=
  hx.lim.sub (ht.mul (h.cone.tendsto_len_one hx.rep))

theorem lower_score (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (ht : Tendsto ts U (𝓝 t)) {bs : ι → ℝ} {b : ℝ} (hb : Tendsto bs U (𝓝 b))
    (le : ∀ᶠ i in U, bs i ≤ (d i).score (ts i) (xs i)) :
    D.Reg x ∧ b ≤ D.score t x ∧ (D.score t x ≤ b → Recover U R d D xs x) := by
  have hle := le.mono fun _ hi => le_sub_iff_add_le.mp hi
  have lim := hb.add (ht.mul (h.cone.tendsto_len_one hx))
  obtain ⟨hx', hb'⟩ := h.relax.lower_bound hx ev lim hle
  refine ⟨hx', le_sub_iff_add_le.mpr hb', fun he => ?_⟩
  rw [hb'.antisymm (sub_le_iff_le_add.mp he)] at lim
  exact h.relax.recover_of_ge hx ev lim hle
variable [∀ i, LenZero (L i)] [LenZero M]

theorem tendsto_H (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i)) U (𝓝 (D.H t)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x,hx,hw⟩ := h.feasible.lt_H_iff.mp hb
    obtain ⟨xs,hxs⟩ := h.relax.upper hx
    filter_upwards [(h.tendsto_score hxs ht).eventually_const_lt hw, hxs.ev, h.feasible_src]
      with i hw hx hi using hw.trans_le (hi.score_le_H _ hx)
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := exists_between hc
    by_contra hnot
    let xs i := Classical.epsilon fun x => (d i).Reg x ∧ b < (d i).score (ts i) x
    have hxs : ∀ᶠ i in U, (d i).Reg (xs i) ∧ b < (d i).score (ts i) (xs i) := by
      filter_upwards [h.feasible_src, Ultrafilter.eventually_not.mpr hnot] with i hi hn
      exact Classical.epsilon_spec (hi.lt_H_iff.mp (hbc.trans_le (not_lt.mp hn)))
    have ev := hxs.mono fun _ hi => hi.1
    obtain ⟨x,hx⟩ := h.exists_rep ev
    obtain ⟨hx',hb',-⟩ := h.lower_score hx ev ht tendsto_const_nhds (hxs.mono fun _ hi => hi.2.le)
    exact hb.not_ge (hb'.trans (h.feasible.score_le_H t hx'))

theorem near_iff (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).H (ts i) - (d i).score (ts i) (xs i)) U (𝓝 0) ↔
    Recover U R d D xs x ∧ D.Opt t x := by
  constructor
  · intro hnear
    have lim := (h.tendsto_H ht).sub hnear
    simp only [sub_zero, sub_sub_cancel] at lim
    obtain ⟨hx',hle,hrec⟩ := h.lower_score hx ev ht lim (.of_forall fun _ => le_rfl)
    have hge := h.feasible.score_le_H t hx'
    exact ⟨hrec hge, hx', hge.antisymm hle⟩
  · rintro ⟨hrec,-,he⟩
    have lim := (h.tendsto_H ht).sub (h.tendsto_score hrec ht)
    rwa [he, sub_self] at lim

theorem opt (hx : R xs x) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, (d i).Opt (ts i) (xs i)) :
    Recover U R d D xs x ∧ D.Opt t x :=
  (h.near_iff hx (hopt.mono fun _ hi => hi.1) ht).mp
    (tendsto_const_nhds.congr' (hopt.mono fun _ hi => (sub_eq_zero.mpr hi.2.symm).symm))
end Relaxed
end Deg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Filter Topology
variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop} {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M}

theorem recover_plus {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (lim : R xs x → Tendsto (fun i => f i (xs i)) l (𝓝 (F x))) :
    Recover l R (fun i => (d i).plus (f i)) (D.plus F) xs x ↔ Recover l R d D xs x := by
  constructor
  · intro h
    refine ⟨h.rep, h.reg, h.ev, ?_⟩
    simpa only [plus, add_sub_cancel_right] using h.lim.sub (lim h.rep)
  · exact fun h => ⟨h.rep, h.reg, h.ev, h.lim.add (lim h.rep)⟩

theorem Recover.of_restrict {p : ∀ i, L i → Prop} {P : M → Prop}
    (h : Recover l R (fun i => (d i).restrict (p i)) (D.restrict P) xs x) :
    Recover l R d D xs x :=
  ⟨h.rep, h.reg.1, h.ev.mono fun _ hi => hi.1, h.lim⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
end

-- C09.Relax.Slope.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set
variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}
namespace Deg
section Cone
variable [LenZero M] [PseudoMetricSpace M] [DistRank M]

theorem FullOn.deg_le_cone (h : D.FullOn u) (hx : D.Reg x) {y : M} (hy : D.Reg y) (t : ℝ) :
    D.deg y ≤ D.deg x + ((D.seg ⊥ x).put (-t) + (D.seg x u).call t) + t * d1 x y := by
  rw [(h.left hx).put, (h.right hx).call]
  have hl := (h.left hx).score_le ⟨h.inf hx hy, bot_le, inf_le_left⟩ (-t)
  have hr := (h.right hx).score_le ⟨h.sup hx hy, le_sup_left,
    sup_le (h.le hx) (h.le hy)⟩ t
  rw [d1_eq_sub]
  unfold score at hl hr ⊢
  linear_combination hl + hr + h.supermod hx hy
end Cone
section Def
variable [∀ i, TopologicalSpace (L i)] [TopologicalSpace M]

structure FullRelax (U : Ultrafilter ι) (us : ∀ i, L i) (u : M)
    (R : (∀ i, L i) → M → Prop)
    (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop extends Relaxed U us u R d D where
  src : ∀ᶠ i in U, (d i).FullOn (us i)
  tgt : D.FullOn u
  recover_top : Recover U R d D us u

theorem Relax.of_recover_top
    (h : Relax U R d D) (hc : ValCone U us u R)
    (hs : ∀ᶠ i in U, (d i).FullOn (us i)) (ht : D.FullOn u)
    (hr : Recover U R d D us u) :
    FullRelax U us u R d D :=
  ⟨⟨h,hc,hs.mono fun _ hi _ => hi.le,u,ht.top⟩,hs,ht,hr⟩
variable (h : FullRelax U us u R d D)
include h

theorem FullRelax.recover_bot : Recover U R d D ⊥ ⊥ where
  rep := h.cone.bot
  reg := h.tgt.bot
  ev := h.src.mono fun _ hi => hi.bot
  lim := by
    rw [h.tgt.deg_bot]
    exact tendsto_const_nhds.congr' (h.src.mono fun _ hi => hi.deg_bot.symm)

theorem FullRelax.law : ∀ᶠ i in U, (d i).Law :=
  h.src.mono fun _ hi => hi.toLaw

theorem FullRelax.onSeg [Strict M]
    {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Relaxed U us u R (fun i => (d i).onSeg (ls i) (rs i)) (D.onSeg l r) :=
  h.restrict_Icc h.law hl hr le

theorem FullRelax.plus_full {f : ∀ i, L i → ℝ} {F : M → ℝ}
    (bdd : ∃ c : ℝ, ∀ᶠ i in U, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, R xs x → Tendsto (fun i => f i (xs i)) U (𝓝 (F x)))
    (hs : ∀ᶠ i in U, ((d i).plus (f i)).FullOn (us i))
    (ht : (D.plus F).FullOn u) :
    FullRelax U us u R (fun i => (d i).plus (f i)) (D.plus F) :=
  ⟨h.plus bdd cont, hs, ht, (recover_plus cont).mpr h.recover_top⟩
end Def
variable [∀ i, LenZero (L i)] [∀ i, PseudoMetricSpace (L i)] [∀ i, DistRank (L i)]

theorem relaxBdd_of_ui {l : Filter ι} (hs : ∀ᶠ i in l, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) l) : RelaxBdd l d := by
  obtain ⟨c,hc⟩ := ui.call 0
  refine ⟨c, ?_⟩
  filter_upwards [hs,hc] with i hi hci
  intro x hx
  rw [hi.call] at hci
  simpa only [score_zero] using (hi.score_le_H 0 hx).trans hci
namespace Relax
variable (h : Relax U R d D) (hc : ValCone U us u R)
    (hs : ∀ᶠ i in U, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) U)
include h hc hs

theorem recover_of_ui (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (left : SLaw.UI (fun i => (d i).seg ⊥ (xs i)) U)
    (right : SLaw.UI (fun i => (d i).seg (xs i) (us i)) U) :
    Recover U R d D xs x := by
  obtain ⟨a,ha⟩ := left.ultralimit
  obtain ⟨b,hb⟩ := right.ultralimit
  have hd : Tendsto (fun i => (d i).deg (xs i)) U (𝓝 a.moment) := by
    refine ha.slMoment.congr' ?_
    filter_upwards [hs, ev] with i hi hi' using
      (hi.left hi').moment.trans (by rw [hi.deg_bot, sub_zero])
  obtain ⟨hx',hle⟩ := h.lower hx ev hd
  suffices D.deg x ≤ a.moment from
    ⟨hx,hx',ev,(hle.antisymm this) ▸ hd⟩
  obtain ⟨ys, hy⟩ := h.upper hx'
  have hxy : Tendsto (fun i => d1 (xs i) (ys i)) U (𝓝 0) := by
    simpa only [one_mul, d1_self] using hc.tendsto_d1 hx hy.rep
  have hcone (t : ℝ) : D.deg x ≤ a.moment + (a.put (-t) + b.call t) := by
    have lim := (hd.add ((ha.slPut (-t)).add (hb.slCall t))).add (hxy.const_mul t)
    rw [mul_zero, add_zero] at lim
    apply le_of_tendsto_of_tendsto hy.lim lim
    filter_upwards [hs,ev,hy.ev] with i hi hi' hy' using hi.deg_le_cone hi' hy' t
  simpa only [add_zero] using ge_of_tendsto ((a.put_neg_tail.add b.call_tail).const_add a.moment)
    (.of_forall hcone)
include ui

theorem recover_top_of_ui : Recover U R d D us u :=
  h.recover_of_ui hc hs hc.top (hs.mono fun _ hi => hi.top)
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.top).symm))

theorem recover_bot_of_ui : Recover U R d D ⊥ ⊥ :=
  h.recover_of_ui hc hs hc.bot (hs.mono fun _ hi => hi.bot)
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.bot).symm))
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))

theorem fullRelax [TopologicalSpace M] (ht : D.FullOn u) :
    FullRelax U us u R d D :=
  h.of_recover_top hc hs ht (h.recover_top_of_ui hc hs ui)

theorem fullRelax' [MetricSpace M] [DistRank M] [FreeUl U] :
    FullRelax U us u R d D := by
  refine h.fullRelax hc hs ui ?_
  exact {
    toGood := h.good hc DistRank.eq (hs.mono fun _ hi => hi.toLaw) (h.recover_bot_of_ui hc hs ui)
    top := (h.recover_top_of_ui hc hs ui).reg
    le := fun hx => by
      obtain ⟨xs,hxs⟩ := h.upper hx
      exact hc.tgt hxs.rep
  }
end Relax

theorem fullRelax_relax [MetricSpace M] [DistRank M] [FreeUl U]
    (hc : ValCone U us u R) (hs : ∀ᶠ i in U, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) U) :
    FullRelax U us u R d (relax U R d) :=
  ((relaxBdd_of_ui hs ui).relax hc DistRank.eq).fullRelax' hc hs ui
namespace FullRelax
variable [LenZero M] [PseudoMetricSpace M] [DistRank M]
variable (h : FullRelax U us u R d D)
include h

theorem tendsto_slope : Tendsto (fun i => (d i).slope) U (𝓝 D.slope) := by
  refine SLaw.tendsto_iff.mpr ⟨fun t => ?_, fun t => ?_⟩
  · rw [h.tgt.call]
    exact (h.tendsto_H tendsto_const_nhds).congr'
      (h.src.mono fun _ hi => (hi.call t).symm)
  · rw [h.tgt.put]
    exact ((h.tendsto_H tendsto_const_nhds).sub
      (h.tendsto_score h.recover_top tendsto_const_nhds)).congr'
      (h.src.mono fun _ hi => (hi.put t).symm)

theorem ui : SLaw.UI (fun i => (d i).slope) U :=
  SLaw.UI.of_tendsto h.tendsto_slope
variable [Strict M]

theorem tendsto_seg {ls rs : ∀ i, L i} {l r : M}
    (hl : Recover U R d D ls l) (hr : Recover U R d D rs r)
    (le : ∀ᶠ i in U, ls i ≤ rs i) :
    Tendsto (fun i => (d i).seg (ls i) (rs i)) U (𝓝 (D.seg l r)) := by
  have tgt := h.tgt.segment hl.reg hr.reg (h.cone.le hl.rep hr.rep le)
  have src : ∀ᶠ i in U, (d i).Segment (ls i) (rs i) := by
    filter_upwards [h.src, hl.ev, hr.ev, le] with i hi hl hr hle using hi.segment hl hr hle
  have rlx := h.onSeg hl hr le
  refine SLaw.tendsto_iff.mpr ⟨fun t => ?_, fun t => ?_⟩
  · rw [tgt.call]
    exact ((rlx.tendsto_H tendsto_const_nhds).sub (h.tendsto_score hl tendsto_const_nhds)).congr'
      (src.mono fun _ hi => (hi.call t).symm)
  · rw [tgt.put]
    exact ((rlx.tendsto_H tendsto_const_nhds).sub (h.tendsto_score hr tendsto_const_nhds)).congr'
      (src.mono fun _ hi => (hi.put t).symm)

theorem recover_iff :
    Recover U R d D xs x ↔
      R xs x ∧ (∀ᶠ i in U, (d i).Reg (xs i)) ∧
      SLaw.UI (fun i => (d i).seg ⊥ (xs i)) U ∧
      SLaw.UI (fun i => (d i).seg (xs i) (us i)) U :=
  ⟨fun hx => ⟨hx.rep, hx.ev,
    SLaw.UI.of_tendsto (h.tendsto_seg h.recover_bot hx (.of_forall fun _ => bot_le)),
    SLaw.UI.of_tendsto (h.tendsto_seg hx h.recover_top (h.cone.src hx.rep))⟩,
   fun ⟨hx,ev,l,r⟩ => h.relax.recover_of_ui h.cone h.src hx ev l r⟩
end FullRelax
end Deg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C09.Relax.Pressure.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Pens
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {ι κ κ' : Type*} {L : ι → Type*} {M : Type*}
variable {l : Filter ι} {R : (∀ i, L i) → M → Prop}
variable {ps : ∀ i, Pens κ (L i)} {p : Pens κ M}
variable {qs : ∀ i, Pens κ' (L i)} {q : Pens κ' M}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}
namespace Pens

structure Pass (l : Filter ι) (R : (∀ i, L i) → M → Prop)
    (ps : ∀ i, Pens κ (L i)) (p : Pens κ M) : Prop where
  w (k) : Tendsto (fun i => (ps i).w k) l (𝓝 (p.w k))
  tgt (k) : R (fun i => (ps i).tgt k) (p.tgt k)
namespace Pass

theorem empty : Pass l R (fun _ => .empty) .empty :=
  ⟨fun k => k.elim, fun k => k.elim⟩

theorem single (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => .single (ts i) (xs i)) (.single t x) :=
  ⟨fun _ => ht, fun _ => hx⟩
variable (hp : Pass l R ps p)
include hp

theorem nonneg [l.NeBot] (hw : ∀ᶠ i in l, (ps i).Nonneg) : p.Nonneg :=
  fun k => ge_of_tendsto (hp.w k) (hw.mono fun _ hi => hi k)

theorem mass [Fintype κ] : Tendsto (fun i => (ps i).mass) l (𝓝 p.mass) :=
  tendsto_finsetSum _ fun k _ => hp.w k

theorem append (hq : Pass l R qs q) :
    Pass l R (fun i => (ps i).append (qs i)) (p.append q) where
  w
    | .inl k => hp.w k
    | .inr k => hq.w k
  tgt
    | .inl k => hp.tgt k
    | .inr k => hq.tgt k

theorem push (ht : Tendsto ts l (𝓝 t)) (hx : R xs x) :
    Pass l R (fun i => (ps i).push (ts i) (xs i)) (p.push t x) :=
  hp.append (.single ht hx)

theorem scale (ht : Tendsto ts l (𝓝 t)) :
    Pass l R (fun i => (ps i).scale (ts i)) (p.scale t) :=
  ⟨fun k => ht.mul (hp.w k), hp.tgt⟩

theorem reindex (g : κ' → κ) :
    Pass l R (fun i => (ps i).reindex g) (p.reindex g) :=
  ⟨fun k => hp.w (g k), fun k => hp.tgt (g k)⟩

theorem map {L' : ι → Type*} {M' : Type*} {R' : (∀ i, L' i) → M' → Prop}
    {f : ∀ i, L i → L' i} {F : M → M'}
    (h : ∀ ⦃xs x⦄, R xs x → R' (fun i => f i (xs i)) (F x)) :
    Pass l R' (fun i => (ps i).map (f i)) (p.map F) :=
  ⟨hp.w, fun k => h (hp.tgt k)⟩
end Pass
end Pens
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable [Fintype κ]
namespace Pens.Pass
variable (hp : Pens.Pass l R ps p)
include hp

theorem loss (h : ValCone l us u R) (hx : R xs x) :
    Tendsto (fun i => (ps i).loss (xs i)) l (𝓝 (p.loss x)) :=
  tendsto_finsetSum _ fun k _ =>
    (hp.w k).mul ((h.tendsto_len_one hx).sub (h.tendsto_len_one (h.inf hx (hp.tgt k))))

theorem loss_bdd (h : ValCone l us u R) :
    ∃ c : ℝ, ∀ᶠ i in l, ∀ x, x ≤ us i → |(ps i).loss x| ≤ c := by
  let b i := (∑ k, |(ps i).w k|) * (len (us i) - len (⊥ : L i))
  have hb : Tendsto b l (𝓝 ((∑ k, |p.w k|) * (len u - len (⊥ : M)))) :=
    (tendsto_finsetSum _ fun k _ => (hp.w k).abs).mul
      ((h.tendsto_len_one h.top).sub (h.tendsto_len_one h.bot))
  obtain ⟨c, hc⟩ := hb.isBoundedUnder_le
  change ∀ᶠ i in l, b i ≤ c at hc
  refine ⟨c, hc.mono fun i hi x hx => le_trans ?_ hi⟩
  exact (ps i).abs_loss_le x fun _ => sub_le_sub (len_mono hx) (len_mono bot_le)
end Pens.Pass
namespace Deg

theorem recover_penalize_iff (h : ValCone l us u R) (hp : Pens.Pass l R ps p) :
    Recover l R (fun i => (d i).penalize (ps i)) (D.penalize p) xs x ↔
    Recover l R d D xs x :=
  recover_plus (f := fun i y => -(ps i).loss y) (F := fun y => -p.loss y)
    (fun hx => (hp.loss h hx).neg)
namespace Relaxed
variable (h : Relaxed U us u R d D)
include h

theorem penalize (hp : Pens.Pass U R ps p) :
    Relaxed U us u R (fun i => (d i).penalize (ps i)) (D.penalize p) := by
  refine h.plus (f := fun i y => -(ps i).loss y) (F := fun y => -p.loss y)
    ?_ (fun hx => (hp.loss h.cone hx).neg)
  obtain ⟨c, hc⟩ := hp.loss_bdd h.cone
  refine ⟨c, ?_⟩
  filter_upwards [hc, h.host] with i hc hi
  exact fun x hx => (neg_le_abs _).trans (hc x (hi hx))

theorem tendsto_pObj (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : Recover U R d D xs x) :
    Tendsto (fun i => (d i).pObj (ps i) (ts i) (xs i)) U (𝓝 (D.pObj p t x)) :=
  (hx.lim.add (ht.mul (h.cone.tendsto_len_one hx.rep))).sub (hp.loss h.cone hx.rep)
variable [∀ i, LenZero (L i)] [LenZero M]

theorem tendsto_P (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => (d i).P (ps i) (ts i)) U (𝓝 (D.P p t)) :=
  (h.penalize hp).tendsto_H ht.neg

theorem tendsto_pinCost {ss : ι → ℝ} {s : ℝ}
    (hx : R xs x) (ht : Tendsto ts U (𝓝 t)) (hs : Tendsto ss U (𝓝 s)) :
    Tendsto (fun i => (d i).pinCost (xs i) (ts i) (ss i)) U (𝓝 (D.pinCost x t s)) :=
  (ht.mul (h.cone.tendsto_len_one hx)).sub
    (h.tendsto_P (.single (ht.add hs) hx) ht)

theorem popt (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : R xs x) (hopt : ∀ᶠ i in U, (d i).POpt (ps i) (ts i) (xs i)) :
    Recover U R d D xs x ∧ D.POpt p t x := by
  obtain ⟨r,o⟩ := (h.penalize hp).opt hx ht.neg
    (hopt.mono fun _ hi => (popt_iff_opt _ _).mp hi)
  exact ⟨(recover_penalize_iff h.cone hp).mp r, (popt_iff_opt _ _).mpr o⟩

theorem pnear_iff (hp : Pens.Pass U R ps p) (ht : Tendsto ts U (𝓝 t))
    (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i)) :
    Tendsto (fun i => (d i).P (ps i) (ts i) - (d i).pObj (ps i) (ts i) (xs i)) U (𝓝 0) ↔
    Recover U R d D xs x ∧ D.POpt p t x := by
  simp_rw [pObj_eq_score]
  rw [← recover_penalize_iff h.cone hp, popt_iff_opt]
  exact (h.penalize hp).near_iff hx ev ht.neg
end Relaxed

theorem FullRelax.penalize_full
    [∀ i, TopologicalSpace (L i)] [∀ i, ContinuousInf (L i)] [∀ i, ContinuousLen (L i)]
    [TopologicalSpace M] [ContinuousInf M] [ContinuousLen M]
    (h : FullRelax U us u R d D) (hp : Pens.Pass U R ps p)
    (nonneg : ∀ᶠ i in U, (ps i).Nonneg) :
    FullRelax U us u R (fun i => (d i).penalize (ps i)) (D.penalize p) :=
  ⟨h.penalize hp, (h.src.and nonneg).mono fun _ hi => hi.1.penalize hi.2,
    h.tgt.penalize (hp.nonneg nonneg),
    (recover_penalize_iff h.cone hp).mpr h.recover_top⟩
end Deg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C04.Lift.LinkCone.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι] [UPTheory]
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {D : Sheet} [D.Length] {F : (UP U C).Map D} [F.PP] [F.LengthPreserving]
variable (l : F.UPLink)

theorem valCone : ValCone U (fun i => (l.src i).full) l.tgt.full l.Cut where
  bot := Cut.bot l
  top := Cut.full l
  src := Cut.host
  tgt := Cut.le_full
  sup := Cut.sup
  inf := Cut.inf
  exists_rep h := ⟨_, l.cut_self h⟩
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_len h := by simpa only [one_mul] using h.len
variable [D.Complete]

def rankCone :
    RankCone U (fun i => Iic (l.src i).full) (Iic l.tgt.full) where
  lim x := ⟨l.cut (fun i => (x i).val),
    l.valCone.tgt ⟨.of_forall fun i => (x i).property, rfl⟩⟩
  nonneg := l.valCone.nonneg
  tendsto_len x := l.valCone.tendsto_len ⟨.of_forall fun i => (x i).property, rfl⟩
  lim_bot := Subtype.ext l.valCone.bot.eq
  lim_top := Subtype.ext l.valCone.top.eq
  lim_inf x y := Subtype.ext (l.valCone.inf
    ⟨.of_forall fun i => (x i).property, rfl⟩ ⟨.of_forall fun i => (y i).property, rfl⟩).eq
  lim_sup x y := Subtype.ext (l.valCone.sup
    ⟨.of_forall fun i => (x i).property, rfl⟩ ⟨.of_forall fun i => (y i).property, rfl⟩).eq

theorem cut_rankCone (x : ∀ i, Iic (l.src i).full) :
    l.Cut (fun i => (x i).val) (l.rankCone.lim x).val :=
  ⟨.of_forall fun i => (x i).property, rfl⟩

theorem rankCone_surjective [F.CutSurj] : Function.Surjective l.rankCone.lim := by
  intro x
  obtain ⟨a, ha, hx⟩ := l.cut_surj_all x.property
  exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext hx.eq⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- C03.Limit.Relax.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter Topology
variable {ι : Type*}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem ValCone.congr_host
    {L : ι → Type*} {M : Type*}
    [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M] [Strict M]
    {l : Filter ι} [l.NeBot] {s s' : ∀ i, L i} {t : M}
    {R : (∀ i, L i) → M → Prop} {r : ι → ℝ}
    (h : ValCone l s t R r) (e : ∀ᶠ i in l, s i = s' i) :
    ValCone l s' t R r :=
  { h with
    top := h.congr h.top e
    src := fun hx => ((h.src hx).and e).mono fun _ hi => hi.1.trans_eq hi.2
    exists_rep := fun hx =>
      h.exists_rep ((hx.and e).mono fun _ hi => hi.1.trans_eq hi.2.symm) }
namespace Coh.Ultra.BLink
open Sheet
variable [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable (a : L.BLink)
variable {xs ys zs : ∀ i, (W i).G.Cut} {x y z : V.G.Cut}
variable {ts : ι → ℝ} {t : ℝ}

theorem valCone : ValCone U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut := by
  rw [a.eta_tgt]
  exact a.g.valCone.congr_host (a.eta_src.mono fun _ hi => congrArg _ hi.symm)

theorem relaxed : Deg.Relaxed U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  ⟨a.relax, a.valCone, .of_forall fun i X h => (show (W i).Reg _ X from h).le,
    ⊥, a.bundle_tgt.law.bot⟩

theorem ev_law : ∀ᶠ i in U, ((W i).D (a.src i)).Law :=
  a.bundle_src.mono fun _ hi => hi.law

variable {a} in
theorem Recover.recovers (h : a.Recover xs x) :
    Deg.Recover U a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) xs x :=
  a.recover_iff.mp h

theorem lower_bound (hx : a.g.Cut xs x) (ev : ∀ᶠ i in U, (W i).Reg (a.src i) (xs i))
    (ht : Tendsto ts U (𝓝 t)) (le : ∀ᶠ i in U, ts i ≤ (W i).deg (a.src i) (xs i)) :
    V.Reg a.tgt x ∧ t ≤ V.deg a.tgt x :=
  a.relax.lower_bound hx ev ht le

theorem recover_of_ge (hx : a.g.Cut xs x) (ev : ∀ᶠ i in U, (W i).Reg (a.src i) (xs i))
    (ht : Tendsto ts U (𝓝 (V.deg a.tgt x)))
    (le : ∀ᶠ i in U, ts i ≤ (W i).deg (a.src i) (xs i)) :
    a.Recover xs x :=
  a.recover_iff.mpr (a.relax.recover_of_ge hx ev ht le)

theorem recover_bot : a.Recover ⊥ ⊥ := by
  apply a.recover_iff.mpr
  refine ⟨a.valCone.bot, a.bundle_tgt.law.bot, a.ev_law.mono (fun _ hi => hi.bot), ?_⟩
  rw [a.bundle_tgt.law.deg_bot]
  exact tendsto_const_nhds.congr' (a.ev_law.mono fun _ hi => hi.deg_bot.symm)

theorem tendsto_H (ht : Tendsto ts U (𝓝 t)) :
    Tendsto (fun i => ((W i).D (a.src i)).H (ts i)) U (𝓝 ((V.D a.tgt).H t)) :=
  a.relaxed.tendsto_H ht

theorem opt (hx : a.g.Cut xs x) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, ((W i).D (a.src i)).Opt (ts i) (xs i)) :
    a.Recover xs x ∧ (V.D a.tgt).Opt t x :=
  (a.relaxed.opt hx ht hopt).imp_left a.recover_iff.mpr
namespace Recover
variable {a}

theorem lattice (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : V.deg a.tgt (x ⊓ y) + V.deg a.tgt (x ⊔ y) ≤ V.deg a.tgt x + V.deg a.tgt y) :
    a.Recover (xs ⊓ ys) (x ⊓ y) ∧ a.Recover (xs ⊔ ys) (x ⊔ y) :=
  ((a.relax.supermod a.valCone.repLat a.ev_law hx.recovers hy.recovers).2.2.2 le).imp
    a.recover_iff.mpr a.recover_iff.mpr

theorem inf_sup (hx : a.Recover xs x) (hy : a.Recover ys y) (le : x ≤ y) :
    a.Recover (xs ⊓ ys) x ∧ a.Recover (xs ⊔ ys) y :=
  (a.relax.recover_inf_sup a.valCone.repLat a.ev_law hx.recovers hy.recovers le).imp
    a.recover_iff.mpr a.recover_iff.mpr

theorem between (hx : a.Recover xs x) (hy : a.Recover ys y)
    (hz : V.Reg a.tgt z) (xz : x ≤ z) (zy : z ≤ y) :
    ∃ zs, a.Recover zs z ∧ ∀ i, xs i ≤ ys i → xs i ≤ zs i ∧ zs i ≤ ys i := by
  obtain ⟨zs,hzs,l⟩ := a.relax.recover_between a.valCone.repLat a.ev_law
    hx.recovers hy.recovers hz xz zy
  exact ⟨zs,a.recover_iff.mpr hzs,l⟩

theorem onSeg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : ∀ᶠ i in U, xs i ≤ ys i) :
    Deg.Relaxed U (fun i => ((W i).η.ob (a.src i)).full) (V.η.ob a.tgt).full a.g.Cut
      (fun i => ((W i).D (a.src i)).onSeg (xs i) (ys i))
      ((V.D a.tgt).onSeg x y) :=
  a.relaxed.restrict_Icc a.ev_law hx.recovers hy.recovers le

theorem opt_onSeg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (hz : a.g.Cut zs z) (ht : Tendsto ts U (𝓝 t))
    (hopt : ∀ᶠ i in U, (((W i).D (a.src i)).onSeg (xs i) (ys i)).Opt (ts i) (zs i)) :
    a.Recover zs z ∧ ((V.D a.tgt).onSeg x y).Opt t z := by
  have le : ∀ᶠ i in U, xs i ≤ ys i := hopt.mono fun _ h => h.1.2.1.trans h.1.2.2
  obtain ⟨hz, opt⟩ := (hx.onSeg hy le).opt hz ht hopt
  exact ⟨a.recover_iff.mpr hz.of_restrict, opt⟩
end Recover
variable [∀ i, (W i).Metric] [V.Metric]

theorem fullRelax : Deg.FullRelax U (fun i => ((W i).η.ob (a.src i)).full)
    (V.η.ob a.tgt).full a.g.Cut (fun i => (W i).D (a.src i)) (V.D a.tgt) :=
  a.relax.fullRelax a.valCone (a.bundle_src.mono fun _ hi => hi.fullOn)
    a.adm.ui a.bundle_tgt.fullOn

theorem recover_full :
    a.Recover (fun i => ((W i).η.ob (a.src i)).full) (V.η.ob a.tgt).full :=
  a.recover_iff.mpr a.fullRelax.recover_top
variable {a}

theorem Recover.tendsto_seg (hx : a.Recover xs x) (hy : a.Recover ys y)
    (le : ∀ᶠ i in U, xs i ≤ ys i) :
    Tendsto (fun i => ((W i).D (a.src i)).seg (xs i) (ys i))
      U (𝓝 ((V.D a.tgt).seg x y)) :=
  a.fullRelax.tendsto_seg hx.recovers hy.recovers le

variable (a) in
theorem recover_iff_ui :
    a.Recover xs x ↔ a.g.Cut xs x ∧ (∀ᶠ i in U, (W i).Reg (a.src i) (xs i)) ∧
      SLaw.UI (fun i => ((W i).D (a.src i)).seg ⊥ (xs i)) U ∧
      SLaw.UI (fun i => ((W i).D (a.src i)).seg (xs i) ((W i).η.ob (a.src i)).full) U :=
  a.recover_iff.trans a.fullRelax.recover_iff
end Coh.Ultra.BLink
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C03.Limit.DiagProof.lean
section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
noncomputable section
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V Z : Coh}
variable [∀ i, (W i).Core] [V.Core] [Z.Core]
variable (L : Ultra U W V) (F : ∀ i, Z.Strong (W i))

omit [V.Core] in
theorem exists_generic :
    ∃ g : Z.G.Map V.G, ∃ _ : g.Total, ∃ _ : g.PP, ∃ _ : g.Sym, ∃ _ : g.Strict,
      ∃ l, L.DiagLaw F g l := by
  let H := UP.constant L.g (fun i => (F i).g)
  obtain ⟨s,hs,-⟩ := H.exists_strict_section (fun _ => True)
    (Shape.Closed.top _) (fun X => ⟨H.link X, by exact Map.src_link H ((Map.comp_dom L.g (Sheet.Map.comp (UP.map U fun i => (F i).g) (UP.diag U Z.G)) X).mpr ⟨(Map.comp_dom (UP.map U fun i => (F i).g) (UP.diag U Z.G) X).mpr ⟨Map.dom_all (UP.diag U Z.G) X, Map.dom_all (UP.map U fun i => (F i).g) ((UP.diag U Z.G).ob X)⟩, Map.dom_all L.g ((Sheet.Map.comp (UP.map U fun i => (F i).g) (UP.diag U Z.G)).ob X)⟩), trivial⟩)
  refine ⟨s.replace,inferInstance,inferInstance,inferInstance,s.strict hs,
    fun X => UP.constantLink (s.l X), ?_⟩
  have d := H.dom_all
  have src : ∀ X, (s.l X).src = X := fun X => s.src (d X)
  constructor
  · intro X
    rw [UP.src_constantLink,src]
  · intro; rfl
  · intro X Y f hf
    rw [s.replace_arr hf (d _) (d _)]
    exact UP.constantLink_arr _ _ (by rw [src,src]; exact hf)
  · intro X A ha
    rw [s.replace_cut (d _) ha]
    exact UP.constantLink_cut _ (by rw [src]; exact ha)
  · rw [hs.one, UP.constantLink_one]
  · intro X Y
    rw [hs.mul X Y (d _) (d _), UP.constantLink_mul]
  · intro X Y
    rw [hs.plus X Y (d _) (d _), UP.constantLink_plus]

def relation (l : Z.G.Ob → L.g.UPLink) (A : Z.C.Ob) (B : V.C.Ob) : Prop :=
  Z.Bundle A ∧ L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) B
namespace DiagLaw
variable {L F} {g : Z.G.Map V.G} [g.Total] [g.PP] [g.Sym] [g.Strict]
  {l : Z.G.Ob → L.g.UPLink} (h : L.DiagLaw F g l)
include h

omit [V.Core] [g.Total] [g.Sym] [g.Strict] in
theorem exists_relation {A} (ha : Z.Bundle A) : ∃ B, L.relation F l A B := by
  have a : Adm U W (fun i => (F i).c.ob A) :=
    ⟨.of_forall (fun i => (F i).bundle ha),
     (SLaw.UI.const _ _).congr (.of_forall fun i => ((F i).slope ha).symm)⟩
  obtain ⟨B,b⟩ := L.passLaw.exists_pass a (l (Z.η.ob A)) (by
    rw [h.src]
    exact .of_forall fun i => (F i).eta_ob _)
  exact ⟨B,ha,b⟩

omit [V.Core] in
theorem builder : Strong.Builder Z V g (L.relation F l) where
  rk X := by
    have t := (l X).rk
    rw [h.tgt,h.src] at t
    exact tendsto_nhds_unique (t.congr (fun i => (F i).g.rk_ob ((F i).g.dom_all X)))
      tendsto_const_nhds
  bundle r := ⟨r.1, (L.passLaw.typed r.2).2.2.1⟩
  η r := (L.passLaw.typed r.2).2.2.2.trans (h.tgt _)
  one := by
    refine ⟨Z.bundle_one, ?_⟩
    simp only [Sheet.Map.ob_one,h.one]
    exact L.passLaw.pass_one
  mul r s := by
    refine ⟨r.1.mul s.1, ?_⟩
    simp only [Sheet.Map.ob_mulT,h.mul]
    exact L.passLaw.pass_mul r.2 s.2
  plus r s := by
    refine ⟨r.1.plus s.1, ?_⟩
    simp only [Sheet.Map.ob_plusT,h.plus]
    exact L.passLaw.pass_plus r.2 s.2
  ess {A} ha := by
    obtain ⟨B,r⟩ := h.exists_relation ha
    exact ⟨A,B,A.id,r,⟨rfl,rfl⟩,A.iso_id⟩
  P_fin r _ p t nn le := by
    let a : L.BLink := ⟨_,_,_,r.2⟩
    have k : Pens.Pass U a.g.Cut (fun i => p.map (F i).g.cut) (p.map g.cut) :=
      ⟨fun _ => tendsto_const_nhds, fun j => h.cut (le j)⟩
    exact tendsto_nhds_unique ((a.relaxed.tendsto_P k tendsto_const_nhds).congr
      (fun i => (F i).P_fin r.1 p t nn le)) tendsto_const_nhds

theorem exists_diag [Strong.BuildTheory] :
    ∃ D : L.Diag F, D.Over g ∧ D.link = l := by
  obtain ⟨M,m,e⟩ := Strong.BuildTheory.build h.builder
  have passes {A} (ha : Z.Bundle A) :
      L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (M.c.ob A) := by
    obtain ⟨_,r⟩ := h.exists_relation ha
    rw [e r]
    exact r.2
  let D : L.Diag F := ⟨M.changeG g m,l,h,passes⟩
  exact ⟨D,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,D.l_eq_link.symm⟩
end DiagLaw
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Limit

theorem diagTheory [Strong.BuildTheory] : DiagTheory where
  nonempty L F := by
    obtain ⟨_,_,_,_,_,_,h⟩ := L.exists_generic F
    exact ⟨h.exists_diag.choose⟩
  givenH _ := fun h => h.exists_diag
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Limit
end

-- Cat.UP.LinkSelect.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
variable {x : D.Ob} {P : F.UPLink → Prop}

def pick (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink := h.choose

theorem pick_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) :
    (pick h).src = X ∧ (pick h).tgt = x ∧ P (pick h) := h.choose_spec

def select (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink where
  src := X
  tgt := x
  fits := (pick_spec h).1 ▸ (pick h).fits
  dom := (pick_spec h).1 ▸ (pick h).dom
  iso := (pick h).iso
  iso_on := by
    have t := (pick h).iso_on
    rw [(pick_spec h).1, (pick_spec h).2.1] at t
    exact t
  isIso := (pick h).isIso

theorem select_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) :
    P (select h) := by
  have e : pick h = select h := ext (pick_spec h).1 rfl
  rw [← e]
  exact (pick_spec h).2.2
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- Cat.UP.LinkSub.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
open Ob Sheet.Arr
variable [F.Total] [F.PP]

theorem exists_mono (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), (Sheet.Arr.On (f i) (X i) (l.src i)))
    (ha : (Sheet.Arr.On a x l.tgt))
    (ef : ∀ᶠ i in (U : Filter _), (f i).Mono) (ea : a.Mono)
    (im : l.cut (fun i => (f i).im) = a.im) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ m.Arr l f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on hx l.fits hf
  have onF : (Sheet.Arr.On (UP.arr U f) (UP.ob U X) l.toLink.src) := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.im, UP.cut_im fits] at im
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_mono onF.tgt ha.tgt (UP.arr_mono fits ef) ea
    im (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.src).symm, rfl, t.trans ha.src, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e

theorem exists_epi (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), (Sheet.Arr.On (f i) (l.src i) (X i)))
    (ha : (Sheet.Arr.On a l.tgt x))
    (ef : ∀ᶠ i in (U : Filter _), (f i).Epi) (ea : a.Epi)
    (ker : l.cut (fun i => (f i).ker) = a.ker) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ l.Arr m f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_le)
  have fits := FitsArr.of_on l.fits hx hf
  have onF : (Sheet.Arr.On (UP.arr U f) l.toLink.src (UP.ob U X)) := UP.arr_on hf
  rw [l.cut_eq_of_fits fits.ker, UP.cut_ker fits] at ker
  obtain ⟨m,s,t,e⟩ := l.toLink.exists_link_epi onF.src ha.src (UP.arr_epi fits ef) ea
    ker (F.dom_all _)
  refine ⟨ofLink m hx (s.trans onF.tgt).symm, rfl, t.trans ha.tgt, arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact e
section
variable [∀ i, (C i).Reg] [D.Reg]

theorem exists_sub (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).sub (A i)) ∧ m.tgt = l.tgt.sub (l.cut A) ∧
      m.Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) := by
  apply exists_mono _ (.of_forall fun _ => incl_on ..) (incl_on ..)
    (.of_forall fun _ => mono_incl ..) (mono_incl ..)
  simp only [im_incl_inf, cut_inf, cut_full]

def sub (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_sub l A)

@[simp] theorem src_sub (l : F.UPLink) (A) :
    (l.sub A).src = fun i => (l.src i).sub (A i) := rfl

@[simp] theorem tgt_sub (l : F.UPLink) (A) :
    (l.sub A).tgt = l.tgt.sub (l.cut A) := rfl

theorem Arr.incl (l : F.UPLink) (A) :
    (l.sub A).Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A)) :=
  select_spec (exists_sub l A)

theorem eq_sub (h : m.src = fun i => (l.src i).sub (A i))
    (e : m.Arr l (fun i => (l.src i).incl (A i)) (l.tgt.incl (l.cut A))) :
    m = l.sub A :=
  eq_of_mono h e (Arr.incl ..) (by exact mono_incl l.tgt (l.cut A))

@[simp] theorem sub_inf (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.sub (fun i => A i ⊓ (l.src i).full) = l.sub A := by
  apply eq_sub
  · simp
  · simpa only [incl_inf, cut_inf, cut_full] using
      (Arr.incl l (fun i => A i ⊓ (l.src i).full))
end
section
variable [∀ i, (C i).Coker] [D.Coker]

theorem exists_quot (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    ∃ m : F.UPLink,
      m.src = (fun i => (l.src i).quot (A i)) ∧ m.tgt = l.tgt.quot (l.cut A) ∧
      l.Arr m (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) := by
  apply exists_epi _ (.of_forall fun _ => proj_on ..) (proj_on ..)
    (.of_forall fun _ => epi_proj ..) (epi_proj ..)
  simp only [ker_proj_inf, cut_inf, cut_full]

def quot (l : F.UPLink) (A : ∀ i, (C i).Cut) : F.UPLink :=
  select (exists_quot l A)

@[simp] theorem src_quot (l : F.UPLink) (A) :
    (l.quot A).src = fun i => (l.src i).quot (A i) := rfl

@[simp] theorem tgt_quot (l : F.UPLink) (A) :
    (l.quot A).tgt = l.tgt.quot (l.cut A) := rfl

theorem Arr.proj (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.Arr (l.quot A) (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A)) :=
  select_spec (exists_quot l A)

theorem eq_quot (h : m.src = fun i => (l.src i).quot (A i))
    (e : l.Arr m (fun i => (l.src i).proj (A i)) (l.tgt.proj (l.cut A))) :
    m = l.quot A :=
  eq_of_epi h e (Arr.proj ..) (by exact epi_proj l.tgt (l.cut A))

@[simp] theorem quot_inf (l : F.UPLink) (A : ∀ i, (C i).Cut) :
    l.quot (fun i => A i ⊓ (l.src i).full) = l.quot A := by
  apply eq_quot
  · simp
  · simpa only [proj_inf, cut_inf, cut_full] using
      (Arr.proj l (fun i => A i ⊓ (l.src i).full))
end

theorem Arr.subMap [∀ i, (C i).Reg] [D.Reg] (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter _), (f i).map (A i) ≤ B i) :
    (l.sub A).Arr (m.sub B) (fun i => (f i).subMap (A i) (B i)) (a.subMap (l.cut A) (m.cut B)) := by
  have t := arr_self (l.sub A) (m.sub B) (f := fun i => (f i).subMap (A i) (B i))
    (h.host.mono fun i hi => by simp only [src_sub]; exact on_iff.mpr ⟨Eq.trans (src_subMap (f i) (A i) (B i)) (congrArg (fun x => x.sub (A i)) (on_iff.mp hi).left), Eq.trans (tgt_subMap (f i) (A i) (B i)) (congrArg (fun x => x.sub (B i)) (on_iff.mp hi).right)⟩)
  have ha := h.on
  refine ⟨t.host, (subMap_eq (by exact Eq.trans (Eq.trans (tgt_arr (l.sub A) (m.sub B) fun i => (f i).subMap (A i) (B i)) (tgt_sub m B)) (Eq.symm (congrArg (fun x => x.sub (m.cut B)) (on_iff.mp ha).right))) ?_).symm⟩
  rw [ha.src, ha.tgt]
  exact (((Arr.incl m B).comp t).congr ((h.host.and e).mono fun _ r =>
    r.1.incl_subMap r.2)).unique (h.comp (Arr.incl l A))

theorem Arr.quotMap [∀ i, (C i).Coker] [D.Coker] (h : l.Arr m f a)
    (e : ∀ᶠ i in (U : Filter _), (f i).map (A i) ≤ B i) :
    (l.quot A).Arr (m.quot B) (fun i => (f i).quotMap (A i) (B i)) (a.quotMap (l.cut A) (m.cut B)) := by
  have t := arr_self (l.quot A) (m.quot B) (f := fun i => (f i).quotMap (A i) (B i))
    (h.host.mono fun i hi => by simp only [src_quot]; exact on_iff.mpr ⟨Eq.trans (src_quotMap (f i) (A i) (B i)) (congrArg (fun x => x.quot (A i)) (on_iff.mp hi).left), Eq.trans (tgt_quotMap (f i) (A i) (B i)) (congrArg (fun x => x.quot (B i)) (on_iff.mp hi).right)⟩)
  have ha := h.on
  refine ⟨t.host, (quotMap_eq (by exact Eq.trans (Eq.trans (src_arr (l.quot A) (m.quot B) fun i => (f i).quotMap (A i) (B i)) (tgt_quot l A)) (Eq.symm (congrArg (fun x => x.quot (l.cut A)) (on_iff.mp ha).left))) ?_).symm⟩
  rw [ha.src, ha.tgt]
  exact ((t.comp (Arr.proj l A)).congr ((h.host.and e).mono fun _ r =>
    r.1.quotMap_proj r.2)).unique ((Arr.proj m B).comp h)
variable [∀ i, (C i).Ab] [D.Ab]

def cell (l : F.UPLink) (A B : ∀ i, (C i).Cut) : F.UPLink :=
  (l.sub B).quot (fun i => ((l.src i).incl (B i)).comap (A i))

@[simp] theorem src_cell (l : F.UPLink) (A B) :
    (l.cell A B).src = fun i => (l.src i).cell (A i) (B i) := rfl

@[simp] theorem tgt_cell (l : F.UPLink) (A B) :
    (l.cell A B).tgt = l.tgt.cell (l.cut A) (l.cut B) := by
  rw [cell, tgt_quot, (Arr.incl l B).cut_comap]
  rfl

theorem Arr.cls (l : F.UPLink) (A B) :
    (l.sub B).Arr (l.cell A B) (fun i => (l.src i).cls (A i) (B i))
      (l.tgt.cls (l.cut A) (l.cut B)) := by
  have h := Arr.proj (l.sub B) (fun i => ((l.src i).incl (B i)).comap (A i))
  rw [(Arr.incl l B).cut_comap] at h
  exact h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- Pressure.Pin.lean
section
section
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology NNReal
variable {L : Type*} [ValLat L] {D : Deg L ℝ} {x y : L} {t s c : ℝ}

lemma pinCost_of_host (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t s : ℝ) :
    D.pinCost y t s = t * len y - D.H (-t) := by
  rw [pinCost, ← P_empty]
  exact congrArg (_ - ·) (D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)])

lemma pinCost_restrict_le (D : Deg L ℝ) (y : L) (t s : ℝ) :
    (D.restrict (· ≤ y)).pinCost y t s =
      t * len y - (D.restrict (· ≤ y)).H (-t) :=
  pinCost_of_host (D := D.restrict (· ≤ y)) (fun _ hx ↦ hx.2) _ _

lemma pinCost_shift (D : Deg L ℝ) (x : L) (c t s : ℝ) :
    (D.shift c).pinCost x t s = D.pinCost x (t+c) (s-c) - c * len x := by
  rw [pinCost, pinCost, P_shift, show t+c+(s-c) = t+s by ring]
  ring

lemma Same.pinCost_eq {E : Deg L ℝ} (h : D.Same E) :
    D.pinCost = E.pinCost := by
  funext x t s
  rw [pinCost, pinCost, h.P_eq]
variable [OrderBot L] [LenZero L]
namespace Feasible
variable (h : D.Feasible)
include h

lemma le_pinCost_iff :
    c ≤ D.pinCost x t s ↔ ∀ y, D.Reg y →
      c ≤ -D.deg y + t * gap x y + s * gap y x := by
  simp only [pinCost, ← D.pinCost_pObj, le_sub_comm (a := c), h.P_le_iff]

lemma pinCost_lt_iff :
    D.pinCost x t s < c ↔ ∃ y, D.Reg y ∧ -D.deg y + t * gap x y + s * gap y x < c := by
  simp [← not_le, h.le_pinCost_iff]

lemma pinCost_le (x : L) (t s : ℝ) (hy : D.Reg y) :
    D.pinCost x t s ≤ -D.deg y + t * gap x y + s * gap y x :=
  h.le_pinCost_iff.mp le_rfl y hy

lemma pinCost_le_neg (hx : D.Reg x) (t s : ℝ) : D.pinCost x t s ≤ -D.deg x := by
  simpa using h.pinCost_le x t s hx

lemma pinCost_le_d1 (x : L) (t : ℝ) (hy : D.Reg y) :
    D.pinCost x t t ≤ -D.deg y + t * d1 x y := by
  rw [d1, mul_add, ← add_assoc]
  exact h.pinCost_le x t t hy

lemma le_pinCost_diag_iff :
    c ≤ D.pinCost x t t ↔ ∀ y, D.Reg y → c ≤ -D.deg y + t * d1 x y := by
  simp only [h.le_pinCost_iff, d1, mul_add, ← add_assoc]

lemma pinCost_nonneg (hn : ∀ y, D.Reg y → D.deg y ≤ 0) (x : L)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : 0 ≤ D.pinCost x t s :=
  h.le_pinCost_iff.mpr fun y hy ↦ add_nonneg
    (add_nonneg (neg_nonneg.mpr (hn y hy)) (mul_nonneg ht (gap_nonneg ..)))
    (mul_nonneg hs (gap_nonneg ..))

lemma pinCost_mono (x : L) {u v : ℝ} (ht : t ≤ u) (hs : s ≤ v) :
    D.pinCost x t s ≤ D.pinCost x u v :=
  h.le_pinCost_iff.mpr fun _ hy ↦ (h.pinCost_le x t s hy).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (gap_nonneg ..)))
    (mul_le_mul_of_nonneg_right hs (gap_nonneg ..)))

lemma monotone_pinCost (x : L) : Monotone (fun t ↦ D.pinCost x t t) :=
  fun _ _ hts ↦ h.pinCost_mono x hts hts

lemma pinCost_of_lower (hx : ∀ ⦃y⦄, D.Reg y → x ≤ y) (t s : ℝ) :
    D.pinCost x t s = -s * len x - D.H s := by
  apply eq_of_forall_le_iff
  intro c
  rw [h.le_pinCost_iff, le_sub_comm (c := D.H s), h.H_le_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [gap_of_le (hx hy), gap_of_ge (hx hy), le_sub_comm (a := D.score _ _), score]
  ring_nf

lemma pinCost_bot (t s : ℝ) : D.pinCost ⊥ t s = -D.H s := by
  simp [h.pinCost_of_lower (x := ⊥) (fun _ _ ↦ bot_le), LenZero.len_bot]

lemma sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    D.pinCost x t s - D.pinCost y t s ≤ t * gap x y + s * gap y x := by
  have k : D.P (.single (t+s) y) t - D.P (.single (t+s) x) t ≤ (t+s) * gap y x := by
    simpa using h.P_change (q := Pens.single (t+s) y)
      ((Pens.single_nonneg (t+s) x).mpr ht) rfl t
  rw [pinCost, pinCost]
  linear_combination k - t * gap_sub_rev x y

lemma abs_sub_pinCost_le (ht : 0 ≤ t + s) (x y : L) :
    |D.pinCost x t s - D.pinCost y t s| ≤ max t s * d1 x y := by
  have aux (x y : L) : D.pinCost x t s - D.pinCost y t s ≤ max t s * d1 x y := by
    rw [d1, mul_add]
    exact (h.sub_pinCost_le ht x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (gap_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (gap_nonneg ..)))
  exact abs_sub_le_iff.mpr ⟨aux x y, by rw [d1_comm]; exact aux y x⟩

lemma abs_sub_pinCost_diag_le (ht : 0 ≤ t) (x y : L) :
    |D.pinCost x t t - D.pinCost y t t| ≤ t * d1 x y := by
  simpa using h.abs_sub_pinCost_le (add_nonneg ht ht) x y

lemma pinCost_le_restrict {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) (x : L) (t s : ℝ) :
    D.pinCost x t s ≤ (D.restrict r).pinCost x t s :=
  sub_le_sub_left (h.P_restrict_le ne _ _) _

lemma concaveOn_pinCost (x : L) : ConcaveOn ℝ univ (Function.uncurry (D.pinCost x)) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨t, s⟩ _ ⟨u, v⟩ _ a b ha hb hab
  simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [h.le_pinCost_iff]
  intro y hy
  linear_combination a * h.pinCost_le x t s hy + b * h.pinCost_le x u v hy - D.deg y * hab

lemma concaveOn_pinCost_diag (x : L) : ConcaveOn ℝ univ (fun t ↦ D.pinCost x t t) :=
  by
    refine ⟨convex_univ, ?_⟩
    intro t _ u _ a b ha hb hab
    simp only [smul_eq_mul]
    rw [h.le_pinCost_iff]
    intro y hy
    linear_combination a * h.pinCost_le x t t hy + b * h.pinCost_le x u u hy - D.deg y * hab
variable [TopologicalSpace L] [ContinuousLen L] [ContinuousInf L] {α : Type*}

lemma continuous_pinCost' [TopologicalSpace α] {f : α → L} {g k : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (fun i ↦ D.pinCost (f i) (g i) (k i)) :=
  (hg.mul hf.len).sub (h.continuous_P' (Pens.continuous_single (hg.add hk) hf) hg)

omit h in
private lemma tendstoTriple {A B E T : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace T]
    (op : A → B → E → T) (hc : Continuous (fun p : A × B × E => op p.1 p.2.1 p.2.2))
    {l : Filter α} {a : A} {b : B} {e : E} {f : α → A} {g : α → B} {k : α → E}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hk : Tendsto k l (𝓝 e)) :
    Tendsto (fun i => op (f i) (g i) (k i)) l (𝓝 (op a b e)) :=
  (hc.tendsto (a,b,e)).comp (hf.prodMk_nhds (hg.prodMk_nhds hk))

lemma tendsto_pinCost_params {l : Filter α} {f : α → L} {g k : α → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 t)) (hk : Tendsto k l (𝓝 s)) :
    Tendsto (fun i ↦ D.pinCost (f i) (g i) (k i)) l (𝓝 (D.pinCost x t s)) :=
  tendstoTriple D.pinCost (h.continuous_pinCost' continuous_fst continuous_snd.fst continuous_snd.snd) hf hg hk
end Feasible

lemma Feasible.exists_le_pinCost (h : D.Feasible) {δ : ℝ} (hδ : 0 < δ)
    (near : ∀ y, D.Reg y → d1 y x < δ → c ≤ -D.deg y) :
    ∃ t : ℝ, c ≤ D.pinCost x t t := by
  obtain ⟨b, hb⟩ := h.bdd
  let t := max 0 ((c + b) / δ)
  have ht : 0 ≤ t := le_max_left ..
  have ht' : c + b ≤ t * δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  refine ⟨t, h.le_pinCost_diag_iff.mpr fun y hy ↦ ?_⟩
  rw [d1_comm]
  rcases lt_or_ge (d1 y x) δ with hl | hl
  · exact (near y hy hl).trans (le_add_of_nonneg_right (mul_nonneg ht (d1_nonneg ..)))
  · linarith only [hb hy, ht', mul_le_mul_of_nonneg_left hl ht]

lemma Feasible.pinCost_scale_le (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) (t s : ℝ) {c : ℝ} (hc : 1 ≤ c) :
    D.pinCost x (c*t) (c*s) ≤ c * D.pinCost x t s := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  rw [← div_le_iff₀' cp, h.le_pinCost_iff]
  intro y hy
  rw [div_le_iff₀' cp]
  apply (h.pinCost_le x _ _ hy).trans
  linear_combination mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr (hn y hy))

lemma Feasible.antitoneOn_pinCost_ratio (h : D.Feasible) (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) :
    AntitoneOn (fun t ↦ D.pinCost x t t / t) (Ioi 0) := by
  intro t ht s hs hts
  rw [mem_Ioi] at ht hs
  change _ / _ ≤ _ / _
  rw [div_le_iff₀' hs, ← mul_div_assoc, ← div_mul_eq_mul_div]
  simpa [div_mul_cancel₀ _ ht.ne'] using
    h.pinCost_scale_le hn x t t ((one_le_div ht).mpr hts)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- Pressure.PinLimit.lean
section
section
open Filter Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology
variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  [PseudoMetricSpace L] [DistRank L] {D : Deg L ℝ} {x : L}
variable {α : Type*} {l : Filter α} {t s : α → ℝ}

lemma Feasible.eventually_le_pinCost_of_near (h : D.Feasible) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y < -c)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    ∀ᶠ i in l, c ≤ D.pinCost x (t i) (s i) := by
  obtain ⟨δ, hδ, hk⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨a, ha⟩ : ∃ a : ℝ, c ≤ D.pinCost x a a := h.exists_le_pinCost hδ fun y hy hxy =>
    by simpa using neg_le_neg (hk ((DistRank.eq y x).trans_lt hxy) hy).le
  filter_upwards [ht.eventually (eventually_ge_atTop a), hs.eventually (eventually_ge_atTop a)]
    with i ht hs
  exact ha.trans (h.pinCost_mono x ht hs)

lemma Feasible.tendsto_pinCost_of_usc (h : D.Feasible) (hx : D.Reg x)
    (hu : UpperSemicontinuousWithinAt D.deg {y | D.Reg y} x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    exact (h.eventually_le_pinCost_of_near (eventually_nhdsWithin_iff.mp
      (hu (-c) (by simpa using neg_lt_neg hc))) ht hs).mono fun _ => hbc.trans_le
  · exact fun b hb => Eventually.of_forall fun _ => (h.pinCost_le_neg hx _ _).trans_lt hb

lemma RelativeLaw.tendsto_pinCost (h : D.RelativeLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma RelativeLaw.tendsto_pinCost_diag (h : D.RelativeLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Weak.tendsto_pinCost (h : D.Weak) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.feasible.tendsto_pinCost_of_usc hx (h.usc x hx) ht hs

lemma Weak.tendsto_pinCost_diag (h : D.Weak) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma ClosedLaw.tendsto_pinCost (h : D.ClosedLaw) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma ClosedLaw.tendsto_pinCost_diag (h : D.ClosedLaw) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id

lemma Good.tendsto_pinCost (h : D.Good) (hx : D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 (-D.deg x)) :=
  h.relativeLaw.tendsto_pinCost hx ht hs

lemma Good.tendsto_pinCost_diag (h : D.Good) (hx : D.Reg x) :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 (-D.deg x)) :=
  h.tendsto_pinCost hx tendsto_id tendsto_id
namespace ClosedLaw
variable (h : D.ClosedLaw) {c : ℝ}
include h

lemma tendsto_pinCost_atTop (hx : ¬ D.Reg x)
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l atTop :=
  tendsto_atTop.mpr fun _ =>
    h.eventually_le_pinCost_of_near (h.usc.eventually fun k => (hx k).elim) ht hs

lemma pinCost_diag_le_iff :
    (∀ t, 0 ≤ t → D.pinCost x t t ≤ c) ↔ D.Reg x ∧ -D.deg x ≤ c := by
  refine ⟨fun k => ?_, fun ⟨hx, hc⟩ _ _ => (h.pinCost_le_neg hx _ _).trans hc⟩
  have ke := (eventually_ge_atTop (0 : ℝ)).mono k
  by_cases hx : D.Reg x
  · exact ⟨hx, le_of_tendsto (h.tendsto_pinCost_diag hx) ke⟩
  · obtain ⟨_, hl, hg⟩ := (ke.and
      ((h.tendsto_pinCost_atTop hx tendsto_id tendsto_id).eventually (eventually_gt_atTop c))).exists
    exact (not_le_of_gt hg hl).elim

lemma tendsto_pinCost_iff [l.NeBot]
    (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => D.pinCost x (t i) (s i)) l (𝓝 c) ↔
      D.Reg x ∧ -D.deg x = c := by
  constructor
  · intro k
    by_cases hx : D.Reg x
    · exact ⟨hx, tendsto_nhds_unique (h.tendsto_pinCost hx ht hs) k⟩
    · exact (not_tendsto_atTop_of_tendsto_nhds k (h.tendsto_pinCost_atTop hx ht hs)).elim
  · rintro ⟨hx, rfl⟩
    exact h.tendsto_pinCost hx ht hs

lemma tendsto_pinCost_diag_iff :
    Tendsto (fun t => D.pinCost x t t) atTop (𝓝 c) ↔ D.Reg x ∧ -D.deg x = c :=
  h.tendsto_pinCost_iff tendsto_id tendsto_id
end ClosedLaw
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
