import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Flags

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {f g : ι → SLaw} {a b}

namespace UI

lemma mass (h : UI f l) : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M := h.1
lemma tails (h : UI f l) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε ∧ (f i).put (-t) ≤ ε := h.2 ε hε

lemma tails_eventually (h : UI f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in l, (f i).call t ≤ ε ∧ (f i).put (-t) ≤ ε := by
  obtain ⟨s, hs⟩ := h.tails hε
  filter_upwards [eventually_ge_atTop s] with t ht
  filter_upwards [hs] with i hi
  exact ⟨((f i).call_antitone ht).trans hi.1,
    ((f i).put_monotone (neg_le_neg ht)).trans hi.2⟩

lemma mass_pos (h : UI f l) : ∃ M, 0 < M ∧ ∀ᶠ i in l, (f i).mass ≤ M := by
  obtain ⟨M,H⟩ := h.mass
  exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, H.mono fun _ hi ↦ le_max_of_le_right hi⟩

lemma mk' (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).put t ≤ ε) : UI f l := by
  refine ⟨hm, fun ε hε ↦ ?_⟩
  obtain ⟨s,hs⟩ := hc ε hε
  obtain ⟨t,ht⟩ := hp ε hε
  refine ⟨max s (-t), ?_⟩
  filter_upwards [hs,ht] with i hi hj
  exact ⟨((f i).call_antitone (le_max_left ..)).trans hi,
    ((f i).put_monotone (neg_le.mp (le_max_right ..))).trans hj⟩

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : UI f l := by
  apply mk'
  · exact ⟨_, ((slMass h).eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.call_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((slCall h t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.put_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((slPut h t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩

lemma const (a : SLaw) (l : Filter ι) : UI (fun _ ↦ a) l :=
  of_tendsto tendsto_const_nhds

lemma dev (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).dev t ≤ M := by
  obtain ⟨M,hm⟩ := h.mass
  obtain ⟨s,hs⟩ := h.tails zero_lt_one
  refine ⟨2 + M * |t - s| + M * |t - -s|, ?_⟩
  filter_upwards [hm,hs] with i hi hcp
  have hc := (abs_le.mp ((f i).call_lip t s)).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  have hp := (abs_le.mp ((f i).put_lip t (-s))).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  rw [← call_add_put]
  linarith [hcp.1,hcp.2]

lemma call (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).call t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (call_le_dev ..).trans hi⟩
lemma put (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).put t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (put_le_dev ..).trans hi⟩
lemma moment (h : UI f l) : ∃ M, ∀ᶠ i in l, |(f i).moment| ≤ M := by
  obtain ⟨M,hM⟩ := h.dev 0
  exact ⟨M,hM.mono fun i hi ↦ le_trans (by simpa using (f i).le_dev 0) hi⟩

lemma comp (h : UI f l) {u : κ → ι} (hu : Tendsto u k l) : UI (fun i ↦ f (u i)) k :=
  ⟨h.mass.imp fun _ ↦ hu.eventually, fun _ hε ↦ (h.tails hε).imp fun _ ↦ hu.eventually⟩

lemma mono (h : UI f l) {l' : Filter ι} (h' : l' ≤ l) : UI f l' :=
  h.comp (tendsto_id.mono_left h')

lemma of_dom (h : UI g l)
    (he : ∀ᶠ i in l, (f i).CallLE (g i) ∧ (f i).PutLE (g i)) : UI f l :=
  ⟨h.mass.imp fun _ hM ↦ (he.and hM).mono fun _ hi ↦ hi.1.1.mass.trans hi.2,
    fun _ hε ↦ (h.tails hε).imp fun _ ht ↦ (he.and ht).mono fun _ hi ↦
      ⟨(hi.1.1 _).trans hi.2.1, (hi.1.2 _).trans hi.2.2⟩⟩

lemma congr (h : UI f l) (he : f =ᶠ[l] g) : UI g l :=
  h.of_dom (he.mono fun i hi ↦ by rw [hi]; exact ⟨.rfl,.rfl⟩)

private lemma ultrareal {u : Ultrafilter ι} {g : ι → ℝ} (hn : ∀ i, 0 ≤ g i)
    (hb : ∃ M, ∀ᶠ i in (u : Filter ι), g i ≤ M) :
    ∃ x, Tendsto g u (𝓝 x) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), g i ∈ Icc 0 M
      from hM.mono fun i hi ↦ ⟨hn i,hi⟩))
  exact ⟨x,hx⟩

lemma ultralimit {u : Ultrafilter ι} (h : UI f u) : ∃ a, Tendsto f u (𝓝 a) := by
  obtain ⟨r,hr⟩ := ultrareal (fun i ↦ (f i).mass_nonneg) h.mass
  choose C hc using fun t ↦ ultrareal (fun i ↦ (f i).call_nonneg t) (h.call t)
  choose P hp using fun t ↦ ultrareal (fun i ↦ (f i).put_nonneg t) (h.put t)
  have hc0 (t) := ge_of_tendsto' (hc t) (fun i ↦ (f i).call_nonneg t)
  have hp0 (t) := ge_of_tendsto' (hp t) (fun i ↦ (f i).put_nonneg t)
  have hca : Antitone C := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hc _) (hc _) (fun i ↦ (f i).call_antitone hst)
  have hpm : Monotone P := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hp _) (hp _) (fun i ↦ (f i).put_monotone hst)
  have hm : Tendsto (fun i ↦ (f i).moment) u (𝓝 (C 0 - P 0)) := by
    simpa only [← moment_eq] using (hc 0).sub (hp 0)
  have ex : ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = r ∧ a.moment = C 0 - P 0 := by
    refine exists_law (ge_of_tendsto' hr (fun i ↦ (f i).mass_nonneg)) hc0 hp0 hca hpm ?_ ?_ ?_ ?_
    · intro t
      apply tendsto_nhds_unique ((hc t).sub (hp t))
      simpa only [parity] using hm.sub (hr.mul_const t)
    · refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      exact le_of_tendsto_of_tendsto' (hc _) (((hc x).const_mul a).add ((hc y).const_mul b))
        (fun i ↦ (f i).call_convex.2 hx hy ha hb hab)
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hc0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hc t) (ht.mono fun _ hi ↦ hi.1)
      filter_upwards [eventually_ge_atTop t] with s hs
      exact (hca hs).trans_lt (ht'.trans_lt (half_lt_self he))
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hp0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hp (-t)) (ht.mono fun _ hi ↦ hi.2)
      filter_upwards [eventually_le_atBot (-t)] with s hs
      exact (hpm hs).trans_lt (ht'.trans_lt (half_lt_self he))
  obtain ⟨a,hac,hap,-⟩ := ex
  exact ⟨a,tendsto_iff.mpr (by rw [hac,hap]; exact ⟨hc,hp⟩)⟩

lemma tendsto {u : Ultrafilter ι} (h : UI f u) : Tendsto f u (𝓝 (limUnder ↑u f)) :=
  tendsto_nhds_limUnder h.ultralimit

private lemma of_ultra_directed {p : ℝ → ι → Prop} (hp : Monotone p)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∃ t, ∀ᶠ i in (u : Filter ι), p t i) :
    ∃ t, ∀ᶠ i in l, p t i := by
  by_contra! hh
  let F (t) := l ⊓ 𝓟 {i | ¬p t i}
  have hd : Antitone F := fun _ _ hst ↦
    inf_le_inf le_rfl (principal_mono.mpr fun _ hi ↦ mt (hp hst _) hi)
  have : (⨅ t, F t).NeBot :=
    iInf_neBot_of_directed' hd.directed_ge (fun t ↦ frequently_iff_neBot.mp (hh t))
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (⨅ t, F t)
  obtain ⟨t,ht⟩ := h u (hu.trans ((iInf_le F 0).trans inf_le_left))
  have hnt : ∀ᶠ i in (u : Filter ι), ¬p t i :=
    le_principal_iff.mp (hu.trans ((iInf_le F t).trans inf_le_right))
  obtain ⟨i,hi,ni⟩ := (ht.and hnt).exists
  exact ni hi

lemma of_ultra (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → UI f u) : UI f l := by
  constructor
  · exact of_ultra_directed (fun _ _ hst _ hi ↦ le_trans hi hst) (fun u hu ↦ (h u hu).mass)
  · intro ε he
    refine of_ultra_directed ?_ (fun u hu ↦ (h u hu).tails he)
    intro s t hst i hi
    exact ⟨((f i).call_antitone hst).trans hi.1,
      ((f i).put_monotone (neg_le_neg hst)).trans hi.2⟩

lemma iff_ultra : UI f l ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
    ∃ a, Tendsto f u (𝓝 a) :=
  ⟨fun h _ hu ↦ (h.mono hu).ultralimit,
    fun h ↦ of_ultra fun u hu ↦ (h u hu).elim fun _ ↦ of_tendsto⟩

lemma continuous (h : UI f l) {F : SLaw → SLaw} (hF : Continuous F) :
    UI (fun i ↦ F (f i)) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hF.tendsto _).comp (h.mono hu).tendsto)

lemma add (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i + g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.add (hg.mono hu).tendsto)
lemma mul (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i * g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.mul (hg.mono hu).tendsto)


end UI
end Conjectures.Bsd.SeedC03.SLaw

namespace Conjectures.Bsd.RadcomC09C10.Adm

variable {ι : Type} {U : Ultrafilter ι} {W : ι → Coh}
variable {A B : ∀ i, (W i).C.Ob} [∀ i, (W i).Metric]

theorem bdd_r (h : Adm U W A) : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r := by
  obtain ⟨r, hr⟩ := h.ui.mass
  refine ⟨r, ?_⟩
  filter_upwards [hr,h.bundle] with i hi hb using hb.slope_mass ▸ hi

theorem fits (h : Adm U W A) : UP.Fits U (C := fun i => (W i).G) (fun i => (W i).η.ob (A i)) :=
  h.bdd_r

theorem bdd_d (h : Adm U W A) : ∃ d, ∀ᶠ i in U, |(W i).d (A i)| ≤ d := by
  obtain ⟨d, hd⟩ := h.ui.moment
  refine ⟨d, ?_⟩
  filter_upwards [hd,h.bundle] with i hi hb using hb.slope_moment ▸ hi


omit [∀ i, (W i).Metric] in
theorem mul [∀ i, (W i).TensorCompat] (ha : Adm U W A) (hb : Adm U W B) :
    Adm U W (fun i => A i * B i) :=
  ⟨(ha.bundle.and hb.bundle).mono (fun _ h => h.1.mul h.2),
   (ha.ui.mul hb.ui).congr ((ha.bundle.and hb.bundle).mono fun i h =>
    ((W i).slope_mul h.1 h.2).symm)⟩


theorem plus [∀ i, (W i).Strict] (a : Adm U W A) (b : Adm U W B) :
    Adm U W (fun i => Ob.plus (A i) (B i)) where
  bundle := (a.bundle.and b.bundle).mono fun _ h => h.1.plus h.2
  ui := (a.ui.add b.ui).congr <|
    (a.bundle.and b.bundle).mono fun i h => ((W i).slope_plus h.1 h.2).symm


omit [∀ i, (W i).Metric] in
theorem const (U : Ultrafilter ι) {V : Coh} {C : V.C.Ob} (h : V.Bundle C) :
    Adm U (fun _ => V) (fun _ => C) :=
  ⟨.of_forall (fun _ => h), SLaw.UI.const (V.slope _) _⟩


theorem degree_upper (h : Adm U W A) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ ⦃X⦄, (W i).Reg (A i) X → (W i).deg (A i) X ≤ C := by
  obtain ⟨C,hC⟩ := h.ui.call 0
  refine ⟨C, ?_⟩
  filter_upwards [h.bundle,hC] with i b c
  intro X x
  rw [b.slope_call] at c
  simpa only [Deg.score, zero_mul, sub_zero, Coh.D_deg] using
    (b.good.score_le_H 0 x).trans c

end Conjectures.Bsd.RadcomC09C10.Adm

namespace Conjectures.Bsd.RadcomC09C10
open Set
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.CAT (UL)

theorem FreeUl.diagonal {ι : Type*} {U : Ultrafilter ι} [FreeUl U] {P : ℕ → ι → Prop}
    (h : ∀ n, ∀ᶠ i in U, P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in U, P (d i) i := by
  have : UL.Free U := ⟨FreeUl.exists_tendsto (U := U)⟩
  exact UL.diagonal h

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

/-- Diagonal representatives of a Cauchy sequence, retaining an eventual property per row. -/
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

end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.SeedC03.Deg
open Set
variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable (l : Filter ι) (rep : (∀ i, L i) → X → Prop)
  (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ)

/-- Uniform eventual upper bound on degrees. -/
def RelaxBdd : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C


/-- Values attainable at representatives of x. -/
def realizable (x : X) : Set ℝ :=
  {s | ∃ xs, rep xs x ∧ (∀ᶠ i in l, (d i).Reg (xs i)) ∧
      Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)}

/-- Concrete relaxed degree (works when suprema are attained). -/
def relax : Deg X ℝ where
  Reg x := (realizable l rep d x).Nonempty
  deg x := sSup (realizable l rep d x)


end Conjectures.Bsd.SeedC03.Deg

namespace Conjectures.Bsd.RadcomC09C10
open Deg Set

variable {ι : Type*} {L : ι → Type*} {X : Type*} {l : Filter ι}
  {rep : (∀ i, L i) → X → Prop} {d : ∀ i, Deg (L i) ℝ} {D : Deg X ℝ}
  {xs : ∀ i, L i} {x : X}

lemma DegRelax.lower' (h : DegRelax l rep d D) {s} (hs : s ∈ realizable l rep d x) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨_, hrep, hev, hlim⟩ := hs
  exact h.lower hrep hev hlim

lemma DegRecover.mem (h : DegRecover l rep d D xs x) : D.deg x ∈ realizable l rep d x :=
  ⟨xs, h.rep, h.ev, h.lim⟩

lemma DegRelax.greatest (h : DegRelax l rep d D) (hx : D.Reg x) :
    IsGreatest (realizable l rep d x) (D.deg x) := by
  obtain ⟨_, hxs⟩ := h.upper hx
  exact ⟨hxs.mem, fun _ hs => (h.lower' hs).2⟩

lemma DegRelax.same_relax (h : DegRelax l rep d D) : D.Same (relax l rep d) where
  iff _ := ⟨fun hx => ⟨_, (h.greatest hx).1⟩, fun ⟨_, hs⟩ => (h.lower' hs).1⟩
  eq hx := (h.greatest hx).csSup_eq.symm

lemma DegRelax.same {E} (h : DegRelax l rep d D) (h' : DegRelax l rep d E) : D.Same E := by
  have h1 x := (h.same_relax.iff x).trans (h'.same_relax.iff x).symm
  exact ⟨h1, fun {x} hx => (h.same_relax.eq hx).trans (h'.same_relax.eq ((h1 x).mp hx)).symm⟩

lemma DegRecover.congr (h : DegRecover l rep d D xs x)
    {rep' : (∀ i, L i) → X → Prop} {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hrep : rep' xs x) (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    DegRecover l rep' d' E xs x where
  rep := hrep
  reg := (he.iff x).mp h.reg
  ev := (h.ev.and hs).mono fun _ hi => (hi.2.iff _).mp hi.1
  lim := by
    rw [← he.eq h.reg]
    exact h.lim.congr' ((h.ev.and hs).mono fun _ hi => hi.2.eq hi.1)

lemma DegRecover.congr_xs (h : DegRecover l rep d D xs x)
    {ys : ∀ i, L i} (e : ∀ᶠ i in l, xs i = ys i) (hrep : rep ys x) :
    DegRecover l rep d D ys x where
  rep := hrep
  reg := h.reg
  ev := by
    filter_upwards [h.ev, e] with i hi ei using ei ▸ hi
  lim := h.lim.congr' (e.mono fun _ hi => congrArg _ hi)

lemma DegRelax.congr (h : DegRelax l rep d D) {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    DegRelax l rep d' E where
  bdd := by
    obtain ⟨C, hc⟩ := h.bdd
    refine ⟨C, ?_⟩
    filter_upwards [hc, hs] with i hi ei
    intro x hx
    have hx' := (ei.iff _).mpr hx
    exact (ei.eq hx').ge.trans (hi hx')
  lower hrep ev lim := by
    have ev' := (ev.and hs).mono fun _ hi => (hi.2.iff _).mpr hi.1
    obtain ⟨hx, le⟩ := h.lower hrep ev'
      (lim.congr' ((ev'.and hs).mono fun _ hi => (hi.2.eq hi.1).symm))
    exact ⟨(he.iff _).mp hx, le.trans_eq (he.eq hx)⟩
  upper hx := by
    obtain ⟨xs, hxs⟩ := h.upper ((he.iff _).mpr hx)
    exact ⟨xs, hxs.congr hxs.rep hs he⟩

section Bound
variable [l.NeBot]

lemma realizable_bound (h : RelaxBdd l d) (rep : (∀ i, L i) → X → Prop) :
    ∃ C : ℝ, ∀ x, C ∈ upperBounds (realizable l rep d x) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, ?_⟩
  rintro x s ⟨xs, -, ev, lim⟩
  exact le_of_tendsto lim ((hc.and ev).mono fun _ hi => hi.1 hi.2)

lemma DegRelax.bounded (h : DegRelax l rep d D) : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C := by
  obtain ⟨C, hc⟩ := realizable_bound h.bdd rep
  exact ⟨C, fun _ hx => hc _ (h.greatest hx).1⟩

lemma DegRelax.relax_of_closed (h : RelaxBdd l d)
    (closed : ∀ x, IsClosed (realizable l rep d x)) :
    DegRelax l rep d (relax l rep d) := by
  obtain ⟨C, hc⟩ := realizable_bound h rep
  have hb x : BddAbove (realizable l rep d x) := ⟨C, hc x⟩
  refine ⟨h, ?_, ?_⟩
  · intro xs x s hrep ev lim
    have hs : s ∈ realizable l rep d x := ⟨xs, hrep, ev, lim⟩
    exact ⟨⟨s, hs⟩, le_csSup (hb x) hs⟩
  · intro x hx
    obtain ⟨xs, hrep, ev, lim⟩ := (closed x).csSup_mem hx (hb x)
    exact ⟨xs, hrep, hx, ev, lim⟩

end Bound

section Ultra
variable {u : Ultrafilter ι}

lemma DegRelax.finite_limit (h : DegRelax u rep d D)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    ∃ t, s ≤ t ∧ Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) := by
  obtain ⟨C, hc⟩ := h.bdd
  have hs : s - 1 < s := sub_one_lt _
  let g i := (d i).deg (xs i)
  have mem : ((u.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (s - 1) C) := by
    rw [le_principal_iff]
    change ∀ᶠ i in (u : Filter ι), g i ∈ Icc (s - 1) C
    filter_upwards [ev, hc, lim.eventually (lt_mem_nhds hs), le] with i hr hb h₁ h₂
    exact ⟨(le_of_lt h₁).trans h₂, hb hr⟩
  obtain ⟨t, -, lim'⟩ := isCompact_Icc.ultrafilter_le_nhds _ mem
  have lim' : Tendsto g u (𝓝 t) := lim'
  exact ⟨t, le_of_tendsto_of_tendsto lim lim' le, lim'⟩

lemma DegRelax.lower_bound (h : DegRelax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  exact ⟨hx, hst.trans hx'⟩

lemma DegRelax.recover_of_ge (h : DegRelax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ}
    (lim : Tendsto f u (𝓝 (D.deg x)))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    DegRecover u rep d D xs x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  cases hx'.antisymm hst
  exact ⟨hrep, hx, ev, ht⟩


end Ultra

/-- Closedness from closedness of the graph of realizable values. -/
lemma DegRelax.closed_of_graph [PseudoMetricSpace X] {l : Filter ι} [l.NeBot]
    (h : DegRelax l rep d D)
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



section
namespace UPLink
variable {ι : Type} {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {G : Sheet} [G.Length] [G.Ranked] {g : u.D.Map G} [g.PP]

variable [g.LengthPreserving] [FreeUl U] (l : UPLink u g)
  (D : ∀ i, Deg (C i).Cut ℝ)

theorem closed_graph :
    IsClosed {p : G.Cut × ℝ | p.2 ∈ realizable U l.Cut D p.1} :=
  isClosed_graph_represented (R := l.Cut) (good := fun i a => a ≤ (l.src i).full)
    (fun {_ _} h => h.host) (fun {_} h => ⟨_, h, rfl⟩)
    (d := fun _ a b => dist a b) (fun {_ _ _ _} h k => h.distance k)
    (fun i => (D i).Reg) (fun i => (D i).deg)

theorem degree_relax (b : RelaxBdd U D) :
    DegRelax U l.Cut D (relax U l.Cut D) :=
  DegRelax.relax_of_closed b fun x => (l.closed_graph D).preimage <|
    (continuous_const (y := x)).prodMk continuous_id

end UPLink
end
end Conjectures.Bsd.RadcomC09C10
end
