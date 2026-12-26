import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.Normed.Module.Completion
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Mathlib.Analysis.Normed.Operator.Banach
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_Apex_Lead
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Momentum_Defs

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Spectrum_Arena -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open NumberField
open scoped RealInnerProductSpace

/-- Continuity, with arbitrarily small slack, of analytic-window constraints. -/
def EnvelopeStable (S : Scene) (L : Type) [NormedField L] : Prop :=
  ∀ {β : Type} {N : Word S L β → ℝ}
    {F : Frame S} {U : Set F.M}, F.Window U →
    ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {w}, Meets N w F U g → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N' in 𝓝 N, Realizable.{1} N' → Meets N' w F U (fun r => g r - ε)

/-- Constraint on all positive slabs within (a,b). -/
def Slabs {S : Scene} {L α : Type} (N : Word S L α → ℝ)
    (w : Word S L α) (F : Frame S) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (i : Band), a ≤ i.a → i.b ≤ b → ∀ t : ℝ, (∀ r ∈ Ioo i.a i.b, t ≤ g r) →
    N (w.cut F (F.slab i) (F.slab_cell i)) ≤ Real.exp (-t)

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Test API at a single finite place. -/
structure Arena (C : Config.Costs S K) (v : FinEmb K p) where
  cost {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) : ℝ
  N {α : Type} [Finite α] [Nonempty α] (c : Config S K α) (ts : Multiset (ATest S (Cp p) α)) (center : ℝ) :
    Word S (Cp p) α → ℝ
  compact : ModelCompact S (Cp p)
  stable : EnvelopeStable S (Cp p)
  base {α : Type} [Finite α] [Nonempty α] {c : Config S K α} (hc : c.Valid) :
    cost c 0 = C.cost (.fin ⟨p,v⟩) c
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d : Config S K β} {us} (hd : Valid d us) :
    cost (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      cost c ts + cost d us
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts) (e : β ≃ α) :
    cost (Config.pull e c) (ts.map (ATest.pull e)) = cost c ts
  mono {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d : Config S K α} {us} (hd : Valid (c+d) (ts+us)) :
    cost c ts ≤ cost (c+d) (ts+us)
  free {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + Config.record x f) ts = cost c ts
  convex {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {d e : Config S K α} {us ws} (hd : Valid d us) (he : Valid e ws)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hm : Config.Mix t c d e) (hw : ATest.Mix t ts us ws) :
    cost e ws ≤ (1-t)*cost c ts + t*cost d us
  move {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : Valid (c + Config.record x f) ts) (hy : Valid (c + Config.record y f) ts) :
    cost (c + Config.record y f) ts ≤ cost (c + Config.record x f) ts + d * Config.rangeLog f
  copy {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      cost c ts + (gwidth r - gwidth s) * Config.rangeLog f
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts) (b f x) :
    cost (c + Config.mask b f x 0) ts = cost (c + Config.record (S.core x) f) ts

  model {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x : ℝ} {B : Type} {f : α → B} (h : c.Holds (S.core x) f) :
    Realizable.{1} (N c ts x ∘ Word.map f)
  extend {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {c : Config S K α} {ts} (hc : Valid c ts) (m : ℝ)
    {f : β → α} (hf : Function.Surjective f)
    {x : ℝ} {w} (hw : Word.All (c.Holds (S.core x)) w)
    {d : Config S K β} {us}
    (hd : Valid (Config.pull f (Config.shift m c) + d)
                ((ts.map (ATest.shift m)).map (ATest.pull f) + us)) :
    N (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) (x + m) (w.map f)
    ≤ N c ts x w
  transport {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {x y : ℝ} {w} (hx : Word.All (c.Holds (S.core x)) w)
    (hy : Word.All (c.Holds (S.core y)) w)
    (F : Frame S) {U : Set F.M} (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N c ts y (w.cut F U h) ≤ Real.exp d * N c ts x (w.cut F U h)
  wall {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    (x : ℝ) (F : Frame S) (z : F.M) (f : α → Cp p)
    (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
    (hf : ∀ a, ‖f a‖ ≤ 1)
    {U : Set F.M} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N c ts x ((Word.leaf f).cut F U h) ≤ Real.exp (-b)

  test {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {t} (ht : t ∈ ts) :
    Meets (N c ts t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  /-- Bound for an additional spectral test. -/ add_test {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {t : ATest S (Cp p) α} (ht : t.Held c)
    (a b : ℝ) (hab : ∀ k ∈ t.U, 0 ≤ a+b*k.fst)
    (hm : Meets (N c ts t.center) t.word t.F t.U (fun r => (t.h-a)+(t.d-b)*r)) :
    cost c (ts + {t}) ≤ cost c ts + (t.F.mass t.U * a + t.F.moment t.U * b)
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N c ts x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
      Real.exp (-t)
  /-- Cost of the extra sensor. -/ add_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts) (z : Sensor K α)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S)
    (hm : Slabs (N c ts x) (Word.leaf (fun j => v (z.read j))) F (z.lo x) (z.hi x)
                  (z.tent x)) :
    cost (c + Config.sensor z) ts = cost c ts
  /-- Cost after a nonnegative shift. -/ add_shift_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} {ts} (hc : Valid c ts)
    {z} (hz : z ∈ c.sensors)
    {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    {d : ℝ} (hd : 0 ≤ d) :
    let y := { z with center := z.center + d }
    x ∈ Ioo y.minus y.plus →
      cost (c + Config.sensor y) ts ≤
        cost c ts + d * max 0 (Real.log (y.hi x / y.lo x))
  copy_bit (F : Frame S) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ bs : Finset Band, ∀ {α : Type} [Finite α] [Nonempty α]
      {c : Config S K α} {ts}, Valid c ts →
      ∀ {x} {z : α → Bool}, c.Holds (S.core x) z →
      (∀ i ∈ bs,
        N c ts x
          ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
          Real.exp (ε - d*i.a)) →
      cost (c + Config.record (S.core (x+d)) z) ts ≤ cost c ts + ε

/-- Arena choices for finite places. -/
def Arenas (C : Config.Costs S K) := ∀ (p : Nat.Primes) (v : FinEmb K p), Arena C v

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_Virtual_Mesh -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Horizontal subdivision; stability
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {F : Frame S} {U V : Set F.M}

/-- Abstract projection-gluing predicate. -/
def Glues (F : Frame S) (P : Set F.M → Prop) : Prop :=
  ∀ ⦃U x b⦄, IsCut U x b → P (U ∩ half x b) → P (U ∩ half (-x) (-b)) → P U

structure Mesh (F : Frame S) (i : Band) (T : Finset Band) (ε : ℝ) : Prop where
  tiny (j : Band) (h : j ∈ T) : i.a ≤ j.a ∧ j.b ≤ i.b ∧ j.b - j.a < ε
  use {P} (h : Glues F P) {U : Set F.M} (hU : IsCell U) (hs : U ⊆ F.slab i)
    (ok : ∀ j ∈ T, ∀ V, IsCell V → V ⊆ U → V ⊆ F.slab j → P V) : P U

lemma mesh (F : Frame S) (i : Band) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Mesh F i T ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((i.b - i.a) / ε) (by norm_num : (1:ℝ) < 2)
  have h := (div_lt_iff₀ he).mp hn
  clear hn
  induction n generalizing i with
  | zero =>
    refine ⟨{i},?_,?_⟩
    · simpa using h
    intro P _ U hu hs a
    exact a i (by simp) U hu subset_rfl hs
  | succ n ih =>
    let m := (i.a + i.b)/2
    have mp : 0 < m := by unfold m; linarith only [i.pos,i.lt]
    obtain ⟨t,ht⟩ := ih ⟨i.a,m,i.pos,by unfold m; linarith only [i.lt]⟩ (by change m - i.a < _; unfold m; rw [pow_succ] at h; linarith only [h])
    obtain ⟨s,hs⟩ := ih ⟨m,i.b,mp,by unfold m; linarith only [i.lt]⟩ (by change i.b - m < _; unfold m; rw [pow_succ] at h; linarith only [h])
    refine ⟨t ∪ s, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with h|h
      · obtain ⟨a,b,c⟩ := ht.tiny j h
        exact ⟨a,b.trans (show m ≤ _ by unfold m; linarith only [i.lt]),c⟩
      · obtain ⟨a,b,c⟩ := hs.tiny j h
        exact ⟨(show i.a ≤ m by unfold m; linarith only [i.lt]).trans a,b,c⟩
    intro P g U hu hb a
    have cut : IsCut U F.H m := ⟨hu,F.H_ne_zero,fun _ => mp.ne'⟩
    refine g cut (ht.use g cut.left ?_ ?_) (hs.use g cut.flip.left ?_ ?_)
    · exact fun k hk => ⟨(hb hk.1).1,by simpa only [mem_half,F.inner_H] using hk.2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_left _ h) V g (hv.trans inter_subset_left)
    · exact fun k hk =>
        ⟨by simpa only [mem_half,inner_neg_left, F.inner_H, neg_lt_neg_iff] using hk.2, (hb hk.1).2⟩
    · exact fun _ h V g hv => a _ (Finset.mem_union_right _ h) V g (hv.trans inter_subset_left)

/-- Bound on a projected element, on a slab. -/
lemma glue {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [Algebra L A]
    (act : Action S L A) (F : Frame S) (z : A) (m : ℝ) :
    Glues F (fun V => ‖act.e F V z‖ ≤ m) := by
  intro U x b c l r
  rw [← act.cut F c z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le l r)

/-- Piecewise sufficient conditions to meet a constraint. -/
lemma via_mesh {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} (h : IsCell U) {i} (hi : U ⊆ F.slab i) {g : ℝ → ℝ}
    {T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ k ∈ U ∩ F.slab j, g k.fst ≤ t) ∧
      N (w.cut F (U ∩ F.slab j) (h.inter (F.slab_cell j))) ≤ exp (-t)) :
    Meets N w F U g := by
  obtain ⟨M,x,val⟩ := R
  intro V sub v b hb
  rw [← val, Model.Symbol.eval]
  refine m.use (glue M.act F (x.eval w) (exp (-b))) v (sub.trans hi) ?_
  intro j hj Z hZ zv zj
  obtain ⟨t,tg,g⟩ := ok j hj
  rcases Z.eq_empty_or_nonempty with e|⟨k,hk⟩
  · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
  have zh : Z ⊆ U ∩ F.slab j := subset_inter (zv.trans sub) zj
  have bt := (hb k (zv hk)).trans (tg k (zh hk))
  rw [← val, Model.Symbol.eval] at g
  have a := M.contraction F hZ (M.act.e F (U ∩ F.slab j) (x.eval w))
  rw [M.act.inter F hZ (h.inter (F.slab_cell j)), inter_eq_left.mpr zh] at a
  exact a.trans (g.trans (Real.exp_le_exp.mpr (neg_le_neg bt)))

lemma stable (S : Scene) (L : Type) [NormedField L] : EnvelopeStable S L := by
  intro α N F U h g hg w hw ε he
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn) (ε/4) (by positivity)
  obtain ⟨T,m⟩ := mesh F i hδ
  let c (j : Band) := w.cut F (U ∩ F.slab j) (h.cell.inter (F.slab_cell j))
  let t (j : Band) := g j.a - ε/2
  have osc (j) (hj : j ∈ T) (k : F.M) (hk : k ∈ U ∩ F.slab j) :
      |g k.fst - g j.a| < ε/4 := by
    obtain ⟨a,b,d⟩ := m.tiny j hj
    apply mod _ (Ioo_subset_Icc_self (hi hk.1)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; rw [abs_of_pos (sub_pos.mpr hk.2.1)]; linarith only [d, hk.2.2]
  have : ∀ᶠ N' in 𝓝 N, ∀ j ∈ T, N' (c j) < exp (-(t j)) := by
    apply (eventually_all_finset T).mpr
    intro j hj
    apply (isOpen_lt (continuous_apply (c j)) continuous_const).eventually_mem
    exact (hw _ inter_subset_left _ (g j.a - ε/4) (fun k hk => by linarith only [(abs_lt.mp (osc j hj k hk)).1, (abs_lt.mp (osc j hj k hk)).2, he])).trans_lt
      (Real.exp_lt_exp.mpr (by unfold t; linarith only [he]))
  filter_upwards [this] with M hm hM
  exact via_mesh hM h.cell hi m fun j hj =>
    ⟨t j,fun k hk => by unfold t; linarith only [(abs_lt.mp (osc j hj k hk)).1, (abs_lt.mp (osc j hj k hk)).2, he], (hm j hj).le⟩

lemma le_exp_slack {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ exp (-(b-ε))) :
    a ≤ exp (-b) := by
  have t : Tendsto (fun ε => exp (-(b-ε))) (𝓝[>] 0) (𝓝 (exp (-b))) :=
    by simpa [ContinuousWithinAt] using ((show Continuous (fun ε => exp (-(b-ε))) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0))
  exact ge_of_tendsto t (eventually_nhdsWithin_of_forall h)

lemma via_mesh_slab {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} {i T δ} (m : Mesh F i T δ)
    (ok : ∀ j ∈ T, ∃ t, (∀ r ∈ Ioo j.a j.b, g r ≤ t) ∧
      N (w.cut F (F.slab j) (F.slab_cell j)) ≤ exp (-t)) :
    Meets N w F (F.slab i) g := by
  apply via_mesh R (F.slab_cell i) subset_rfl m
  intro j hj
  obtain ⟨t,a,b⟩ := ok j hj
  refine ⟨t,fun k hk => a _ hk.2, ?_⟩
  have sub : F.slab j ⊆ F.slab i :=
    fun _ hk => Ioo_subset_Ioo (m.tiny j hj).1 (m.tiny j hj).2.1 hk
  simpa only [inter_eq_self_of_subset_right sub] using b

/-- Recover a full meets property from slabs. -/
lemma via_slabs {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
    {w : Word S L α} {g : ℝ → ℝ} (hg : Continuous g)
    (i : Band) (h : Slabs N w F i.a i.b g) :
    Meets N w F (F.slab i) g := by
  intro V sub v b hb
  apply le_exp_slack
  intro ε he
  suffices h : Meets N w F (F.slab i) (fun r => g r - ε) from
    h V sub v _ fun k hk => sub_le_sub_right (hb k hk) _
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn)
    (ε/2) (by positivity)
  obtain ⟨T,m⟩ := mesh F i hδ
  apply via_mesh_slab R m
  intro j hj
  obtain ⟨a,b,d⟩ := m.tiny j hj
  have osc (r) (hr : r ∈ Ioo j.a j.b) : |g r - g j.a| < ε/2 := by
    apply mod _ (Ioo_subset_Icc_self (Ioo_subset_Ioo a b hr)) _ ⟨a,j.lt.le.trans b⟩
    rw [Real.dist_eq]; rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith only [d,hr.2]
  exact ⟨g j.a - ε/2,fun r hr => by linarith only [(abs_lt.mp (osc r hr)).1, (abs_lt.mp (osc r hr)).2, he], h j a b _ fun r hr => by linarith only [(abs_lt.mp (osc r hr)).1, (abs_lt.mp (osc r hr)).2, he]⟩

omit [NormedField L] in
lemma to_slabs {α : Type} {N : Word S L α → ℝ}
    {w : Word S L α} {g : ℝ → ℝ} {i : Band} (h : Meets N w F (F.slab i) g) :
    Slabs N w F i.a i.b g :=
  fun _ a b t ht => h _ (fun _ hk => Ioo_subset_Ioo a b hk) _ t fun _ hk => ht _ hk

end OAI.NumberTheory.RankCircuits.Virtual
end
end
end

/- OAI_NumberTheory_RankCircuits_Virtual_Project -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Projections from additive support subspaces on regular cells
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sides_disjoint (U : Set E) (x b) :
    Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
  disjoint_left.mpr fun _ h g => (mem_half.mp h.2).not_ge (by
    have := mem_half.mp g.2
    rw [inner_neg_left,neg_lt_neg_iff] at this; exact this.le)

variable {A : Type*} [AddCommGroup A] [Module L A]

structure Grains (R : Set E → Submodule L A) : Prop where
  all (a) : a ∈ R univ
  hit_empty {a} (h : a ∈ R ∅) : a = 0
  mono : Monotone R
  split {U : Set E} {x b} (h : IsCut U x b) {a} (ha : a ∈ R U) :
    ∃ l ∈ R (U ∩ half x b), ∃ r ∈ R (U ∩ half (-x) (-b)), l+r = a
  disj {U : Set E} {x b} (h : IsCut U x b) {a}
      (hl : a ∈ R (U ∩ half x b)) (hr : a ∈ R (U ∩ half (-x) (-b))) : a = 0

namespace Grains

variable {R : Set E → Submodule L A} (G : Grains R)
    {U V : Set E} {x : E} {b : ℝ}

include G

/-- A linear map is determined on R(U) and on all R(V) disjoint from U. -/
lemma ext (p q : A →ₗ[L] A) (h : IsCell U)
    (inU : ∀ a ∈ R U, p a = q a)
    (outU : ∀ V, IsCell V → Disjoint V U → ∀ a ∈ R V, p a = q a) :
    ∀ a, p a = q a := by
  induction h with
  | univ => exact fun a => inU a (G.all a)
  | empty => exact fun a => outU _ .univ (by simp) a (G.all a)
  | @cut U h x b hx hb ih =>
    have hc : IsCut U x b := ⟨h,hx,hb⟩
    apply ih
    · intro a ha
      obtain ⟨l,hl,r,hr,rfl⟩ := G.split hc ha
      rw [map_add,map_add,inU l hl,
        outU _ hc.flip.left (sides_disjoint ..).symm r hr]
    · exact fun V hv hd => outU V hv (hd.mono_right inter_subset_left)

structure Projects (R : Set E → Submodule L A) (U : Set E) (p : A →ₗ[L] A) : Prop where
  fixes {a} (ha : a ∈ R U) : p a = a
  preserves {V : Set E} (h : IsCell V) {a} (ha : a ∈ R V) : p a ∈ R (V ∩ U)

lemma exists_projects (h : IsCell U) : ∃ p, Projects R U p := by
  induction h with
  | univ => exact ⟨LinearMap.id,fun _ => rfl,fun _ _ ha => by simpa using ha⟩
  | empty => exact ⟨0,fun ha => (G.hit_empty ha).symm, fun _ _ _ => Submodule.zero_mem _⟩
  | @cut U h x b hx hb ih =>
    obtain ⟨p,hp⟩ := ih

    have hp' (a) : p a ∈ R U := by simpa using hp.preserves .univ (G.all a)
    have hc : IsCut U x b := ⟨h,hx,hb⟩
    choose l hl hr₀ using fun a => G.split hc (hp' a)
    choose r hr he using hr₀
    have unique a y (hy : y ∈ R (U ∩ half x b))
        z (hz : z ∈ R (U ∩ half (-x) (-b))) (e : y + z = p a) : l a = y := by
      refine sub_eq_zero.mp (G.disj hc (Submodule.sub_mem _ (hl a) hy) ?_)
      rw [sub_eq_sub_iff_add_eq_add.mpr ((he a).trans (by rw [← e,add_comm y z]))]
      exact Submodule.sub_mem _ hz (hr a)
    let q : A →ₗ[L] A := {
      toFun := l
      map_add' a c :=
        unique _ _ (Submodule.add_mem _ (hl a) (hl c))
          _ (Submodule.add_mem _ (hr a) (hr c))
          (by rw [add_add_add_comm,he,he,map_add])
      map_smul' k a :=
        unique _ _ (Submodule.smul_mem _ k (hl a))
          _ (Submodule.smul_mem _ k (hr a))
          (by rw [RingHom.id_apply,← smul_add,he,map_smul])
    }
    refine ⟨q, ?_, ?_⟩
    · exact fun ha => unique _ _ ha 0 (Submodule.zero_mem _)
        (by rw [hp.fixes (G.mono inter_subset_left ha), add_zero])

    · intro V hV a ha
      have hc' : IsCut (V ∩ U) x b := ⟨hV.inter h,hx,fun hz => hb hz.2⟩
      obtain ⟨y,hy,z,hz,eq⟩ := G.split hc' (hp.preserves hV ha)
      rw [inter_assoc] at hy hz
      change l a ∈ _
      rw [unique a y (G.mono inter_subset_right hy) z (G.mono inter_subset_right hz) eq]
      exact hy

def e (U : Set E) : A →ₗ[L] A :=
  if h : IsCell U then (G.exists_projects h).choose else 0

lemma projects (h : IsCell U) : Projects R U (G.e U) := by
  rw [e,dite_eq_left h]
  exact (G.exists_projects h).choose_spec

lemma fixes (h : IsCell U) {a} (ha : a ∈ R U) : G.e U a = a :=
  (G.projects h).fixes ha

lemma supported (h : IsCell U) (a) : G.e U a ∈ R U := by
  simpa using (G.projects h).preserves .univ (G.all a)

lemma kills (h : IsCell U) (j : IsCell V) (d : Disjoint V U)
    {a} (ha : a ∈ R V) : G.e U a = 0 :=
  G.hit_empty (by simpa [d.inter_eq] using (G.projects h).preserves j ha)

lemma e_all (a) : G.e univ a = a := G.fixes .univ (G.all a)

lemma e_empty (a) : G.e ∅ a = 0 := G.hit_empty (G.supported .empty a)

lemma e_inter (h : IsCell U) (j : IsCell V) (a) :
    G.e U (G.e V a) = G.e (U ∩ V) a := by
  refine G.ext ((G.e U).comp (G.e V)) (G.e _) (h.inter j) ?_ ?_ a
  · intro c hc; rw [LinearMap.comp_apply,G.fixes j (G.mono inter_subset_right hc),
      G.fixes h (G.mono inter_subset_left hc),G.fixes (h.inter j) hc]
  · intro W w d c hc
    have d' : Disjoint (W ∩ V) U := disjoint_left.mpr fun _ g k => disjoint_left.mp d g.1 ⟨k,g.2⟩
    rw [LinearMap.comp_apply,G.kills h (w.inter j) d' ((G.projects j).preserves w hc),
      G.kills (h.inter j) w d hc]

lemma left (h : IsCut U x b) {l r a} (hl : l ∈ R (U ∩ half x b))
    (hr : r ∈ R (U ∩ half (-x) (-b))) (hadd : l+r = G.e U a) :
    G.e (U ∩ half x b) a = l := by
  have := congrArg (G.e (U ∩ half x b)) hadd.symm
  rwa [G.e_inter h.left h.cell, inter_eq_left.mpr inter_subset_left, map_add,
      G.fixes h.left hl,G.kills h.left h.flip.left (sides_disjoint ..).symm hr, add_zero] at this

lemma e_cut (h : IsCut U x b) (a) :
    G.e (U ∩ half x b) a + G.e (U ∩ half (-x) (-b)) a = G.e U a := by
  obtain ⟨l,hl,r,hr,eq⟩ := G.split h (G.supported h.cell a)
  rw [G.left h hl hr eq,G.left h.flip hr (by simpa using hl) ((add_comm r l).trans eq),eq]

lemma kills_away {a} (ha : ∀ V : Set E, 0 ∈ V → a ∈ R V)
    (h : IsCell U) (hne : 0 ∉ U) : G.e U a = 0 := by
  induction h with
  | univ => exact False.elim (hne trivial)
  | empty => exact G.e_empty a
  | @cut U h x b hx hb ih =>
    have hc : IsCut U x b := ⟨h,hx,hb⟩
    by_cases hz : 0 ∈ U
    · apply G.kills hc.left hc.flip.left (sides_disjoint ..).symm (ha _ ⟨hz,?_⟩)
      have hn : 0 ∉ half x b := fun g => hne ⟨hz,g⟩
      simp at hn ⊢
      exact hn.lt_of_ne (hb hz)
    · have := G.e_inter hc.left h a
      rwa [ih hz,map_zero, inter_eq_left.mpr inter_subset_left,eq_comm] at this

end Grains
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end

/- OAI_NumberTheory_RankCircuits_Virtual_Completion -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

universe u

/-- Action model without completeness or separatedness. -/
structure Room (S : Scene) (L : Type) (A : Type u) [NormedField L]
    [SeminormedCommRing A] [NormedAlgebra L A] where
  act : Action S L A
  contraction (F : Frame S) {U : Set F.M} (h : IsCell U) (a : A) : ‖act.e F U a‖ ≤ ‖a‖
  unit : ‖(1 : A)‖ ≤ 1
  power (a : A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n
  ultra (a b : A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖

namespace Room

open UniformSpace Completion

variable {A : Type u} [SeminormedCommRing A] [NormedAlgebra L A]
  (P : Room S L A) {F : Frame S} {U : Set F.M}

def cut (F : Frame S) (U : Set F.M) : Completion A →L[L] Completion A :=
  if h : IsCell U then
    ((P.act.e F U).mkContinuous 1 (fun a => by rw [one_mul]; exact P.contraction F h a)).completion
  else 0

lemma cut_coe (h : IsCell U) (a : A) :
    P.cut F U a = ↑(P.act.e F U a) := by
  rw [cut, dite_eq_left h, ContinuousLinearMap.completion_apply_coe]
  rfl

lemma cut_univ (F : Frame S) (a : Completion A) : P.cut F univ a = a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe .univ, P.act.univ]

lemma cut_empty (F : Frame S) (a : Completion A) : P.cut F ∅ a = 0 := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe .empty, P.act.empty, coe_zero]

lemma cut_add {x b} (h : IsCut U x b) (a) :
    P.cut F (U ∩ half x b) a + P.cut F (U ∩ half (-x) (-b)) a = P.cut F U a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe h.left,P.cut_coe h.flip.left, P.cut_coe h.cell, ← coe_add, P.act.cut F h]

lemma cut_inter {V} (h : IsCell U) (g : IsCell V) (a) :
    P.cut F U (P.cut F V a) = P.cut F (U ∩ V) a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe g,P.cut_coe h, P.cut_coe (h.inter g), P.act.inter F h g]

open scoped Pointwise in
lemma cut_mul {V W} (h : IsCell U) (g : IsCell V) (i : IsCell W) (j : U + V ⊆ W) (a b) :
    P.cut F W (P.cut F U a * P.cut F V b) = P.cut F U a * P.cut F V b := by
  refine induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [P.cut_coe h, P.cut_coe g, ← coe_mul, P.cut_coe i, P.act.mul F h g i j
    (P.act.idempotent F h a) (P.act.idempotent F g b)]

lemma cut_cross {G V} (h : Tandem false F G U V) (a) :
    P.cut G V (P.cut F U a) = P.cut F U a := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [P.cut_coe h.cell, P.cut_coe h.symm.cell, P.act.cross h (P.act.idempotent F h.cell a)]

def action : Action S L (Completion A) where
  e F U := (P.cut F U).toLinearMap
  univ := P.cut_univ
  empty := P.cut_empty
  cut _ _ _ _ h a := P.cut_add h a
  inter _ _ _ h g a := P.cut_inter h g a
  one F U h g := by
    change P.cut F U _ = _
    rw [← coe_one, P.cut_coe h, P.act.one F h g]
  one_zero F U h g := by
    change P.cut F U _ = _
    rw [← coe_one, P.cut_coe h, P.act.one_zero F h g, coe_zero]
  mul _ _ _ _ h g i j _ _ ha hb := by rw [← ha, ← hb]; exact P.cut_mul h g i j _ _
  cross h _ ha := by rw [← ha]; exact P.cut_cross h _

include P in
lemma ultra_complete (a b : Completion A) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  refine induction_on₂ a b (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a b; rw [← coe_add, norm_coe,norm_coe,norm_coe]; exact P.ultra a b

include P in
lemma power_complete (a : Completion A) (n : ℕ) (hn : 0 < n) : ‖a ^ n‖ = ‖a‖ ^ n := by
  refine induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have h : ((a^n:A):Completion A) = (a:Completion A)^n := map_pow coeRingHom a n
  rw [← h,norm_coe,norm_coe,P.power a n hn]

lemma norm_cut (h : IsCell U) (a : Completion A) : ‖P.cut F U a‖ ≤ ‖a‖ := by
  refine induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a; rw [P.cut_coe h,norm_coe,norm_coe]; exact P.contraction F h a

def model : Model S L where
  A := Completion A
  ultra := ⟨by
    intro a b c
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
    simpa using P.ultra_complete (a-b) (b-c)⟩
  unit := by rw [← coe_one,norm_coe]; exact P.unit
  power := P.power_complete
  act := P.action
  contraction _ _ h a := P.norm_cut h a

variable {α : Type} (x : (α → L) →ₐ[L] A)

def eval : Word S L α → A
| .leaf f => x f
| .add v w => eval v + eval w
| .mul v w => eval v * eval w
| .cut F U _ w => P.act.e F U (eval w)

theorem realizes
    (hx : ∀ f c, 0 ≤ c → (∀ i, ‖f i‖ ≤ c) → ‖x f‖ ≤ c) :
    Realizable.{u} (fun w => ‖P.eval x w‖) := by
  let i : A →ₐ[L] Completion A :=
    { coeRingHom with commutes' := fun r => (algebraMap_def _ _ r).symm }
  let y : P.model.Symbol α :=
    ⟨i.comp x, fun f c hc hf => (norm_coe (x f)).le.trans (hx f c hc hf)⟩
  have h (w : Word S L α) : y.eval w = ((P.eval x w): Completion A) := by
    induction w with
    | leaf => rfl
    | add _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_add]; rfl
    | mul _ _ hv hw => rw [Model.Symbol.eval,hv,hw,eval,coe_mul]; rfl
    | cut _ _ hU _ hw => rw [Model.Symbol.eval,hw,eval]; exact P.cut_coe hU _
  exact ⟨_,y,fun w => by rw [h]; exact norm_coe _⟩

end Room
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end

/- OAI_NumberTheory_RankCircuits_Virtual_Yard -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Filtration to a seminormed algebra
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

/-- Height bounds (higher = stronger), on a possibly incomplete domain. -/
structure Yard (L : Type) [NormedField L] (A : Type*) [CommRing A] [Algebra L A] where
  High : A → ℝ → Prop
  scalar (r : L) (a : ℝ) (h : ‖r‖ ≤ exp (-a)) : High (algebraMap L A r) a
  weaken {z a b} : High z a → b ≤ a → High z b
  sub {z w a} : High z a → High w a → High (z-w) a
  mul {z w a b} : High z a → High w b → High (z*w) (a+b)
  root {z a b} (n : ℕ) : 0 < n → High z b → High (z^n) (n*a) → High z a

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A) {z w : A} {a b : ℝ}

lemma high_zero (a) : Y.High 0 a := by simpa using Y.scalar 0 a (by rw [norm_zero]; positivity)

lemma neg (h : Y.High z a) : Y.High (-z) a := by simpa using Y.sub (Y.high_zero a) h

lemma add (h : Y.High z a) (g : Y.High w a) : Y.High (z+w) a := by
  simpa using Y.sub h (Y.neg g)

lemma high_one : Y.High 1 0 := by simpa using Y.scalar 1 0 (by simp)

end Yard

lemma exp_surj {r : ℝ} (hr : 0 < r) : ∃ a, r = exp (-a) :=
  ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩

lemma exp_close {r : ℝ} (hr : 0 ≤ r) {P : ℝ → Prop}
    (hc : IsClosed {t | P t}) (h : ∀ a, r < exp (-a) → P (exp (-a))) : P r :=
  hc.closure_subset <| closure_mono (show Ioi r ⊆ {t | P t} from by
    intro t ht
    obtain ⟨a,rfl⟩ := exp_surj (hr.trans_lt ht)
    exact h a ht) (by simp)

lemma exp_test {r t : ℝ} (hr : 0 ≤ r) (h : ∀ a, r < exp (-a) → t ≤ exp (-a)) : t ≤ r :=
  exp_close hr isClosed_Ici h

lemma exp_bound (r : ℝ) : ∃ a, r ≤ exp (-a) := by
  obtain ⟨a,h⟩ := exp_surj (show 0 < max 1 r from zero_lt_one.trans_le (le_max_left _ _))
  exact ⟨a,h ▸ le_max_right _ _⟩

namespace Yard
variable {A : Type*} [CommRing A] [Algebra L A]
  (Y : Yard L A)

def Bound (z : A) := ∃ a, Y.High z a

def bounded : Subalgebra L A := {
  carrier := {z | Y.Bound z}
  algebraMap_mem' r := by
    obtain ⟨a,h⟩ := exp_bound ‖r‖
    exact ⟨a,Y.scalar r a h⟩
  , add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨min a b,Y.add (Y.weaken h (min_le_left ..)) (Y.weaken g (min_le_right ..))⟩
  mul_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨_,Y.mul h g⟩
}

def Part := {z // Y.Bound z}

instance : CommRing Y.Part := inferInstanceAs (CommRing Y.bounded)
instance : Algebra L Y.Part := inferInstanceAs (Algebra L Y.bounded)

def out : Y.Part →ₐ[L] A := Y.bounded.val

lemma inj_out : Function.Injective Y.out := Subtype.val_injective

lemma bound (x : Y.Part) : Y.Bound (Y.out x) := x.2

def gauge (x : Y.Part) : ℝ := sInf {r | ∃ a, Y.High (Y.out x) a ∧ exp (-a) = r}

lemma gauge_lower (x : Y.Part) {r} (h : ∀ a, Y.High (Y.out x) a → r ≤ exp (-a)) :
    r ≤ Y.gauge x := by
  obtain ⟨a,ha⟩ := Y.bound x
  refine le_csInf ⟨_,a,ha,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩; exact h b hb

lemma gauge_nn (x : Y.Part) : 0 ≤ Y.gauge x := Y.gauge_lower x (by intros; positivity)

lemma gauge_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : Y.gauge x ≤ exp (-a) := by
  refine csInf_le ⟨0,?_⟩ ⟨a,h,rfl⟩
  rintro _ ⟨b,-,rfl⟩; exact (Real.exp_pos _).le

lemma of_gauge {x : Y.Part} {a} (h : Y.gauge x < exp (-a)) : Y.High (Y.out x) a := by
  by_contra hn
  refine h.not_ge (Y.gauge_lower x fun b hb => ?_)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact le_of_not_ge fun hab => hn (Y.weaken hb hab)

lemma gauge_add (x y : Y.Part) : Y.gauge (x+y) ≤ max (Y.gauge x) (Y.gauge y) := by
  refine exp_test ((Y.gauge_nn x).trans (le_max_left ..)) fun a h => Y.gauge_le ?_
  rw [map_add]
  exact Y.add (Y.of_gauge (max_lt_iff.mp h).1) (Y.of_gauge (max_lt_iff.mp h).2)

lemma gauge_neg (x : Y.Part) : Y.gauge (-x) ≤ Y.gauge x :=
  Y.gauge_lower x fun _ h => Y.gauge_le (by rw [map_neg]; exact Y.neg h)

lemma gauge_mul (x y : Y.Part) : Y.gauge (x*y) ≤ Y.gauge x * Y.gauge y := by
  refine exp_close (Y.gauge_nn x) (P := fun r => _ ≤ r * _)
      (isClosed_le continuous_const (continuous_id'.mul continuous_const)) ?_
  intro a h
  refine exp_close (Y.gauge_nn y) (P := fun r => _ ≤ _ * r)
      (isClosed_le continuous_const (continuous_const.mul continuous_id')) ?_
  intro b g
  rw [← Real.exp_add,← neg_add]
  exact Y.gauge_le (by rw [map_mul]; exact Y.mul (Y.of_gauge h) (Y.of_gauge g))

def seminorm : AddGroupSeminorm Y.Part := {
  toFun := Y.gauge
  map_zero' := le_antisymm
    (exp_test le_rfl (fun a _ => Y.gauge_le (by rw [map_zero]; exact Y.high_zero a)))
    (Y.gauge_nn _)
  , add_le' x y := (Y.gauge_add x y).trans (max_le (le_add_of_nonneg_right (Y.gauge_nn y)) (le_add_of_nonneg_left (Y.gauge_nn x)))
  neg' x := le_antisymm (Y.gauge_neg x) (by simpa using Y.gauge_neg (-x))
}

instance : SeminormedCommRing Y.Part :=
  { (inferInstance : CommRing Y.Part), Y.seminorm.toSeminormedAddCommGroup with
    norm_mul_le := Y.gauge_mul }

lemma norm_le {x : Y.Part} {a} (h : Y.High (Y.out x) a) : ‖x‖ ≤ exp (-a) := Y.gauge_le h

lemma of_lt {x : Y.Part} {a} (h : ‖x‖ < exp (-a)) : Y.High (Y.out x) a := Y.of_gauge h

lemma norm_map (r : L) : ‖algebraMap L Y.Part r‖ ≤ ‖r‖ :=
  exp_test (norm_nonneg _) fun a h => Y.norm_le (by rw [AlgHom.commutes]; exact Y.scalar r a h.le)

instance : NormedAlgebra L Y.Part where
  norm_smul_le r z := by
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (Y.norm_map _) (norm_nonneg _))

lemma unit : ‖(1 : Y.Part)‖ ≤ 1 := by simpa using Y.norm_map 1

lemma ultra (x y : Y.Part) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := Y.gauge_add x y
lemma power (x : Y.Part) (n : ℕ) (hn : 0 < n) : ‖x^n‖ = ‖x‖^n := by
  refine (norm_pow_le' x hn).antisymm (exp_test (norm_nonneg _) fun a h => ?_)
  obtain ⟨d,rfl⟩ : ∃ d : ℝ, a = n*d := ⟨a/n, (mul_div_cancel₀ a (Nat.cast_ne_zero.mpr hn.ne')).symm⟩
  obtain ⟨b,hb⟩ := Y.bound x
  have hh := Y.of_lt h
  rw [map_pow] at hh
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (Y.norm_le (Y.root n hn hb hh)) _

end Yard
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end

/- OAI_NumberTheory_RankCircuits_Virtual_Charge -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Affine charge on a positive window
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Momentum MeasureTheory

def charge (F : Frame S) (U : Set F.M) (a b : ℝ) :=
  U.indicator (fun k => a + b*k.fst)

def fee (F : Frame S) (U : Set F.M) (a b : ℝ) :=
  F.mass U * a + F.moment U * b

variable {F : Frame S} {U : Set F.M}

lemma charge_nn {a b : ℝ} (h : ∀ k ∈ U, 0 ≤ a + b*k.fst) (k) :
    0 ≤ charge F U a b k := indicator_nonneg h k

lemma charge_info (w : F.Window U) (a b : ℝ) :
    Integrable (charge F U a b) (Λ F.M) ∧
    ∫ k, charge F U a b k ∂(Λ F.M) = fee F U a b := by
  have ms := w.cell.isOpen.measurableSet
  obtain ⟨i,hi⟩ := w.bounded
  have f : Λ F.M U < ⊤ := (measure_mono hi).trans_lt (by rw [F.measure_slab]; exact ENNReal.ofReal_lt_top)
  have c : IntegrableOn (fun _ => a) U (Λ F.M) := integrableOn_const f.ne
  have r : IntegrableOn (fun k => k.fst) U (Λ F.M) := by
    apply (show IntegrableOn (fun _ => i.b) U (Λ F.M) from integrableOn_const f.ne).mono'
    · simp_rw [← F.inner_H]; fun_prop
    · filter_upwards [ae_restrict_mem ms] with k hk
      rw [Real.norm_eq_abs, abs_of_pos (i.pos.trans (hi hk).1)]
      exact (hi hk).2.le
  unfold IntegrableOn at c r
  refine ⟨(integrable_indicator_iff ms).mpr (c.add (r.const_mul _)), ?_⟩
  rw [charge, integral_indicator ms, integral_add c (r.const_mul _),
    integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm b]
  rfl

end OAI.NumberTheory.RankCircuits.Virtual
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Faces -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

namespace Sector

/-- Finite list of nonzero functionals cutting out the cone (`cone_faces`).
Includes `-coord none` for vertical constraint; redundancy allowed. -/
def faces (K : Sector ι) : Finset (Face ι) :=
  insert (-coord none) (K.poly.choose.erase 0)

@[simp] theorem back_mem_faces (K : Sector ι) : -coord none ∈ K.faces :=
  Finset.mem_insert_self ..

theorem faces_nonempty (K : Sector ι) : K.faces.Nonempty :=
  ⟨_, K.back_mem_faces⟩

@[simp] theorem zero_notMem_faces (K : Sector ι) : 0 ∉ K.faces := by
  simp [faces, eq_comm]
  intro e
  simpa using DFunLike.congr_fun e (dir 0)

variable {K : Sector ι} {p : Mom ι}

theorem mem_iff_faces {x : Slope ι} : x ∈ K ↔ ∀ f ∈ K.faces, f (dir x) ≤ 0 := by
  change x ∈ K.carrier ↔ _
  rw [K.poly.choose_spec x]
  simp [faces]
  constructor
  · exact fun h f _ => h f
  · intro h f
    by_cases e : f = 0
    · simp [e]
    · exact h f e

theorem facets_le (hp : p ∈ K.cone) : ∀ f ∈ K.faces, f p ≤ 0 := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hp
  intro f hf
  rw [map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hr (mem_iff_faces.mp hx _ hf)

theorem cone_slice_compact (K : Sector ι) (r : ℝ) :
    IsCompact {p ∈ K.cone | p none ≤ r} := by
  have : {p ∈ K.cone | p none ≤ r} =
      (fun t : ℝ × Slope ι => t.1 • dir t.2) '' (Icc 0 r ×ˢ (K : Set (Slope ι))) := by
    ext p
    constructor
    · rintro ⟨⟨t,ht,x,hx,rfl⟩,tr⟩
      exact ⟨(t,x), ⟨⟨ht,by simpa using tr⟩,hx⟩, rfl⟩
    · rintro ⟨⟨t,x⟩,⟨⟨ht,tr⟩,hx⟩,rfl⟩
      exact ⟨⟨_,ht,_,hx,rfl⟩, by simpa using tr⟩
  rw [this]
  exact (isCompact_Icc.prod K.compact).image (continuous_fst.smul (continuous_dir.comp continuous_snd))

theorem cone_faces : p ∈ K.cone ↔ ∀ f ∈ K.faces, f p ≤ 0 := by
  refine ⟨facets_le, fun h => ?_⟩
  have p0 : 0 ≤ p none := by simpa using h _ K.back_mem_faces
  obtain ⟨x,hx⟩ := K.nonempty
  have lim : Tendsto (fun t : ℝ => p + t • dir x) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • dir x) :=
      continuous_const.add (continuous_id'.smul continuous_const)
    simpa [ContinuousWithinAt, zero_smul, add_zero] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
  refine ((K.cone_slice_compact (p none + 1)).isClosed.mem_of_tendsto lim ?_).1

  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have tp : 0 < (p + t • dir x) none := by simpa using add_pos_of_nonneg_of_pos p0 ht.1
  refine ⟨(cone_iff tp).mpr (mem_iff_faces.mpr ?_), by simpa using ht.2⟩
  intro f hf
  apply nonpos_of_mul_nonpos_right _ tp
  rw [← smul_eq_mul, ← map_smul, smul_dir_slope tp.ne', map_add, map_smul]
  exact add_nonpos (h _ hf) (mul_nonpos_of_nonneg_of_nonpos ht.1.le (mem_iff_faces.mp hx _ hf))

theorem cone_closed (K : Sector ι) : IsClosed K.cone := by
  rw [show K.cone = ⋂ f ∈ K.faces, {p | f p ≤ 0} by ext; simp [cone_faces]]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le f.continuous continuous_const

theorem add {q : Mom ι} (hp : p ∈ K.cone) (hq : q ∈ K.cone) : p + q ∈ K.cone :=
  cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_nonpos (facets_le hp _ hf) (facets_le hq _ hf)

theorem cone_convex (K : Sector ι) : Convex ℝ K.cone :=
  fun _ hp _ hq _ _ ha hb _ => add (smul ha hp) (smul hb hq)

end Sector

theorem interior_half {f : Face ι} (hf : f ≠ 0) (r : ℝ) :
    interior (f ⁻¹' Iic r) = f ⁻¹' Iio r := by
  have e : f.toLinearMap ≠ 0 := fun e => hf (DFunLike.ext _ _ (fun x => by
    have := DFunLike.congr_fun e x; exact this))
  have o := f.isOpenMap (LinearMap.surjective_of_ne_zero e)
  rw [← o.preimage_interior_eq_interior_preimage f.continuous, interior_Iic]

namespace Sector
variable {K : Sector ι} {p : Mom ι}

theorem interior_cone_faces : p ∈ interior K.cone ↔ ∀ f ∈ K.faces, f p < 0 := by
  constructor
  · intro h f hf
    have ne : f ≠ 0 := by rintro rfl; simp at hf
    have sub : K.cone ⊆ f ⁻¹' Iic 0 := fun _ h => facets_le h _ hf
    simpa [interior_half ne] using interior_mono sub h
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have : ∀ᶠ q in 𝓝 p, ∀ f ∈ K.faces, f q ≤ 0 :=
      (eventually_all_finset K.faces).mpr fun f hf =>
        (f.continuous.tendsto p).eventually (ge_mem_nhds (h _ hf))
    exact this.mono fun _ => cone_faces.mpr

theorem pos (hp : p ∈ interior K.cone) : 0 < p none := by
  simpa using interior_cone_faces.mp hp _ K.back_mem_faces

theorem smul_interior {r : ℝ} (hr : 0 < r) (hp : p ∈ interior K.cone) :
    r • p ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_smul]
    exact mul_neg_of_pos_of_neg hr (interior_cone_faces.mp hp _ hf)

theorem interior_add {q : Mom ι} (hp : p ∈ interior K.cone) (hq : q ∈ K.cone) :
    p + q ∈ interior K.cone :=
  interior_cone_faces.mpr fun f hf => by
    rw [map_add]
    exact add_neg_of_neg_of_nonpos (interior_cone_faces.mp hp _ hf) (facets_le hq _ hf)

theorem interior_cone_iff :
    p ∈ interior K.cone ↔ 0 < p none ∧ slope p ∈ interior (K : Set (Slope ι)) := by
  constructor
  · intro hp
    refine ⟨pos hp, ?_⟩
    have h := smul_interior (inv_pos.mpr (pos hp)) hp
    rw [← show dir (slope p) = (p none)⁻¹ • p by
      conv_rhs => rhs; rw [← smul_dir_slope (pos hp).ne']
      rw [inv_smul_smul₀ (pos hp).ne']] at h
    exact interior_mono (show dir ⁻¹' K.cone ⊆ (K : Set (Slope ι)) from fun _ =>
      (dir_mem_cone _).mp) (preimage_interior_subset_interior_preimage continuous_dir h)
  · rintro ⟨hp,hq⟩
    rw [mem_interior_iff_mem_nhds] at hq ⊢
    filter_upwards [(continuousAt_slope hp.ne') hq,
      (continuous_apply none).continuousAt (lt_mem_nhds hp)] with q hq' hq0
    exact (cone_iff hq0).mpr hq'

@[simp] theorem dir_mem_interior_cone (x : Slope ι) :
    dir x ∈ interior K.cone ↔ x ∈ interior (K : Set (Slope ι)) := by
  simp [interior_cone_iff]

theorem interior_faces {x : Slope ι} :
    x ∈ interior (K : Set (Slope ι)) ↔ ∀ f ∈ K.faces, f (dir x) < 0 := by
  rw [← dir_mem_interior_cone, interior_cone_faces]

end Sector
end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Flag -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Matrix

open Burke Route

namespace Fleet

def priority (F : Fleet) : F.Slot → ℤ
  | ⟨_,.inl (i,j)⟩ => cx i j
  | ⟨_,.inr (k,i)⟩ => cy k i

/-- Monomial weight shared by all routes. -/
def weight (F : Fleet) : Weight F.Slot :=
  Finsupp.liftAddHom (fun s =>
    ⟨⟨fun n => n * F.priority s, by simp⟩,fun _ _ => by simp [add_mul]⟩)

lemma weight_one {F : Fleet} (s : F.Slot) :
    F.weight (Finsupp.single s 1) = F.priority s := by simp [weight]

variable (F : Fleet)
variable (K : Type) [CommRing K]

/-- Entry polynomial in slot variables. -/
def quad (e : F.Entry) : MvPolynomial F.Slot K :=
  ∑ i, X (F.x e.1 i e.2.2) * X (F.y e.1 e.2.1 i)

end Fleet

namespace Flag

variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

def xw (i : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  if h : r.Mark i then Finsupp.single (F.x k a (lane h)) 1 else 0

def yw (j : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  Finsupp.single (F.y k (r.row j) a) 1

/-- Exponents in determinant term. -/
def tracks (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :=
  ∑ i, (xw k r i (f i) + yw k r (p i) (f i))

theorem charge (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :
    F.weight (tracks k r f p) = r.charge f p := by
  rw [tracks,map_sum,Route.charge]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add,yw,Fleet.weight_one]
  congr 1
  rw [xw,cx']
  split
  · rw [Fleet.weight_one]; rfl
  · rw [map_zero]

/-- Route monomial exponents; see `path_at_x`, `path_at_y`. -/
def path := tracks k r Subtype.val 1

variable (K : Type) [CommRing K]

/-- Use columns of Y, except columns of YX for marks. -/
def mat : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => if h : r.Mark i then
    F.quad K ⟨k, r.row j, lane h⟩ else X (F.y k (r.row j) i)

def factor (i : r.Node) (a : (F.c k).Col) : MvPolynomial F.Slot K :=
  if h : r.Mark i then X (F.x k a (lane h)) else if a = i then 1 else 0

/-- Select single term per column from column expansion on Y. -/
def sel (f : r.Node → (F.c k).Col) : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => factor k r K i (f i) * X (F.y k (r.row j) (f i))

theorem det_sum : (mat k r K).det = ∑ f, (sel k r K f).det := by
  have mult j i : mat k r K j i =
      ∑ a, factor k r K i a * X (F.y k (r.row j) a) := by
    by_cases h : r.Mark i
    · simp [mat,factor,h,Fleet.quad]
    · simp [mat,factor,h]
  simp_rw [det_apply',mult,Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]; rfl

/-- Distinct Y columns, respecting unmarked columns. -/
def Good (f : r.Node → (F.c k).Col) :=
  Function.Injective f ∧ ∀ i, ¬ r.Mark i → f i = i

/-- Discard other assignments before comparing term weights. -/
theorem det_zero {f : r.Node → (F.c k).Col} (h : ¬ Good k r f) :
    (sel k r K f).det = 0 := by
  refine (Matrix.det_mul_row (fun i => factor k r K i (f i))
    (of fun j i => X (F.y k (r.row j) (f i)))).trans ?_
  by_cases inj : Function.Injective f
  · have : ¬ ∀ i, ¬ r.Mark i → f i = i := fun rule => h ⟨inj,rule⟩
    push Not at this
    obtain ⟨i,hm,ne⟩ := this
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [factor,dite_eq_right hm, ite_eq_right ne])) _
  · obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp inj
    exact mul_eq_zero_of_right _ (det_zero_of_column_eq ne fun _ => by simp [e])

theorem term_lead {f : r.Node → (F.c k).Col} (h : Good k r f) (p : Equiv.Perm r.Node) :
    Lead F.weight (∏ i, sel k r K f (p i) i) (tracks k r f p) := by
  refine Lead.prod _ (fun i _ => ?_)
  rw [sel,of_apply]
  apply Lead.mul _ (Lead.mon _ _)
  rw [factor,xw]
  split
  · exact Lead.mon _ _
  · rw [ite_eq_left (h.2 i ‹_›)]
    exact Lead.mon _ _

theorem coeff_edge (b : F.Slot →₀ ℕ) (low : F.weight b ≤ F.weight (path k r)) :
    (mat k r K).det.coeff b = (monomial (path k r) 1).coeff b := by
  have off (f : r.Node → (F.c k).Col) (h : Good k r f) (p : Equiv.Perm r.Node)
      (ne : ¬ (f = Subtype.val ∧ p = 1)) :
      ((Equiv.Perm.sign p : ℤ) • ∏ i, sel k r K f (p i) i).coeff b = 0 := by
    rw [coeff_smul]
    apply smul_eq_zero_of_right
    by_contra nz
    have cheap := ((term_lead k r K h p).lower nz).trans low
    rw [charge,path,charge] at cheap
    exact ne (r.priority f p h.1 h.2 cheap)
  rw [det_sum,coeff_sum,Finset.sum_eq_single_of_mem Subtype.val (Finset.mem_univ _)]
  · have good : Good k r Subtype.val := ⟨Subtype.val_injective,fun _ _ => rfl⟩
    rw [det_apply,coeff_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _),map_one,one_smul]
    · exact (term_lead k r K good 1).coeff_match low
    · exact fun p _ ne => off _ good p (fun h => ne h.2)
  · intro f _ ne
    by_cases h : Good k r f
    · rw [det_apply,coeff_sum]
      exact Finset.sum_eq_zero fun p _ => off f h p (fun e => ne e.1)
    · rw [det_zero k r K h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- Route determinant leads with the route monomial (`priority`). -/
theorem lead : Lead F.weight (mat k r K).det (path k r) where
  one := (coeff_edge k r K _ le_rfl).trans (by simp [coeff_monomial])
  vanish b ne low := (coeff_edge k r K b low).trans (by simp [coeff_monomial,ne.symm])

end Flag
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Coupon -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Rules of availability (instantiate at center in `Gas.furnace`). -/
structure Fuel (A : Type) [CommRing A] where
  ok : ℝ → A → Prop
  zero a : ok a 0
  one : ok 0 1
  neg {a x} : ok a x → ok a (-x)
  add {a x y} : ok a x → ok a y → ok a (x+y)
  mul {a b x y} : ok a x → ok b y → ok (a+b) (x*y)

namespace Fuel

variable {A ι : Type} [CommRing A] (f : Fuel A)

lemma sum {a} (s : Finset ι) {x : ι → A} (h : ∀ i ∈ s, f.ok a (x i)) :
    f.ok a (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => f.add) (f.zero _) h

lemma prod (s : Finset ι) {a : ι → ℝ} {x : ι → A} (h : ∀ i ∈ s, f.ok (a i) (x i)) :
    f.ok (∑ i ∈ s, a i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact f.one
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact f.mul (h i (by simp)) (ih (fun _ hj => h _ (by simp [hj])))

lemma pow {a} {x : A} (h : f.ok a x) (n : ℕ) : f.ok (a*n) (x^n) := by
  induction n with
  | zero => simpa using f.one
  | succ n ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact f.mul ih h

/-- Pay column scores; determinant gets sum. -/
lemma det [Fintype ι] [DecidableEq ι] (B : Matrix ι ι A) {a : ι → ℝ}
    (h : ∀ j i, f.ok (a i) (B j i)) : f.ok (∑ i, a i) B.det := by
  rw [Matrix.det_apply]
  refine f.sum _ fun p _ => ?_
  have term := f.prod Finset.univ (fun i _ => h (p i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
  · simpa [e]
  · simpa [e] using f.neg term

end Fuel

variable {σ : Type} [Fintype σ]
variable {K : Type} [CommRing K]

/-- Score on monomials induced by variable scores. -/
def linear (s : σ → ℝ) : (σ →₀ ℕ) →+ ℝ where
  toFun a := ∑ i, s i * a i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]

theorem linear_one (s : σ → ℝ) (i : σ) : linear s (Finsupp.single i 1) = s i := by
  simp [linear,Finsupp.single_apply]

open MvPolynomial

lemma Fuel.mon (f : Fuel (MvPolynomial σ K)) {s}
    (h : ∀ i, f.ok (s i) (X i)) (a : σ →₀ ℕ) :
    f.ok (linear s a) (monomial a 1) := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  exact f.prod Finset.univ (fun i _ => f.pow (h i) _)

namespace Flag

open Burke Route
variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

lemma path_at_y (i : (F.c k).Col) (j : (F.c k).Row) :
    path k r (F.y k j i) = if r.y i j then 1 else 0 := by
  rw [path,tracks,Finsupp.finsetSum_apply]
  have miss (a : r.Node) : xw k r a a (F.y k j i) = 0 := by
    rw [xw]
    split <;> simp [Fleet.x,Fleet.y,Chunk.x,Chunk.y]
  simp only [Finsupp.add_apply, miss, zero_add]
  simp only [Equiv.Perm.one_apply, yw,
    Finsupp.single_apply, Fleet.y, Chunk.y, Sigma.mk.injEq, heq_eq_eq, true_and,
    Sum.inr.injEq, Prod.mk.injEq]
  by_cases h : r.y i j
  · let a : r.Node := ⟨i,j,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [ite_eq_left (And.intro ((r.row_eq a j).mp h) (show a.val = i from rfl))]
    · exact fun b _ ne => ite_eq_right fun e => ne (Subtype.ext e.2)
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (by
      rintro ⟨rfl,rfl⟩; exact h (r.row_mem b))

lemma path_at_x (i : (F.c k).Col) (j : (F.c k).Lane) :
    path k r (F.x k i j) = if r.x i j then 1 else 0 := by
  rw [path,tracks,Finsupp.finsetSum_apply]
  have miss (a : r.Node) : yw k r a a (F.x k i j) = 0 := by
    simp [yw,Fleet.x,Fleet.y,Chunk.x,Chunk.y]
  simp only [Finsupp.add_apply, Equiv.Perm.one_apply, miss,add_zero]
  by_cases h : r.x i j
  · let a : r.Node := ⟨i,r.link h⟩
    have mark : r.Mark a := ⟨j,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [xw,dite_eq_left mark,(lane_eq mark j).mp h,Finsupp.single_eq_same]
    · intro b _ ne
      have : b.val ≠ i := fun e => ne (Subtype.ext e)
      rw [xw]; split <;> simp [Fleet.x,Chunk.x,this]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [xw]; split
    · rename_i hb
      rw [Finsupp.single_apply,ite_eq_right]
      simp only [Fleet.x,Chunk.x,Sigma.mk.injEq, heq_eq_eq,true_and,
        Sum.inl.injEq, Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩; exact h (lane_mem hb)
    · rfl

lemma path_out (k' : F.I) (ne : k ≠ k') (s : (F.c k').Slot) :
    path k r ⟨k',s⟩ = 0 := by
  rw [path,tracks,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.add_apply,xw,yw]
  split <;> simp [Fleet.x,Fleet.y,ne]

theorem marks :
    r.marks = ∑ i, if r.Mark i then 1 else 0 := by
  unfold Route.marks
  have sub :
      (∑ i : r.Node, ∑ j, if r.x i j then 1 else 0) =
        ∑ i, ∑ j, if r.x i j then 1 else 0 := by
    refine (Finset.sum_subtype (Finset.univ.filter fun i => ∃ j, r.y i j)
      (fun _ => by simp)
      (fun i => ∑ j, if r.x i j then 1 else 0)).symm.trans ?_
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun hx =>
        hn (Finset.mem_filter.mpr ⟨hi,r.link hx⟩))
  rw [←sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    simp [lane_eq h]
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j,e⟩

/-- Score route determinant: linear plus bonus e per mark. -/
theorem coupon (f : Fuel (MvPolynomial F.Slot K)) (s : ℝ) (e : F.I → ℝ)
    (var : ∀ i, f.ok s (X i))
    (out : ∀ j, f.ok (2*s+e j.1) (F.quad K j)) :
    f.ok (linear (fun _ => s) (path k r) + e k * r.marks) (mat k r K).det := by
  rw [path,tracks,map_sum,marks,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply f.det
  intro j i
  simp only [mat,Matrix.of_apply,map_add,yw,linear_one,xw]
  by_cases h : r.Mark i
  · rw [dite_eq_left h,ite_eq_left h,dite_eq_left h,linear_one,Nat.cast_one,mul_one,←two_mul]
    exact out ⟨k,_⟩
  · simpa [h] using var (F.y k (r.row j) i)

end Flag
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Single -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {I J : Type} [Fintype I] [Fintype J] {A : I → ℝ} {f : (I → ℕ) → ℝ}
variable {x : J → I} {y : I}

/-- Scalar service: if y has enough resource to serve all x-demand,
assume payoff at least total demand. Lower bound expectation:
sum over shipped states (injectively raise y by demand), use
Bernoulli inequality for weight factor and second moment. -/
theorem single (h : ∀ i, 0 ≤ A i) (inj : Function.Injective x) (ne : ∀ j, x j ≠ y)
    (pay : ∀ z : I → ℕ, (∑ j, z (x j)) ≤ z y → (∑ j, (z (x j):ℝ)) ≤ f z)
    (nn : ∀ z, 0 ≤ f z)
    {a : ℝ} (hf : (iid A).Mean f a) :
    let M := ∑ j, A (x j)
    M * (1 - (2*M+1)/(A y+1)) ≤ a := by
  intro M
  let n (z : I → ℕ) := ∑ j, z (x j)
  let ship (z : I → ℕ) (i : I) := z i + if i=y then n z else 0
  have ship_n z : n (ship z) = n z := by simp [n,ship,ne]
  have hi : Function.Injective ship := by
    intro z w e
    have g := congrArg n e
    simp only [ship_n] at g
    funext i
    exact Nat.add_right_cancel (show z i + (if i=y then n z else 0) = _
      from by rw [g]; simpa [ship,g] using congrFun e i)
  have hy := h y
  have wage (z) : (iid A).w z * ((n z:ℝ) - (A y+1)⁻¹ * (n z:ℝ)^2)
      ≤ (iid A).w (ship z) * f (ship z) := by
    have py : (n z:ℝ) ≤ f (ship z) := by
      rw [←ship_n z]
      unfold n; rw [Nat.cast_sum]
      apply pay
      change n (ship z) ≤ _
      rw [ship_n]
      simp [ship]
    rw [show (iid A).w (ship z) = (iid A).w z * ratio (A y)^n z by
      simp only [iid,Die.pi,geom,Function.comp_apply,ship,pow_add,←mul_assoc]
      rw [prod_mul_distrib]
      simp [apply_ite]]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) ((iid A).nn z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left py (pow_nonneg (ratio_nonneg _) _))
    rw [show ratio (A y) = 1 + -(A y+1)⁻¹ by rw [ratio, max_eq_left hy]; field_simp <;> ring]
    nlinarith only [mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (show -2 ≤ -(A y+1)⁻¹ by linarith only [inv_le_one_of_one_le₀ (show 1 ≤ A y + 1 by linarith only [hy])]) (n z)) (Nat.cast_nonneg (n z))]
  let V := ∑ j, A (x j)*(A (x j)+1)
  have m1 : (iid A).Mean (fun z => (n z:ℝ)) M := by simpa [M,n] using iid_first h x
  have m2 : (iid A).Mean (fun z => (n z:ℝ)^2) (V+M^2) := by
    convert! ((iid_second h inj).add (m1.scale (2*M))).sub (mean_const _ (M^2)) using 1
    · ext; simp only [n,M,Nat.cast_sum]; ring
    · unfold V; ring
  have vv : V ≤ M*(M+1) := by
    calc
      _ ≤ ∑ j, A (x j)*(M+1) := by
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left
          (by gcongr; exact single_le_sum (fun _ _ => h _) hj) (h _)
      _ = _ := by rw [← sum_mul]
  refine le_trans (b := M - (A y+1)⁻¹ * (V+M^2)) (by
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left vv (inv_nonneg.mpr (add_nonneg hy zero_le_one))]) ?_
  apply hasSum_le_of_sum_le (m1.sub (m2.scale _))
  intro s
  refine (sum_le_sum (fun z _ => wage z)).trans ?_
  simpa only [sum_map] using! sum_le_hasSum (s.map ⟨_,hi⟩)
    (fun z _ => mul_nonneg ((iid A).nn z) (nn z)) hf

end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Stencil -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

namespace Fleet

/-- The retained incidences at an output probe. -/
def kept (j : F.Entry) (s t : F.Slot) :=
  ∃ i, s = F.x j.1 i j.2.2 ∧ t = F.y j.1 j.2.1 i

end Fleet

/-- Slot substitution and degeneration data. -/
structure Stencil (C : Frame S) (F : Fleet) (G : Type) where
  /-- slot window -/
  D : F.Slot → Set C.M
  /-- output window -/
  Z : F.Entry → Set C.M
  slot (s) : C.Window (D s)
  out (j) : C.Window (Z j)
  tag : F.Slot → G
  edge : F.Entry → G → G → Prop
  h : F.I → ℝ
  R : F.Slot → ℝ
  q : ℝ

/-- The old symbol windows. -/
structure Desk (C : Frame S) (I G : Type) where
  U : I → Set C.M
  win (i) : C.Window (U i)
  tag : I → G
  /-- uniform threshold for full readout (`cap` charges this per mass) -/
  d : ℝ

namespace Stencil
variable (J : Stencil C F G)

/-- Term present in the slot-substituted readout. -/
def has (j : F.Entry) (s t : F.Slot) := J.edge j (J.tag s) (J.tag t)

/-- Degeneration scores. -/
structure Scores where
  a : F.Slot → C.M → ℝ
  b : F.Entry → C.M → ℝ
  cont_slot (s) : ContinuousOn (a s) (closure (J.D s))
  cont_out (j) : ContinuousOn (b j) (closure (J.Z j))
  agree : ∀ j s t, Fleet.kept j s t → ∀ p ∈ J.D s, ∀ r ∈ J.D t,
    a s p + a t r = b j (p+r)
  gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
    ∀ p ∈ J.D s, ∀ r ∈ J.D t, p+r ∈ J.Z j →
      b j (p+r) + 1 ≤ a s p + a t r

/-- Adequate credit certificate. In particular, matrix-product terms
are present and land inside the output window, and scores pick them out. -/
structure Good : Prop where
  compact_slot (s) : IsCompact (closure (J.D s))
  compact_out (j) : IsCompact (closure (J.Z j))
  kept_has : ∀ j s t, Fleet.kept j s t → J.has j s t
  kept_sum : ∀ j s t, Fleet.kept j s t → J.D s + J.D t ⊆ J.Z j
  scores : Nonempty J.Scores
  high (j) : 0 < J.h j
  wet : F.Wet J.R J.q
  rate (s) : J.R s < C.mass (J.D s)

/-- Compatibility with old-symbol data: coverage by the right windows,
and full threshold dominates output thresholds. -/
structure Fits (L : Desk C I G) : Prop where
  cover (s) : ∀ p ∈ closure (J.D s), ∃ i, J.tag s = L.tag i ∧ p ∈ L.U i
  low (j) : J.h j ≤ L.d
  pos : 0 < L.d

/-- Credit claimed against quadratic readout by the `Bank` inequality. -/
def credit := F.payoff J.R J.q J.h

end Stencil

/-- Charge full reads at unit rate per threshold per window mass. -/
def Desk.cap (L : Desk C I G) := ∑ i, L.d * C.mass (L.U i)

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Height -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

abbrev Tone := ℝ × ℝ × ℝ

namespace Tone

/-- Lex positive. -/
def Up (x : Tone) :=
  x.1 ≤ 0 → x.1 = 0 ∧ (x.2.1 ≤ 0 → x.2.1 = 0 ∧ 0 < x.2.2)

lemma boost {K : Set Tone} (cp : IsCompact K) (f g : Tone → ℝ)
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ K, f x ≤ 0 → f x = 0 ∧ 1 < g x) :
    ∃ a : ℝ, ∀ x ∈ K, 1 < a*f x + g x := by
  have hp (x) (hx : x ∈ K) (hg : g x ≤ 1) : 0 < f x :=
    lt_of_not_ge fun he => hg.not_gt (h x hx he).2
  obtain ⟨b,hb⟩ := (cp.inter_right (isClosed_le cg continuous_const)).bddAbove_image
    (f := fun x => (1-g x)/f x)
    ((continuous_const.sub cg).continuousOn.div cf.continuousOn
      (fun x e => (hp x e.1 e.2).ne'))
  refine ⟨max (b+1) 0,fun x hx => ?_⟩
  rcases le_or_gt (g x) 1 with hg|hg
  · rw [← sub_lt_iff_lt_add, ← div_lt_iff₀ (hp _ hx hg)]
    exact lt_of_le_of_lt (hb ⟨x,⟨hx,hg⟩,rfl⟩)
      (lt_of_lt_of_le (lt_add_one _) (le_max_left ..))
  · have hf : 0 ≤ f x := le_of_not_gt fun hn => hn.ne (h _ hx hn.le).1
    exact hg.trans_le (le_add_of_nonneg_left (mul_nonneg (le_max_right ..) hf))

/-- Uniform scalarization on any compact lex-positive set. -/
lemma shift {K : Set Tone} (cp : IsCompact K) (h : ∀ x ∈ K, Up x) :
    ∃ f : Tone →L[ℝ] ℝ, ∀ x ∈ K, 1 ≤ f x := by
  have cp' := cp.inter_right (isClosed_le continuous_fst (continuous_const (y := 0)))
  have cp'' := cp'.inter_right
    (isClosed_le continuous_snd.fst (continuous_const (y := 0)))
  obtain ⟨c,hc⟩ := boost cp'' (fun x => x.2.2) (fun _ => 0)
    (by fun_prop) (by fun_prop) (fun x m u =>
      False.elim (u.not_gt (((h x m.1.1 m.1.2).2 m.2).2)))
  simp only [add_zero] at hc
  obtain ⟨b,hb⟩ := boost cp' (fun x => x.2.1) (fun x => c*x.2.2)
    (by fun_prop) (by fun_prop)
    (fun x m u => ⟨((h x m.1 m.2).2 u).1,hc x ⟨m,u⟩⟩)
  obtain ⟨a,ha⟩ := boost cp Prod.fst (fun x => b*x.2.1 + c*x.2.2)
    (by fun_prop) (by fun_prop) (fun x m u => ⟨(h x m u).1,hb x ⟨m,u⟩⟩)
  exact ⟨{ toFun := fun x => a*x.1 + (b*x.2.1 + c*x.2.2)
           map_add' := by intros; simp; ring
           map_smul' := by intros; simp; ring
           cont := by fun_prop },
    fun x hx => (ha x hx).le⟩

end Tone

namespace Stencil
open OAI.NumberTheory.RankCircuits Spectrum Set
variable {S : Scene} {C : Frame S} {F : Fleet} {G : Type}

/-- From continuous three-level scores with strict off-match gap on compact
closures to continuous scores with gap at least one on windows. -/
lemma tunes {J : Stencil C F G}
    (cp : ∀ s, IsCompact (closure (J.D s)))
    (a : F.Slot → C.M → Tone) (b : F.Entry → C.M → Tone)
    (ca : ∀ s, Continuous (a s)) (cb : ∀ j, Continuous (b j))
    (agree : ∀ j s t, Fleet.kept j s t → ∀ p r,
      p ∈ J.D s → r ∈ J.D t → a s p + a t r = b j (p+r))
    (gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
      ∀ p ∈ closure (J.D s), ∀ r ∈ closure (J.D t), p+r ∈ closure (J.Z j) →
        Tone.Up (a s p + a t r - b j (p+r))) :
    Nonempty J.Scores := by
  let D j s t := (closure (J.D s) ×ˢ closure (J.D t)) ∩
    {x | x.1+x.2 ∈ closure (J.Z j)}
  let f j s t (x : C.M × C.M) := a s x.1 + a t x.2 - b j (x.1+x.2)
  let K := ⋃ j, ⋃ s, ⋃ t, ⋃ (_ : J.has j s t ∧ ¬ Fleet.kept j s t), f j s t '' D j s t
  have h : IsCompact K := isCompact_iUnion fun j => isCompact_iUnion fun s =>
    isCompact_iUnion fun t => isCompact_iUnion fun _ =>
      (((cp s).prod (cp t)).inter_right
        (isClosed_closure.preimage (continuous_fst.add continuous_snd))).image
          (by unfold f; fun_prop)
  obtain ⟨l,hl⟩ := Tone.shift h (by
    intro u hu
    simp only [K,mem_iUnion] at hu
    obtain ⟨j,s,t,⟨m,n⟩,x,hx,rfl⟩ := hu
    exact gap j s t m n _ hx.1.1 _ hx.1.2 hx.2)
  refine ⟨fun s p => l (a s p),fun j q => l (b j q),
    by fun_prop,by fun_prop,?_,?_⟩
  · intro j s t m p hp r hr
    rw [← map_add,agree _ _ _ m p r hp hr]
  · intro j s t m n p hp r hr hz
    rw [add_comm _ 1, ← le_sub_iff_add_le, ← map_add, ← map_sub]
    apply hl
    simp only [K,mem_iUnion]
    exact ⟨j,s,t,⟨m,n⟩,(p,r),⟨⟨subset_closure hp,subset_closure hr⟩,subset_closure hz⟩,rfl⟩

end Stencil
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Lens -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

/-- Subdivision of slot (`Fine`) and output (`Zoom`) windows. -/
structure Lens (J : Stencil C F G) where
  x : (s : F.Slot) → Glass (J.D s)
  z : (j : F.Entry) → Glass (J.Z j)

namespace Lens
variable (N : Lens J)

abbrev Fine := (s : F.Slot) × (N.x s).I
abbrev Zoom := (j : F.Entry) × (N.z j).I
abbrev span (f : N.Fine) := (N.x f.1).cell f.2
abbrev pan (z : N.Zoom) := (N.z z.1).cell z.2

def Hits (z : N.Zoom) (s t : N.Fine) :=
  ¬Disjoint (N.span s + N.span t) (N.pan z)

/-- Addressing back to the old symbol windows. -/
structure Route (L : Desk C I G) where
  index : N.Fine → I
  tag (s) : J.tag s.1 = L.tag (index s)
  room (s) : N.span s ⊆ L.U (index s)

/-- Approximate degeneration scores, constant per piece and with off-term
gap d (less the error). -/
structure Focus (d δ : ℝ) where
  a : N.Fine → ℝ
  b : N.Zoom → ℝ
  lo (s) : d ≤ a s
  equal : ∀ z s t, N.Hits z s t → Fleet.kept z.1 s.1 t.1 →
    |a s + a t - b z| ≤ δ
  high : ∀ z s t, N.Hits z s t → J.has z.1 s.1 t.1 → ¬Fleet.kept z.1 s.1 t.1 →
    b z + d - δ ≤ a s + a t

omit [Fintype I] in
/-- Choose subdivisions, address slot pieces to old windows, sample scores. -/
lemma refine_score (good : J.Good) (fit : J.Fits L) {δ : ℝ} (dp : 0 < δ) :
    ∃ N : Lens J, Nonempty (N.Route L) ∧ Nonempty (N.Focus L.d δ) := by
  obtain ⟨S⟩ := good.scores
  let a s p := L.d * S.a s p
  let b j p := L.d * S.b j p
  choose x small cover using fun s => Glass.focus (J.slot s) (good.compact_slot s)
    (s := a s) (continuousOn_const.mul (S.cont_slot s)) (show 0 < δ/3 by positivity)
    (fun i : {i : I // J.tag s = L.tag i} => (L.win i.1).cell.isOpen) (fun p hp =>
      mem_iUnion.mpr (let ⟨i,h,e⟩ := fit.cover s p hp; ⟨⟨i,h⟩,e⟩))
  choose z fine _ using fun j => Glass.focus (J.out j) (good.compact_out j)
    (s := b j) (continuousOn_const.mul (S.cont_out j)) (show 0 < δ/3 by positivity)
    (fun _ : Unit => isOpen_univ) (fun _ _ => mem_iUnion.mpr ⟨(),trivial⟩)
  let N : Lens J := ⟨x,z⟩
  choose idx room using cover
  refine ⟨N,⟨⟨fun s => (idx s.1 s.2).1,fun s => (idx s.1 s.2).2,fun s => room s.1 s.2⟩⟩,?_⟩
  let m (s : N.Fine) := a s.1 ((x s.1).pt s.2)
  let n (j : N.Zoom) := b j.1 ((z j.1).pt j.2)
  obtain ⟨B,hB⟩ := (finite_range m).bddBelow
  have hit (j : N.Zoom) (s t : N.Fine) (h : N.Hits j s t) :
      ∃ p ∈ J.D s.1, ∃ r ∈ J.D t.1, p+r ∈ J.Z j.1 ∧
        |a s.1 p - m s| ≤ δ/3 ∧ |a t.1 r - m t| ≤ δ/3 ∧
        |b j.1 (p+r) - n j| ≤ δ/3 := by
    obtain ⟨_,⟨_,hp,_,hr,rfl⟩,hz⟩ := not_disjoint_iff.mp h
    exact ⟨_,(x s.1).sub s.2 hp,_,(x t.1).sub t.2 hr,
      (z j.1).sub j.2 hz,small _ _ _ hp,small _ _ _ hr,fine _ _ _ hz⟩
  refine ⟨⟨fun s => m s + (L.d-B),fun j => n j + 2*(L.d-B),
    fun s => by linarith only [show B ≤ m s from hB ⟨s,rfl⟩],?_,?_⟩⟩
  · intro j s t h kept
    obtain ⟨p,hp,r,hr,-,ea,eb,ec⟩ := hit j s t h
    have : a s.1 p + a t.1 r = b j.1 (p+r) := by
      unfold a b
      rw [←mul_add,S.agree _ _ _ kept _ hp _ hr]
    rw [abs_le]; constructor <;> linarith only [this, (abs_le.mp ea).1, (abs_le.mp ea).2, (abs_le.mp eb).1, (abs_le.mp eb).2, (abs_le.mp ec).1, (abs_le.mp ec).2]
  · intro j s t h has off
    obtain ⟨p,hp,r,hr,hz,ea,eb,ec⟩ := hit j s t h
    have : b j.1 (p+r) + L.d ≤ a s.1 p + a t.1 r := by
      simpa [a,b,mul_add] using mul_le_mul_of_nonneg_left
        (S.gap _ _ _ has off _ hp _ hr hz) fit.pos.le
    linarith only [this, (abs_le.mp ea).1, (abs_le.mp ea).2, (abs_le.mp eb).1, (abs_le.mp eb).2, (abs_le.mp ec).1, (abs_le.mp ec).2]
end Lens
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Chord -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

/-- Addresses over a point. -/
def over {B : Type} (f : I → B) (b : B) := Finset.univ.filter (f · = b)

@[simp] lemma mem_over {B : Type} {f : I → B} {b i} : i ∈ over f b ↔ f i = b := by simp [over]

/-- Edges as ordered pairs. -/
def pairs (e : I → I → Prop) := Finset.univ.filter (fun p : I × I => e p.1 p.2)
@[simp] lemma mem_pairs {e : I → I → Prop} {p} : p ∈ pairs e ↔ e p.1 p.2 := by simp [pairs]

variable {A : Type*} [CommRing A]

/-- Quadratic readout given by a directed graph. -/
def chord (e : I → I → Prop) (x : I → A) :=
  ∑ p ∈ pairs e, x p.1 * x p.2

lemma chord_pull {B : Type} [Fintype B]
    (f : I → B) {e : I → I → Prop} {e' : B → B → Prop}
    (pull : ∀ i j, e i j ↔ e' (f i) (f j))
    {x : I → A} {y : B → A}
    (share : ∀ b, y b = ∑ i ∈ over f b, x i) :
    chord e' y = chord e x := by
  let g (p : I × I) := (f p.1,f p.2)
  have map : ∀ p ∈ pairs e, g p ∈ pairs e' := by simp [g,pull]
  unfold chord
  rw [←Finset.sum_fiberwise_of_maps_to map]
  refine Finset.sum_congr rfl fun ⟨a,b⟩ h => ?_
  have fiber : {p ∈ pairs e | g p = (a,b)} = over f a ×ˢ over f b := by
    ext
    simp [g,pull]
    rintro rfl rfl
    exact mem_pairs.mp h
  rw [fiber,Finset.sum_product,share,share,Finset.sum_mul_sum]

lemma chord_part {e t : I → I → Prop} (incl : ∀ i j, t i j → e i j)
    (x : I → A) :
    chord t x + chord (fun i j => e i j ∧ ¬ t i j) x = chord e x := by
  have d : Disjoint (pairs t) (pairs (fun i j => e i j ∧ ¬t i j)) := by
    simp [Finset.disjoint_left]
    exact fun _ _ h _ => h
  rw [chord,chord,chord,←Finset.sum_union d]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_union,mem_pairs]
  specialize incl p.1 p.2
  tauto

lemma over_sigma {B : I → Type} [∀ i, Fintype (B i)] (i : I) (x : Sigma B → A) :
    ∑ s ∈ over Sigma.fst i, x s = ∑ b, x ⟨i,b⟩ := by
  symm
  refine Finset.sum_bij (fun b _ => ⟨i,b⟩) (fun _ _ => by simp) (by simp) ?_ (fun _ _ => rfl)
  rintro ⟨i,b⟩ h
  obtain rfl := mem_over.mp h
  exact ⟨b,Finset.mem_univ _,rfl⟩

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Book -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

variable {P K α : Type} [NormedField P] [Field K]

namespace Sheet

section
variable {B : Type} (w : B → Word S P α)

def series : List B → Word S P α
| [] => .leaf 0
| i::l => .add (w i) (series l)

def total (s : Finset B) := series w s.toList

lemma total_all (H : (α → P) → Prop) (zero : H 0) (s : Finset B) :
    (total w s).All H ↔ ∀ i ∈ s, (w i).All H := by
  have all (l : List B) : (series w l).All H ↔ ∀ i ∈ l, (w i).All H := by
    induction l <;> simp [series,Word.All, *]
  simp [total,all]

lemma read_total {A : Type*} [AddCommMonoid A] (r : Word S P α → A)
    (zero : r (.leaf 0) = 0)
    (add : ∀ x y, r (.add x y) = r x + r y)
    (s : Finset B) :
    r (total w s) = ∑ i ∈ s, r (w i) := by
  have e (l : List B) : r (series w l) = (l.map (r ∘ w)).sum := by
    induction l <;> simp [series, *]
  simp [total,e]
end

variable (L J) (f : I → α → P)

/-- Dummy word containing all the leaves (and 0). -/
def readout := total (S := S) (fun i => .leaf (f i)) Finset.univ

def edges (j : F.Entry) (i k : I) := J.edge j (L.tag i) (L.tag k)

/-- Input at window U. -/
def old (i : I) : Word S P α := .cut C (L.U i) (L.win i).cell (.leaf (f i))

/-- Quadratic readout (before output projection) on old inputs. -/
def song (j : F.Entry) : Word S P α :=
  total (fun p : I × I => .mul (old L f p.1) (old L f p.2))
    (pairs (edges J L j))

def full (i : I) : ATest S P α :=
  ⟨C,L.U i,L.win i,0,.leaf (f i),L.d,0⟩

def ask (j : F.Entry) : ATest S P α :=
  ⟨C,J.Z j,J.out j,0,song J L f j,J.h j.1,0⟩

/-- Test the old inputs to threshold d. -/
def Full := Finset.univ.val.map (full L f)

/-- Test quadratic readouts at output windows to thresholds h. -/
def Ask := Finset.univ.val.map (ask J L f)

lemma readout_all (H : (α → P) → Prop) (zero : H 0) :
    (readout (S := S) f).All H ↔ ∀ i, H (f i) := by
  rw [readout,total_all _ H zero]
  simp [Word.All]

variable {f} {x : Config S K α}

variable (held : ∀ i, x.Holds (S.core 0) (f i))
include held

lemma ask_held (j) : (ask J L f j).Held x :=
  (total_all _ _ (by intro _ _ _; rfl) _).mpr fun _ _ => ⟨held _,held _⟩

variable {ts : Multiset (ATest S P α)}

omit [NormedField P] in
lemma full_valid (g : Valid x ts) : Valid x (ts + Full L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp m
  exact held i

lemma ask_valid (g : Valid x ts) : Valid x (ts + Ask J L f) := by
  refine ⟨g.config,fun t h => ?_⟩
  rcases Multiset.mem_add.mp h with m|m
  · exact g.held t m
  obtain ⟨j,-,rfl⟩ := Multiset.mem_map.mp m
  exact ask_held J L held j

end Sheet
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Bank_API -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Sheet

variable {S : Scene} {K : Type} [Field K] [NumberField K] {B : Config.Costs S K}
variable {p : Nat.Primes} {v : FinEmb K p}

/-- On every configuration with arbitrary prior tests, a quadratic
readout prices nearly as high as a full readout, when certified by
a well-scored slot substitution earning nearly the full cap. -/
structure Bank (A : Arena B v) : Prop where
  earn
    {C : Frame S} {F : Fleet} {I G : Type} [Fintype I]
    {J : Stencil C F G} {L : Desk C I G} (good : J.Good) (fit : J.Fits L)
    {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts} (g : Valid c ts)
    {f : I → α → Cp p} (held : ∀ i, c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1) :
    A.cost c (ts + Full L f) + J.credit ≤ A.cost c (ts + Ask J L f) + L.cap

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_High -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

variable {I : Type} [Fintype I]
open Real (exp)

/-- Valuation at least a (in the sense of a norm bound). -/
def High (a : ℝ) {A : Type*} [Norm A] (x : A) := ‖x‖ ≤ exp (-a)

namespace High
variable {A : Type*} [NormedCommRing A] {x y : A} {a b : ℝ}

lemma zero : High a (0 : A) := by simpa [High] using (Real.exp_pos _).le

lemma weaken (hx : High a x) (le : b ≤ a) : High b x :=
  le_trans hx (Real.exp_le_exp.mpr (neg_le_neg le))

lemma neg (hx : High a x) : High a (-x) := by simpa [High]

lemma mul (hx : High a x) (hy : High b y) : High (a+b) (x*y) := by
  rw [High,neg_add,Real.exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

variable [IsUltrametricDist A]

lemma add (hx : High a x) (hy : High a y) : High a (x+y) :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma sub (hx : High a x) (hy : High a y) : High a (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma undo (h : High a (x-y)) (hx : High a x) : High a y := by simpa using hx.sub h

lemma redo (h : High a (x-y)) (hy : High a y) : High a x := by simpa using h.add hy

omit [Fintype I] in
lemma sum {x : I → A} {s : Finset I} (h : ∀ i ∈ s, High a (x i)) :
    High a (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | cons _ _ _ ih =>
    simp only [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons]
    exact h.1.add (ih h.2)

lemma relative {x y : I → A} (unit : ∀ i, High 0 (x i)) (u : ∀ i, High 0 (y i))
    (diff : ∀ i, High a (x i-y i)) (e : I → I → Prop) :
    High a (chord e x - chord e y) := by
  rw [chord,chord,←Finset.sum_sub_distrib]
  refine sum fun ⟨i,j⟩ _ => ?_
  rw [show x i*x j - y i*y j = (x i-y i)*x j + y i*(x j-y j) by ring]
  exact add (add_zero a ▸ (diff i).mul (unit j)) (zero_add a ▸ (u i).mul (diff j))

end High
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Radar_Receiver -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set

variable {S : Scene} {F : Frame S}
variable {K α : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
variable {H : Config.Costs S K}
variable [Finite α] [Nonempty α]

/-- A model realizes arena norms on words with leaves available at zero. -/
def Accepts (R : Arena H v) (c : Config S K α) (ts)
    {M : Model.{1} S (Cp p)} (x : M.Symbol α) :=
  ∀ (w : Word S (Cp p) α), w.All (c.Holds (S.core 0)) →
    ‖x.eval w‖ = R.N c ts 0 w

/-- Joint model via a signal carrying all available information. -/
lemma receiver (R : Arena H v) {c : Config S K α} {ts : Multiset (ATest S (Cp p) α)} (hc : Valid c ts) :
    ∃ M, ∃ x : Model.Symbol M α, Accepts R c ts x := by
  let s (a b : α) := ∀ r ∈ c.records, r.site = S.core 0 → r.eqv.r a b
  let t : Setoid α := ⟨s, fun _ r _ _ => r.eqv.refl' _,
    fun h r m e => r.eqv.symm' (h r m e),
    fun h k r m e => r.eqv.trans' (h r m e) (k r m e)⟩
  let f (a : α) := (Quotient.mk t a).out
  have held : c.Holds (S.core 0) f :=
    fun _ _ h => congrArg Quotient.out (Quotient.sound (s := t) h)
  obtain ⟨M,x,e⟩ := R.model hc held
  refine ⟨M,x,fun w h => ?_⟩
  rw [e,Function.comp_apply]
  congr 1
  induction w with
  | leaf z =>
    simp only [Word.map,Word.leaf.injEq]
    exact funext fun a => h (Quotient.exact (Quotient.out_eq (Quotient.mk t a)))
  | add _ _ i j => simp [Word.map,i h.1,j h.2]
  | mul _ _ i j => simp [Word.map,i h.1,j h.2]
  | cut _ _ _ _ i => simp [Word.map,i h]

variable {M : Model.{1} S (Cp p)} {x : M.Symbol α} {d : ℝ}

lemma High.project {y : M.A} (h : High d y) {U : Set F.M} (u : IsCell U) :
    High d (M.act.e F U y) := (M.contraction F u y).trans h

omit [Finite α] [Nonempty α] in
lemma High.value (x : M.Symbol α) {z : α → Cp p} (h : ∀ i, High d (z i)) :
    High d (x.val z) := x.bound _ (Real.exp_pos _).le h

variable {R : Arena H v} {c : Config S K α} {ts : Multiset (ATest S (Cp p) α)}

lemma Accepts.cut (h : Accepts R c ts x) {w} (hw : Word.All (c.Holds (S.core 0)) w)
    {U : Set F.M} (u : IsCell U) :
    (R.N c ts 0 (w.cut F U u) ≤ Real.exp (-d)) ↔ High d (M.act.e F U (x.eval w)) := by
  rw [← h (w.cut F U u) hw]; rfl

open scoped RealInnerProductSpace

lemma Accepts.wall (h : Accepts R c ts x) (hc : Valid c ts)
    {z : α → Cp p} (unit : ∀ i, ‖z i‖ ≤ 1)
    (held : c.Holds (S.core 0) z) (a : F.M) (held' : c.Holds (F.site a) z)
    {U : Set F.M} (u : IsCell U) (b : ∀ t ∈ U, d ≤ ⟪a,t⟫) :
    High d (M.act.e F U (x.val z)) :=
  (h.cut (w := .leaf z) held u).mp (R.wall hc 0 F a z held (by simpa) unit u d b)

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Angular -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- Euclidean norm (not necessarily the norm instance on `Mom`). -/
def radius (p : Mom ι) : ℝ := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option ι))‖

def rootTau : ℝ := Real.sqrt (2 * Real.pi)

/-- In dimension `n`, momentum density at radius one,
from Gaussian scale mixing (`Momentum`). -/
def normalizer (n : ℕ) : ℝ :=
  (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal ((r / rootTau)^n *
      ((rootTau⁻¹)^n * Real.exp (-((r / rootTau)^2 / 2))))).toReal

abbrev dim (ι : Type) [Fintype ι] := Fintype.card (Option ι)

/-- Momentum density as a function of radius, off zero. -/
def dens (ι : Type) [Fintype ι] (r : ℝ) : ℝ :=
  normalizer (dim ι) / r ^ (dim ι + 1)

/-- Angular probability: the same density on the vertical-one slice.
See `Polar`, `Tilt` for other characterizations. -/
def angular (ι : Type) [Fintype ι] : Measure (Slope ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (dens ι (radius (dir x))))

def Sector.mass (K : Sector ι) : ℝ := (angular ι).real K

theorem radius_sq (p : Mom ι) : radius p ^ 2 = ∑ i, p i ^ 2 := by
  simp [radius, EuclideanSpace.norm_sq_eq]

theorem continuous_radius : Continuous (radius (ι := ι)) := by
  unfold radius; fun_prop

theorem radius_nonneg (p : Mom ι) : 0 ≤ radius p := norm_nonneg _

theorem radius_smul (a : ℝ) (p : Mom ι) : radius (a • p) = |a| * radius p :=
  (norm_smul a (WithLp.toLp 2 p : EuclideanSpace ℝ _)).trans (by rw [Real.norm_eq_abs]; rfl)

theorem abs_le_radius (p : Mom ι) (i) : |p i| ≤ radius p := by
  refine le_of_sq_le_sq ?_ (radius_nonneg p)
  rw [radius_sq, sq_abs]
  exact Finset.single_le_sum (f := fun j => (p j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem one_le_radius_dir (x : Slope ι) : 1 ≤ radius (dir x) := by
  simpa using abs_le_radius (dir x) none

theorem rootTau_pos : 0 < rootTau := by unfold rootTau; positivity

theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n := ENNReal.toReal_nonneg

variable (ι)
theorem dens_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ dens ι r :=
  div_nonneg (normalizer_nonneg _) (pow_nonneg h _)

theorem dens_antitone {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) : dens ι t ≤ dens ι r :=
  div_le_div_of_nonneg_left (normalizer_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le hrt _)

theorem measurable_dens : Measurable (dens ι) := by unfold dens; fun_prop

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_ACT_Cert -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind

/-- Single activation problem. Inputs x,y outputs z. Output z reads sum of
products along edge projected to its sector. y the multiplier inputs (may be shared
across repetitions). -/
structure Problem (ι : Type) [Fintype ι] where
  X : Type
  Y : Type
  Z : Type
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]
  sx : X → Sector ι
  sy : Y → Sector ι
  sz : Z → Sector ι
  edge : X → Y → Z → Prop

instance {ι : Type} [Fintype ι] (x : Problem ι) : Finite x.X := x.xfin
instance {ι : Type} [Fintype ι] (x : Problem ι) : Finite x.Y := x.yfin
instance {ι : Type} [Fintype ι] (x : Problem ι) : Finite x.Z := x.zfin

variable {ι : Type} [Fintype ι]

/-- Equilibrium range for propagating costs. -/
def Problem.Range (A : Problem ι) (a b : ℝ) : Prop :=
  ∀ x y z, A.edge x y z →
  ∀ p ∈ (A.sx x).cone, ∀ q ∈ (A.sy y).cone,
    p + q ∈ (A.sz z).cone → (p + q) none = 1 → q none ∈ Set.Icc a b

/-- Group inputs (for forming sums) and outputs
(with same raw polynomial before angular projection). -/
structure Grouping (A : Problem ι) where
  X : Type
  Y : Type
  Z : Type
  gx : A.X → X
  gy : A.Y → Y
  gz : A.Z → Z
  E : X → Y → Z → Prop
  [xfin : Finite X]
  [yfin : Finite Y]
  [zfin : Finite Z]

instance {A : Problem ι} (x : Grouping A) : Finite x.X := x.xfin
instance {A : Problem ι} (x : Grouping A) : Finite x.Y := x.yfin
instance {A : Problem ι} (x : Grouping A) : Finite x.Z := x.zfin

variable {A : Problem ι}

def Grouping.Valid (G : Grouping A) : Prop :=
  ∀ x y z, A.edge x y z ↔ G.E (G.gx x) (G.gy y) (G.gz z)

def Grouping.CoverX (G : Grouping A) (g : G.X) (p : Mom ι) :=
  ∃ x, G.gx x = g ∧ p ∈ (A.sx x).cone

def Grouping.CoverY (G : Grouping A) (g : G.Y) (p : Mom ι) :=
  ∃ y, G.gy y = g ∧ p ∈ (A.sy y).cone

def Grouping.CoverZ (G : Grouping A) (g : G.Z) (p : Mom ι) :=
  ∃ z, G.gz z = g ∧ p ∈ (A.sz z).cone

namespace ACT

/-- Common parameters: slack `q`, bin width `h`, y-share `δ`, supply scale
`P` (including for the microscopic grid) and mutable `axes`. -/
structure Spec (ι : Type) where
  q : ℝ
  h : ℝ
  δ : ℝ
  P : ℝ
  axes : Finset (Option ι)

structure Spec.Valid (s : Spec ι) : Prop where
  q_pos : 0 < s.q
  q_le : s.q ≤ 1 / 10^6
  h_pos : 0 < s.h
  h_le : s.h ≤ s.q
  δ_pos : 0 < s.δ
  δ_le : s.δ ≤ s.q * s.h
  P_ge : 1 / s.q ≤ s.P
  axes_card : s.axes.card ≤ 12
  axes_none : none ∈ s.axes

/-- Closed box, full widths. -/
def box (c w : Mom ι) : Set (Mom ι) := {p | ∀ k, |p k - c k| ≤ w k / 2}

/-- One rectangular product with x, y and z group labels and box geometry.
`w` are x widths; `t` controls y widths and the row requirement;
`Rx`, `Ry` bound radii on x and y; `χ` for binning; scores `fx` etc.
for selecting products. -/
structure Block (G : Grouping A) where
  I : Type -- columns
  R : Type -- rows
  J : Type -- lanes
  [ifin : Finite I]
  [rfin : Finite R]
  [jfin : Finite J]
  x : I → J → G.X
  y : R → I → G.Y
  z : R → J → G.Z
  t : ℝ
  C : J → Mom ι
  D : Mom ι
  w : Mom ι
  Rx : ℝ
  Ry : ℝ
  χ : Face ι
  fx : I → J → Mom ι → ℝ
  fy : R → I → Mom ι → ℝ
  fz : R → J → Mom ι → ℝ

instance {G : Grouping A} (x : Block G) : Finite x.I := x.ifin
instance {G : Grouping A} (x : Block G) : Finite x.R := x.rfin
instance {G : Grouping A} (x : Block G) : Finite x.J := x.jfin

namespace Block

variable {G : Grouping A} (B : Block G)

def wz (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then B.w k else (1+B.t) * B.w k

/-- Generous y-envelope in mutable dimensions. -/
def wy (s : Spec ι) (k : Option ι) : ℝ :=
  if k ∈ s.axes then 6 * B.w k / s.P else B.t * B.w k

def bx (j : B.J) := box (B.C j) B.w
def by' (s : Spec ι) := box B.D (B.wy s)
def bz (s : Spec ι) (j : B.J) := box (B.C j + B.D) (B.wz s)

/-- Claimed lower bound contribution (angular units, before loss). No multiplicity M here. -/
def claim : ℝ := Nat.card B.I * (Nat.card B.J : ℝ) * dens ι B.Rx * ∏ k : ι, B.w (some k)

/-- Block level constraints. M allows for horizontal repetition. -/
structure Valid (s : Spec ι) (M : ℝ) : Prop where
  match_edge (i r j) : G.E (B.x i j) (B.y r i) (B.z r j)
  t_pos : 0 < B.t
  t_le : B.t ≤ s.P
  w_pos (k) : 0 < B.w k
  C_none (j) : B.C j none = 1
  D_none : B.D none = s.δ
  w_none : B.w none = s.h
  Rx_pos : 0 < B.Rx
  Ry_pos : 0 < B.Ry
  radius_x : ∀ j, ∀ p ∈ B.bx j, radius p ≤ B.Rx
  radius_y : ∀ p ∈ B.by' s, radius p ≤ B.Ry
  χ_y : ∀ p ∈ B.by' s, |B.χ p - 1| ≤ s.h / 8
  vert_y : ∀ p ∈ B.by' s, |p none - s.δ| ≤ s.q * s.δ
  cover_x : ∀ i j, ∀ p ∈ B.bx j, G.CoverX (B.x i j) p
  cover_y : ∀ r i, ∀ p ∈ B.by' s, G.CoverY (B.y r i) p
  cover_z : ∀ r j, ∀ p ∈ B.bz s j, G.CoverZ (B.z r j) p
  cols : s.P ^ 200 * Nat.card B.J * M ≤ Nat.card B.I
  rows : Nonempty B.J →
    (1 - s.q) * Nat.card B.I * (1+B.t)^s.axes.card *
      (1 + (B.Ry/B.Rx)^(dim ι+1) / B.t^dim ι) ≤ Nat.card B.R
  fx_cont (i j) : Continuous (B.fx i j)
  fy_cont (r i) : Continuous (B.fy r i)
  fz_cont (r j) : Continuous (B.fz r j)
  score_eq : ∀ i r j, ∀ p ∈ B.bx j, ∀ q ∈ B.by' s, p + q ∈ B.bz s j →
    B.fx i j p + B.fy r i q = B.fz r j (p+q)

end Block

/-- Assembly of blocks. -/
structure Cert (A : Problem ι) where
  G : Grouping A
  s : Spec ι
  Key : Type
  [finite_key : Finite Key]
  B : Key → Block G

instance (x : Cert A) : Finite x.Key := x.finite_key

namespace Cert
variable (T : Cert A)

/-- Claimed lower bound on standalone activation. -/
def claim : ℝ :=
  (1 - 10^4 * T.s.q) * Real.log 2 * ∑ᶠ k, (T.B k).claim

/-- Inter-block compatibility of `χ` and strict score gap on nonmatches. -/
structure Valid (M : ℝ) : Prop where
  range : A.Range ((1 - T.s.q) * T.s.δ) ((1 + T.s.q) * T.s.δ)
  spec : T.s.Valid
  grouping : T.G.Valid
  block : ∀ k, (T.B k).Valid T.s M
  chi : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
      (T.B a).χ = (T.B c).χ ∧ (T.B b).χ = (T.B c).χ
  select : ∀ a b c i j r i' r' j',
    T.G.E ((T.B a).x i j) ((T.B b).y r i') ((T.B c).z r' j') →
    ∀ p ∈ (T.B a).bx j, ∀ q ∈ (T.B b).by' T.s, p+q ∈ (T.B c).bz T.s j' →
    (T.B a).fx i j p + (T.B b).fy r i' q ≤ (T.B c).fz r' j' (p+q) →
      a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j'

end Cert

/-- Activation certificate. Designed to give standalone activation ≥ claim
per copy on horizontal repetition by any number of copies through M (real).
Claim in unscaled entropy units (not angular: includes log 2). -/
def Activates (A : Problem ι) (M claim : ℝ) : Prop :=
  ∃ T : Cert A, T.Valid M ∧ claim ≤ T.claim

end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Chart -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits
open scoped RealInnerProductSpace

variable (ι : Type) [Fintype ι]

abbrev Chart (S : Scene) (ι : Type) [Fintype ι] := S.Apt (EuclideanSpace ℝ ι)
abbrev Space := FloorSpace (EuclideanSpace ℝ ι)

variable {S : Scene}

abbrev frame {ι : Type} [Fintype ι] (a : Chart S ι) := Spectrum.Frame.ofApt a

/-- Coordinates identifying RC's working Euclidean space with `Mom`. -/
def mom : Space ι ≃L[ℝ] Mom ι :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Option.elim' x.fst x.snd
    invFun := fun y => Scene.xy (y none) (WithLp.toLp _ (y ∘ some))
    left_inv _ := rfl
    right_inv _ := by ext (_|i) <;> rfl
    map_add' _ _ := by ext (_|i) <;> rfl
    map_smul' _ _ := by ext (_|i) <;> rfl
  }

variable {ι}

@[simp] theorem mom_none (p : Space ι) : mom ι p none = p.fst := rfl
@[simp] theorem mom_some (p : Space ι) (i) : mom ι p (some i) = p.snd i := rfl
@[simp] theorem fst_mom_symm (p : Mom ι) : ((mom ι).symm p).fst = p none := rfl
@[simp] theorem snd_mom_symm (p : Mom ι) (i) : ((mom ι).symm p).snd i = p (some i) := rfl

@[simp] theorem radius_mom (p : Space ι) : radius (mom ι p) = ‖p‖ := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (norm_nonneg _), radius_sq, WithLp.prod_norm_sq_eq_of_L2]
  simp [Fintype.sum_option, EuclideanSpace.norm_sq_eq]

variable (ι)

/-- Riesz identification. -/
def dual : Face ι ≃L[ℝ] Space ι :=
  ((mom ι).symm.arrowCongr (.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (Space ι)).symm.toContinuousLinearEquiv

variable {ι}

@[simp] theorem dual_inner (a : Face ι) (x : Space ι) :
    ⟪dual ι a, x⟫ = a (mom ι x) := by
  simp [dual]

@[simp] theorem dual_void : dual ι (coord none) = Scene.up _ := by
  apply ext_inner_right ℝ
  intro p
  rw [dual_inner]
  simp [Scene.up, WithLp.prod_inner_apply]

/-- Site in the chart indexed by a linear functional on momentum. -/
def here (a : Chart S ι) (f : Face ι) : S.Site := a.site (dual ι f)

theorem here_vertical (a : Chart S ι) (r : ℝ) :
    here a (r • coord none) = S.core r := by simp [here]

theorem here_add_vertical (a : Chart S ι) (r : ℝ) (f : Face ι) :
    here a (f + r • coord none) = Scene.shift r (here a f) := by
  unfold here
  rw [map_add, map_smul, dual_void, a.site_shift]

end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_API -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

/-- Common laser profile. `q` is slack, `h` bin width, `δ` y-share,
`w` weight of X in bin selection (`w = 0` means the rigid variant). -/
structure Tint where
  q : ℝ
  h : ℝ
  δ : ℝ
  w : ℝ

structure Tint.Good (T : Tint) : Prop where
  h_pos : 0 < T.h
  h_le : T.h ≤ T.q
  δ_pos : 0 < T.δ
  δ_le : T.δ ≤ T.q
  q_le : T.q ≤ 1 / 10^6
  w_nonneg : 0 ≤ T.w
  rig : T.w = 0 → T.δ ≤ T.q * T.h

/-- Momentum window, group tag and two-level scores. -/
structure Spot (ι γ : Type) where
  D : Set (Mom ι)
  tag : γ
  s : Mom ι → ℝ
  t : Mom ι → ℝ

open OAI.NumberTheory.RankCircuits.Momentum OAI.NumberTheory.RankCircuits.Spectrum

structure Spot.Good {γ : Type} (X : Spot ι γ) : Prop where
  compact : IsCompact X.D
  cell : IsCell (mom ι ⁻¹' interior X.D)
  cs : Continuous X.s
  ct : Continuous X.t

def Spot.Offers {γ : Type} (X : Spot ι γ) (r : ℝ) : Prop :=
  ENNReal.ofReal r < Λ (Space ι) (mom ι ⁻¹' interior X.D)

/-- Single rectangular component of a score degeneration, before binning.
`χ` for binning (see `Trace`). -/
structure Facet (G : Grouping A) where
  c : Chunk
  r : c.Slot → ℝ
  χ : Face ι
  x : c.Col → c.Lane → Spot ι G.X
  y : c.Row → c.Col → Spot ι G.Y
  z : c.Row → c.Lane → Spot ι G.Z

namespace Facet

variable (G : Grouping A)

structure GoodX (T : Tint) (χ : Face ι) (r : ℝ) (X : Spot ι G.X) : Prop extends X.Good where
  money : X.Offers r
  cover : ∀ p ∈ X.D, G.CoverX X.tag p
  shell : ∀ p ∈ X.D, |p none - 1| ≤ 2*T.q
  aim : 0 < T.w → ∀ p ∈ X.D, |χ p - T.w| ≤ T.w * T.h/2
  rig : T.w = 0 → ∀ p ∈ X.D, |p none - 1| ≤ T.h/2

structure GoodY (T : Tint) (χ : Face ι) (r : ℝ) (Y : Spot ι G.Y) : Prop extends Y.Good where
  money : Y.Offers r
  cover : ∀ p ∈ Y.D, G.CoverY Y.tag p
  shell : ∀ p ∈ Y.D, |p none - T.δ| ≤ T.q*T.δ
  aim : ∀ p ∈ Y.D, |χ p - 1| ≤ T.h/2

structure GoodZ (T : Tint) (Z : Spot ι G.Z) : Prop extends Z.Good where
  cover : Z.D ⊆ interior {p | G.CoverZ Z.tag p}
  shell : ∀ p ∈ Z.D, |p none - 1| ≤ 2*T.q
  rig : T.w = 0 → ∀ p ∈ Z.D, |p none - (1+T.δ)| ≤ T.h/2

variable {G} (F : Facet G)

/-- In particular all matching sums land, with scores adding. -/
structure Good (T : Tint) : Prop where
  wet : F.c.Wet F.r T.q
  gx : ∀ i j, GoodX G T F.χ (F.r (F.c.x i j)) (F.x i j)
  gy : ∀ r i, GoodY G T F.χ (F.r (F.c.y r i)) (F.y r i)
  gz : ∀ r j, GoodZ G T (F.z r j)
  edge : ∀ r i j, G.E (F.x i j).tag (F.y r i).tag (F.z r j).tag
  exact_match : ∀ r i j, ∀ p ∈ (F.x i j).D, ∀ q ∈ (F.y r i).D,
    p+q ∈ (F.z r j).D ∧
    (F.x i j).s p + (F.y r i).s q = (F.z r j).s (p+q) ∧
    (F.x i j).t p + (F.y r i).t q = (F.z r j).t (p+q)

def fuel : ℝ := ∑ i, ∑ j, F.r (F.c.x i j)

end Facet

/-- Assembly for `Light` (see `Prism.Valid`). -/
structure Prism (A : Problem ι) where
  G : Grouping A
  T : Tint
  K : Type
  [finite : Finite K]
  F : K → Facet G

instance (x : Prism A) : Finite x.K := x.finite

/-- Across facets: compatibility of the `χ`, and strict lex score gap on
off-match sums (even at window boundaries). Claim may use nearly `log 2 / h`
(anticipating bin count) times total X rates. -/
structure Prism.Valid (P : Prism A) (claim : ℝ) : Prop where
  tint : P.T.Good
  range : A.Range ((1-P.T.q)*P.T.δ) ((1+P.T.q)*P.T.δ)
  grouping : P.G.Valid
  facet : ∀ k, (P.F k).Good P.T
  chi : ∀ a b c i j r i' r' j',
    P.G.E ((P.F a).x i j).tag ((P.F b).y r i').tag ((P.F c).z r' j').tag →
    (P.F a).χ = (P.F c).χ ∧ (P.F b).χ = (P.F c).χ
  select : ∀ a b c i j r i' r' j',
    let X := (P.F a).x i j
    let Y := (P.F b).y r i'
    let Z := (P.F c).z r' j'
    P.G.E X.tag Y.tag Z.tag →
    ∀ p ∈ X.D, ∀ q ∈ Y.D, p + q ∈ Z.D →
      X.s p + Y.s q ≤ Z.s (p+q) →
      X.s p + Y.s q = Z.s (p+q) ∧
       (X.t p + Y.t q ≤ Z.t (p+q) →
         a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j')
  payoff : claim * P.T.h ≤
    (1 - 1000*P.T.q) * Real.log 2 * ∑ᶠ k, (P.F k).fuel

def Light (A : Problem ι) (claim : ℝ) := ∃ P : Prism A, P.Valid claim

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Cuts -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set OAI.NumberTheory.RankCircuits.Spectrum

variable {ι : Type} [Fintype ι] {S U V : Set (Mom ι)}

def Cell (U : Set (Mom ι)) := IsCell (mom ι ⁻¹' U)

lemma Cell.univ : Cell (ι := ι) univ := IsCell.univ

lemma Cell.cut (h : Cell S) (f : Face ι) (a : ℝ) (ha : 0 ∈ S → a ≠ 0) :
    Cell (S ∩ {p | f p < a}) := by
  unfold Cell
  have : mom ι ⁻¹' {p | f p < a} = half (dual ι f) a := by ext; rw [mem_preimage,mem_ofPred_eq,mem_half,dual_inner]
  rw [preimage_inter,this]
  exact IsCell.inter_half h _ _ (by simpa)

lemma Cell.away {a : ℝ} (ha : 0 < a) : Cell (ι := ι) {p | a < p none} := by
  simpa using Cell.univ.cut (ι := ι) (-coord none) (-a)
    (fun _ => neg_ne_zero.mpr ha.ne')

lemma Cell.iInter (h : Cell S) {J : Type} [Finite J] {W : J → Set (Mom ι)}
    (cut : ∀ j, Cell (S ∩ W j)) :
    Cell (S ∩ ⋂ j, W j) := by
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, Cell (S ∩ ⋂ j ∈ s, W j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert j s _ ih =>
    rw [Finset.set_biInter_insert,inter_inter_distrib_left]
    exact IsCell.inter (cut j) ih

lemma Cell.ribbon (h : Cell S) (f : Face ι) (c r : ℝ) (ha : 0 ∉ S) :
    Cell (S ∩ {p | |f p - c| < r}) := by
  rw [show {p : Mom ι | |f p - c| < r} =
    {p | (-f) p < r-c} ∩ {p | f p < c+r} by
      ext; simp [abs_lt]; constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith]
  rw [← inter_assoc]
  exact (h.cut _ _ (by simp [ha])).cut _ _ (by simp [ha])

lemma Cell.inside (h : Cell S) (K : Sector ι) (v : Mom ι)
    (ha : 0 ∈ S → -v ∈ interior K.cone) :
    Cell (S ∩ {p | p-v ∈ interior K.cone}) := by
  rw [show {p | p-v ∈ interior K.cone} =
    ⋂ f : K.faces, {p | f.val p < f.val v} by
      ext; simp [Sector.interior_cone_faces]]
  refine h.iInter fun f => h.cut _ _ fun h0 => ?_
  have := Sector.interior_cone_faces.mp (ha h0) f.1 f.2
  rw [map_neg,neg_lt_zero] at this
  exact this.ne'

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Prism_Beacon -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits

/-- Inputs of a quadratic problem. -/
abbrev Problem.Wire (A : Problem ι) := A.X ⊕ A.Y

def Problem.color (A : Problem ι) : A.Wire → Sector ι := Sum.elim A.sx A.sy

namespace Grouping
variable (G : Grouping A)

abbrev Port := G.X ⊕ G.Y

def mark : A.Wire → G.Port := Sum.map G.gx G.gy

def parses (z : G.Z) : G.Port → G.Port → Prop
  | .inl x, .inr y => G.E x y z
  | _,_ => False

end Grouping

variable {S : Scene}

/-- Physical tap depth used on outputs. Small enough to keep probe thresholds
safely below the valuation of `2`. -/
def beat := Real.log 2 / 8

lemma beat_pos : 0 < beat := by unfold beat; positivity

/-- Bottom of the spectral band for each input. -/
def Tint.minima (T : Tint) : A.Wire → ℝ := Sum.elim (fun _ => 1) (fun _ => T.δ)

/-- Stencil for the Bank payout with additional control relating slots and
probes to sectors and bands. `point` assigns each probe an output group. -/
structure Beacon (A : Problem ι) (a : Chart S ι) where
  T : Tint
  G : Grouping A
  F : Fleet
  J : Stencil (frame a) F G.Port
  point : F.Entry → G.Z

namespace Beacon
variable {a : Chart S ι} (B : Beacon A a)

/-- The `level` requirement will ensure Out can pay probe thresholds;
`margin` ensures robust momentum localization. -/
structure Good : Prop where
  tint : B.T.Good
  range : A.Range ((1-B.T.q)*B.T.δ) ((1+B.T.q)*B.T.δ)
  groups : B.G.Valid
  bank : B.J.Good
  edge (j) : B.J.edge j = B.G.parses (B.point j)
  cover : ∀ s, ∀ p ∈ closure (B.J.D s), ∃ i : A.Wire, B.J.tag s = B.G.mark i ∧
    mom ι p ∈ (A.color i).cone ∧ p.fst ∈ Ioo (B.T.minima i) (2 * B.T.minima i)
  low k : B.J.h k ≤ 2 * beat
  level : ∀ j, ∀ p ∈ B.J.Z j, B.J.h j.1 ≤ beat * p.fst
  margin : ∀ j, ∀ p ∈ closure (B.J.Z j),
    mom ι p ∈ interior {q | B.G.CoverZ (B.point j) q} ∧
    p.fst ∈ Ioo (1+10*B.T.q) (2-10*B.T.q)

end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_ACT_Knot -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Subdivision center, total width `w`. -/
def knot (w : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  (i.val + 1/2 : ℝ) * (w/n) - w/2

variable {w : ℝ} (hw : 0 < w) {n : ℕ}

include hw

theorem abs_knot_add (i : Fin n) :
    |knot w i| + w/n/2 ≤ w/2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have b : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hw' := div_pos hw hn
  unfold knot
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right b hw'.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hw'.le, mul_div_cancel₀ w hn.ne']

omit hw

theorem knot_separate {i j : Fin n} (h : i ≠ j) :
    w/n ≤ |knot w i - knot w j| := by
  have : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold knot
  by_cases hpos : 0 < w / (n : ℝ)
  · rcases lt_or_gt_of_ne this with hij | hji
    · have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      apply le_trans _ (neg_le_abs _)
      linarith only [mul_le_mul_of_nonneg_right h hpos.le]
    · have h : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hji
      apply le_trans _ (le_abs_self _)
      linarith only [mul_le_mul_of_nonneg_right h hpos.le]
  · exact (le_of_not_gt hpos).trans (abs_nonneg _)

theorem knot_unique {i j : Fin n} {x : ℝ} (hi : |x - knot w i| < w/n/2)
    (hj : |x - knot w j| ≤ w/n/2) : i = j := by
  by_contra h
  have hab := abs_sub_le (knot w i) x (knot w j)
  rw [abs_sub_comm (knot w i) x] at hab
  linarith only [hab,hi,hj,knot_separate (w := w) h]

include hw in
theorem knot_cover (hn : 0 < n) {x : ℝ} (hx : |x| ≤ w/2) :
    ∃ i : Fin n, |x - knot w i| ≤ w/n/2 := by
  let i := min ⌊(x+w/2)/(w/n)⌋₊ (n-1)
  have : i < n := lt_of_le_of_lt (min_le_right ..) (by omega)
  refine ⟨⟨i,this⟩, ?_⟩
  unfold knot
  change |x - ((i + 1/2 : ℝ)*_ - w/2)| ≤ _
  let r := w / (n : ℝ)
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have pr : 0 < r := div_pos hw pn
  have en : (n : ℝ) * r = w := mul_div_cancel₀ w pn.ne'
  have h0 : 0 ≤ x+w/2 := by linarith only [(abs_le.mp hx).1]
  have lo : (i : ℝ)*r ≤ x+w/2 :=
    (le_div_iff₀ pr).mp ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg h0 pr.le)))
  have hi : x+w/2 ≤ (i+1 : ℝ)*r := by
    by_cases c : ⌊(x+w/2)/r⌋₊ ≤ n-1
    · have ei : i = ⌊(x+w/2)/r⌋₊ := min_eq_left c
      rw [ei]
      exact ((div_lt_iff₀ pr).mp (Nat.lt_floor_add_one _)).le
    · have ei : i = n-1 := min_eq_right (le_of_not_ge c)
      have h : (i:ℝ)+1 = n := by exact_mod_cast (show i+1=n by omega)
      rw [h,en]
      linarith only [(abs_le.mp hx).2]
  change |x - ((i + 1/2 : ℝ)*r - w/2)| ≤ r/2
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

/-- Tangent line to square function at `a`, evaluated at `x`. -/
def tangent (a x : ℝ) := 2*a*x - a^2

theorem tangent_lt {x a b : ℝ} (h : 2*|x-a| < |a-b|) :
    tangent b x < tangent a x := by
  have : |x-a| < |x-b| := by
    have d := abs_sub_le a x b
    rw [abs_sub_comm a x] at d
    linarith only [d,h]
  unfold tangent
  nlinarith only [sq_lt_sq.mpr this]

theorem tangent_knot {i : Fin n} {x : ℝ} (h : |x-knot w i| < w/n/2)
    (j : Fin n) : tangent (knot w j) x ≤ tangent (knot w i) x ∧
      (tangent (knot w j) x = tangent (knot w i) x → i = j) := by
  by_cases e : i = j
  · simp [e]
  · have ne := tangent_lt (lt_of_lt_of_le (by linarith : 2*|x-knot w i| < w/n)
      (knot_separate e))
    exact ⟨ne.le, fun h => (ne.ne h).elim⟩

end OAI.NumberTheory.EllipticRank.Apex
end
end
end
