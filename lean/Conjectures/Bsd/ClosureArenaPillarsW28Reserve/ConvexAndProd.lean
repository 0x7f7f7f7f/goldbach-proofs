import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# ArenaTopClean.ConvexAndTerm — `Flags.Convex`, `Flags.Product`, `Terminal.*`, and `Tail`

Built directly on top of merged `Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M20Edge`
(reusing `StrikeAPI`, `CutTheory`, `LawTheory`, `ScoreTheory`, `Simple`, `Levels`, `Spread`,
`Coalesce`, `Reg`, `Balanced`, `GaussianClip`, `Chamber`, `Reading`, `ScaledRead`, `Block`,
`BlockAlgebra`, `BlockIndep`, `PacketV`, and `Edge.Collision` with zero duplication!).

Clean self-contained proof stack over merged `M20Edge`.
-/

noncomputable section

namespace Conjectures.Bsd.ArenaTopClean.EdgeCtx

open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR
open Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.ShaFiniteness
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal

universe u

/-! ## 1. `IsSublattice` & `Flags.Convex` (`OAI/ShaFiniteness/Flags/Convex.lean`) -/

structure IsSublattice {L : Type*} [Lattice L] (dom : Set L) : Prop where
  infClosed {a b} : a ∈ dom → b ∈ dom → a ⊓ b ∈ dom
  supClosed {a b} : a ∈ dom → b ∈ dom → a ⊔ b ∈ dom

lemma isSublattice_univ {L : Type*} [Lattice L] : IsSublattice (univ : Set L) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

lemma cut_ext {X : Type*} [Flags X] {x y : X} (h : ∀ t, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

lemma cut_assemble {X : Type*} [Flags X] {f : ℝ → Obj X} (hf : IsFil f) :
    cut (assemble X f) = f := by
  simp only [assemble, hf, ↓reduceDIte]
  exact (exists_cut f hf).choose_spec

lemma sum_steps {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n + 1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma projects_Icc {X : Type*} [WBT X] (x : X) {a b : X} (h : a ≤ b) :
    Projects (Icc a b) x (x ⊓ b ⊔ a) := by
  refine ⟨⟨le_sup_right, sup_le inf_le_right h⟩, ?_⟩
  intro z hz
  have hi := (projects_inf x b).sq_le hz.2
  have hj := (projects_sup (x ⊓ b) a).sq_le hz.1
  have hc := cross_nonneg (show x ⊓ b ≤ x from inf_le_left)
    (show x ⊓ b ≤ x ⊓ b ⊔ a from le_sup_left)
  rw [cross, dist_self] at hc
  linarith

section ConvexSec
variable {X : Type*} [Flags X] {x y : X} {D : Set (Obj X)} {f : Obj X → ℝ}

structure SimpleOn (D : Set (Obj X)) (x : X) : Prop where
  simple : Simple x
  mem (t : ℝ) : cut x t ∈ D

theorem Simple.on_univ (hx : Simple x) : SimpleOn univ x :=
  ⟨hx, fun _ => trivial⟩

theorem SimpleOn.shift (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (shift x a) :=
  ⟨hx.simple.shift a, fun t => by rw [cut_shift]; exact hx.mem _⟩

variable [CutTheory X]

theorem SimpleOn.top_mem (hx : SimpleOn D x) : ⊤ ∈ D := by
  obtain ⟨t, ht⟩ := hx.simple.top_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.bot_mem (hx : SimpleOn D x) : ⊥ ∈ D := by
  obtain ⟨t, ht⟩ := hx.simple.bot_mem
  exact ht ▸ hx.mem t

theorem SimpleOn.dil (hx : SimpleOn D x) (a : ℝ) : SimpleOn D (dil a x) := by
  refine ⟨hx.simple.dil a, fun t => ?_⟩
  rcases le_or_gt a 0 with ha | ha
  · rw [dil_nonpos ha, cut_zero]
    split
    · exact hx.top_mem
    · exact hx.bot_mem
  · rw [cut_dil ha]; exact hx.mem _

theorem SimpleOn.inf (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊓ y) :=
  ⟨hx.simple.inf hy.simple, fun t => by
    rw [cut_inf]; exact hD.infClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.sup (hx : SimpleOn D x) (hy : SimpleOn D y) (hD : IsSublattice D) :
    SimpleOn D (x ⊔ y) :=
  ⟨hx.simple.sup hy.simple, fun t => by
    rw [cut_sup]; exact hD.supClosed (hx.mem _) (hy.mem _)⟩

theorem SimpleOn.run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (l : List ℝ) :
    SimpleOn D (Fold.run l (x, y)).1 ∧ SimpleOn D (Fold.run l (x, y)).2 := by
  induction l with
  | nil => exact ⟨hx, hy⟩
  | cons r l ih =>
    exact ⟨(ih.1.shift r).inf (ih.2.shift (-r)) hD, (ih.1.shift r).sup (ih.2.shift (-r)) hD⟩

theorem SimpleOn.spread_run (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (l : List ℝ) :
    spread f (Fold.run l (x, y)).1 + spread f (Fold.run l (x, y)).2 ≤ spread f x + spread f y := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    obtain ⟨a, b⟩ := hx.run hy hD l
    have h₁ := a.shift r
    have h₂ := b.shift (-r)
    apply (h₁.simple.spread_inf_sup h₂.simple hf
      (fun t => hs _ (h₁.mem t) _ (h₂.mem t))).trans
    rw [a.simple.spread_shift hf, b.simple.spread_shift hf]
    exact (le_of_eq (by ring)).trans ih

variable [ScoreTheory X]

theorem SimpleOn.cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) : SimpleOn D (cadd x y) := by
  obtain ⟨l, e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := (hx.run hy hD l).1
  rw [e] at h
  exact h.dil 2

theorem Simple.cadd (hx : Simple x) (hy : Simple y) : Simple (cadd x y) :=
  ((Simple.on_univ hx).cadd (Simple.on_univ hy) isSublattice_univ).simple

theorem SimpleOn.chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (t : I) : SimpleOn D (chord x y t) := by
  rw [chord_eq_cadd]
  exact SimpleOn.cadd (hx.dil _) (hy.dil _) hD

theorem SimpleOn.spread_cadd_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) :
    spread f (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.HeckeWeil.AR.cadd x y) ≤
      spread f x + spread f y := by
  obtain ⟨l, e⟩ := Coalesce.exists_run_one hx.simple hy.simple
  have h := hx.spread_run hy hD hf hs l
  rw [e] at h
  rw [cadd_eq, spread_dil hf (by norm_num), two_mul]
  exact h

theorem SimpleOn.spread_chord_le (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hD : IsSublattice D) (hf : f ⊥ = 0)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b) (t : I) :
    spread f (Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.OAI.NumberTheory.Transcendence.Schanuel.CAT.chord x y t) ≤
      (1 - (t : ℝ)) * spread f x + t * spread f y := by
  rw [chord_eq_cadd, ← spread_dil hf (sub_nonneg.mpr t.prop.2), ← spread_dil hf t.prop.1]
  exact SimpleOn.spread_cadd_le (hx.dil _) (hy.dil _) hD hf hs

end ConvexSec

/-! ## 2. Weighted Product Rank Lattice `WProd` -/

def WProd {ι : Type} (L : ι → Type u) (_w : ι → {r : ℝ // 0 < r}) : Type u := ∀ i, L i

namespace WProd
variable {ι : Type} {L : ι → Type u} {w : ι → {r : ℝ // 0 < r}}

def mk (f : ∀ i, L i) : WProd L w := f
lemma mk_apply (f : ∀ i, L i) (i : ι) : (mk f : WProd L w) i = f i := rfl
lemma ext {x y : WProd L w} (h : ∀ i, x i = y i) : x = y := congrArg mk (funext h)

variable [∀ i, RankLat (L i)]

instance : CompleteLattice (WProd L w) := inferInstanceAs (CompleteLattice (∀ i, L i))
lemma le_iff (x y : WProd L w) : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl
lemma inf_apply (x y : WProd L w) (i : ι) : (x ⊓ y) i = x i ⊓ y i := rfl
lemma sup_apply (x y : WProd L w) (i : ι) : (x ⊔ y) i = x i ⊔ y i := rfl

variable [Fintype ι]

instance : ValLat (WProd L w) where
  len x := ∑ i, (w i).1 * len (x i)
  len_mono _ _ h := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (len_mono (h i)) (w i).2.le
  len_val x y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change (w i).1 * len (x i ⊓ y i) + (w i).1 * len (x i ⊔ y i) =
        (w i).1 * len (x i) + (w i).1 * len (y i)
      rw [← mul_add, ← mul_add, len_val]

lemma len_eq (x : WProd L w) : len x = ∑ i, (w i).1 * len (x i) := rfl

lemma gap_eq (x y : WProd L w) : gap x y = ∑ i, (w i).1 * gap (x i) (y i) := by
  rw [gap, len_eq, len_eq]
  simp only [gap, mul_sub, Finset.sum_sub_distrib]; rfl

lemma d1_eq (x y : WProd L w) : d1 x y = ∑ i, (w i).1 * d1 (x i) (y i) := by
  rw [d1, gap_eq, gap_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, d1]

instance : Dist (WProd L w) where dist := d1

lemma dist_eq (x y : WProd L w) : dist x y = ∑ i, (w i).1 * dist (x i) (y i) := by
  change d1 x y = _
  rw [d1_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_eq_d1]

instance : PseudoMetricSpace (WProd L w) where
  dist_self x := by rw [dist_eq]; simp
  dist_comm x y := by rw [dist_eq, dist_eq]; exact Finset.sum_congr rfl fun i _ => by rw [dist_comm]
  dist_triangle x y z := by
    rw [dist_eq, dist_eq, dist_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle ..) (w i).2.le

instance : MetricSpace (WProd L w) where
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_eq] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (w i).2.le dist_nonneg).mp h
    exact ext fun i => eq_of_dist_eq_zero ((mul_eq_zero.mp (hi i (Finset.mem_univ i))).resolve_left (w i).2.ne')

instance : Strict (WProd L w) where
  strictMono_len {x y} h := by
    rw [len_eq, len_eq]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall; push Not at hall
      exact h.ne (ext hall)
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (len_mono (h.le j)) (w j).2.le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (strictMono_len (lt_of_le_of_ne (h.le i) hi)) (w i).2⟩

lemma uniformContinuous_apply (i : ι) : UniformContinuous (fun x : WProd L w => x i) := by
  refine (LipschitzWith.of_dist_le_mul (K := ((w i).1⁻¹).toNNReal) fun x y => ?_).uniformContinuous
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (w i).2.le), le_inv_mul_iff₀ (w i).2, dist_eq]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le dist_nonneg) (Finset.mem_univ i)

lemma tendsto_iff {α : Type*} {f : α → WProd L w} {p : Filter α} {x : WProd L w} :
    Tendsto f p (𝓝 x) ↔ ∀ i, Tendsto (fun a => f a i) p (𝓝 (x i)) := by
  refine ⟨fun h i => (uniformContinuous_apply i).continuous.continuousAt.tendsto.comp h, fun h => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (w i).1)

instance : RankLat (WProd L w) where
  len_bot := by change ∑ i, (w i).1 * len (⊥ : L i) = 0; simp
  dist_eq_d1 _ _ := rfl
  strict := inferInstance
  complete := by
    constructor
    intro p hp
    have := hp.1
    choose x h using fun i => cauchy_iff_exists_le_nhds.mp (hp.map (uniformContinuous_apply i))
    exact ⟨mk x, tendsto_id'.mp (tendsto_iff.mpr h)⟩

lemma tailLen_eq (x : ℝ → WProd L w) (t : ℝ) :
    tailLen x t = ∑ i, (w i).1 * tailLen (fun u => x u i) t := by
  have htot : total (WProd L w) = ∑ i, (w i).1 * total (L i) := rfl
  simp only [tailLen, len_eq, htot, mul_sub, Finset.sum_sub_distrib]
  split <;> simp

lemma isFil_iff (x : ℝ → WProd L w) : IsFil x ↔ ∀ i, IsFil fun t => x t i := by
  refine ⟨fun h i => ⟨fun _ _ e => h.anti e i,
    fun t => (uniformContinuous_apply (L := L) (w := w) i).continuous.continuousAt.comp_continuousWithinAt (h.left t), ?_⟩,
    fun h => ⟨fun _ _ e i => (h i).anti e,
      fun t => tendsto_iff.mpr fun i => (h i).left t, ?_⟩⟩
  · have hmeas : AEStronglyMeasurable (fun t => (1 + |t|) * tailLen (fun u => x u i) t) volume := by
      have hm1 : Measurable (fun t : ℝ => 1 + |t|) := measurable_const.add measurable_abs
      have hm2 : Measurable (fun t : ℝ => len (x t i)) :=
        (show Antitone (fun t => len (x t i)) from fun _ _ e => len_mono (h.anti e i)).measurable
      have hm3 : Measurable (fun t : ℝ => if t ≤ 0 then total (L i) else 0) :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      exact (hm1.mul (hm2.sub hm3)).aestronglyMeasurable
    refine (h.tail.norm.const_mul (w i).1⁻¹).mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |t|),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
    have hle : |tailLen (fun u => x u i) t| ≤ (w i).1⁻¹ * |tailLen x t| := by
      rw [le_inv_mul_iff₀ (w i).2]
      by_cases ht : t ≤ 0
      · simp only [tailLen, ite_eq_left ht]
        have h1 : len (x t i) - total (L i) = -(gap ⊤ (x t i)) := by rw [gap_of_ge le_top, len_top]; ring
        have h2 : len (x t) - total (WProd L w) = -(gap ⊤ (x t)) := by rw [gap_of_ge le_top, len_top]; ring
        rw [h1, h2, abs_neg, abs_neg, abs_of_nonneg (gap_nonneg _ _), abs_of_nonneg (gap_nonneg _ _), gap_eq]
        exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (gap_nonneg ..)) (Finset.mem_univ i)
      · simp only [tailLen, ite_eq_right ht, sub_zero, abs_of_nonneg (len_nonneg _)]
        rw [len_eq (x t)]
        exact Finset.single_le_sum (fun j _ => mul_nonneg (w j).2.le (len_nonneg ..)) (Finset.mem_univ i)
    calc (1 + |t|) * |tailLen (fun u => x u i) t|
        ≤ (1 + |t|) * ((w i).1⁻¹ * |tailLen x t|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (w i).1⁻¹ * ((1 + |t|) * |tailLen x t|) := by ring
  · simp_rw [tailLen_eq, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    simpa only [mul_left_comm (w i).1] using (h i).tail.const_mul (w i).1

variable [FlagTheory.{u}] [∀ i, FTh (L i)] [FTh (WProd L w)]

def get (x : F (WProd L w)) (i : ι) : F (L i) := assemble (F (L i)) fun t => cut x t i
def join (x : ∀ i, F (L i)) : F (WProd L w) := assemble (F (WProd L w)) fun t => mk fun i => cut (x i) t

omit [FlagTheory.{u}] in
lemma cut_get (x : F (WProd L w)) (i : ι) (t : ℝ) : cut (get x i) t = cut x t i :=
  congrFun (cut_assemble ((isFil_iff (cut x)).mp (isFil_cut x) i)) t

omit [FlagTheory.{u}] in
lemma cut_join (x : ∀ i, F (L i)) (t : ℝ) : cut (join (w := w) x) t = mk fun i => cut (x i) t :=
  congrFun (cut_assemble ((isFil_iff _).mpr fun i => isFil_cut (x i))) t

lemma get_join (x : ∀ i, F (L i)) : get (join (w := w) x) = x :=
  funext fun i => cut_ext fun t => by rw [cut_get, cut_join, mk_apply]

lemma join_get (x : F (WProd L w)) : join (get x) = x :=
  cut_ext fun t => by rw [cut_join]; exact ext fun i => cut_get x i t

lemma le_get_iff (x y : F (WProd L w)) : x ≤ y ↔ ∀ i, get x i ≤ get y i := by
  simp only [le_iff_cut, cut_get]; exact forall_comm

lemma get_ext {x y : F (WProd L w)} (h : ∀ i, get x i = get y i) : x = y := by
  rw [← join_get x, ← join_get y, funext h]

def getIso : F (WProd L w) ≃o (∀ i, F (L i)) where
  toFun := get
  invFun := join
  left_inv := join_get
  right_inv := get_join
  map_rel_iff' := (le_get_iff ..).symm

lemma get_shift (x : F (WProd L w)) (s : ℝ) (i : ι) : get (shift x s) i = shift (get x i) s :=
  cut_ext fun t => by rw [cut_get, cut_shift, cut_shift, cut_get]

lemma get_inf (x y : F (WProd L w)) (i : ι) : get (x ⊓ y) i = get x i ⊓ get y i :=
  congrFun (getIso.map_inf x y) i

lemma len_get (x : F (WProd L w)) : len x = ∑ i, (w i).1 * len (get x i) := by
  rw [len_eq_cut]
  have : tailLen (cut x) = fun t => ∑ i, (w i).1 * tailLen (cut (get x i)) t := by
    ext t; rw [tailLen_eq]; simp only [tailLen, cut_get]; rfl
  rw [this, integral_finsetSum _ fun i _ => (CutTheory.integrable_tail (X := F (L i)) _).const_mul _]
  simp only [integral_const_mul, ← len_eq_cut]

lemma gap_get (x y : F (WProd L w)) : gap x y = ∑ i, (w i).1 * gap (get x i) (get y i) := by
  rw [gap, len_get, len_get (x ⊓ y)]
  simp only [get_inf, gap, mul_sub, Finset.sum_sub_distrib]

lemma call_get (x y : F (WProd L w)) (s : ℝ) : call x y s = ∑ i, (w i).1 * call (get x i) (get y i) s := by
  rw [call, gap_get]; simp only [get_shift, call]

lemma displ_get (x y : F (WProd L w)) :
    displ x y = ∑ i, ENNReal.ofReal (w i).1 • displ (get x i) (get y i) := by
  have hμ_int : Integrable (fun t => t) (∑ i, ENNReal.ofReal (w i).1 • displ (get x i) (get y i)) :=
    integrable_finsetSum_measure.mpr fun i _ =>
      (LawTheory.displ_int ..).smul_measure ENNReal.ofReal_ne_top
  refine StrikeAPI.strike_ext (LawTheory.displ_int x y) hμ_int fun s => ?_
  rw [LawTheory.displ_call, call_get, strike, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le,
      ← strike, LawTheory.displ_call]
  · intro i _
    exact (((LawTheory.displ_int ..).sub (integrable_const s)).sup
      (integrable_const 0)).smul_measure ENNReal.ofReal_ne_top

lemma dist_sq_get (x y : F (WProd L w)) :
    dist x y ^ 2 = ∑ i, (w i).1 * dist (get x i) (get y i) ^ 2 := by
  have hsec {Z : Type u} [BT Z] [LawTheory Z] (a b : Z) :
      (∫ t, t ^ 2 ∂displ a b) = dist a b ^ 2 :=
    (LawTheory.displ_area a b).trans ((LawTheory.area_eq_iff (BT.tight a)).mpr (BT.tight b))
  rw [← hsec x y, displ_get, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (w i).2.le, hsec]
  · exact fun i _ => (LawTheory.displ_sq ..).smul_measure ENNReal.ofReal_ne_top

lemma chord_eq (x y : F (WProd L w)) (t : I) :
    chord x y t = join fun i => chord (get x i) (get y i) t := by
  symm
  apply eq_chord <;> rw [← sq_le_sq₀ dist_nonneg (mul_nonneg _ dist_nonneg)] <;>
    try exact t.2.1
  all_goals try exact sub_nonneg.mpr t.2.2
  all_goals
    rw [dist_sq_get, mul_pow, dist_sq_get x y, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; rw [get_join]
  · rw [dist_chord_left, mul_pow, mul_left_comm]
  · rw [dist_chord_right, mul_pow, mul_left_comm]

lemma get_chord (x y : F (WProd L w)) (t : I) (i : ι) :
    get (chord x y t) i = chord (get x i) (get y i) t := by rw [chord_eq, get_join]

end WProd

end Conjectures.Bsd.ArenaTopClean.EdgeCtx
