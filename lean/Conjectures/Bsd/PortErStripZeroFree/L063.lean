import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L043

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Galois/Label/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
open scoped symmDiff
variable {L L' L'' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {T U U' : Type*} [m : MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace U']
  {V V' : Set T}

theorem measurable_induction {C : Set (Set T)} (gen : m = .generateFrom C) {P : Set T → Prop} (basic : ∀ V ∈ C, P V) (empty : P ∅)
    (compl : ∀ V, MeasurableSet V → P V → P Vᶜ) (union : ∀ V V', MeasurableSet V → MeasurableSet V' → P V → P V' → P (V ∪ V'))
    (lim : ∀ (W : ℕ → Set T) V, (∀ n, MeasurableSet (W n)) → MeasurableSet V → (∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) → (∀ n, P (W n)) → P V)
    (h : MeasurableSet V) : P V := by
  subst gen
  let _ := MeasurableSpace.generateFrom C
  induction V, h using MeasurableSpace.generateFrom_induction with
  | hC V c _ => exact basic V c
  | empty => exact empty
  | compl V h p => exact compl V h p
  | iUnion W h p =>
    have k (s : Finset ℕ) : MeasurableSet (⋃ i ∈ s, W i) := s.measurableSet_biUnion fun i _ => h i
    refine lim (fun n => ⋃ i ∈ Finset.range n, W i) _ (fun _ => k _) (.iUnion h) (fun t => ?_) fun n => ?_
    · by_cases e : ∃ i, t ∈ W i
      · obtain ⟨i, e⟩ := e; filter_upwards [eventually_gt_atTop i]; aesop
      · simp_all
    · induction Finset.range n using Finset.induction with
      | empty => simpa
      | insert i s _ q => rw [Finset.set_biUnion_insert]; exact union _ _ (h i) (k s) (p i) q

theorem exists_dist_eq {α β : Type*} [MetricSpace α] [CompleteSpace α] (e : β → α) (d : β → ℝ) (b : ℕ → β)
    (z : Tendsto (fun n => d (b n)) atTop (𝓝 0)) (t : ∀ c, Tendsto (fun n => dist (e (b n)) (e c)) atTop (𝓝 (d c))) :
    ∃ x, ∀ c, dist x (e c) = d c := by
  obtain ⟨x, l⟩ := cauchySeq_tendsto_of_complete (u := fun n => e (b n)) <| Metric.cauchySeq_iff.2 fun ε p => by
    obtain ⟨k, h⟩ := (z.eventually_lt_const (half_pos p)).exists
    obtain ⟨N, h⟩ := eventually_atTop.1 ((t (b k)).eventually_lt_const h)
    exact ⟨N, fun i hi j hj => by linarith [h i hi, h j hj, dist_triangle_right (e (b i)) (e (b j)) (e (b k))]⟩
  exact ⟨x, fun c => tendsto_nhds_unique (l.dist tendsto_const_nhds) (t c)⟩

namespace Label
section
variable [Ranked L] [Ranked L'] [Ranked L''] (u : Label L T) {v : Label L T} {P Q : Class L}

theorem ext {u v : Label L T} (h : ∀ V, MeasurableSet V → u V = v V) : u = v := by
  have e : u.event = v.event := funext fun V => by by_cases k : MeasurableSet V <;> simp [h, k, junk]
  have l : u.law = v.law := Measure.ext fun V k => by rw [← ofReal_measureReal, ← u.rk_eq k, e, v.rk_eq k, ofReal_measureReal]
  cases u; cases v; congr

theorem ext_iff {u v : Label L T} : u = v ↔ ∀ V, MeasurableSet V → u V = v V :=
  ⟨fun h V _ => h ▸ rfl, ext⟩

include u in
theorem nonempty : Nonempty T := u.law.nonempty_of_neZero

@[simp] theorem empty : u ∅ = ⊥ := rk_eq_zero.1 (by rw [u.rk_eq .empty]; simp)
@[simp] protected theorem univ : u univ = ⊤ := rk_eq_card.1 (by simp [u.rk_eq])

theorem mono (h' : MeasurableSet V') (l : V ⊆ V') : u V ≤ u V' := by
  by_cases h : MeasurableSet V
  · rw [← sup_eq_right, ← u.union h h', union_eq_right.2 l]
  · simp [u.junk h]

protected theorem inter (h : MeasurableSet V) (h' : MeasurableSet V') : u (V ∩ V') = u V ⊓ u V' := by
  refine eq_of_le_of_rk_le (le_inf (u.mono h inter_subset_left) (u.mono h' inter_subset_right)) ?_
  have := rk_sup_add_inf (u V) (u V')
  rw [← u.union h h', u.rk_eq h, u.rk_eq h', u.rk_eq (h.union h')] at this
  linarith [u.rk_eq (h.inter h'), measureReal_union_add_inter (μ := u.law) (s := V) h']

theorem isCompl (h : MeasurableSet V) : IsCompl (u V) (u Vᶜ) := .of_eq (by simp [← u.inter h h.compl]) (by simp [← u.union h h.compl])

theorem isCompl_pow (h : MeasurableSet V) : IsCompl ((u V).pow ι) ((u Vᶜ).pow ι) :=
  .of_eq (by simp [← pow_inf, (u.isCompl h).inf_eq_bot]) (by simp [← pow_sup, (u.isCompl h).sup_eq_top])

theorem dist_eq (h : MeasurableSet V) (h' : MeasurableSet V') : dist (u V) (u V') = u.law.real (V ∆ V') := by
  rw [dist_eq_rk, ← u.union h h', ← u.inter h h', u.rk_eq (h.union h'), u.rk_eq (h.inter h'),
    ← measureReal_sdiff (inter_subset_left.trans subset_union_left) (h.inter h'), symmDiff_eq_sup_sdiff_inf]

theorem eq_bot_iff (h : MeasurableSet V) : u V = ⊥ ↔ u.law V = 0 := by rw [← rk_eq_zero, u.rk_eq h, measureReal_eq_zero_iff]

theorem tendsto {W : ℕ → Set T} (k : ∀ n, MeasurableSet (W n)) (h : MeasurableSet V) (e : ∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) :
    Tendsto (fun n => u (W n)) atTop (𝓝 (u V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop u.law (fun n => (k n).symmDiff h)
    fun t => (e t).mono fun n e => by simp [mem_symmDiff, e]
  simpa [u.dist_eq (k _) h] using! (ENNReal.tendsto_toReal (by simp)).comp this

theorem tendsto_compl {W : ℕ → Set T} (k : ∀ n, MeasurableSet (W n)) (h : MeasurableSet V) (e : ∀ t, ∀ᶠ n in atTop, t ∈ W n ↔ t ∈ V) :
    Tendsto (fun n => u (W n)ᶜ) atTop (𝓝 (u Vᶜ)) := u.tendsto (fun n => (k n).compl) h.compl fun t => (e t).mono fun _ => not_congr

theorem induction₂ (v : Label L' T) {C : Set (Set T)} (gen : m = .generateFrom C) (p : L.Sub Unit → L'.Sub Unit → Prop)
    (closed : IsClosed {x : _ × _ | p x.1 x.2}) (bot : p ⊥ ⊥) (top : p ⊤ ⊤) (sup : ∀ {a b c d}, p a b → p c d → p (a ⊔ c) (b ⊔ d))
    (inf : ∀ {a b c d}, p a b → p c d → p (a ⊓ c) (b ⊓ d)) (basic : ∀ V ∈ C, p (u V) (v V) ∧ p (u Vᶜ) (v Vᶜ)) (V) : p (u V) (v V) := by
  by_cases h : MeasurableSet V; swap; · rwa [u.junk h, v.junk h]
  refine (measurable_induction gen basic (by simp [*]) (fun _ _ q => by simpa using q.symm) (fun V V' h h' q q' => ?_) (fun W V k h e q => ?_) h).1
  · simpa only [compl_union, union _ h h', Label.inter _ h.compl h'.compl] using And.intro (sup q.1 q'.1) (inf q.2 q'.2)
  · exact ⟨closed.mem_of_tendsto ((u.tendsto k h e).prodMk_nhds (v.tendsto k h e)) (.of_forall fun n => (q n).1),
      closed.mem_of_tendsto ((u.tendsto_compl k h e).prodMk_nhds (v.tendsto_compl k h e)) (.of_forall fun n => (q n).2)⟩

theorem in_of_measurable (h : ∀ V, MeasurableSet V → P (u V)) : u.In P := fun V => by by_cases k : MeasurableSet V <;> simp [h, k, junk]

theorem in_of_generators {C : Set (Set T)} (gen : m = .generateFrom C) (c : P.Closed) (h : ∀ V ∈ C, P (u V) ∧ P (u Vᶜ)) : u.In P :=
  u.induction₂ u gen (fun X _ => P X) ((c _).preimage continuous_fst) P.bot P.top P.sup P.inf h

theorem ext_of_generators {u : Label L T} {C : Set (Set T)} (gen : m = .generateFrom C) (h : ∀ V ∈ C, u V = v V ∧ u Vᶜ = v Vᶜ) : u = v :=
  ext fun V _ => u.induction₂ v gen Eq isClosed_diagonal rfl rfl (congrArg₂ _) (congrArg₂ _) h V

@[simp] theorem map_id {k} : u.map (fun t => t) k = u := ext fun _ h => by simp [h]
@[simp] theorem map_map {f : T → U} {g : U → U'} {k l} : (u.map f k).map g l = u.map (fun t => g (f t)) (l.comp k) :=
  ext fun _ h => by simp only [map_apply _ h, map_apply _ (l h)]; rfl
theorem image_map (φ : Emb L L') {f : T → U} {k} : (u.map f k).image φ = (u.image φ).map f k := ext fun _ h => by simp [h]
@[simp] theorem image_inj {u : Label L T} (φ : Emb L L') : u.image φ = v.image φ ↔ u = v := by simp [Label.ext_iff]

variable {u}

theorem In.mono (h : u.In P) (l : P ≤ Q) : u.In Q := fun V => l (h V)
theorem In.map (h : u.In P) {f : T → U} {k} : (u.map f k).In P := in_of_measurable _ fun _ k => by simpa [k] using h _

theorem exists_image (φ : Emb L' L) (h : ∀ V, ∃ X, φ X = u V) : ∃ v : Label L' T, v.image φ = u := by
  choose f e using h
  exact ⟨⟨f, u.law, u.prob, fun h h' => φ.eq_iff.1 (by simp [e, u.union h h']), fun h => by rw [← φ.rk_eq, e, u.rk_eq h],
    fun h => φ.eq_iff.1 (by simp [e, u.junk h])⟩, ext fun V _ => e V⟩

variable (u)

def Cuts (V : Set T) (X : L.Sub ι) : Prop := ∀ a ∈ (u V).pow ι, ∀ b ∈ (u Vᶜ).pow ι, a + b ∈ X → a ∈ X

variable {u} {X Y : L.Sub ι}

theorem exists_add (u : Label L T) (h : MeasurableSet V) (x : ι → L.M) : ∃ a ∈ (u V).pow ι, ∃ b ∈ (u Vᶜ).pow ι, a + b = x :=
  Lin.Sub.mem_sup.1 (by simp [(u.isCompl_pow (ι := ι) h).sup_eq_top])

theorem add_unique (h : MeasurableSet V) {a b a' b'} (ha : a ∈ (u V).pow ι) (hb : b ∈ (u Vᶜ).pow ι) (ha' : a' ∈ (u V).pow ι)
    (hb' : b' ∈ (u Vᶜ).pow ι) (e : a + b = a' + b') : a = a' :=
  sub_eq_zero.1 <| (u.isCompl_pow (ι := ι) h).disjoint.le_bot <|
    Lin.Sub.mem_inf.2 ⟨sub_mem ha ha', by rw [show a - a' = b' - b by grind]; exact sub_mem hb' hb⟩

theorem Cuts.compl (c : u.Cuts V X) : u.Cuts Vᶜ X := fun a ha b hb x =>
  (add_mem_cancel_right (c b (by rwa [compl_compl] at hb) a ha (by rwa [add_comm]))).1 x

theorem cuts_iff (h : MeasurableSet V) : u.Cuts V X ↔ X ≤ X ⊓ (u V).pow ι ⊔ X ⊓ (u Vᶜ).pow ι := by
  refine ⟨fun c x hx => ?_, fun l a ha b hb x => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := u.exists_add h x
    exact Lin.Sub.mem_sup.2 ⟨a, ⟨c a ha b hb hx, ha⟩, b, ⟨(add_mem_cancel_left (c a ha b hb hx)).1 hx, hb⟩, rfl⟩
  · obtain ⟨a', ha', b', hb', e⟩ := Lin.Sub.mem_sup.1 (l x)
    exact add_unique h ha'.2 hb'.2 ha hb e ▸ ha'.1

theorem Cuts.sup_inf (h : MeasurableSet V) (c : u.Cuts V X) (c' : u.Cuts V Y) :
    (X ⊔ Y) ⊓ (u V).pow ι = X ⊓ (u V).pow ι ⊔ Y ⊓ (u V).pow ι := by
  rw [cuts_iff h] at c c'
  have l : X ⊔ Y ≤ (X ⊓ (u V).pow ι ⊔ Y ⊓ (u V).pow ι) ⊔ (u Vᶜ).pow ι := by order
  refine le_antisymm ((inf_le_inf_right _ l).trans ?_) (by order)
  rw [sup_inf_assoc_of_le _ (by order), (u.isCompl_pow (ι := ι) h).symm.inf_eq_bot, sup_bot_eq]

theorem Cuts.inf_union (h : MeasurableSet V) (h' : MeasurableSet V') (d : Disjoint V V') (c : u.Cuts V X) :
    X ⊓ (u (V ∪ V')).pow ι = X ⊓ (u V).pow ι ⊔ X ⊓ (u V').pow ι := by
  rw [u.union h h', pow_sup]
  refine le_antisymm (fun x hx => ?_) (by order)
  obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 hx.2
  have := c a ha b (pow_mono (u.mono h.compl d.subset_compl_left) hb) hx.1
  exact Lin.Sub.mem_sup.2 ⟨a, ⟨this, ha⟩, b, ⟨(add_mem_cancel_left this).1 hx.1, hb⟩, rfl⟩

theorem Cuts.union (h : MeasurableSet V) (h' : MeasurableSet V') (c : u.Cuts V X) (c' : u.Cuts V' X) : u.Cuts (V ∪ V') X := by
  intro a ha b hb x
  rw [← union_sdiff_self, u.union h (h'.diff h), pow_sup] at ha
  obtain ⟨a, k, a', ha', rfl⟩ := Lin.Sub.mem_sup.1 ha
  rw [add_assoc] at x
  have := c a k _ (add_mem (pow_mono (u.mono h.compl (by grind)) ha') (pow_mono (u.mono h.compl (by grind)) hb)) x
  exact add_mem this (c' a' (pow_mono (u.mono h' (by grind)) ha') b (pow_mono (u.mono h'.compl (by grind)) hb) ((add_mem_cancel_left this).1 x))

def Inv (u : Label L T) : Class L where
  Mem X := ∀ V, MeasurableSet V → u.Cuts V X
  top _ _ _ _ _ _ _ := trivial
  inf c c' V h a ha b hb x := ⟨c V h a ha b hb x.1, c' V h a ha b hb x.2⟩
  map {_ _ _ _ f X} c V h a ha b hb := by
    rintro ⟨x, hx, e⟩
    obtain ⟨a', ha', b', hb', rfl⟩ := u.exists_add h x
    exact ⟨a', c V h a' ha' b' hb' hx, add_unique h (pow_le_comap _ f ha') (pow_le_comap _ f hb') ha hb (by simpa using e)⟩
  comap {_ _ _ _ f X} c V h a ha b hb x := c V h (f.app a) (pow_le_comap _ f ha) (f.app b) (pow_le_comap _ f hb) (by simpa using x)

theorem inv_iff : u.Inv X ↔ ∀ V, MeasurableSet V → X ≤ X ⊓ (u V).pow ι ⊔ X ⊓ (u Vᶜ).pow ι := forall₂_congr fun _ => cuts_iff

theorem closed_inv (u : Label L T) : u.Inv.Closed := fun ι _ => by
  simp only [inv_iff, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_id (by fun_prop)

@[simp] theorem inv_image (φ : Emb L L') : (u.image φ).Inv (φ X) ↔ u.Inv X := by
  simp only [inv_iff, image_apply, ← φ.map_pow, ← φ.map_inf, ← φ.map_sup, φ.le_iff]

theorem inv_le_map (u : Label L T) {f : T → U} {k} : u.Inv ≤ (u.map f k).Inv := fun _ _ _ c V h => by
  simpa only [Cuts, map_apply _ h, map_apply _ h.compl, preimage_compl] using c _ (k h)

theorem in_inv (u : Label L T) : u.In u.Inv := u.in_of_measurable fun V h => inv_iff.2 fun V' h' => by
  rw [pow_unit, pow_unit, ← u.inter h h', ← u.inter h h'.compl, ← u.union (h.inter h') (h.inter h'.compl), inter_union_compl]

theorem exists_of_finite [Fintype T] [DiscreteMeasurableSpace T] (Q : T → L.Sub Unit) (top : Finset.univ.sup Q = ⊤) (sum : ∑ t, rk (Q t) = 1) :
    ∃ u : Label L T, ∀ t, u {t} = Q t := by
  classical
  have le (s : Finset T) : rk (s.sup Q) ≤ ∑ t ∈ s, rk (Q t) := by simpa using exc_finsetSup_le_sum s Q fun _ => ⊥
  have e (s : Finset T) : rk (s.sup Q) = ∑ t ∈ s, rk (Q t) := by
    have := rk_sup_le (s.sup Q) (sᶜ.sup Q)
    rw [← Finset.sup_union, Finset.union_compl, top, rk_top, Nat.card_unique, Nat.cast_one] at this
    linarith [le s, le sᶜ, s.sum_add_sum_compl fun t => rk (Q t)]
  let μ : Measure T := ∑ t, ENNReal.ofReal (rk (Q t)) • .dirac t
  have f V : μ V = .ofReal (∑ t with t ∈ V, rk (Q t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (by simp)]; simp [μ, indicator_apply, Finset.sum_filter]
  refine ⟨⟨fun V => ({t | t ∈ V} : Finset T).sup Q, μ, ⟨by simp [f, sum]⟩, fun _ _ => ?_, fun _ => ?_, fun h => (h .of_discrete).elim⟩, fun t => ?_⟩
  · rw [← Finset.sup_union]; congr 1; ext; simp
  · simp [Measure.real, f, ← e]
  · exact (congrArg (Finset.sup · Q) (by ext; simp)).trans (Finset.sup_singleton (b := t))

end

section
variable [Sited L] [Sited L'] {u : Label L T} {S S' : Set Site} {g h : Equiv.Perm Site}

theorem In.subset (o : u.In (On S)) (l : S ⊆ S') : u.In (On S') := fun V => On.mono (o V) l
theorem In.copy (o : u.In (On S)) (g : Equiv.Perm Site) : (u.image (perm g)).In (On (g '' S)) := fun V => On.image (o V) g
theorem In.emb (o : u.In (On S)) (σ : SitedFieldEmbedding L L') : (u.image σ.toEmb).In (On S) := fun V => σ.on (o V)
theorem In.perm_mem {F : SubField L} (o : u.In F.toClass) (g) : (u.image (perm g)).In F.toClass := fun V => F.perm_mem g (o V)
theorem In.congr (o : u.In (On S)) (e : ∀ s ∈ S, g s = h s) : u.image (perm g) = u.image (perm h) := ext fun V _ => On.congr (o V) e
theorem In.fixed (o : u.In (On S)) (e : ∀ s ∈ S, g s = s) : u.image (perm g) = u := ext fun V _ => On.fixed (o V) e
@[simp] theorem image_one : u.image (perm 1) = u := ext (by simp)
@[simp] theorem perm_perm : (u.image (perm h)).image (perm g) = u.image (perm (g * h)) := ext (by simp [perm_mul])
theorem image_perm (σ : SitedFieldEmbedding L L') : (u.image (perm g)).image σ.toEmb = (u.image σ.toEmb).image (perm g) := ext (by simp)

theorem In.exists_countable [MeasurableSpace.CountablyGenerated T] (o : u.In (On S)) : ∃ S' ⊆ S, S'.Countable ∧ u.In (On S') := by
  obtain ⟨C, c, gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := T)
  obtain ⟨R, r, h⟩ := Site.exists_large ((eventually_countable_ball c).2 fun V _ => (eventually_on (u V)).and (eventually_on (u Vᶜ)))
  exact ⟨S ∩ R, inter_subset_left, r.mono inter_subset_right, fun V => On.inter (o V) (u.in_of_generators gen (On.closed R) h V)⟩

theorem exists_on [MeasurableSpace.CountablyGenerated T] (u : Label L T) : ∃ S : Set Site, S.Countable ∧ u.In (On S) :=
  (In.exists_countable fun V => on_univ (u V)).imp fun _ h => h.2

end

theorem inv_of_indep [Tensor L] {u : Label L T} {X : L.Sub ι} (i : ∀ V, Indep X (u V)) : u.Inv X :=
  inv_iff.2 fun V h => by simp [← inf_pow_sup (i _) (i _), (u.isCompl h).sup_eq_top]

end Label
end GaussianFoundations.Galois
end
end

-- Galois/Label/FiniteIntegral.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {T β : Type*} [MeasurableSpace T]

theorem integral_comp_simple (μ : Measure T) [IsFiniteMeasure μ] (f : SimpleFunc T β) (r : β → ℝ) :
    ∫ t, r (f t) ∂μ = ∑ b ∈ f.range, r b * μ.real (f ⁻¹' {b}) := by
  classical
  have e t : r (f t) = ∑ b ∈ f.range, (f ⁻¹' {b}).indicator (fun _ => r b) t := by simp [indicator_apply]
  simp_rw [e]
  rw [integral_finsetSum _ fun b _ => (integrable_const _).indicator (f.measurableSet_fiber b)]
  simp [integral_indicator_const _ (f.measurableSet_fiber _), mul_comm]

section
variable [Ranked L] [Ranked L'] (u : Label L T) (f : SimpleFunc T β) {A B : SimpleFunc T (L.Sub ι)} {X : L.Sub ι}

theorem sum_le_iff : u.sum A ≤ X ↔ ∀ t, A t ⊓ (u (A ⁻¹' {A t})).pow ι ≤ X := by simp [sum]

theorem le_sum (t : T) {V : Set T} (h : ∀ s ∈ V, A s = A t) : A t ⊓ (u V).pow ι ≤ u.sum A :=
  (inf_le_inf_left _ (pow_mono (u.mono (A.measurableSet_fiber _) h))).trans (u.sum_le_iff.1 le_rfl t)

theorem inf_preimage (c : u.Inv X) (s : Finset β) : X ⊓ (u (f ⁻¹' s)).pow ι = s.sup fun b => X ⊓ (u (f ⁻¹' {b})).pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s n e =>
    rw [Finset.sup_cons, ← e, Finset.coe_cons, insert_eq, preimage_union]
    exact (c _ (f.measurableSet_fiber b)).inf_union (f.measurableSet_fiber b) (f.measurableSet_preimage _) (.preimage _ (by simpa))

theorem sum_map (B : β → L.Sub ι) (c : ∀ t, u.Inv (B (f t))) : u.sum (f.map B) = f.range.sup fun b => B b ⊓ (u (f ⁻¹' {b})).pow ι := by
  refine le_antisymm (u.sum_le_iff.2 fun t => ?_) (Finset.sup_le (SimpleFunc.forall_mem_range.2 fun t => ?_))
  · rw [SimpleFunc.map_preimage_singleton, SimpleFunc.map_apply, u.inf_preimage f (c t), Finset.sup_le_iff]
    intro b h; simp only [Finset.mem_filter] at h
    exact Finset.le_sup_of_le h.1 (by rw [h.2])
  · exact u.le_sum (A := f.map B) t fun s h => congrArg B h

theorem rk_sup_parts (B : β → L.Sub ι) (s : Finset β) :
    rk (s.sup fun b => B b ⊓ (u (f ⁻¹' {b})).pow ι) = ∑ b ∈ s, rk (B b ⊓ (u (f ⁻¹' {b})).pow ι) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s n e =>
    rw [Finset.sup_cons, Finset.sum_cons, ← e, ← rk_sup_add_inf, left_eq_add, rk_eq_zero, ← disjoint_iff]
    exact (u.isCompl_pow (f.measurableSet_fiber b)).disjoint.mono inf_le_right
      (Finset.sup_le fun a h => inf_le_right.trans (pow_mono (u.mono (f.measurableSet_fiber b).compl (by grind))))

theorem sum_sup (a : ∀ t, u.Inv (A t)) (b : ∀ t, u.Inv (B t)) : u.sum (A ⊔ B) = u.sum A ⊔ u.sum B := by
  rw [show u.sum A = _ from u.sum_map (A.pair B) Prod.fst a, show u.sum B = _ from u.sum_map (A.pair B) Prod.snd b,
    show u.sum (A ⊔ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊔ p.2) fun t => u.Inv.sup (a t) (b t), ← Finset.sup_sup]
  have h := (A.pair B).measurableSet_fiber
  exact Finset.sup_congr rfl (SimpleFunc.forall_mem_range.2 fun t => (a t _ (h _)).sup_inf (h _) (b t _ (h _)))

theorem sum_inf (a : ∀ t, u.Inv (A t)) (b : ∀ t, u.Inv (B t)) : u.sum (A ⊓ B) = u.sum A ⊓ u.sum B := by
  have c t : u.Inv ((A ⊓ B) t) := u.Inv.inf (a t) (b t)
  refine eq_of_le_of_rk_le (le_inf ?_ ?_) (Eq.le ?_)
  · rw [← sup_eq_right, ← u.sum_sup c a, sup_eq_right.2 inf_le_left]
  · rw [← sup_eq_right, ← u.sum_sup c b, sup_eq_right.2 inf_le_right]
  rw [← add_right_inj (rk (u.sum A ⊔ u.sum B)), rk_sup_add_inf, ← u.sum_sup a b,
    show u.sum A = _ from u.sum_map (A.pair B) Prod.fst a, show u.sum B = _ from u.sum_map (A.pair B) Prod.snd b,
    show u.sum (A ⊔ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊔ p.2) fun t => u.Inv.sup (a t) (b t),
    show u.sum (A ⊓ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊓ p.2) c]
  simp only [rk_sup_parts, ← Finset.sum_add_distrib]
  have h := (A.pair B).measurableSet_fiber
  refine Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => ?_)
  rw [SimpleFunc.pair_apply, (a t _ (h _)).sup_inf (h _) (b t _ (h _)), inf_inf_distrib_right, rk_sup_add_inf]

@[simp] theorem sum_const (X : L.Sub ι) : u.sum (.const T X) = X := by
  have := u.nonempty
  simp [sum, preimage]

theorem sum_piecewise {V : Set T} (h : MeasurableSet V) (X : L.Sub ι) :
    u.sum (.piecewise V h (.const T X) (.const T ⊥)) = X ⊓ (u V).pow ι := by
  refine le_antisymm (u.sum_le_iff.2 fun t => ?_) ?_
  · by_cases e : X = ⊥; · simp [e]
    by_cases k : t ∈ V; swap; · simp [k]
    exact inf_le_inf (by simp [k]) (pow_mono (u.mono h fun s => by by_cases k' : s ∈ V <;> simp [k, k', Ne.symm e]))
  · obtain rfl | ⟨t, k⟩ := V.eq_empty_or_nonempty; · simp
    exact le_trans (by simp [k]) (u.le_sum t (V := V) fun s k' => by simp [k, k'])

theorem In.sum {P : Class L} {u : Label L T} (h : u.In P) (a : ∀ t, P (A t)) : P (u.sum A) :=
  P.finsetSup (SimpleFunc.forall_mem_range.2 fun t => P.inf (a t) (P.pow (h _)))

theorem map_sum (φ : Emb L L') (a : ∀ t, u.Inv (A t)) : φ (u.sum A) = (u.image φ).sum (A.map (φ ·)) := by
  rw [sum_map _ _ _ (by simpa)]; simp [sum]

end

variable [Tensor L] (u : Label L T) {A B : SimpleFunc T (L.Sub ι)}

theorem rk_sum (a : ∀ t V, Indep (A t) (u V)) : rk (u.sum A) = ∫ t, rk (A t) ∂u.law := by
  rw [integral_comp_simple, sum, rk_sup_parts]
  exact Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => by rw [rk_inf_pow (a ..), u.rk_eq (A.measurableSet_fiber _)])

theorem dist_sum (a : ∀ t V, Indep (A t) (u V)) (b : ∀ t V, Indep (B t) (u V)) : dist (u.sum A) (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law := by
  have a' t := inv_of_indep (a t); have b' t := inv_of_indep (b t)
  simp_rw [dist_eq_rk]
  rw [← u.sum_sup a' b', ← u.sum_inf a' b', u.rk_sum (A := A ⊔ B) fun t V => (a t V).sup_left (b t V),
    u.rk_sum (A := A ⊓ B) fun t V => (a t V).inf_left (b t V)]
  exact (integral_sub ((A ⊔ B).map rk).integrable_of_isFiniteMeasure ((A ⊓ B).map rk).integrable_of_isFiniteMeasure).symm

theorem sum_mat (a : ∀ t V, Indep (A t) (u V)) (f : Mat ι κ) : u.sum (A.map (Lin.Sub.map f)) = (u.sum A).map f := by
  rw [u.sum_map _ _ fun t => u.Inv.map (inv_of_indep (a t)), sum, Lin.Sub.map_finsetSup]
  exact Finset.sup_congr rfl (SimpleFunc.forall_mem_range.2 fun t => (map_inf_pow (a ..) f).symm)

end GaussianFoundations.Galois.Label
end
end

-- Galois/Label/Extension.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
open scoped symmDiff
variable {L : Lin} [Ranked L] [Complete L] {T : Type*} [m : MeasurableSpace T] {𝒜 : Set (Set T)}

theorem Label.exists_of_algebra (μ : Measure T) [IsProbabilityMeasure μ] (a : IsSetAlgebra 𝒜) (gen : m = .generateFrom 𝒜) (e : Set T → L.Sub Unit)
    (union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W) (r : ∀ V ∈ 𝒜, rk (e V) = μ.real V) : ∃ u : Label L T, u.law = μ ∧ ∀ V ∈ 𝒜, u V = e V := by
  have D := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ a gen
  have d {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : dist (e V) (e W) = μ.real (V ∆ W) := by
    have x {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : exc (e V) (e W) = μ.real (V \ W) := by
      rw [exc, ← union V v W w, r _ (a.union_mem v w), r W w, ← measureReal_sdiff subset_union_right (D.measurable W w), union_sdiff_right]
    rw [dist_eq_excess_add_excess, x v w, x w v, measureReal_symmDiff_eq (D.measurable V v) (D.measurable W w)]
  have tri (A B C : Set T) : μ.real (A ∆ C) ≤ μ.real (A ∆ B) + μ.real (B ∆ C) := measureReal_symmDiff_le C
  have seq {V} (h : MeasurableSet V) : ∃ W : ℕ → 𝒜, Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0) := by
    choose W w l using fun n : ℕ => D.approx V h (by simp) (1 / (n + 1)) (by positivity)
    exact ⟨fun n => ⟨W n, w n⟩, squeeze_zero (by simp) (fun n => (ENNReal.toReal_lt_of_lt_ofReal (l n)).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have ex V : ∃ X : L.Sub Unit, (¬MeasurableSet V → X = ⊥) ∧ (MeasurableSet V → ∀ W : 𝒜, dist X (e W) = μ.real (V ∆ W)) := by
    by_cases h : MeasurableSet V; swap; · simp [h]
    obtain ⟨W, l⟩ := seq h
    refine (exists_dist_eq (fun W : 𝒜 => e W) (fun W => μ.real (V ∆ W)) W l fun C => ?_).imp fun _ k => ⟨(absurd h ·), fun _ => k⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) l)
    rw [d (W n).2 C.2, Real.dist_eq, abs_le]
    have := tri (W n) V C; rw [symmDiff_comm _ V] at this
    constructor <;> linarith [tri V (W n) C]
  choose f junk k using ex
  have lim {V} (h : MeasurableSet V) {W : ℕ → 𝒜} (l : Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0)) : Tendsto (fun n => e (W n)) atTop (𝓝 (f V)) :=
    tendsto_iff_dist_tendsto_zero.2 (l.congr fun n => by rw [dist_comm, k V h])
  refine ⟨⟨f, μ, ‹_›, fun h h' => ?_, fun h => ?_, junk _⟩, rfl, fun V v => by simpa using k V (D.measurable V v) ⟨V, v⟩⟩
  · obtain ⟨W, l⟩ := seq h; obtain ⟨W', l'⟩ := seq h'
    refine tendsto_nhds_unique (lim (h.union h') (W := fun n => ⟨_, a.union_mem (W n).2 (W' n).2⟩) ?_)
      (((lim h l).sup_nhds (lim h' l')).congr fun n => (union _ (W n).2 _ (W' n).2).symm)
    exact squeeze_zero (by simp) (fun n => (measureReal_mono union_symmDiff_union_subset).trans (measureReal_union_le ..)) (by simpa using l.add l')
  · simpa [show e ∅ = ⊥ by simpa using r ∅ a.empty_mem, Set.symmDiff_def] using k _ h ⟨∅, a.empty_mem⟩

variable [TopologicalSpace T]

theorem Label.exists_of_compact [CompactSpace T] (a : IsSetAlgebra 𝒜) (gen : m = .generateFrom 𝒜) (e : Set T → L.Sub Unit)
    (union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W) (inter : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∩ W) = e V ⊓ e W) (bot : e ∅ = ⊥) (top : e univ = ⊤)
    (reg : ∀ V ∈ 𝒜, ∀ ε > 0, ∃ C ∈ 𝒜, IsClosed C ∧ C ⊆ V ∧ exc (e V) (e C) ≤ ε) : ∃ u : Label L T, ∀ V ∈ 𝒜, u V = e V := by
  let c : AddContent ENNReal 𝒜 := a.isSetRing.addContent_of_union (fun V => .ofReal (rk (e V))) (by simp [bot]) fun v w d => by
    rw [← ENNReal.ofReal_add (by simp) (by simp), ← rk_sup_add_inf, ← inter _ v _ w]; simp [d.inter_eq, bot, union _ v _ w]
  have z ⦃V : ℕ → Set T⦄ (v : ∀ n, V n ∈ 𝒜) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    suffices Tendsto (fun n => rk (e (V n))) atTop (𝓝 0) by simpa using! ENNReal.tendsto_ofReal this
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (by simp), fun ε p => ?_⟩
    choose C mem cl sub le using fun n => reg _ (v n) (ε / 2 / 2 ^ n) (by positivity)
    obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subfamily_closed C cl (by simpa using subset_eq_empty (iInter_mono sub) em)
    filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop i] with n l
    have (t : Finset ℕ) : e (⋂ i ∈ t, C i) = t.inf fun i => e (C i) := by
      induction t using Finset.induction with
      | empty => simpa
      | insert i t _ q => rw [Finset.set_biInter_insert, inter _ (mem i) _ (a.biInter_mem t fun i _ => mem i), q, Finset.inf_insert]
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc _ ≤ exc (s.inf fun i => e (V i)) (s.inf fun i => e (C i)) := by
          rw [← this, show ⋂ i ∈ s, C i = ∅ by simpa using h, bot, excess_bot₂]
          exact rk_mono (Finset.le_inf fun i h => by rw [← inf_eq_left, ← inter _ (v n) _ (v i), inter_eq_left.2 (anti (l i h))])
      _ ≤ ∑ i ∈ s, ε / 2 / 2 ^ i := (exc_finsetInf_le_sum₂ ..).trans (Finset.sum_le_sum fun i _ => le i)
      _ < ∑ i ∈ insert N s, ε / 2 / 2 ^ i := by rw [Finset.sum_insert fun h => by simpa using hN h]; exact lt_add_of_pos_left _ (by positivity)
      _ ≤ ε := sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' ε)
  have σ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum a.isSetRing
    (addContent_iUnion_eq_sum_of_tendsto_zero a.isSetRing c (fun _ _ => ENNReal.ofReal_ne_top) z)
  let μ := c.measure a.isSetRing.isSetSemiring gen.le σ
  have q {V} (v : V ∈ 𝒜) : μ V = .ofReal (rk (e V)) := c.measure_eq _ gen σ v
  have : IsProbabilityMeasure μ := ⟨by simp [q a.univ_mem, top]⟩
  exact (exists_of_algebra μ a gen e union fun V v => by simp [Measure.real, q v]).imp fun _ h => h.2

def Label.cells (μ : Measure T) : Set (Set T) := {V | MeasurableSet V ∧ μ (frontier V) = 0}

theorem Label.isSetAlgebra_cells (μ : Measure T) : IsSetAlgebra (cells μ) where
  empty_mem := by simp [cells]
  compl_mem := by simp [cells]
  union_mem V W v w := ⟨v.1.union w.1, measure_mono_null ((frontier_union_subset V W).trans (by grind)) (measure_union_null v.2 w.2)⟩

theorem Label.generate_cells [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T] (μ : Measure T) [SFinite μ] : m = .generateFrom (cells μ) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric T
  refine le_antisymm ((BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed).trans_le (MeasurableSpace.generateFrom_le fun F c => ?_))
    (MeasurableSpace.generateFrom_le fun _ h => h.1)
  choose r p z using fun n : ℕ => exists_null_frontier_thickening μ F (Nat.one_div_pos_of_nat (n := n))
  rw [← IsClosed.closure_eq c, Metric.closure_eq_iInter_thickening' F (range r) (range_subset_iff.2 fun n => (p n).1)
    fun ε h => let ⟨n, l⟩ := exists_nat_one_div_lt h; ⟨r n, ⟨n, rfl⟩, (p n).1, ((p n).2.trans l).le⟩, biInter_range]
  exact .iInter fun n => .basic _ ⟨Metric.isOpen_thickening.measurableSet, z n⟩

end GaussianFoundations.Galois
end
end

-- Galois/Label/DirectIntegral.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {T U β : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {S : Set Site} {V : Set T} {A B : T → L.Sub ι} {X Y : L.Sub ι}

theorem dist_le_card (X Y : L.Sub ι) : dist X Y ≤ Nat.card ι := by linarith [dist_eq_rk X Y, rk_le_card (X ⊔ Y), rk_nonneg (X ⊓ Y)]

theorem integrable_dist {μ : Measure T} [IsFiniteMeasure μ] (a : StronglyMeasurable A) (b : StronglyMeasurable B) :
    Integrable (fun t => dist (A t) (B t)) μ := .of_bound (a.dist b).aestronglyMeasurable (Nat.card ι) (by simp [dist_le_card])

theorem integrable_rk {μ : Measure T} [IsFiniteMeasure μ] (a : StronglyMeasurable A) : Integrable (fun t => rk (A t)) μ := by
  simpa using integrable_dist (μ := μ) a (stronglyMeasurable_const (b := ⊥))

theorem tendsto_integral_dist (μ : Measure T) [IsFiniteMeasure μ] {C D : ℕ → T → L.Sub ι} (c : ∀ n, StronglyMeasurable (C n))
    (d : ∀ n, StronglyMeasurable (D n)) (a : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) (b : ∀ t, Tendsto (D · t) atTop (𝓝 (B t))) :
    Tendsto (fun n => ∫ t, dist (C n t) (D n t) ∂μ) atTop (𝓝 (∫ t, dist (A t) (B t) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => Nat.card ι) (fun n => ((c n).dist (d n)).aestronglyMeasurable) (integrable_const _)
    (by simp [dist_le_card]) (.of_forall fun t => (a t).dist (b t))

namespace Label
variable {u : Label L T}

structure Integrand (u : Label L T) (A : T → L.Sub ι) : Prop where
  measurable : StronglyMeasurable A
  apart (t V) : Indep (A t) (u V)

structure HasIntegral (u : Label L T) (A : T → L.Sub ι) (X : L.Sub ι) : Prop extends u.Integrand A where
  eq : u.integral A = X

theorem hasIntegral (m : StronglyMeasurable A) (o : u.In (On S)) (a : ∀ t, On Sᶜ (A t)) : u.HasIntegral A (u.integral A) :=
  ⟨⟨m, fun t V => (On.indep_compl (o V) (a t)).symm⟩, rfl⟩

theorem hasIntegral_of_continuous [TopologicalSpace T] [OpensMeasurableSpace T] [CompactSpace T] (c : Continuous A) (o : u.In (On S))
    (a : ∀ t, On Sᶜ (A t)) : u.HasIntegral A (u.integral A) := by
  borelize (L.Sub ι)
  exact hasIntegral (stronglyMeasurable_iff_measurable_separable.2 ⟨c.measurable, (isCompact_range c).isSeparable⟩) o a

theorem Integrand.of_range (h : u.Integrand A) (l : range B ⊆ range A) (t V) : Indep (B t) (u V) :=
  let ⟨s, e⟩ := l ⟨t, rfl⟩; e ▸ h.apart s V

theorem Integrand.exists_approx (h : u.Integrand A) :
    ∃ B : ℕ → SimpleFunc T (L.Sub ι), (∀ n, range (B n) ⊆ range A) ∧ ∀ t, Tendsto (B · t) atTop (𝓝 (A t)) := by
  borelize (L.Sub ι)
  obtain ⟨t⟩ := u.nonempty
  have := h.measurable.isSeparable_range.separableSpace
  exact ⟨SimpleFunc.approxOn A h.measurable.measurable (range A) _ ⟨t, rfl⟩, fun n => range_subset_iff.2 (SimpleFunc.approxOn_mem _ _ n),
    fun t => SimpleFunc.tendsto_approxOn _ _ (subset_closure ⟨t, rfl⟩)⟩

theorem HasIntegral.congr (h : u.HasIntegral A X) (e : ∀ t, A t = B t) : u.HasIntegral B X := funext e ▸ h
theorem HasIntegral.unique (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (e : ∀ t, A t = B t) : X = Y := (h.congr e).eq.symm.trans k.eq

variable [Complete L]

theorem Integrand.dist_sum (h : u.Integrand A) {C : SimpleFunc T (L.Sub ι)} (c : ∀ t V, Indep (C t) (u V)) :
    dist (u.integral A) (u.sum C) = ∫ t, dist (A t) (C t) ∂u.law := by
  obtain ⟨B, r, l⟩ := h.exists_approx
  have z : Tendsto (fun n => ∫ t, dist (A t) (B n t) ∂u.law) atTop (𝓝 0) := by
    simpa using tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (B n).stronglyMeasurable) (fun _ => tendsto_const_nhds) l
  have k (C : SimpleFunc T (L.Sub ι)) (c : ∀ t V, Indep (C t) (u V)) :=
    (tendsto_integral_dist u.law (fun n => (B n).stronglyMeasurable) (fun _ => C.stronglyMeasurable) l fun _ => tendsto_const_nhds).congr
      fun n => (u.dist_sum (h.of_range (r n)) c).symm
  obtain ⟨X, e⟩ := exists_dist_eq (fun C : {C : SimpleFunc T (L.Sub ι) // range C ⊆ range A} => u.sum C.1)
    (fun C => ∫ t, dist (A t) (C.1 t) ∂u.law) (fun n => ⟨B n, r n⟩) z fun C => k _ (h.of_range C.2)
  have e n : dist (u.integral A) (u.sum (B n)) = _ := Classical.epsilon_spec (p := fun X => ∀ B : SimpleFunc T (L.Sub ι),
    range B ⊆ range A → dist X (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law) ⟨X, Subtype.forall.1 e⟩ (B n) (r n)
  exact tendsto_nhds_unique ((tendsto_iff_dist_tendsto_zero.2 (z.congr fun n => by rw [dist_comm, e])).dist tendsto_const_nhds) (k C c)

theorem hasIntegral_sum {C : SimpleFunc T (L.Sub ι)} (c : ∀ t V, Indep (C t) (u V)) : u.HasIntegral C (u.sum C) :=
  have h : u.Integrand C := ⟨C.stronglyMeasurable, c⟩
  ⟨h, by simpa using h.dist_sum c⟩

theorem hasIntegral_const (i : ∀ V, Indep X (u V)) : u.HasIntegral (fun _ => X) X := by
  simpa using! hasIntegral_sum (C := .const T X) fun _ => i

theorem hasIntegral_on (o : u.In (On S)) (x : On Sᶜ X) : u.HasIntegral (fun _ => X) X := hasIntegral_const fun V => (On.indep_compl (o V) x).symm

theorem hasIntegral_event (u : Label L T) [DecidablePred (· ∈ V)] (h : MeasurableSet V) :
    u.HasIntegral (fun t => if t ∈ V then ⊤ else ⊥) ((u V).pow ι) := by
  have := hasIntegral_sum (u := u) (ι := ι) (C := .piecewise V h (.const T ⊤) (.const T ⊥)) fun t _ => by by_cases k : t ∈ V <;> simp [k]
  rw [sum_piecewise, top_inf_eq] at this
  exact this.congr fun t => by split_ifs with k <;> simp [k]

theorem hasIntegral_finite [Fintype T] [MeasurableSingletonClass T] (i : ∀ t V, Indep (A t) (u V)) :
    u.HasIntegral A (Finset.univ.sup fun t => A t ⊓ (u {t}).pow ι) := by
  have := hasIntegral_sum (C := (SimpleFunc.ofFinite id).map A) i
  rwa [sum_map _ _ _ fun t => inv_of_indep (i _), show (SimpleFunc.ofFinite (id : T → T)).range = .univ from
    Finset.eq_univ_of_forall fun t => SimpleFunc.mem_range.2 ⟨t, rfl⟩] at this

omit [Complete L] in
theorem in_of_finite [Finite T] [MeasurableSingletonClass T] {P : Class L} (h : ∀ t, P (u {t})) : u.In P := fun V => by
  induction V, V.toFinite using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ p => rw [insert_eq, u.union .of_discrete .of_discrete]; exact P.sup (h _) p

namespace HasIntegral

theorem tendsto_sum (h : u.HasIntegral A X) {C : ℕ → SimpleFunc T (L.Sub ι)} (c : ∀ n t V, Indep (C n t) (u V))
    (l : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) : Tendsto (fun n => u.sum (C n)) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm _ X, ← h.dist_sum (c _), h.eq] using
    tendsto_integral_dist u.law (fun _ => h.measurable) (fun n => (C n).stronglyMeasurable) (fun _ => tendsto_const_nhds) l

theorem exists_seq (h : u.HasIntegral A X) : ∃ C : ℕ → SimpleFunc T (L.Sub ι), (∀ n t V, Indep (C n t) (u V)) ∧
    (∀ t, Tendsto (C · t) atTop (𝓝 (A t))) ∧ Tendsto (fun n => u.sum (C n)) atTop (𝓝 X) ∧ ∀ n t, ∃ s, A s = C n t :=
  let ⟨C, r, l⟩ := h.exists_approx
  ⟨C, fun n => h.of_range (r n), l, h.tendsto_sum (fun n => h.of_range (r n)) l, fun n t => r n ⟨t, rfl⟩⟩

theorem dist_eq (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : dist X Y = ∫ t, dist (A t) (B t) ∂u.law := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  exact tendsto_nhds_unique ((x.dist y).congr fun n => u.dist_sum (c n) (d n))
    (tendsto_integral_dist _ (fun n => (C n).stronglyMeasurable) (fun n => (D n).stronglyMeasurable) a b)

protected theorem bot : u.HasIntegral (fun _ => ⊥) (⊥ : L.Sub ι) := hasIntegral_const (by simp)
protected theorem top : u.HasIntegral (fun _ => ⊤) (⊤ : L.Sub ι) := hasIntegral_const (by simp)

theorem rk_eq (h : u.HasIntegral A X) : rk X = ∫ t, rk (A t) ∂u.law := by simpa using h.dist_eq .bot

theorem mem {P : Class L} (h : u.HasIntegral A X) (c : P.Closed) (p : u.In P) (a : ∀ t, P (A t)) : P X :=
  let ⟨_, _, _, x, r⟩ := h.exists_seq
  c.of_tendsto x (.of_forall fun n => p.sum fun t => let ⟨s, e⟩ := r n t; e ▸ a s)

protected theorem tendsto {C : ℕ → T → L.Sub ι} {Y : ℕ → L.Sub ι} (h : u.HasIntegral A X) (k : ∀ n, u.HasIntegral (C n) (Y n))
    (l : ∀ t, Tendsto (C · t) atTop (𝓝 (A t))) : Tendsto Y atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [(k _).dist_eq h] using tendsto_integral_dist u.law (fun n => (k n).measurable) (fun _ => h.measurable) l fun _ => tendsto_const_nhds

protected theorem sup (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : u.HasIntegral (fun t => A t ⊔ B t) (X ⊔ Y) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  have i : u.Integrand fun t => A t ⊔ B t := ⟨h.measurable.sup k.measurable, fun t V => (h.apart t V).sup_left (k.apart t V)⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => C n ⊔ D n) (fun n t V => (c n t V).sup_left (d n t V))
    fun t => (a t).sup_nhds (b t)) ((x.sup_nhds y).congr fun n => ?_)⟩
  exact (u.sum_sup (fun t => inv_of_indep (c n t)) fun t => inv_of_indep (d n t)).symm

protected theorem inf (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : u.HasIntegral (fun t => A t ⊓ B t) (X ⊓ Y) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq; obtain ⟨D, d, b, y, -⟩ := k.exists_seq
  have i : u.Integrand fun t => A t ⊓ B t := ⟨h.measurable.inf k.measurable, fun t V => (h.apart t V).inf_left (k.apart t V)⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => C n ⊓ D n) (fun n t V => (c n t V).inf_left (d n t V))
    fun t => (a t).inf_nhds (b t)) ((x.inf_nhds y).congr fun n => ?_)⟩
  exact (u.sum_inf (fun t => inv_of_indep (c n t)) fun t => inv_of_indep (d n t)).symm

protected theorem map (h : u.HasIntegral A X) (f : Mat ι κ) : u.HasIntegral (fun t => (A t).map f) (X.map f) := by
  obtain ⟨C, c, a, x, -⟩ := h.exists_seq
  have i : u.Integrand fun t => (A t).map f := ⟨(continuous_map f).comp_stronglyMeasurable h.measurable, fun t V => (Apart _).map (h.apart t V)⟩
  exact ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).map (Lin.Sub.map f)) (fun n t V => (Apart _).map (c n t V))
    fun t => tendsto_mapSub f (a t)) ((tendsto_mapSub f x).congr fun n => (u.sum_mat (c n) f).symm)⟩

theorem le (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ t, A t ≤ B t) : X ≤ Y := sup_eq_right.1 ((h.sup k).unique k (by simpa))

theorem exc_eq_integral (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : exc X Y = ∫ t, exc (A t) (B t) ∂u.law := by
  rw [exc, (h.sup k).rk_eq, k.rk_eq]; exact (integral_sub (integrable_rk (h.sup k).measurable) (integrable_rk k.measurable)).symm

protected theorem comap (h : u.HasIntegral A X) (f : Mat κ ι) : u.HasIntegral (fun t => (A t).comap f) (X.comap f) := by
  have i : u.HasIntegral (fun t => (A t).comap f) _ :=
    ⟨⟨(continuous_comap f).comp_stronglyMeasurable h.measurable, fun t V => (Apart _).comap (h.apart t V)⟩, rfl⟩
  refine ⟨i.1, eq_of_le_of_rk_le (Lin.Sub.map_le_iff.1 ((i.map f).le h fun _ => Lin.Sub.map_le_iff.2 le_rfl)) ?_⟩
  have k := HasIntegral.top (u := u) |>.map f
  simp_rw [i.rk_eq, rk_comap, k.exc_eq_integral h]
  rw [integral_sub (integrable_const _) (by exact (integrable_rk (k.sup h).measurable).sub (integrable_rk h.measurable))]; simp

variable {C : T → L.Sub κ} {Z : L.Sub κ}

protected theorem prod (h : u.HasIntegral A X) (k : u.HasIntegral C Z) : u.HasIntegral (fun t => (A t).prod (C t)) (X.prod Z) :=
  (h.comap _).inf (k.comap _)

protected theorem finsetInf {s : Finset β} {A : T → β → L.Sub ι} {X : β → L.Sub ι} (h : ∀ a ∈ s, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => s.inf (A t)) (s.inf X) := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a (by simp)).inf (k fun a m => h a (by simp [m]))

protected theorem inter {A : T → α → L.Sub ι} {X : α → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => inter (A t)) (inter X) := .finsetInf fun a _ => h a
protected theorem pi {A : T → α → L.Sub ι} {X : α → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => .pi (A t)) (.pi X) := .inter fun a => (h a).comap _
protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {A : T → ∀ a, L.Sub (ι a)} {X : ∀ a, L.Sub (ι a)}
    (h : ∀ a, u.HasIntegral (A · a) (X a)) : u.HasIntegral (fun t => .sigma (A t)) (.sigma X) := .inter fun a => (h a).comap _
protected theorem left (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).left κ) (X.left κ) := .inter fun _ => h.comap _
protected theorem right (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).right κ) (X.right κ) := .inter fun _ => h.comap _
protected theorem pow {A : T → L.Sub Unit} {X} (h : u.HasIntegral A X) : u.HasIntegral (fun t => (A t).pow κ) (X.pow κ) := .inter fun _ => h.comap _
protected theorem tens (h : u.HasIntegral A X) (k : u.HasIntegral C Z) : u.HasIntegral (fun t => (A t).tens (C t)) (X.tens Z) := h.left.inf k.right
protected theorem relImage {R : T → L.Sub (ι ⊕ κ)} {Z} (k : u.HasIntegral R Z) (h : u.HasIntegral A X) :
    u.HasIntegral (fun t => (R t).relImage (A t)) (Z.relImage X) := ((h.comap _).inf k).map _

protected theorem sorted {A : T → ℕ → L.Sub ι} {X : ℕ → L.Sub ι} (h : ∀ a, u.HasIntegral (A · a) (X a)) :
    ∀ j r, u.HasIntegral (fun t => sorted (A t) j r) (sorted X j r)
  | _, 0 => by simpa using .top
  | 0, _ + 1 => .bot
  | j + 1, r + 1 => (HasIntegral.sorted h j _).sup ((HasIntegral.sorted h j r).inf (h j))

theorem dist_inf_event (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (m : MeasurableSet V) :
    dist (X ⊓ (u V).pow ι) (Y ⊓ (u V).pow ι) = ∫ t in V, dist (A t) (B t) ∂u.law := by
  classical
  rw [(h.inf (u.hasIntegral_event m)).dist_eq (k.inf (u.hasIntegral_event m)), ← integral_indicator m]
  congr! with t; split_ifs with e <;> simp [e]

theorem inv (h : u.HasIntegral A X) : u.Inv X := h.mem u.closed_inv u.in_inv fun t => inv_of_indep (h.apart t)

theorem of_emb [Complete L'] (h : u.HasIntegral A X) (φ : Emb L L') (j : ∀ t V, Indep (φ (A t)) (φ (u V))) :
    (u.image φ).HasIntegral (fun t => φ (A t)) (φ X) := by
  obtain ⟨C, c, a, x, r⟩ := h.exists_seq
  have i : (u.image φ).Integrand fun t => φ (A t) := ⟨φ.continuous.comp_stronglyMeasurable h.measurable, j⟩
  exact ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).map (φ ·))
    (fun n t V => by obtain ⟨s, e⟩ := r n t; simpa [e] using j s V) fun t => (φ.continuous.tendsto _).comp (a t))
    (((φ.continuous.tendsto _).comp x).congr fun n => u.map_sum φ fun t => inv_of_indep (c n t))⟩

protected theorem image [Complete L'] (h : u.HasIntegral A X) (σ : SitedFieldEmbedding L L') : (u.image σ.toEmb).HasIntegral (fun t => σ (A t)) (σ X) :=
  h.of_emb _ fun t V => (h.apart t V).imp fun _ => .imp σ.on σ.on

theorem copy (h : u.HasIntegral A X) (g) : (u.image (perm g)).HasIntegral (fun t => perm g (A t)) (perm g X) :=
  h.of_emb _ fun t V => (h.apart t V).perm g

theorem of_map {f : T → U} {m} {A : U → L.Sub ι} (h : (u.map f m).HasIntegral A X) (j : ∀ t V, Indep (A t) (u V)) :
    u.HasIntegral (fun t => A (f t)) X := by
  obtain ⟨C, -, a, x, r⟩ := h.exists_seq
  have c n t V : Indep (C n t) (u V) := let ⟨s, e⟩ := r n t; e ▸ j s V
  have i : u.Integrand fun t => A (f t) := ⟨h.measurable.comp_measurable m, fun _ => j _⟩
  refine ⟨i, tendsto_nhds_unique (tendsto_sum ⟨i, rfl⟩ (C := fun n => (C n).comp f m) (fun n _ => c n _) fun _ => a _) (x.congr fun n => ?_)⟩
  refine le_antisymm ((sum_le_iff _).2 fun s => ?_) (u.sum_le_iff.2 fun t => ?_)
  · rw [map_apply _ ((C n).measurableSet_fiber _)]
    obtain e | ⟨t, e⟩ := (f ⁻¹' C n ⁻¹' {C n s}).eq_empty_or_nonempty; · simp [e]
    rw [← show C n (f t) = C n s from e]; exact u.le_sum (A := (C n).comp f m) t fun _ => id
  · simpa [(C n).measurableSet_fiber] using! (u.map f m).le_sum (A := C n) (f t) (V := C n ⁻¹' {C n (f t)}) fun _ => id

end HasIntegral

theorem hasIntegral_map {f : T → U} (m : Measurable f) {A : U → L.Sub ι} (a : StronglyMeasurable A) (j : ∀ t V, Indep (A t) (u V)) :
    (u.map f m).HasIntegral A X ↔ u.HasIntegral (fun t => A (f t)) X :=
  have i : (u.map f m).Integrand A := ⟨a, fun t V => .symm (In.map (P := Apart (A t)) (fun V => (j t V).symm) V)⟩
  ⟨(·.of_map j), fun h => ⟨i, (HasIntegral.of_map ⟨i, rfl⟩ j).unique h fun _ => rfl⟩⟩

end Label

namespace Action.Normal
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ρ : Action G L} {u : Label L G} (n : ρ.Normal u)
include n

theorem copy (g) : ρ.Normal (u.image (perm g)) := fun k V h => by simp [n k V h]

variable [IsTopologicalGroup G] [BorelSpace G]

theorem image_eq (g : G) : u.image (ρ g).toEmb = u.map (· * g⁻¹) := Label.ext fun V h => by simp [n g V h, h]

theorem fixed_integral [Complete L] [CompactSpace G] (o : u.In (On S)) (x : On Sᶜ X) : ρ.fixed (u.integral fun g => ρ g X) := by
  have h {X : L.Sub ι} (x : On Sᶜ X) := Label.hasIntegral_of_continuous (ρ.continuous X) o fun g => (ρ g).on x
  refine ρ.fixed_apply.2 fun g => ?_
  have := (h x).image (ρ g)
  rw [n.image_eq] at this
  exact (this.of_map fun _ V => (On.indep_compl (o V) (by simpa)).symm).unique (h x) (by simp [mul_apply])

end Action.Normal
end GaussianFoundations.Galois
end
end

-- Galois/Label/IndependentProducts.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set
variable {L Ω Ω' : Lin} {ι : Type} [Finite ι] {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {S : Set Site} {s : ℝ}

theorem prod_generate : (inferInstance : MeasurableSpace (T × U)) =
    .generateFrom (preimage Prod.fst '' {V | MeasurableSet V} ∪ preimage Prod.snd '' {V | MeasurableSet V}) := by
  rw [← MeasurableSpace.generateFrom_sup_generateFrom, ← MeasurableSpace.comap_generateFrom, ← MeasurableSpace.comap_generateFrom,
    MeasurableSpace.generateFrom_measurableSet, MeasurableSpace.generateFrom_measurableSet]; rfl

theorem exists_threshold (s : ℝ) :
    ∃ k : ℕ → ℕ, ∀ p, 0 ≤ p → p ≤ 1 → Tendsto (fun m => binTail p m (k m)) atTop (𝓝 (if s < p then 1 else 0)) := by
  obtain n | n := lt_or_ge s 0
  · exact ⟨0, fun p h _ => by simp [n.trans_le h]⟩
  have r : Tendsto (fun m : ℕ => √m) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun m => ⌈(s + (√√m)⁻¹) * m⌉₊, fun p h0 h1 => ?_⟩
  split_ifs with l
  · obtain ⟨t, l, l'⟩ := exists_between l
    refine tendsto_binTail_one h0 h1 l' ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp r).inv_tendsto_atTop.eventually_le_const (sub_pos.2 l)] with m h
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by gcongr; exact le_sub_iff_add_le'.1 h)
  · refine squeeze_zero (fun _ => binTail_nonneg h0 h1 ..) (fun m => ?_) (Real.tendsto_exp_neg_atTop_nhds_zero.comp r)
    refine (binTail_hoeffding h0 h1 (ε := (√√m)⁻¹) (by positivity) (le_trans (by gcongr; exact not_lt.1 l) (Nat.le_ceil _))).trans ?_
    rw [inv_pow, Real.sq_sqrt (by positivity), mul_assoc, inv_mul_eq_div, Real.div_sqrt]
    exact Real.exp_le_exp.2 (by linarith [Real.sqrt_nonneg m])

namespace Label

section
variable [Ranked L] {w w' : Label L (T × U)}

theorem in_of_coordinates {P : Class L} (c : P.Closed) (h : (w.map Prod.fst).In P) (k : (w.map Prod.snd).In P) : w.In P := by
  refine w.in_of_generators prod_generate c ?_
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [m] using And.intro (h V) (h Vᶜ), by simpa [m] using And.intro (k V) (k Vᶜ)]

theorem ext_prod (h : w.map Prod.fst = w'.map Prod.fst) (k : w.map Prod.snd = w'.map Prod.snd) : w = w' := by
  refine ext_of_generators prod_generate ?_
  rw [Label.ext_iff] at h k
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [m] using And.intro (h V) (h Vᶜ), by simpa [m] using And.intro (k V) (k Vᶜ)]

theorem stronglyMeasurable_section (v : Label L U) {W : Set (T × U)} (h : MeasurableSet W) : StronglyMeasurable fun t => v (Prod.mk t ⁻¹' W) := by
  classical
  let P (W : Set (T × U)) := StronglyMeasurable fun t => v (Prod.mk t ⁻¹' W)
  have m {W : Set (T × U)} (h : MeasurableSet W) t : MeasurableSet (Prod.mk t ⁻¹' W) := measurable_prodMk_left h
  have a {V} (h : MeasurableSet V) : P (Prod.fst ⁻¹' V) := by
    have : StronglyMeasurable fun t => if t ∈ V then v univ else v ∅ := .ite h stronglyMeasurable_const stronglyMeasurable_const
    unfold P; convert this using 2
    split_ifs with e <;> simp [preimage, e]
  have b V : P (Prod.snd ⁻¹' V) := stronglyMeasurable_const (b := v V)
  refine (measurable_induction (P := fun W => P W ∧ P Wᶜ) prod_generate ?_ ⟨b ∅, b ∅ᶜ⟩ (fun _ _ q => by simpa using q.symm)
    (fun W W' h h' q q' => ?_) (fun W V k h e q => ?_) h).1
  · rintro _ (⟨V, h, rfl⟩ | ⟨V, h, rfl⟩)
    exacts [⟨a h, a (.compl h)⟩, ⟨b V, b Vᶜ⟩]
  · simpa only [P, compl_union, preimage_union, preimage_inter, v.union (m h _) (m h' _), v.inter (m h.compl _) (m h'.compl _)]
      using! And.intro (q.1.sup q'.1) (q.2.inf q'.2)
  · exact ⟨stronglyMeasurable_of_tendsto atTop (fun n => (q n).1) (tendsto_pi_nhds.2 fun t => v.tendsto (fun n => m (k n) t) (m h t) fun _ => e _),
      stronglyMeasurable_of_tendsto atTop (fun n => (q n).2) (tendsto_pi_nhds.2 fun t => v.tendsto_compl (fun n => m (k n) t) (m h t) fun _ => e _)⟩

end

variable [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω']

section
variable (u : Label L T) (v : Label L U) (i : ∀ V V', Indep (u V) (v V'))

def prod : Label L (T × U) :=
  have k {W : Set (T × U)} (h : MeasurableSet W) : u.HasIntegral (fun t => v (Prod.mk t ⁻¹' W)) _ :=
    ⟨⟨v.stronglyMeasurable_section h, fun _ _ => (i ..).symm⟩, rfl⟩
  { event W := open Classical in if MeasurableSet W then u.integral fun t => v (Prod.mk t ⁻¹' W) else ⊥
    law := u.law.prod v.law
    prob := inferInstance
    union h h' := by
      simpa [h, h'] using (k (h.union h')).unique ((k h).sup (k h')) fun t => v.union (measurable_prodMk_left h) (measurable_prodMk_left h')
    rk_eq h := by
      simp only [h, ite_true, (k h).rk_eq, v.rk_eq (measurable_prodMk_left h), Measure.real, Measure.prod_apply h]
      exact integral_toReal (measurable_measure_prodMk_left h).aemeasurable (by simp)
    junk h := by simp [h] }

@[simp] theorem law_prod : (u.prod v i).law = u.law.prod v.law := rfl

theorem hasIntegral_prod {W} (h : MeasurableSet W) : u.HasIntegral (fun t => v (Prod.mk t ⁻¹' W)) (u.prod v i W) :=
  ⟨⟨v.stronglyMeasurable_section h, fun _ _ => (i ..).symm⟩, by simp [prod, h]⟩

@[simp] theorem prod_fst {m} : (u.prod v i).map Prod.fst m = u := ext fun V h => by
  classical
  simpa [h] using (u.hasIntegral_prod v i (m h)).unique (u.hasIntegral_event h) fun t => by split_ifs with e <;> simp [preimage, e]

@[simp] theorem prod_snd {m} : (u.prod v i).map Prod.snd m = v := ext fun V h => by
  simpa [h] using (u.hasIntegral_prod v i (m h)).unique (hasIntegral_const (X := v V) fun _ => (i ..).symm) fun _ => rfl

variable {u v} in
theorem In.prod {P : Class L} (h : u.In P) (k : v.In P) (c : P.Closed) : (u.prod v i).In P := in_of_coordinates c (by simpa) (by simpa)

end

variable {u : Label Ω T} {u' : Label Ω' U}

theorem HasIntegral.tendsto_sorted {A : T → Ω.Sub Unit} {X R} {g : ℕ → Equiv.Perm Site} (h : u.HasIntegral A X) (c : Copies S R g)
    (o : u.In (On S)) (a : ∀ t, On R (A t)) (s : ℝ) :
    Tendsto (fun m => sorted (fun i => perm (g i) X) m ((exists_threshold s).choose m)) atTop (𝓝 (u {t | s < rk (A t)})) := by
  have e := u.hasIntegral_event (ι := Unit) (measurableSet_lt (measurable_const (a := s)) (continuous_rk.comp_stronglyMeasurable h.measurable).measurable)
  rw [pow_unit] at e
  refine e.tendsto (fun m => .sorted (A := fun t i => perm (g i) (A t)) (fun i => o.fixed (c.fix i) ▸ h.copy (g i)) ..) fun t => ?_
  have l := (exists_threshold s).choose_spec _ (rk_nonneg (A t)) (rk_le_one _)
  rw [tendsto_iff_dist_tendsto_zero]
  split_ifs at l with q
  · simpa [q, dist_of_le, c.rk_sorted (a t)] using l.const_sub 1
  · simpa [q, c.rk_sorted (a t)] using l

theorem exists_event (p : (⊤ : SubField L).HasPackings) (σ : SitedFieldEmbedding L Ω) (τ : SitedFieldEmbedding L Ω') {X : L.Sub ι} {A A'} (h : u.HasIntegral A (σ X))
    (h' : u'.HasIntegral A' (τ X)) (cS : S.Countable) (o : u.In (On S)) (o' : u'.In (On S)) (a : ∀ t, On Sᶜ (A t)) (a' : ∀ t, On Sᶜ (A' t))
    (s : ℝ) : ∃ E, σ E = u {t | s < rk (A t)} ∧ τ E = u' {t | s < rk (A' t)} := by
  cases isEmpty_or_nonempty ι
  · have z {N : Lin} [Ranked N] (X : N.Sub ι) : rk X = 0 := (rk_nonneg X).antisymm' (by simpa using rk_le_card X)
    by_cases n : s < 0
    exacts [⟨⊤, by simp [z, n]⟩, ⟨⊥, by simp [z, n]⟩]
  obtain ⟨R, cR, r⟩ := exists_on_of_separable h.measurable.isSeparable_range
  obtain ⟨R', cR', r'⟩ := exists_on_of_separable h'.measurable.isSeparable_range
  obtain ⟨Φ, q, f⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ On (S ∪ R ∪ R')ᶜ Φ :=
    let ⟨Φ, q, _⟩ := p ι; let ⟨g, f⟩ := exists_on_compl ((cS.union cR).union cR') Φ; ⟨_, q.perm g, f⟩
  obtain ⟨F, cF, f'⟩ := GaussianFoundations.exists_on Φ
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS (((cR.union cR').union cF).mono (inter_subset_right (s := Sᶜ))) cS (by grind)
  have key {N : Lin} [Tensor N] [Complete N] (σ : SitedFieldEmbedding L N) {B : N.Sub ι} (b : On Sᶜ B) (b' : On (R ∪ R') B) :
      On (Sᶜ ∩ (R ∪ R' ∪ F)) (pack (σ Φ) B) ∧ (s / Nat.card ι < rk (pack (σ Φ) B) ↔ s < rk B) := by
    refine ⟨(On _).pack (σ.on (On.mono (On.inter f f') (by grind))) (On.inter b (On.inl b')), ?_⟩
    rw [(q.hom σ.toHom).rk_pack (On.indep b' (σ.on f) (by grind)), div_lt_div_iff_of_pos_right (by simp)]
  have k t := key σ (a t) (On.inl (r _ ⟨t, rfl⟩))
  have k' t := key τ (a' t) (On.inr (r' _ ⟨t, rfl⟩))
  have fS : On Sᶜ Φ := On.mono f (by grind)
  have l := HasIntegral.tendsto_sorted (A := fun t => pack (σ Φ) (A t)) (X := pack (σ Φ) (σ X))
    (((hasIntegral_on o (σ.on fS)).inf (h.comap _)).map _) c o (fun t => (k t).1) (s / Nat.card ι)
  have l' := HasIntegral.tendsto_sorted (A := fun t => pack (τ Φ) (A' t)) (X := pack (τ Φ) (τ X))
    (((hasIntegral_on o' (τ.on fS)).inf (h'.comap _)).map _) c o' (fun t => (k' t).1) (s / Nat.card ι)
  simp only [(k _).2, (k' _).2] at l l'
  simp only [← Hom.map_pack, ← SitedFieldEmbedding.map_perm, ← Hom.map_sorted] at l l'
  obtain ⟨E, e⟩ := σ.range_apply.1 (σ.range.closed.of_tendsto l (.of_forall fun _ => σ.range_self _))
  rw [← e] at l
  exact ⟨E, e, tendsto_nhds_unique ((τ.continuous.tendsto E).comp (σ.isometry.tendsto_nhds_iff.2 l)) l'⟩

theorem HasIntegral.event_mem {F : SubField Ω} {A : T → Ω.Sub ι} {X} (h : u.HasIntegral A X) (p : F.HasPackings) (x : F X) (cS : S.Countable)
    (o : u.In (On S)) (a : ∀ t, On Sᶜ (A t)) (s : ℝ) : F (u {t | s < rk (A t)}) := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  obtain ⟨E, e, -⟩ := exists_event (.of_image F.incl (p.mono F.range_incl.ge)) F.incl F.incl h h cS o o a a s
  exact e ▸ F.incl_mem E

end Label
end GaussianFoundations.Galois
end
end

-- Galois/Label/JointLabel.lean
section
noncomputable section
private abbrev JointGroupInversionClass (X : Type*) := Inv X
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} {ι : Type} [Finite ι] {T U U' G : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace U'] [MeasurableSpace G]

section
variable [Ranked L] [Ranked L'] {u : Label L T} {v : Label L U} {X : L.Sub ι}

protected def Commute (u : Label L T) (v : Label L U) : Prop := v.In u.Inv

theorem Commute.symm (c : u.Commute v) : v.Commute u := u.in_of_measurable fun V h => inv_iff.2 fun W k => by
  simpa [(v.isCompl k).sup_eq_top, inf_comm] using ((c W V h).sup_inf h (c Wᶜ V h)).le

theorem Commute.refl (u : Label L T) : u.Commute u := u.in_inv
theorem Commute.map_right (c : u.Commute v) {f : U → U'} {m} : u.Commute (v.map f m) := In.map c
theorem Commute.map_left (c : u.Commute v) {f : T → U'} {m} : (u.map f m).Commute v := c.symm.map_right.symm
@[simp] theorem commute_map {f : T → U} {g : T → U'} {m k} : (u.map f m).Commute (u.map g k) := (Commute.refl u).map_left.map_right
@[simp] theorem commute_image (φ : Emb L L') : (u.image φ).Commute (v.image φ) ↔ u.Commute v := forall_congr' fun _ => inv_image φ

theorem inv_of_coordinates {w : Label L (T × U)} (h : (w.map Prod.fst).Inv X) (k : (w.map Prod.snd).Inv X) : w.Inv X := by
  refine fun _ => measurable_induction (P := (w.Cuts · X)) prod_generate ?_ (by simp [cuts_iff]) (fun _ _ => .compl) (fun _ _ => .union)
    fun W V k h e q => (cuts_iff h).2 <| ge_of_tendsto' ((tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto k h e))).sup_nhds
      (tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto_compl k h e)))) fun n => (cuts_iff (k n)).1 (q n)
  rintro _ (⟨V, m : MeasurableSet V, rfl⟩ | ⟨V, m : MeasurableSet V, rfl⟩)
  exacts [by simpa [Cuts, m] using h V m, by simpa [Cuts, m] using k V m]

variable [Complete L]

section
variable [TopologicalSpace T] [CompactSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [BorelSpace T]
  [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.PseudoMetrizableSpace U] [BorelSpace U]

theorem Commute.exists_joint (c : u.Commute v) : ∃ w : Label L (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v := by
  let set (f : SimpleFunc T (Set U)) : Set (T × U) := {p | p.2 ∈ f p.1}
  let 𝒜 := set '' {f | ∀ t, MeasurableSet (f t)}
  obtain ⟨e, E⟩ : ∃ e : Set (T × U) → L.Sub Unit, ∀ f, e (set f) = u.sum (f.map v) :=
    ⟨Function.extend set (fun f => u.sum (f.map v)) ⊥, Function.Injective.extend_apply (fun f g h => by ext t s; exact Set.ext_iff.1 h (t, s)) _ _⟩
  have a : IsSetAlgebra 𝒜 := ⟨⟨.const T ∅, fun _ => .empty, rfl⟩, by rintro _ ⟨f, m, rfl⟩; exact ⟨f.map compl, fun t => (m t).compl, rfl⟩,
    by rintro _ _ ⟨f, m, rfl⟩ ⟨g, k, rfl⟩; exact ⟨f ⊔ g, fun t => (m t).union (k t), rfl⟩⟩
  have union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W := by
    rintro _ ⟨f, m, rfl⟩ _ ⟨g, k, rfl⟩
    rw [show set f ∪ set g = set (f ⊔ g) from rfl, E, E, E, ← u.sum_sup (fun _ => c _) fun _ => c _]
    exact congrArg _ (SimpleFunc.ext fun t => v.union (m t) (k t))
  have inter : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∩ W) = e V ⊓ e W := by
    rintro _ ⟨f, m, rfl⟩ _ ⟨g, k, rfl⟩
    rw [show set f ∩ set g = set (f ⊓ g) from rfl, E, E, E, ← u.sum_inf (fun _ => c _) fun _ => c _]
    exact congrArg _ (SimpleFunc.ext fun t => v.inter (m t) (k t))
  have box {V W} (h : MeasurableSet V) (k : MeasurableSet W) : V ×ˢ W ∈ 𝒜 ∧ e (V ×ˢ W) = u V ⊓ v W := by
    rw [show V ×ˢ W = set (.piecewise V h (.const T W) (.const T ∅)) by ext p; by_cases q : p.1 ∈ V <;> simp [set, q],
      E, inf_comm, ← pow_unit (u V), ← u.sum_piecewise h]
    refine ⟨⟨_, fun t => ?_, rfl⟩, congrArg _ (SimpleFunc.ext fun t => ?_)⟩ <;> by_cases q : t ∈ V <;> simp [q, k]
  have bot : e ∅ = ⊥ := by simpa using (box .empty .empty).2
  have parts f : set f = ⋃ b ∈ f.range, (f ⁻¹' {b}) ×ˢ b := by ext; simp [set]; grind
  have gen : (inferInstance : MeasurableSpace (T × U)) = .generateFrom 𝒜 := by
    refine le_antisymm (generateFrom_prod.ge.trans (MeasurableSpace.generateFrom_mono (image2_subset_iff.2 fun _ h _ k => (box h k).1)))
      (MeasurableSpace.generateFrom_le (forall_mem_image.2 fun f m => ?_))
    exact parts f ▸ Finset.measurableSet_biUnion _ (SimpleFunc.forall_mem_range.2 fun t => (f.measurableSet_fiber _).prod (m t))
  obtain ⟨w, h⟩ := exists_of_compact a gen e union inter bot (by simpa using (box .univ .univ).2) <| forall_mem_image.2 fun f m => by
    rw [parts, ← Finset.sup_set_eq_biUnion]
    refine (Finset.sup_induction (s := f.range) (f := fun b : Set U => (f ⁻¹' {b}) ×ˢ b)
      (p := fun V => V ∈ 𝒜 ∧ ∀ ε > 0, ∃ C ∈ 𝒜, IsClosed C ∧ C ⊆ V ∧ exc (e V) (e C) ≤ ε)
      ⟨a.empty_mem, fun ε p => ⟨∅, a.empty_mem, by simp [p.le]⟩⟩ (fun V h W k => ⟨a.union_mem h.1 k.1, fun ε p => ?_⟩)
      (SimpleFunc.forall_mem_range.2 fun t => ⟨(box (f.measurableSet_fiber _) (m t)).1, fun ε p => ?_⟩)).2
    · obtain ⟨C, c, cl, s, l⟩ := h.2 _ (half_pos p); obtain ⟨C', c', cl', s', l'⟩ := k.2 _ (half_pos p)
      refine ⟨_, a.union_mem c c', cl.union cl', union_subset_union s s', ?_⟩
      grw [show e (V ⊔ W) = _ from union _ h.1 _ k.1, union _ c _ c', excess_sup_sup]; linarith
    · have h := f.measurableSet_fiber (f t)
      obtain ⟨C, s, cl, l⟩ := h.exists_isClosed_sdiff_lt (μ := u.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      obtain ⟨C', s', cl', l'⟩ := (m t).exists_isClosed_sdiff_lt (μ := v.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      have b := box cl.measurableSet cl'.measurableSet
      refine ⟨_, b.1, cl.prod cl', Set.prod_mono s s', ?_⟩
      grw [b.2, (box h (m t)).2, excess_inf_inf, excess_le_dist₂, excess_le_dist₂, u.dist_eq h cl.measurableSet, v.dist_eq (m t) cl'.measurableSet,
        symmDiff_of_ge s, symmDiff_of_ge s', Measure.real, Measure.real]
      linarith [ENNReal.toReal_lt_of_lt_ofReal l, ENNReal.toReal_lt_of_lt_ofReal l']
  refine ⟨w, ext fun V m => ?_, ext fun V m => ?_⟩
  · simpa [m, prod_univ] using (h _ (box m .univ).1).trans (box m .univ).2
  · simpa [m, univ_prod] using (h _ (box .univ m).1).trans (box .univ m).2

end

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a b c : Label L G} {P : Class L}

open Classical in
instance instMul : Mul (Label L G) :=
  ⟨fun a b => if h : ∃ w : Label L (G × G), w.map Prod.fst = a ∧ w.map Prod.snd = b then h.choose.map fun p => p.1 * p.2 else a⟩

instance instInv : JointGroupInversionClass (Label L G) := ⟨fun a => a.map (·⁻¹)⟩

@[simp] theorem map_mul_map {f g : T → G} {m k} : u.map f m * u.map g k = u.map (fun t => f t * g t) (m.mul k) := by
  have h : ∃ w : Label L (G × G), w.map Prod.fst = u.map f m ∧ w.map Prod.snd = u.map g k := ⟨u.map fun t => (f t, g t), by simp⟩
  refine (dite_eq_left h).trans ?_
  rw [show h.choose = u.map fun t => (f t, g t) from ext_prod (by simp [h.choose_spec]) (by simp [h.choose_spec]), map_map]

@[simp] theorem inv_map {f : T → G} {m} : (u.map f m)⁻¹ = u.map (fun t => (f t)⁻¹) m.inv := u.map_map

theorem In.mul (h : a.In P) (k : b.In P) (c : P.Closed) : (a * b).In P := by
  classical
  change In (dite ..) P
  split_ifs with e
  exacts [(in_of_coordinates c (by rwa [e.choose_spec.1]) (by rwa [e.choose_spec.2])).map, h]

theorem In.inv (h : a.In P) : a⁻¹.In P := h.map
theorem Commute.mul_right (h : u.Commute a) (k : u.Commute b) : u.Commute (a * b) := In.mul h k u.closed_inv
theorem Commute.mul_left (h : a.Commute u) (k : b.Commute u) : (a * b).Commute u := (h.symm.mul_right k.symm).symm
theorem Commute.inv_right (h : u.Commute a) : u.Commute a⁻¹ := h.map_right
theorem Commute.inv_left (h : a.Commute u) : a⁻¹.Commute u := h.map_left
@[simp] theorem image_inv (φ : Emb L L') : a⁻¹.image φ = (a.image φ)⁻¹ := a.image_map φ

variable [CompactSpace G]

theorem isMul_iff : IsMul a b c ↔ a.Commute b ∧ a * b = c := by
  refine ⟨by rintro ⟨w, rfl, rfl, rfl⟩; simp, ?_⟩
  rintro ⟨h, rfl⟩; obtain ⟨w, rfl, rfl⟩ := h.exists_joint; exact ⟨w, by simp⟩

theorem mul_of_not (h : ¬a.Commute b) : a * b = a := dite_eq_right (by rintro ⟨w, rfl, rfl⟩; simp at h)

@[simp] theorem image_mul [Complete L'] (φ : Emb L L') : (a * b).image φ = a.image φ * b.image φ := by
  by_cases h : a.Commute b
  · obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp [image_map]
  · rw [mul_of_not h, mul_of_not (by simpa)]

theorem inv_mul (h : a.Inv X) (k : b.Inv X) : (a * b).Inv X := by
  by_cases c : a.Commute b
  · obtain ⟨w, rfl, rfl⟩ := c.exists_joint; rw [map_mul_map]; exact w.inv_le_map (inv_of_coordinates h k)
  · rwa [mul_of_not c]

theorem Commute.joint {w : Label L (U × U')} (h : u.Commute (w.map Prod.fst)) (k : u.Commute (w.map Prod.snd)) : u.Commute w :=
  in_of_coordinates u.closed_inv h k

theorem Commute.mul_assoc (h : a.Commute b) (k : a.Commute c) (l : b.Commute c) : a * b * c = a * (b * c) := by
  obtain ⟨w, rfl, rfl⟩ := l.exists_joint; obtain ⟨w, rfl, rfl⟩ := (h.joint k).exists_joint
  simp [mul_assoc]

theorem exists_joint₄ {d : Label L G} (ab : a.Commute b) (ac : a.Commute c) (ad : a.Commute d) (bc : b.Commute c) (bd : b.Commute d)
    (cd : c.Commute d) : ∃ w : Label L (G × G × G × G), w.map (·.1) = a ∧ w.map (·.2.1) = b ∧ w.map (·.2.2.1) = c ∧ w.map (·.2.2.2) = d := by
  obtain ⟨w, rfl, rfl⟩ := cd.exists_joint; obtain ⟨w, rfl, rfl⟩ := (bc.joint bd).exists_joint
  obtain ⟨w, rfl, rfl⟩ := (ab.joint (ac.joint ad)).exists_joint
  exact ⟨w, by simp⟩

theorem Commute.inv_mul_cancel_left (h : a.Commute b) : a⁻¹ * (a * b) = b := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.mul_inv_cancel_left (h : a.Commute b) : a * (a⁻¹ * b) = b := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.mul_inv_cancel_right (h : a.Commute b) : a * b * b⁻¹ = a := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp
theorem Commute.inv_mul_cancel_right (h : a.Commute b) : a * b⁻¹ * b = a := by obtain ⟨w, rfl, rfl⟩ := h.exists_joint; simp

end

theorem In.commute [Tensor L] {u : Label L T} {v : Label L U} {S S' : Set Site} (h : u.In (On S)) (k : v.In (On S')) (d : Disjoint S S') :
    u.Commute v := fun V => inv_of_indep fun W => On.indep (k V) (h W) d.symm

end GaussianFoundations.Galois.Label
end
end

-- Galois/Label/Haar.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory ProbabilityTheory Filter Topology Set

theorem exists_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ∀ x, μ {x} = 0) : ∃ f : ℝ → unitInterval, Measurable f ∧ μ.map f = volume := by
  have c : Continuous (cdf μ) := continuous_iff_continuousAt.2 fun x => by
    rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
    exact ((cdf μ).mono.leftLim_le le_rfl).antisymm (by simpa [measure_cdf, n] using (cdf μ).measure_singleton x)
  let f x : unitInterval := ⟨cdf μ x, cdf_nonneg .., cdf_le_one ..⟩
  have m : Measurable f := (c.subtype_mk _).measurable
  refine ⟨f, m, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply m measurableSet_Iic, unitInterval.volume_Iic]
  change μ {x | cdf μ x ≤ t} = _
  obtain e | l := t.2.2.eq_or_lt; · simp [e, cdf_le_one]
  obtain e | e := {x | cdf μ x ≤ t}.eq_empty_or_nonempty
  · rw [e, measure_empty, ENNReal.zero_eq_ofReal]
    exact ge_of_tendsto' (tendsto_cdf_atBot μ) fun x => le_of_not_ge fun h => e.subset h
  obtain ⟨b, h⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt l).exists
  obtain ⟨x, g⟩ : ∃ x, IsGreatest {x | cdf μ x ≤ t} x :=
    ⟨_, (isClosed_le c continuous_const).isGreatest_csSup e ⟨b, fun x k => ((cdf μ).mono.reflect_lt (lt_of_le_of_lt k h)).le⟩⟩
  rw [show {x | cdf μ x ≤ t} = Iic x from subset_antisymm (fun _ h => g.2 h) fun y h => ((cdf μ).mono h).trans g.1, ← ofReal_cdf]
  exact congrArg _ (le_antisymm g.1 (ge_of_tendsto (c.continuousWithinAt (s := Ioi x) (x := x))
    (eventually_nhdsWithin_of_forall fun y h => le_of_not_ge fun k => (g.2 k).not_gt h)))

variable {L : Lin} [Tensor L] {k : SubField L} {R : Set Site}

theorem SubField.HasPackings.exists_coin (p : k.HasPackings) (c : R.Countable) :
    ∃ b : Label L Bool, b.In k.toClass ∧ b.In (On Rᶜ) ∧ ∀ t, rk (b {t}) = 2⁻¹ := by
  obtain ⟨Φ, q, m⟩ := p Bool
  let X (t : Bool) : L.Sub Bool := ker (.pull fun _ : Unit => t)
  have i t : Indep (X t) Φ := (Apart Φ).comap (Apart Φ).bot
  have r t : rk (pack Φ (X t)) = 2⁻¹ := by
    have : (⊤ : L.Sub Bool).map (.pull fun _ : Unit => t) = ⊤ := top_unique fun x _ => ⟨fun _ => x (), trivial, by simp⟩
    rw [q.rk_pack (i t), rk_comap, this]; norm_num
  have : X true ⊔ X false = ⊤ := top_unique fun x _ => mem_sup_iff_sub.2 ⟨fun t => bif t then 0 else x t, by simp [X, funext_iff]⟩
  obtain ⟨b, e⟩ := Label.exists_of_finite (fun t => pack Φ (X t)) (by simp [← q.packs.pack_sup (i _).base (i _).base, this, q.packs.pack_top])
    (by simp [r])
  obtain ⟨S, cS, o⟩ := b.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint cS c
  exact ⟨b.image (perm g), .perm_mem (Label.in_of_finite fun t => e t ▸ k.pack m (k.comap k.bot)) g, (o.copy g).subset d.subset_compl_left,
    by simp only [Label.image_apply, Emb.rk_eq, e, r, implies_true]⟩

variable [Complete L]

theorem SubField.HasPackings.exists_atomless (p : k.HasPackings) : ∃ u : Label L (ℕ → Bool), u.In k.toClass ∧ ∀ x, u.law {x} = 0 := by
  let D (n : ℕ) (V : Set (ℕ → Bool)) := ∀ x y, (∀ i < n, x i = y i) → (x ∈ V ↔ y ∈ V)
  have cl {n V} (h : D n V) : IsClosed V := ⟨isOpen_iff_forall_mem_open.2 fun x m =>
    ⟨PiNat.cylinder x n, fun y e => (h y x e).not.2 m, PiNat.isOpen_cylinder .., PiNat.self_mem_cylinder x n⟩⟩
  have cyl x n : D n (PiNat.cylinder x n) := by simp +contextual [D, PiNat.mem_cylinder_iff]
  have step n (w : {w : Label L (ℕ → Bool) // w.In k.toClass}) : ∃ w' : {w : Label L (ℕ → Bool) // w.In k.toClass},
      (∀ V, D n V → w'.1 V = w.1 V) ∧ ∀ x, rk (w'.1 (PiNat.cylinder x (n + 1))) = rk (w.1 (PiNat.cylinder x n)) * 2⁻¹ := by
    obtain ⟨S, c, o⟩ := w.1.exists_on
    obtain ⟨b, m, o', r⟩ := p.exists_coin c
    have i V V' : Indep (w.1 V) (b V') := On.indep_compl (o V) (o' V')
    refine ⟨⟨(w.1.prod b i).map (fun p => Function.update p.1 n p.2) measurable_update', (w.2.prod i m k.closed).map⟩, fun V h => ?_, fun x => ?_⟩
    · conv_rhs => rw [← w.1.prod_fst b i (m := measurable_fst)]
      simp only [Label.map_apply _ (cl h).measurableSet]
      exact congrArg _ (Set.ext fun p => h _ _ fun j l => by simp [l.ne])
    · rw [Label.map_apply _ (cl (cyl _ _)).measurableSet, ← r (x n), w.1.rk_eq (cl (cyl _ _)).measurableSet, b.rk_eq .of_discrete,
        ← measureReal_prod_prod, ← w.1.law_prod b i, ← Label.rk_eq _ ((cl (cyl _ _)).measurableSet.prod .of_discrete)]
      congr 2; ext; simp only [mem_preimage, PiNat.mem_cylinder_iff, Nat.forall_lt_succ_right, Set.mem_prod]; grind
  choose next same half using step
  obtain ⟨b, m, -⟩ := p.exists_coin countable_empty
  let w (n : ℕ) : {w : Label L (ℕ → Bool) // w.In k.toClass} := n.rec ⟨b.map fun _ _ => true, m.map⟩ next
  let 𝒜 := {V | ∀ᶠ n in atTop, D n V}
  have mem {n V} (h : D n V) : V ∈ 𝒜 := (eventually_ge_atTop n).mono fun j l x y e => h x y fun i k => e i (k.trans_le l)
  have meas {V} (h : V ∈ 𝒜) : MeasurableSet V := (cl (Eventually.exists h).choose_spec).measurableSet
  have ex V (h : V ∈ 𝒜) : ∃ X, ∀ᶠ n in atTop, (w n).1 V = X := by
    obtain ⟨N, h⟩ := eventually_atTop.1 h
    exact ⟨(w N).1 V, eventually_atTop.2 ⟨N, Nat.le_induction rfl fun n l e => (same n _ V (h n l)).trans e⟩⟩
  choose! e E using ex
  have a : IsSetAlgebra 𝒜 := ⟨by simp [𝒜, D], fun V h => Eventually.mono h fun n h x y e => (h x y e).not,
    fun V W h k => (Eventually.and h k).mono fun n h x y e => (h.1 x y e).or (h.2 x y e)⟩
  have gen : (inferInstance : MeasurableSpace (ℕ → Bool)) = .generateFrom 𝒜 := by
    refine le_antisymm (iSup_le fun n => ?_) (MeasurableSpace.generateFrom_le fun _ => meas)
    rintro _ ⟨V, -, rfl⟩; exact .basic _ (mem (n := n + 1) fun x y e => by simp [e n])
  obtain ⟨u, h⟩ := Label.exists_of_compact a gen e
    (fun V v W h => let ⟨n, x, y, z⟩ := ((E V v).and ((E W h).and (E _ (a.union_mem v h)))).exists; x ▸ y ▸ z ▸ (w n).1.union (meas v) (meas h))
    (fun V v W h => let ⟨n, x, y, z⟩ := ((E V v).and ((E W h).and (E _ (a.inter_mem v h)))).exists; x ▸ y ▸ z ▸ (w n).1.inter (meas v) (meas h))
    (by simpa [eq_comm] using (E _ a.empty_mem).exists) (by simpa [eq_comm] using (E _ a.univ_mem).exists)
    fun V v ε p => ⟨V, v, cl (Eventually.exists v).choose_spec, by simp [p.le]⟩
  have inK {V} (v : V ∈ 𝒜) : k (u V) := let ⟨n, x⟩ := (E V v).exists; h V v ▸ x ▸ (w n).2 V
  refine ⟨u, u.in_of_generators gen k.closed fun V v => ⟨inK v, inK (a.compl_mem v)⟩, fun x => ?_⟩
  rw [← u.eq_bot_iff (.singleton x), ← rk_eq_zero]
  refine (rk_nonneg _).antisymm' (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)) fun n => ?_)
  have r n : rk ((w n).1 (PiNat.cylinder x n)) = 2⁻¹ ^ n := by
    induction n with
    | zero => simp
    | succ n q => rw [pow_succ, ← q]; exact half ..
  obtain ⟨N, l, q⟩ := ((eventually_ge_atTop n).and (E _ (mem (cyl x n)))).exists
  have : ∀ N, n ≤ N → (w N).1 (PiNat.cylinder x n) = (w n).1 (PiNat.cylinder x n) :=
    Nat.le_induction rfl fun N l e => (same N _ _ fun y z e => cyl x n y z fun i k => e i (k.trans_le l)).trans e
  rw [← r, ← this N l, q, ← h _ (mem (cyl x n))]
  exact rk_mono (u.mono (cl (cyl x n)).measurableSet (by simp))

theorem SubField.HasPackings.exists_label (p : k.HasPackings) {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (c : R.Countable) :
    ∃ (a : Label L T) (S : Set Site), a.law = μ ∧ a.In k.toClass ∧ S.Countable ∧ Disjoint R S ∧ a.In (On S) := by
  have := μ.nonempty_of_neZero
  obtain ⟨u, m, n⟩ := p.exists_atomless
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real (ℕ → Bool)
  obtain ⟨f, hf, q⟩ := exists_uniform (u.map e he.measurable).law fun x => by
    rw [Label.law_map, he.map_apply]
    obtain h | ⟨y, h⟩ := (subsingleton_singleton (a := x) |>.preimage he.injective).eq_empty_or_singleton <;> simp [h, n]
  obtain ⟨g, hg, r⟩ := μ.exists_measurable_map_eq
  obtain ⟨S, cS, o⟩ := u.exists_on
  obtain ⟨π, d⟩ := Site.exists_disjoint cS c
  exact ⟨(((u.image (perm π)).map e he.measurable).map f).map g, _, by rw [← r, ← q]; rfl, (m.perm_mem π).map.map.map, cS.image π, d,
    (o.copy π).map.map.map⟩

end GaussianFoundations.Galois
end
end

-- Galois/GeneralPosition/Main.lean
section
noncomputable section
namespace GaussianFoundations.Galois
end GaussianFoundations.Galois
section
open GaussianFoundations GaussianFoundations.Galois
open Lin.Sub
variable {L : Lin} {ι α : Type} [Finite ι] [Finite α]

theorem GaussianFoundations.IsPacking.auto [Ranked L] {Θ : L.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : Packs Θ ⊤ :=
  (rk_eq_card.1 (by simp [h.rk_base]) : packBase Θ = ⊤) ▸ h.packs

def GaussianFoundations.Galois.shear (T : L.Sub (ι ⊕ ι)) (C : L.Sub ι) : L.Sub (ι ⊕ ι) :=
  C.comap .fst ⊓ (T.comap (Mat.fst.prod 1) ⊓ C.comap (Mat.snd.comp .fst - .snd) : L.Sub ((ι ⊕ ι) ⊕ ι)).map .fst

theorem GaussianFoundations.Galois.rel_shear {T : L.Sub (ι ⊕ ι)} {C : L.Sub ι} {x y} : (shear T C).Rel x y ↔ x ∈ C ∧ ∃ z, T.Rel x z ∧ y - z ∈ C := by
  rw [shear, rel_inf, rel_comap_fst, Lin.Sub.Rel, mem_map_fst]; simp [Lin.Sub.Rel]

private theorem GaussianFoundations.Galois.mem_inr {R : L.Sub (ι ⊕ α)} {y} : y ∈ R.comap .inr ↔ R.Rel 0 y := by simp [Lin.Sub.Rel]
private theorem GaussianFoundations.Galois.mem_inl {R : L.Sub (ι ⊕ α)} {x} : x ∈ R.comap .inl ↔ R.Rel x 0 := by simp [Lin.Sub.Rel]

theorem GaussianFoundations.Galois.rk_inf_shear [Ranked L] {T : L.Sub (ι ⊕ ι)} (h : ∀ z, T.Rel 0 z ↔ z = 0) (X C : L.Sub ι) :
    rk (X.prod X ⊓ shear T C) = rk (X ⊓ C ⊓ T.relPreimage (X ⊔ C)) + rk (X ⊓ C) := by
  rw [← rk_map_fst_add]; congr 2 <;> (apply GaussianFoundations.Lin.Sub.ext; intro x)
  · simp only [mem_map_fst, rel_inf, rel_prod, rel_shear, mem_inf, mem_relPreimage]
    constructor
    · rintro ⟨y, ⟨a, b⟩, c, z, t, d⟩
      exact ⟨⟨a, c⟩, z, Lin.Sub.mem_sup.2 ⟨y, b, _, neg_mem d, by abel⟩, t⟩
    · rintro ⟨⟨a, c⟩, z, m, t⟩
      obtain ⟨y, b, w, d, rfl⟩ := Lin.Sub.mem_sup.1 m
      exact ⟨y, ⟨a, b⟩, c, _, t, by simpa⟩
  · rw [mem_inr]; simp [rel_shear, h]

namespace GaussianFoundations.Galois.SubField
end GaussianFoundations.Galois.SubField
section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Galois.SubField
variable [Tensor L] {k F : SubField L} {X : L.Sub ι} {S : Set Site} {ε : ℝ}

private theorem GaussianFoundations.Galois.SubField.ample (p : k.HasPackings) : k.toClass.Ample := ⟨⟨k.closed, k.perm_mem⟩, p⟩

private theorem GaussianFoundations.Galois.SubField.exists_rank_inf_eq_rank_inf_div_card [Nonempty α] (p : k.HasPackings) {D : L.Sub (ι × α)} (d : k D) (c : S.Countable) :
    ∃ C : L.Sub ι, k C ∧ ∀ X, On S X → rk (X ⊓ C) = rk (X.left α ⊓ D) / Nat.card α := by
  obtain ⟨T, c', o⟩ := exists_on D
  obtain ⟨Φ, h, m, f⟩ := (ample p).exists_packing α (c.union c')
  refine ⟨pack (packAlong ι Φ) D, k.pack (k.packAlong m) d, fun X x => ?_⟩
  rw [← h.rk_packAlong (On.indep_compl ((On _).inf ((On _).left (On.inl x)) (On.inr o)) f), (h.along ι).pack_inf,
    h.pack_left (On.indep_compl (On.inl x) f)]

theorem GaussianFoundations.Galois.SubField.improve [Nonempty ι] (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) {V C : L.Sub ι} (c : k C) (v : V ⊓ C = ⊥)
    (e : 0 < ε) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧
      2 * Nat.card ι * rk (X ⊓ C') ≤ rk (X ⊓ C) * (rk (X ⊔ C) + Nat.card ι) + Nat.card ι * ε := by
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨g, i⟩ := exists_indep (X ⊓ C) (X ⊔ C)
  obtain ⟨Θ, m, -, h, d⟩ := s g ∅ (by simp) (by simp) (F.sup x (l c)) ε e
  let T : L.Sub (ι × ι ⊕ ι × ι) := inter fun q : ι × ι => Θ.comap (.pull (Sum.elim (fun _ => .inr q.swap) fun _ => .inl q))
  have rel x z : T.Rel x z ↔ ∀ a b, Sum.elim (fun _ => z (b, a)) (fun _ => x (a, b)) ∈ Θ := by
    simp only [T, Lin.Sub.Rel, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, Prod.forall]
    congr! 3 with a b; ext (_ | _) <;> rfl
  have zero z : T.Rel 0 z ↔ z = 0 :=
    ⟨fun t => funext fun q => congrFun ((h.auto.zero_iff ((rel ..).1 t q.2 q.1)).2 rfl) (), fun t => by simp [t]⟩
  have total : T.relPreimage ⊤ = ⊤ := top_unique fun x _ => by
    choose z t using fun q => h.auto.target fun _ => x q
    exact mem_relPreimage.2 ⟨fun q => z q.swap (), trivial, (rel ..).2 fun a b => t (a, b)⟩
  have pre (Y : L.Sub ι) : T.relPreimage (Y.left ι) ≤ (turn Θ Y).right ι := fun x t => by
    obtain ⟨z, y, t⟩ := mem_relPreimage.1 t
    exact mem_right.2 fun a => mem_turn.2 ⟨_, mem_left.1 y a, (rel ..).1 t a⟩
  obtain ⟨S, cS, oX, oV⟩ := Site.exists_large ((eventually_on X).and (eventually_on V))
  let r := (Equiv.prodSumDistrib ι ι ι).symm
  obtain ⟨C', c', H⟩ := exists_rank_inf_eq_rank_inf_div_card p (D := (shear T (C.left ι)).reindex r) (by unfold shear T; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) cS
  replace H (Y) (o : On S Y) :
      2 * Nat.card ι * rk (Y ⊓ C') = rk ((Y ⊓ C).left ι ⊓ T.relPreimage ((Y ⊔ C).left ι)) + Nat.card ι * rk (Y ⊓ C) := by
    rw [H Y o, show Y.left (ι ⊕ ι) = ((Y.left ι).prod (Y.left ι)).reindex r by apply GaussianFoundations.Lin.Sub.ext; intro; simp [r], ← reindex_inf, rk_reindex,
      rk_inf_shear zero, ← left_inf, ← left_sup, rk_left, Nat.card_sum]
    push_cast; field_simp; ring
  refine ⟨C', c', ?_, ?_, ?_⟩
  · simpa [v, Nat.card_pos.ne'] using H V oV
  · have := H ⊤ (by simp)
    simp [total] at this; nlinarith
  · have a := (abs_le.1 (abs_rk_sub_le ((X ⊓ C).tens (turn Θ (X ⊔ C))) ((X ⊓ C).tens (perm g (X ⊔ C))))).2
    grw [dist_tens_le_card, d, dist_self, rk_tens i, Emb.rk_eq] at a
    grw [H X oX, rk_mono (inf_le_inf le_rfl (pre _)), ← tens]; linarith

theorem GaussianFoundations.Galois.SubField.exists_generic (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) {V C : L.Sub ι} (c : k C) (v : V ⊓ C = ⊥)
    (r : rk X + rk C ≤ Nat.card ι) (e : 0 < ε) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧ rk (X ⊓ C') ≤ ε := by
  cases isEmpty_or_nonempty ι
  · exact ⟨C, c, v, rfl, (rk_le_card _).trans (by simpa using e.le)⟩
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨δ, d, q⟩ : ∃ δ > 0, 3 * Nat.card ι * δ = ε ^ 2 := ⟨ε ^ 2 / (3 * Nat.card ι), by positivity, by field_simp⟩
  by_contra! H
  have (m : ℕ) : ∃ C', k C' ∧ V ⊓ C' = ⊥ ∧ rk C' = rk C ∧ rk (X ⊓ C') + m * δ ≤ rk (X ⊓ C) := by
    induction m with
    | zero => exact ⟨C, c, v, by simp⟩
    | succ m ih =>
      obtain ⟨D, c, v, a, b⟩ := ih
      obtain ⟨D', c', v', a', b'⟩ := improve l p s x c v d
      have h := H D c v a
      grw [show rk (X ⊔ D) ≤ Nat.card ι - ε by linarith [rk_sup_add_inf X D]] at b'
      · have : rk (X ⊓ D') + δ ≤ rk (X ⊓ D) := le_of_mul_le_mul_left (by nlinarith) n
        exact ⟨D', c', v', a'.trans a, by push_cast; linarith⟩
      · simp
  obtain ⟨m, h⟩ := exists_nat_gt (rk (X ⊓ C) / δ)
  obtain ⟨D, -, -, -, b⟩ := this m
  linarith [(div_lt_iff₀ d).1 h, rk_nonneg (X ⊓ D)]

theorem GaussianFoundations.Galois.SubField.complement [Complete L] (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (e : 0 < ε) :
    ∃ C, k C ∧ rk (X ⊓ C) ≤ ε ∧ exc ⊤ (X ⊔ C) ≤ ε := by
  obtain ⟨Q, q, -, r⟩ := (ample p).exists_rk (t := 1 - rk X / Nat.card ι) Set.countable_empty
    (sub_nonneg.2 (div_le_one_of_le₀ (rk_le_card X) (by simp))) (sub_le_self _ (div_nonneg (by simp) (by simp)))
  replace r : rk X + rk (Q.pow ι) = Nat.card ι := by
    rw [rk_pow, r, mul_sub, mul_div_cancel_of_imp' fun h => ((rk_le_card X).trans h.le).antisymm (rk_nonneg X)]; ring
  obtain ⟨C, c, -, a, b⟩ := exists_generic l p s x (k.pow q) (bot_inf_eq _) r.le e
  exact ⟨C, c, b, by rw [excess_of_ge₂ le_top, rk_top]; linarith [rk_sup_add_inf X C]⟩

theorem GaussianFoundations.Galois.SubField.exists_graph (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (r : rk X ≤ Nat.card α) (e : 0 < ε) :
    ∃ Γ : L.Sub (ι ⊕ α), k Γ ∧ Γ.map .fst = ⊤ ∧ Γ.comap .inr = ⊥ ∧ rk (X ⊓ Γ.comap .inl) ≤ ε := by
  obtain ⟨Γ, c, v, a, b⟩ := exists_generic l p s (F.prod x (F.bot (ι := α))) (V := .prod ⊥ ⊤) (k.prod k.top k.bot)
    (by simp [← Lin.Sub.prod_inf]) (by simp; linarith) e
  replace v : Γ.comap .inr = ⊥ := bot_unique fun y h => by
    simpa [funext_iff] using v.le (Lin.Sub.mem_inf.2 ⟨by simp [funext_iff], Lin.Sub.mem_comap.1 h⟩)
  have := rk_map_snd_add (X.prod ⊥ ⊓ Γ)
  rw [Lin.Sub.comap_inf, comap_inl_prod] at this
  exact ⟨Γ, c, rk_eq_card.1 (by simpa [v, a] using rk_map_fst_add Γ), v, by linarith [rk_nonneg ((X.prod ⊥ ⊓ Γ).map .snd)]⟩

theorem GaussianFoundations.Galois.SubField.rescale (l : k ≤ F) (p : k.HasPackings) (s : k.Swaps F) (x : F X) (n : X ≠ ⊥) (c : S.Countable) (_ : On S X) (e : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (Ψ : L.Sub (α × ι ⊕ Unit)) (Q : L.Sub Unit), k Ψ ∧ On Sᶜ Q ∧ Ψ.map .fst = Q.pow _ ∧ Ψ.comap .inr = ⊥ ∧
      |Nat.card α * rk Q * rk X - 1| ≤ ε ∧ rk (X.right α ⊓ Ψ.comap .inl) ≤ ε := by
  have r : 0 < rk X := by simpa using rk_strictMono n.bot_lt
  obtain ⟨b, hb⟩ := exists_nat_gt (rk X / ε)
  have b0 : (0 : ℝ) < b := (div_pos r e).trans hb
  have : NeZero b := ⟨(Nat.cast_pos.1 b0).ne'⟩
  obtain ⟨a, lo, hi⟩ : ∃ a : ℕ, a * rk X ≤ b ∧ b < (a + 1) * rk X :=
    ⟨⌊b / rk X⌋₊, (le_div_iff₀ r).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ r).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨Γ, g, total, func, small⟩ := exists_graph (α := Fin b) l p s (F.right (κ := Fin a) x) (by simpa) e
  obtain ⟨T, c', o⟩ := exists_on Γ
  obtain ⟨Φ, h, m, f⟩ := (ample p).exists_packing (Fin b) (c.union c')
  refine ⟨Fin a, inferInstance, ((packBase Φ).pow _).comap .fst ⊓ Φ.relComp Γ, packBase Φ,
    k.inf (k.comap (k.pow (k.packBase m))) (k.relComp m g), (On _).packBase (On.mono f (by simp)), ?_, ?_, ?_, le_trans ?_ small⟩
  · apply GaussianFoundations.Lin.Sub.ext; intro v
    simp only [mem_map_fst, rel_inf, rel_comap_fst, rel_relComp, exists_and_left, and_iff_left_iff_imp]
    intro q
    obtain ⟨w, t, q⟩ := mem_map_fst.1 ((map_inf_pow (On.indep_compl (On.inr o) f).base .fst).ge ⟨total.ge trivial, q⟩)
    exact ((h.packs.source w).2 (mem_pow.2 fun i => mem_pow.1 q (.inr i))).imp fun y u => ⟨w, t, u⟩
  · refine bot_unique fun y t => ?_
    obtain ⟨w, t, u⟩ := rel_relComp.1 (mem_inr.1 t).2
    exact (h.packs.zero_iff u).1 (func.le (mem_inr.2 t))
  · rw [div_lt_iff₀ e] at hb
    rw [h.rk_base, Nat.card_fin, Nat.card_fin, abs_le]
    constructor <;> field_simp <;> nlinarith
  · refine rk_mono (inf_le_inf_left _ fun v t => ?_)
    obtain ⟨w, t, u⟩ := rel_relComp.1 (mem_inl.1 t).2
    exact mem_inl.2 ((h.packs.zero_iff u).2 rfl ▸ t)

end
end
end
end

-- Galois/Roots/AbsorbingFactor.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Function Equiv Set
variable {L Ω : Lin} [Sited L] [Sited Ω] {ι : Type} [Finite ι] {R S : Set Site} {j j' : Site → Site} {s s' : Emb L L} {X : L.Sub ι}

structure IsShift (j : Site → Site) (s : Emb L L) : Prop where
  injective : Injective j
  eq {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} : On S X → (∀ t ∈ S, g t = j t) → s X = perm g X

variable (L) in
theorem exists_shift (hj : Injective j) : ∃ s : Emb L L, IsShift j s := by
  let m : Matching L L := ⟨fun X Y => ∀ᶠ S in Site.large, ∀ g : Perm Site, (∀ t ∈ S, g t = j t) → perm g X = Y, by simp,
    fun h k => (h.and k).mono fun _ h g e => by rw [Hom.map_inf, h.1 g e, h.2 g e],
    fun _ _ _ h => h.mono fun _ h g e => by rw [Hom.map_map, h g e], fun _ _ _ h => h.mono fun _ h g e => by rw [Hom.map_comap, h g e],
    fun h => let ⟨_, c, h⟩ := Site.exists_large h; let ⟨g, e⟩ := Site.exists_extend c hj.injOn; by rw [← h g e, Emb.rk_eq]⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {S} {g : Perm Site} (o : On S X) (e : ∀ t ∈ S, g t = j t) : m.Rel X (perm g X) :=
    let ⟨_, l, c, o⟩ := On.exists_countable o
    (Site.eventually_subset c).mono fun _ l' _ e' => On.congr o fun t h => (e' t (l' h)).trans (e t (l h)).symm
  obtain ⟨φ, e⟩ := m.exists_pEmb (P := ⊤) fun _ _ X _ =>
    let ⟨_, c, o⟩ := exists_on X; let ⟨_, e⟩ := Site.exists_extend c hj.injOn; ⟨_, key o e⟩
  exact ⟨φ.compEmb (.id L) fun _ _ _ => trivial, hj, fun o h => e (key o h)⟩

theorem isShift_perm (g : Perm Site) : IsShift g (perm g : Emb L L) := ⟨g.injective, fun o e => (On.congr o e).symm⟩

namespace IsShift
variable (h : IsShift j s) (h' : IsShift j' s')
include h

theorem exists_eq (o : On (range j) X) : ∃ Y, s Y = X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage h.injective) h.injective.injOn
  refine ⟨perm g⁻¹ X, (h.eq ((on_image_perm (g := g)).1 ?_) e).trans (by simp)⟩
  rwa [perm_perm_inv, image_congr e, image_preimage_eq_of_subset l]

include h'

theorem congr (o : On S X) (e : ∀ t ∈ S, j t = j' t) : s X = s' X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨g, q⟩ := Site.exists_extend c h.injective.injOn
  rw [h.eq o q, h'.eq o fun t m => (q t m).trans (e t (l m))]

theorem comp : IsShift (j ∘ j') (s.comp s') := ⟨h.injective.comp h'.injective, fun {ι _ X S g} o e => by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨k, q⟩ := Site.exists_extend c h'.injective.injOn
  rw [Emb.comp_apply, h'.eq o q, h.eq (g := g * k⁻¹) (On.image o k), perm_mul, perm_inv_perm]
  rintro _ ⟨t, m, rfl⟩; simpa [← q t m] using e t (l m)⟩

end IsShift

structure Hides (R : Set Site) (i : SitedFieldEmbedding L Ω) (b : Emb L Ω) : Prop where
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On Rᶜ X → b X = i X
  map_perm {ι : Type} [Finite ι] {g : Perm Site} (X : L.Sub ι) : (∀ s ∈ R, g s = s) → b (perm g X) = perm g (b X)
  onSub {ι : Type} [Finite ι] {X : L.Sub ι} {S} : On (R ∪ S) X → On S (b X)
  onto {ι : Type} [Finite ι] {Y : Ω.Sub ι} : On Rᶜ Y → ∃ X, b X = Y

theorem Hides.on_iff {i : SitedFieldEmbedding L Ω} {b} (h : Hides R i b) (c : R.Countable) : On S (b X) ↔ On (R ∪ S) X :=
  ⟨fun ⟨T, l, n, e⟩ => ⟨R ∪ T, by gcongr, c.union n, fun g f => b.eq_iff.1 (by
    rw [h.map_perm X fun s m => f s (.inl m), e g fun s m => f s (.inr m)])⟩, h.onSub⟩

variable (L) in
theorem exists_hides (c : R.Countable) : ∃ (Ω : Lin) (_ : Sited Ω) (i : SitedFieldEmbedding L Ω) (b : Emb L Ω), Hides R i b := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ≃ {s // s ∉ R}) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite R (c.le_aleph0.trans_lt (by simp))).symm
  have fix (g : Perm Site) {t} (m : t ∈ R) : g.extendDomain e t = t := g.extendDomain_apply_not_subtype e (not_not.2 m)
  have split t : t ∈ R ∨ ∃ s, e s = t := (em _).imp_right fun m => ⟨e.symm ⟨t, m⟩, by simp⟩
  have inj : Injective fun s => (e s).1 := Subtype.val_injective.comp e.injective
  obtain ⟨Ω, _, a, onto, q⟩ : ∃ (Ω : Lin) (_ : Sited Ω) (a : Emb L Ω), a.Surjective ∧
      ∀ {ι : Type} [Finite ι] (g : Perm Site) (X : L.Sub ι), perm g (a X) = a (perm (g.extendDomain e) X) := by
    refine ⟨L, ⟨fun g => perm (g.extendDomain e), by simp, by simp [← perm_mul], fun X => ?_⟩, Emb.id L, fun X => ⟨X, rfl⟩, fun _ _ => rfl⟩
    obtain ⟨S, c, o⟩ := exists_on X
    refine ⟨_, c.preimage inj, fun g f => On.fixed o fun t m => ?_⟩
    obtain r | ⟨s, rfl⟩ := split t
    exacts [fix g r, by simp [f s m]]
  let j t := if t ∈ R then t else e t
  obtain ⟨s, h⟩ := exists_shift L inj
  obtain ⟨s', h'⟩ := exists_shift L (j := j) fun x y => by have := (e x).2; have := (e y).2; have := @inj x y; grind
  refine ⟨Ω, ‹_›, ⟨a.comp s, fun g X => ?_⟩, a.comp s', fun o => ?_, fun {ι _ g} X f => ?_, fun {ι _ X S} o => ?_, fun {ι _ Y} o => ?_⟩
  · exact (congrArg (a ·) ((h.comp (isShift_perm g)).congr ((isShift_perm _).comp h) (on_univ X) (by simp))).trans (q g _).symm
  · exact congrArg (a ·) (h'.congr h o (by simp +contextual [j]))
  · refine (congrArg (a ·) ((h'.comp (isShift_perm g)).congr ((isShift_perm _).comp h') (on_univ X) fun t _ => ?_)).trans (q g _).symm
    by_cases m : t ∈ R
    · simp [j, m, f, fix]
    · simp [j, m, show g t ∉ R from fun k => m (g.injective (f _ k) ▸ k)]
  · obtain ⟨T, l, n, o⟩ := On.exists_countable o
    refine ⟨T ∩ S, inter_subset_right, n.mono inter_subset_left, fun g f =>
      (q g _).trans (congrArg (a ·) (((isShift_perm _).comp h').congr h' o fun t k => ?_))⟩
    by_cases m : t ∈ R
    · simp [j, m, fix]
    · simp [j, m, f t ⟨k, (l k).resolve_left m⟩]
  · obtain ⟨Y, rfl⟩ := onto Y
    obtain ⟨T, l, n, o⟩ := On.exists_countable o
    obtain ⟨U, u, y⟩ := exists_on Y
    obtain ⟨g, f, d⟩ := Site.exists_move_off n (u.preimage inj) c (disjoint_compl_left.mono_left l)
    rw [← On.fixed o f, q]
    refine (h'.exists_eq (On.mono (On.image y _) ?_)).imp fun _ => congrArg (a ·)
    rintro _ ⟨t, m, rfl⟩
    obtain r | ⟨s, rfl⟩ := split t
    · exact ⟨t, by simp [j, r, fix]⟩
    · exact ⟨g s, by simp [j, show g s ∉ R from disjoint_right.1 d ⟨s, m, rfl⟩]⟩

theorem exists_fEmb_of_off (c : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) Ω) (ho : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → On Rᶜ (e X))
    (hp : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {g : Perm Site}, On Rᶜ X → (∀ s ∈ R, g s = s) → e (perm g X) = perm g (e X)) :
    ∃ τ : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → τ X = e X := by
  have key {ι : Type} [Finite ι] {X : L.Sub ι} g (o : On Rᶜ X) (o' : On Rᶜ (perm g X)) : e (perm g X) = perm g (e X) := by
    obtain ⟨T, l, n, x⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
    have y : On (R ∪ T) (e X) := (on_iff (c.union n)).2 fun k f => by rw [← hp o fun s m => f s (.inl m), On.fixed x fun s m => f s (.inr m)]
    replace y : On T (e X) := On.mono (On.inter y (ho o)) (by grind)
    obtain ⟨k, f, q⟩ := Site.exists_glue₂ c n 1 g (disjoint_right.2 fun _ m => (l m).1)
      (disjoint_right.2 (forall_mem_image.2 fun _ m => by simpa using (l m).2))
    rw [← On.congr x q, ← On.congr y q, hp o f]
  have (ι : Type) [Finite ι] (X : L.Sub ι) : ∃ Y, ∀ g, On Rᶜ (perm g X) → Y = perm g⁻¹ (e (perm g X)) :=
    let ⟨k, o⟩ := exists_on_compl c X
    ⟨perm k⁻¹ (e (perm k X)), fun g o' => by
      have := key (g * k⁻¹) o (by simpa [perm_mul])
      simp only [perm_mul, perm_inv_perm] at this; simp [this]⟩
  choose f q using this
  refine ⟨⟨⟨.mk' (f _) (fun X Y => ?inf) (fun m X => ?map) fun m X => ?comap, fun X => show rk (f _ X) = _ from ?rank⟩,
    fun g X => show f _ _ = perm g (f _ X) from ?perm⟩, fun o => (q _ _ 1 (by simpa)).trans (by simp)⟩
  case inf =>
    obtain ⟨k, o⟩ := exists_on_compl c (X.prod Y)
    have x : On Rᶜ (perm k X) := by simpa using (On _).map (f := .fst) o
    have y : On Rᶜ (perm k Y) := by simpa using (On _).map (f := .snd) o
    simp [q _ _ k x, q _ _ k y, q _ (X ⊓ Y) k (by simpa using (On _).inf x y), e.map_inf x y]
  all_goals obtain ⟨k, o⟩ := exists_on_compl c X; rw [q _ _ k o]
  case map => simp [q _ (X.map m) k (by simpa using (On _).map o), e.map_map m o]
  case comap => simp [q _ (X.comap m) k (by simpa using (On _).comap o), e.map_comap m o]
  case rank => simp [e.rk_eq o]
  case perm => simp [q _ (perm g X) (k * g⁻¹) (by simpa [perm_mul]), perm_mul]

end GaussianFoundations.Galois
end
end

-- Galois/Roots/FreeSubquotients.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Equiv
variable {L N Ω : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {R : Set Site}

theorem lift_right (S : Subquot L α) (Y : S.lin.Sub κ) : (S.lift (Y.right ι)).reindex (.prodAssoc ι κ α) = (S.lift Y).right ι := by
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [mem_reindex, mem_right, S.mem_lift]
  refine ⟨fun ⟨t, h, e⟩ i => ⟨fun k => t (i, k), h i, funext fun p => congrFun e ((i, p.1), p.2)⟩, fun h => ?_⟩
  choose t h e using h
  exact ⟨fun p => t p.1 p.2, h, funext fun p => congrFun (e p.1.1) (p.1.2, p.2)⟩

variable [Sited L] [Sited N] [Sited Ω] {A : L.Sub ι}

def Free (A : L.Sub ι) : Prop := ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : L.Sub κ⦄, Indep A X → rk (A.tens X) = rk A * rk X

protected theorem Free.perm (h : Free A) (g) : Free (perm g A) := fun κ _ X i => by
  rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using h (X := perm g⁻¹ X) (by simpa using i.perm g⁻¹)

structure Good (φ : Lax L N) : Prop where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : φ (perm g X) = perm g (φ X)
  free {ι : Type} [Finite ι] {A : L.Sub ι} : Free A → Free (φ A)
  rk_eq {ι : Type} [Finite ι] {A : L.Sub ι} : Free A → rk (φ A) = rk A
  map_sup {ι : Type} [Finite ι] {A B : L.Sub ι} : Free A → Free B → Free (A ⊔ B) → Free (A ⊓ B) → φ (A ⊔ B) = φ A ⊔ φ B

namespace Good
variable {φ : Lax L N} {ψ : Lax N Ω}

protected theorem id : Good (Hom.id L).toLax := ⟨fun _ _ => rfl, id, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem on (h : Good φ) {S} : On S A → On S (φ A) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← h.map_perm, e g f]⟩

theorem comp (k : Good ψ) (h : Good φ) : Good (ψ.comp φ) := by
  refine ⟨by simp [h.map_perm, k.map_perm], fun a => k.free (h.free a), fun a => (k.rk_eq (h.free a)).trans (h.rk_eq a), fun {ι _ A B} a b s i => ?_⟩
  have e := h.map_sup a b s i
  have e' := eq_of_le_of_rk_le (φ.inf_le A B) (by
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (φ A) (φ B), h.rk_eq a, h.rk_eq b, e ▸ h.rk_eq s, h.rk_eq i])
  simpa [e] using k.map_sup (h.free a) (h.free b) (e ▸ h.free s) (e' ▸ h.free i)

end Good

theorem Hides.good {i : SitedFieldEmbedding L N} {b} (h : Hides R i b) (c : R.Countable) : Good i.toLax := by
  refine ⟨i.map_perm, fun {ι _ A} a κ _ Y d => ?_, by simp, by simp⟩
  obtain ⟨S, T, s, t, d, x, y⟩ := d.exists_countable
  obtain ⟨g, off⟩ := Site.exists_disjoint (s.union t) c
  rw [Set.image_union, Set.disjoint_union_right] at off
  replace x := On.image (i.on_iff.1 x) g; replace y := On.image y g
  obtain ⟨X, e⟩ := h.onto (On.compl y off.2)
  have := a.perm g (On.indep x ((h.on_iff c).1 (e ▸ y)) (off.1.symm.union_right ((Set.disjoint_image_iff g.injective).2 d)))
  rw [← b.rk_eq, ← b.rk_eq X, tens, b.map_inf, b.map_left, b.map_right, h.off (On.compl x off.1), e, i.map_perm, ← tens, ← perm_tens] at this
  simpa only [Emb.rk_eq] using this

section
variable (S : Subquot L α) (hb : On ∅ S.bot) (ht : On ∅ S.top)
include hb ht

theorem lift_induce_perm (g) (Y : S.lin.Sub ι) : S.lift (S.induce (perm g (S.lift Y))) = perm g (S.lift Y) :=
  S.lift_induce_of_le (by simpa [On.fixed hb] using (perm g).mono (S.le_lift Y)) (by simpa [On.fixed ht] using (perm g).mono (S.lift_le Y))

abbrev subquotSited : Sited S.lin :=
  have e {ι : Type} [Finite ι] := lift_induce_perm (ι := ι) S hb ht
  { perm g := ⟨.mk' (fun Y => S.induce (perm g (S.lift Y))) (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e]))
      (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e, S.lift_map, On.fixed hb]))
      (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e, S.lift_comap, On.fixed ht])), fun Y => show rk (S.induce _) = _ by simp [S.rk_eq, e]⟩
    perm_one Y := show S.induce _ = _ by simp
    perm_mul g h Y := show S.induce _ = S.induce (perm g (S.lift (S.induce _))) by rw [e, perm_mul]
    exists_fixed Y := (Sited.exists_fixed (S.lift Y)).imp fun _ m => ⟨m.1, fun g f => show S.induce _ = _ by simp [m.2 g f]⟩ }

theorem good_subquot (h : S.bot = ⊥ ∨ S.top = ⊤) : letI := subquotSited S hb ht; Good S.lax := by
  let _ := subquotSited S hb ht
  have e {ι : Type} [Finite ι] (g) (Y : S.lin.Sub ι) : S.lift (perm g Y) = perm g (S.lift Y) := lift_induce_perm S hb ht g Y
  have r {ι : Type} [Finite ι] {A : L.Sub ι} (a : Free A) : rk (S.lax A) = rk A := mul_left_cancel₀ S.size_pos.ne' (by
    rw [S.lax_apply, S.rk_induce, ← tens, ← tens, a (On.indep (on_univ A) ht (by simp)), a (On.indep (on_univ A) hb (by simp)), Subquot.size]; ring)
  refine ⟨fun g X => S.lift_inj.1 (by rw [e]; simp [S.lax_apply, S.lift_induce, On.fixed hb, On.fixed ht]), ?_, r, fun {ι _ A B} a b s i => ?_⟩
  · intro ι _ A a κ _ Y d
    obtain ⟨U, T, u, t, d, x, y⟩ := d.exists_countable
    obtain ⟨V, v, o⟩ := exists_on A
    obtain ⟨g, f, off⟩ := Site.exists_move_off u v t d
    have q : S.lax (perm g A) = S.lax A := by
      rw [← On.fixed x f, ← S.lift_inj, e]; simp [S.lax_apply, S.lift_induce, On.fixed hb, On.fixed ht]
    replace y : On T (S.lift Y) := (on_iff t).2 fun k f => by rw [← e, On.fixed y f]
    have h₁ := a.perm g (On.indep (On.image o g) y off.symm)
    have h₂ := a.perm g (On.indep (on_univ _) ((On ∅).right (κ := κ) hb) (by simp))
    rw [← q, r (a.perm g)]
    generalize perm g A = B at h₁ h₂
    have key (Y : S.lin.Sub κ) : rk ((B.left κ).left α ⊓ S.lift (Y.right ι)) = rk (B.tens (S.lift Y)) := by
      rw [← rk_reindex (.prodAssoc ι κ α), reindex_inf, lift_right, tens]; congr 2; apply GaussianFoundations.Lin.Sub.ext; intro; simpa using forall_comm
    have h₃ := S.rk_induce (S.lift (Y.right ι) ⊓ (B.left κ).left α)
    rw [S.induce_inf (S.le_lift _), S.induce_lift, ← S.lax_apply, Lax.map_left, inf_comm, ← tens, inf_comm (S.lift _), inf_assoc, inf_assoc,
      inf_eq_left.2 (S.lift_le (Y.right ι)), inf_eq_right.2 (S.le_lift (Y.right ι)), key, h₁,
      ← S.lift_bot, ← right_bot, key, S.lift_bot, h₂, S.rk_lift, rk_right] at h₃
    exact mul_left_cancel₀ S.size_pos.ne' (h₃.trans (by ring))
  obtain h | h := h
  · have q : S.lax (A ⊓ B) = S.lax A ⊓ S.lax B := by simp only [S.lax_apply, left_inf]; exact S.induce_inf (by simp [h]) _
    refine (eq_of_le_of_rk_le (S.lax.sup_le A B) ?_).symm
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (S.lax A) (S.lax B), r a, r b, r s, q ▸ r i]
  · simp only [S.lax_apply, left_sup]; exact S.induce_sup (by simp [h]) _

end

theorem exists_two_spaces {X : L.Sub α} (c : R.Countable) (o : On R X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) :
    ∃ (N₁ N₂ : Lin) (_ : Sited N₁) (_ : Sited N₂) (ψ₁ : Lax L N₁) (ψ₂ : Lax L N₂) (s t : ℝ), Good ψ₁ ∧ Good ψ₂ ∧ 0 < s ∧ 0 < t ∧
      ∀ {ι : Type} [Finite ι] (C : L.Sub ι), s * rk (ψ₁ C) + t * rk (ψ₂ C) = (s + t) * rk C ∧ (On Rᶜ C → rk (C.tens X) = rk (ψ₁ C) * rk X) := by
  obtain ⟨N, _, i, b, h⟩ := exists_hides L c
  replace o : On ∅ (b X) := h.onSub (On.inl o)
  let S₁ : Subquot N α := ⟨⊥, b X, bot_lt_iff_ne_bot.2 fun e => hb (b.eq_iff.1 (by simpa))⟩
  let S₂ : Subquot N α := ⟨b X, ⊤, lt_top_iff_ne_top.2 fun e => ht (b.eq_iff.1 (by simpa))⟩
  let _ := subquotSited S₁ (Class.bot _) o
  let _ := subquotSited S₂ o (Class.top _)
  refine ⟨S₁.lin, S₂.lin, ‹_›, ‹_›, _, _, _, _, (good_subquot S₁ _ _ (.inl rfl)).comp (h.good c), (good_subquot S₂ _ _ (.inr rfl)).comp (h.good c),
    S₁.size_pos, S₂.size_pos, fun C => ?_⟩
  have h₁ : S₁.size * rk (S₁.lax (i C)) = rk ((i C).tens (b X)) - rk ((i C).tens ⊥) := S₁.rk_induce _
  have h₂ : S₂.size * rk (S₂.lax (i C)) = rk ((i C).tens ⊤) - rk ((i C).tens (b X)) := S₂.rk_induce _
  have s₁ : S₁.size = rk X := by simp [Subquot.size, S₁]
  have s₂ : S₂.size = Nat.card α - rk X := by simp [Subquot.size, S₂]
  refine ⟨(congrArg₂ _ h₁ h₂).trans (by simp [s₁, s₂]), fun x => ?_⟩
  rw [mul_comm, ← s₁]; refine .trans ?_ h₁.symm
  rw [← b.rk_eq, ← h.off x]; simp [tens]

end GaussianFoundations.Galois
end
end

-- LargeExtensions/Roots/FiniteHeight.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois MeasureTheory Topology Set
open Filter hiding map comap
variable {L Ω : Lin} [World L] {G : Type} {T : Set Site}

theorem ae_frequently_le {h : ℕ → ℕ → ℝ} {C : ℝ} (p : ∀ m r, 0 ≤ h m r) (H : ∀ m, ∑ r ∈ .range m, h m r ≤ m * C) :
    ∀ᵐ s : ℝ, s ∈ Ioo 0 1 → ∃ C, ∃ᶠ m : ℕ in atTop, h m ⌊s * m⌋₊ ≤ C := by
  have k (m : ℕ) : Measurable fun s : ℝ => ENNReal.ofReal (h m ⌊s * m⌋₊) := by fun_prop
  have b : ∀ m > 0, ∫⁻ s : ℝ in Ioo 0 1, .ofReal (h m ⌊s * m⌋₊) ≤ .ofReal C := fun m m0 => by
    have m0 : (0 : ℝ) < m := by positivity
    calc _ ≤ ∫⁻ s : ℝ, ∑ r ∈ .range m, (Icc (r / m : ℝ) ((r + 1) / m)).indicator (fun _ => .ofReal (h m r)) s := by
          refine (setLIntegral_mono' measurableSet_Ioo fun s ⟨a, b⟩ => ?_).trans (setLIntegral_le_lintegral ..)
          refine le_trans ?_ (Finset.single_le_sum (a := ⌊s * m⌋₊) (by simp) (Finset.mem_range.2 ((Nat.floor_lt (by positivity)).2 (by nlinarith))))
          rw [indicator_of_mem]
          exact ⟨(div_le_iff₀ m0).2 (Nat.floor_le (by positivity)), (le_div_iff₀ m0).2 (Nat.lt_floor_add_one _).le⟩
      _ ≤ _ := by
          rw [lintegral_finsetSum _ fun _ _ => measurable_const.indicator measurableSet_Icc]
          simp only [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (p ..), ← sub_div, add_sub_cancel_left, mul_one_div]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (p ..) m0.le, ← Finset.sum_div]
          exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' m0).2 (H m))
  have := ae_lt_top (.liminf k) (((lintegral_liminf_le k).trans
    (liminf_le_of_frequently_le' ((eventually_gt_atTop 0).mono b).frequently)).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 this] with s l m
  obtain ⟨n, l⟩ := ENNReal.exists_nat_gt (l m).ne
  exact ⟨n, (frequently_lt_of_liminf_lt (h := l)).mono fun m l => by simpa using l.le⟩

theorem exists_finiteHeight_event [Tensor Ω] [Complete Ω] [MeasurableSpace G] {u : Label Ω G} {j : SitedFieldEmbedding L Ω} {X : L.Sub Unit} {A R}
    (h : u.HasIntegral A (j X)) (b : Bdl X) (cT : T.Countable) (cR : R.Countable) (d : Disjoint T R) (o : u.In (On T)) (a : ∀ t, On R (A t))
    {p q : ℝ} (p0 : 0 ≤ p) (l : p < q) (q1 : q ≤ 1) : ∃ s ∈ Ioo p q, ∃ Z, Bdl Z ∧ j Z = u {t | s < rk (A t)} := by
  obtain ⟨g, c, -⟩ := exists_copies ℕ cT cR cT d
  have r := (continuous_rk.comp_stronglyMeasurable h.measurable).measurable
  have b' m k : Bdl (sorted (fun i => perm (g i) X) m k) := Bdl.sorted (by simp [b])
  have fat := ae_frequently_le (C := ht X) (fun m k => ht_nonneg (b' m (k + 1))) fun m =>
    (sum_sorted_le (Bdl ·) ht Bdl.sup Bdl.inf ht_sup_add_inf (by simp [b])).trans (by simp [ht_perm _ b])
  obtain ⟨s, ⟨fat, null⟩, m⟩ := (Measure.dense_of_ae (fat.and ((Measure.countable_meas_level_set_pos (μ := u.law) r).ae_notMem volume))).exists_between l
  have s0 := p0.trans_lt m.1
  obtain ⟨C, fat⟩ := fat ⟨s0, m.2.trans_le q1⟩
  suffices t : Tendsto (fun m : ℕ => j (sorted (fun i => perm (g i) X) m (⌊s * m⌋₊ + 1))) atTop (𝓝 (u {t | s < rk (A t)})) by
    obtain ⟨Z, z, e⟩ := (j.isometry.isClosedEmbedding.isClosedMap _ (Degrees.closed C)).mem_of_frequently_of_tendsto
      (fat.mono fun m l => ⟨_, ⟨b' .., l⟩, rfl⟩) t
    exact ⟨s, m, Z, z.1, e⟩
  have k := Label.HasIntegral.sorted (u := u) (A := fun t i => perm (g i) (A t)) fun i => o.fixed (c.fix i) ▸ h.copy (g i)
  have e := u.hasIntegral_event (ι := Unit) (measurableSet_lt (measurable_const (a := s)) r)
  rw [pow_unit] at e; rw [tendsto_iff_dist_tendsto_zero, ← integral_zero G ℝ (μ := u.law)]
  simp only [Hom.map_sorted, j.map_perm, (k _ _).dist_eq e]
  refine tendsto_integral_of_dominated_convergence 1 (fun _ => ((k _ _).measurable.dist e.measurable).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun _ => by simpa using dist_le_card (L := Ω) (ι := Unit) _ _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 null))] with t n
  obtain n | n := lt_or_gt_of_ne n
  · simpa [n.not_gt, dist_eq_rk, c.rk_sorted (a t)] using tendsto_binTail_zero (rk_nonneg _) (rk_le_one _) (k := fun m => ⌊s * m⌋₊ + 1) n
      (.of_forall fun m => by simpa using (Nat.lt_floor_add_one _).le)
  · simpa [n, dist_eq_rk, c.rk_sorted (a t)] using (tendsto_binTail_one (rk_nonneg _) (rk_le_one _) (k := fun m => ⌊s * m⌋₊ + 1) n
      (.of_forall fun m => by simpa using Nat.floor_le (by positivity))).const_sub 1

theorem exists_neutral_le {Z : L.Sub Unit} {c : G → Cut L} {Y : G → L.Sub Unit} {F : Finset G} (z : Bdl Z) (n : Z ≠ ⊥) (o : On T Z)
    (y : ∀ i, Bdl (Y i)) (o' : ∀ i, On Tᶜ (Y i)) (s : ∀ i, (c i).Splits Z) (s' : ∀ i k, (c i).Splits (c k).E')
    (cover : (F.inf fun i => (c i).E') = ⊥) (l : ∀ i, (c i).part Z ≤ Y i) : ∃ i R, Neutral R ∧ R ≤ Y i ∧ R ≠ ⊥ := by
  have p := isSubbundlePair_bot z; have q i := isSubbundlePair_bot (y i)
  suffices h : ∀ a < 0, (F.sup fun i => step ⊥ (Y i) a) = ⊤ by
    have := tendsto_nhds_unique_of_eventuallyEq (Tendsto.finset_sup_nhds_apply (s := F) fun i _ =>
      (tendsto_step (q i) 0).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)) tendsto_const_nhds (eventually_nhdsWithin_of_forall h)
    by_contra! h
    have e i := h i _ (neutral_iff_le.2 ⟨bundle_step (q i) 0, by simpa using ht_step_le_left (q i) 0⟩) (step_le (q i) 0)
    simpa [e] using congrArg rk this
  intro a a0
  obtain ⟨t, e, n⟩ : ∃ t, step ⊥ Z t = ⊥ ∧ step ⊥ Z (t + a / 2) ≠ ⊥ := by
    contrapose! n
    refine tendsto_nhds_unique ((tendsto_step_atBot p).comp (tendsto_atBot_add_const_left _ 1
      (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith : a / 2 < 0)))) (tendsto_const_nhds.congr fun k => ?_)
    induction k with
    | zero => exact (step_eq_left p (slopesLe_bot Z) (by simp)).symm
    | succ k ih => simpa [add_mul, add_assoc] using (n _ ih.symm).symm
  have le := (e ▸ slopesLe_step p t).sub (step_le p (t + a / 2))
  have ge := slopesGe_step p (t + a / 2); have x := bundle_step p (t + a / 2); have sub := step_le p (t + a / 2)
  replace o := on_step p (On T).bot o (t + a / 2)
  replace s i : (c i).Splits (step ⊥ Z (t + a / 2)) := Cut.Splits.bot.step (s i) p _
  generalize step ⊥ Z (t + a / 2) = X at *
  have r i := on_step (q i) (On _).bot (o' i) a
  have part i : (c i).part X ≤ step ⊥ (Y i) a := by
    have h := (twisted_slopes_add_pow_of_indep 0 (subquotient_step_right (q i) a) (isSubbundlePair_bot x) (On.indep_compl ((On T).prod (On T).bot o) ((On _).prod (r i) (o' i))).symm)
    have k : SlopesGe 0 ⊥ ((c i).part X) (t + a / 2) := fun V v _ l => by
      have e : (c i).part V = V := inf_eq_left.2 (l.trans inf_le_right)
      have := ge _ (Bdl.sup ((c i).bundle_part v) ((c i).symm.bundle_part x)) bot_le (sup_le (inf_le_of_left_le (l.trans inf_le_left)) inf_le_left)
      have d := (c i).le_deg_sup 0 v x
      rw [Cut.rk_sup] at this; rw [e] at this d
      rw [(s i).rk_eq, (s i).deg_eq 0 x] at this; linarith
    exact (k.le_of_slopesLe (h.le (slopesLe_step (q i) a) le) (by linarith) (isSubbundlePair_bot ((c i).bundle_part x)) h.pair bot_le
      (le_inf (((c i).mono sub).trans (l i)) (by simp [Cut.part]))).trans (by simp)
  have all (F : Finset G) : X ≤ (F.sup fun i => step ⊥ (Y i) a) ⊔ X ⊓ F.inf (fun i => (c i).E') ∧ ∀ i, (c i).Splits (X ⊓ F.inf fun i => (c i).E') := by
    induction F using Finset.cons_induction with
    | empty => simpa using s
    | cons k F _ ih =>
      rw [Finset.sup_cons, Finset.inf_cons, inf_left_comm]
      refine ⟨ih.1.trans (sup_le (le_sup_of_le_left le_sup_right) ((ih.2 k).trans (sup_le_sup ?_ ?_))), fun i => (s' i k).inf (ih.2 i)⟩
      · exact le_sup_of_le_left (((c k).mono inf_le_left).trans (part k))
      · rw [Cut.part, pow_unit, inf_comm]; rfl
  have i : Indep (F.sup fun i => step ⊥ (Y i) a) X := (On.indep_compl o ((On _).finsetSup fun i _ => r i)).symm
  exact top_unique ((inf_pow_le_iff .top_left i n).1 (by simpa [cover] using (all F).1))

end GaussianFoundations.Roots
end
end

-- Galois/NormalBasis/Frame.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] {ρ : Action G L} {δ ε : ℝ} {O : Set G}

structure IsFrame [MeasurableSpace G] (ρ : Action G L) (μ : Measure G) (ε : ℝ) (P : L.Sub Unit) : Prop where
  large : 1 - ε ≤ rk (ρ.span univ P)
  small (V) : rk (ρ.span V P) ≤ μ.real (cthickening ε V) + ε

variable [IsTopologicalGroup G] [CompactSpace G]

theorem Faithful.exists_tame_unit (f : ρ.Faithful) (p : ρ.fixed.HasPackings) (h : O ∈ 𝓝 1) :
    ∃ A : L.Sub Unit, ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g, ρ g A = A → g ∈ O := by
  obtain ⟨ι, _, A, t, n, l⟩ := f.exists_tame h
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => n (bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..))
  obtain ⟨Φ, p, m, i⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ ρ.fixed Φ ∧ Indep A Φ :=
    let ⟨Φ, p, m⟩ := p ι; let ⟨π, i⟩ := exists_indep A Φ; ⟨_, p.perm π, ρ.fixed.perm_mem π m, i⟩
  have e g : ρ g (pack Φ A) = pack Φ (ρ g A) := by simp [ρ.fixed_apply.1 m]
  refine ⟨pack Φ A, fun ε q => ?_, fun z => ?_, fun g k => l g ?_⟩
  · obtain ⟨O, m, r⟩ := t.exists_nhds (mul_pos q (Nat.cast_pos.2 (Nat.card_pos (α := ι))))
    refine ⟨pack Φ (ρ.span O A), ?_, mem_of_superset m fun g m => (e g).trans_le (pack_mono (ρ.le_span m))⟩
    grw [p.rk_pack i, p.rk_pack (i.imp fun _ o => ⟨ρ.on_span o.1, o.2⟩), r]; simp [add_div, Nat.card_pos.ne']
  · simpa [z, n, Nat.card_pos.ne'] using (p.rk_pack i).symm
  · simpa [← e, k, Nat.card_pos.ne'] using (p.dist_pack (i.imp fun _ o => ⟨(ρ g).on o.1, o.2⟩) i).symm

variable [IsIsometricSMul Gᵐᵒᵖ G]

theorem Faithful.exists_separated (f : ρ.Faithful) (p : ρ.fixed.HasPackings) (d : 0 < δ) : ∃ X : L.Sub Unit, 0 < rk X ∧
    ∀ V V', (∀ g ∈ V, ∀ g' ∈ V', δ ≤ dist g g') → rk (ρ.span V X ⊓ ρ.span V' X) ≤ δ * rk X := by
  classical
  have d5 : 0 < δ / 5 := by positivity
  obtain ⟨A, t, n, l⟩ := f.exists_tame_unit p (ball_mem_nhds 1 d5)
  have pos : 0 < rk A := by simpa using rk_strictMono n.bot_lt
  obtain ⟨T, cT, o⟩ := exists_on A
  obtain ⟨π, c, -⟩ := exists_copies ℕ countable_empty cT cT (empty_disjoint _)
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun c : G => closedBall c (δ / 5)) fun _ => closedBall_mem_nhds _ d5
  let U (a : Set s) := ⋃ c ∈ a, closedBall c.1 (δ / 5)
  have compact a : IsCompact (U a) := a.toFinite.isCompact_biUnion fun _ _ => isCompact_closedBall ..
  have : ∀ᶠ m in atTop, ∀ a b, (∀ g ∈ U a, ∀ g' ∈ U b, ρ g A ≠ ρ g' A) →
      rk (ρ.span (U a) (power π (.range m) A) ⊓ ρ.span (U b) (power π (.range m) A)) ≤ δ * rk A ^ m := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun h => ?_
    obtain ⟨t, ⟨C, h⟩, t0, t1⟩ := ((separates c o t n (compact a) (compact b) h).and (Ioo_mem_nhdsLT one_pos)).exists
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).const_mul C).eventually_le_const (u := δ) (by simpa)] with m l
    grw [h, Finset.card_range, mul_pow, ← mul_assoc, l]
  obtain ⟨m, h⟩ := this.exists
  refine ⟨power π (.range m) A, by rw [rk_power c o]; positivity, fun V V' far => ?_⟩
  have sub (V : Set G) : V ⊆ U {c | ∃ g ∈ V, dist g c ≤ δ / 5} := fun g m =>
    let ⟨c, k, d⟩ := mem_iUnion₂.1 (cover.ge (mem_univ g)); mem_iUnion₂.2 ⟨⟨c, k⟩, ⟨g, m, d⟩, d⟩
  rw [rk_power c o, Finset.card_range]
  refine (rk_mono (inf_le_inf (ρ.span_mono (sub V) le_rfl) (ρ.span_mono (sub V') le_rfl))).trans (h _ _ fun g a g' b e => ?_)
  obtain ⟨c, ⟨v, hv, _⟩, a⟩ := mem_iUnion₂.1 a
  obtain ⟨c', ⟨v', hv', _⟩, b⟩ := mem_iUnion₂.1 b
  have : dist g g' < δ / 5 := by simpa [← dist_mul_right _ 1 g'] using l (g * g'⁻¹) (by simp [mul_apply, e])
  rw [mem_closedBall] at a b
  linarith [far v hv v' hv', dist_triangle4 v c c' v', dist_triangle4 c.1 g g' c', dist_comm v' c', dist_comm g c]

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem Faithful.exists_frame (f : ρ.Faithful) (r : ρ.fixed.Rich) (p : 0 < ε) : ∃ P, ρ.IsFrame μ ε P := by
  obtain ⟨δ, d, uniform⟩ := Normal.exists_uniform μ (half_pos p)
  obtain ⟨X, pos, far⟩ := f.exists_separated r.1 d
  obtain ⟨S, c, o⟩ := exists_on X
  have le := rk_mono (ρ.self_le_span (A := X) (mem_univ _))
  replace pos := pos.trans_le le
  have near : Normal.NearAdditive δ fun V => rk (ρ.span V X) / rk (ρ.span univ X) := by
    refine ⟨fun _ _ l => by gcongr; exact rk_mono (ρ.span_mono l le_rfl), by simp, div_self pos.ne', fun V V' => by grw [span_union, rk_sup_le, add_div],
      fun _ _ => by rw [rk_span_mul], fun {V V' U} a b h => ?_⟩
    have := rk_mono (ρ.span_mono (union_subset a b) (le_refl X))
    rw [span_union] at this; field_simp
    linarith [far V V' h, rk_sup_add_inf (ρ.span V X) (ρ.span V' X), mul_le_mul_of_nonneg_left le d.le]
  obtain ⟨α, _, Ψ, Q, m, q, dom, fn, size, ker⟩ := SubField.rescale le_rfl r.1 r.2 (ρ.fixed_span (A := X)) (fun e => by simp [e] at pos) c
    (ρ.on_span o) (half_pos p)
  have i {Y : L.Sub Unit} (o : On S Y) : Indep (Y.right α) Q := On.indep_compl ((On S).right o) q
  have span V : Ψ.relImage ((ρ.span V X).right α) = ρ.span V (Ψ.relImage (X.right α)) := by
    refine ρ.map_span (f := fun Y => Ψ.relImage (Y.right α)) (Lin.Sub.continuous_relImage continuous_const Lin.Sub.continuous_right) o (by simpa [relImage_bot]) (fun Y Z y z => ?_)
      (by simp [ρ.fixed_apply.1 m])
    refine le_antisymm (fun w h => ?_) (sup_le (Lin.Sub.relImage_mono le_rfl (Lin.Sub.right_mono le_sup_left)) (Lin.Sub.relImage_mono le_rfl (Lin.Sub.right_mono le_sup_right)))
    obtain ⟨x, h, rel⟩ := mem_relImage.1 h
    obtain ⟨a, ha, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 ((sup_inf_pow (i y) (i z)).le
      (Lin.Sub.mem_inf.2 ⟨right_sup (κ := α) Y Z ▸ h, dom ▸ mem_map_fst.2 ⟨_, rel⟩⟩))
    obtain ⟨v, e⟩ := mem_map_fst.1 (dom.ge ha.2)
    exact Lin.Sub.mem_sup.2 ⟨v, mem_relImage.2 ⟨a, ha.1, e⟩, w - v, mem_relImage.2 ⟨b, hb.1, by simpa using rel.sub e⟩, by simp⟩
  have rank V := rk_relImage Ψ ((ρ.span V X).right α)
  simp only [span, dom, fn, rk_inf_pow (i (ρ.on_span o)), rk_right, rk_bot] at rank
  rw [abs_le] at size
  refine ⟨Ψ.relImage (X.right α), by linarith [rank univ], fun V => ?_⟩
  have a := mul_le_mul_of_nonneg_right size.2 (near.nonneg V)
  rw [sub_mul, mul_assoc, mul_div_cancel₀ _ pos.ne'] at a
  linarith [rank V, rk_nonneg ((ρ.span V X).right α ⊓ Ψ.comap .inl), uniform _ near V, mul_le_of_le_one_right (half_pos p).le (near.le_one V),
    measureReal_mono (μ := μ) (cthickening_mono (half_le_self p.le) V)]

end GaussianFoundations.Galois.Action
end
end

-- Galois/Roots/Limit.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L Ω : Lin}

theorem exists_complete (L : Lin) [Tensor L] : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω), Nonempty (SitedFieldEmbedding L Ω) :=
  let ⟨Ω, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => L
  ⟨Ω, _, Λ.complete, ⟨Λ.diag, Λ.diag_perm⟩⟩

theorem exists_limit {I : Type} (l : Filter I) [l.NeBot] (Ω : I → Lin) [∀ i, Tensor (Ω i)] :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (lim : ∀ {ι : Type} [Finite ι], (∀ i, (Ω i).Sub ι) → Ω'.Sub ι),
      (∀ {ι : Type} [Finite ι] {X Y : ∀ i, (Ω i).Sub ι}, (∀ᶠ i in l, X i = Y i) → lim X = lim Y) ∧
      ∀ {L : Lin} [Tensor L] {F : I → SubField L} (τ : ∀ i, PartialFieldEmb (F i) (Ω i)) (N : SubField L),
        (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → ∀ᶠ i in l, F i X) →
          ∃ σ : PartialFieldEmb N Ω', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → σ X = lim fun i => τ i X := by
  classical
  let P := Families.supported Ω
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_tensor (.of l) P
  obtain ⟨Ω', _, _, ⟨j⟩⟩ := exists_complete K
  have u := Ultrafilter.of_le l
  refine ⟨Ω', _, ‹_›, fun X => j (Λ.lim (Classical.epsilon fun Y => P Y ∧ ∀ᶠ i in l, Y i = X i)), fun h => ?_, fun {L _ F} τ N h => ?_⟩
  · dsimp only; congr! 5; exact eventually_congr (h.mono fun i e => by rw [e])
  have (ι : Type) [Finite ι] (X : L.Sub ι) (x : N X) : ∃ Y : ∀ i, (Ω i).Sub ι, P Y ∧ ∀ᶠ i in l, Y i = τ i X :=
    ⟨fun i => if F i X then τ i X else ⊥, (exists_on X).imp fun S o => ⟨o.1, fun i => by
      dsimp only; split; exacts [(τ i).on ‹_› o.2, Class.bot _]⟩, (h x).mono fun i m => by simp [m]⟩
  obtain ⟨t, e, ht⟩ : ∃ t : ∀ {ι : Type} [Finite ι], L.Sub ι → ∀ i, (Ω i).Sub ι,
      (∀ {ι : Type} [Finite ι] (X : L.Sub ι), t X = Classical.epsilon fun Y => P Y ∧ ∀ᶠ i in l, Y i = τ i X) ∧
        ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → P (t X) ∧ ∀ᶠ i in Ultrafilter.of l, t X i = τ i X ∧ F i X :=
    ⟨_, fun _ => rfl, fun x => let s := Classical.epsilon_spec (this _ _ x); ⟨s.1, u (s.2.and (h x))⟩⟩
  refine ⟨j.compPartialFieldEmb ⟨⟨⟨fun X => Λ.lim (t X), fun x y => ?_, fun f X x => ?_, fun f X x => ?_⟩, fun x => ?_⟩, fun g X x => ?_⟩,
    fun _ => congrArg (j <| Λ.lim ·) (e _)⟩
  · rw [← Λ.lim_inf (ht x).1 (ht y).1]
    refine Λ.lim_congr (ht (N.inf x y)).1 (P.inf (ht x).1 (ht y).1) ?_
    filter_upwards [(ht x).2, (ht y).2, (ht (N.inf x y)).2] with i a b c; rw [a.1, b.1, c.1, (τ i).map_inf a.2 b.2]
  · rw [← Λ.lim_map f (ht x).1]
    refine Λ.lim_congr (ht (N.map x)).1 (P.map (ht x).1) ?_
    filter_upwards [(ht x).2, (ht (N.map (f := f) x)).2] with i a c; rw [a.1, c.1, (τ i).map_map f a.2]
  · rw [← Λ.lim_comap f (ht x).1]
    refine Λ.lim_congr (ht (N.comap x)).1 (P.comap (ht x).1) ?_
    filter_upwards [(ht x).2, (ht (N.comap (f := f) x)).2] with i a c; rw [a.1, c.1, (τ i).map_comap f a.2]
  · exact tendsto_nhds_unique (Λ.tendsto_rk (ht x).1) (tendsto_nhds_of_eventually_eq ((ht x).2.mono fun i a => by rw [a.1, (τ i).rk_eq a.2]))
  · refine (Λ.lim_congr (ht (N.perm_mem g x)).1 (P.perm_mem g (ht x).1) ?_).trans (Λ.lim_perm g (ht x).1)
    filter_upwards [(ht x).2, (ht (N.perm_mem g x)).2] with i a c; rw [a.1, c.1, (τ i).map_perm g a.2]

variable [Ranked L] [Ranked Ω]

theorem exists_emb_of_sup (φ : ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι) (r : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), rk (φ X) = rk X)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y}, X ≤ comap f Y → φ X ≤ (φ Y).comap f)
    (sup : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ (X ⊔ Y) = φ X ⊔ φ Y) : ∃ ψ : Emb L Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ X = φ X := by
  let ψ : Lax L Ω := ⟨φ, rk_eq_card.1 (by simp [r]), rk_eq_zero.1 (by rw [r, rk_bot]), le⟩
  have inf {ι : Type} [Finite ι] (X Y : L.Sub ι) : ψ (X ⊓ Y) = ψ X ⊓ ψ Y := eq_of_le_of_rk_le (ψ.inf_le X Y) (by
    have := rk_sup_add_inf (φ X) (φ Y)
    simp only [← sup, r, ψ] at this ⊢; linarith [rk_sup_add_inf X Y])
  refine ⟨⟨.mk' (fun X => ψ X) inf (fun f X => le_antisymm (fun y m => ?_) (ψ.map_le ..)) fun f X => (ψ.comap_le ..).antisymm fun x m => ?_, r⟩,
    fun _ => rfl⟩
  · have := ψ.le_comap (f := .inr) (Y := X.prod ⊥ ⊔ ker (f.comp .fst - .snd)) (by
      rintro _ ⟨x, h, rfl⟩; exact mem_sup_iff_sub.2 ⟨Sum.elim (-x) 0, by simpa using h, by simp⟩) m
    obtain ⟨a, h, k⟩ := mem_sup_iff_sub.1 ((sup _ _).le this)
    replace h := (ψ.map_prod X ⊥).le h; replace k := ψ.comap_le _ _ k
    simp [funext_iff] at h
    exact ⟨_, neg_mem h.1, by simpa [h.2, sub_eq_zero, Mat.app_fun_neg] using k⟩
  · have a := ψ.le_comap (f := .pair 1 f) (X := ⊤) (Y := ker (f.comp .fst - .snd)) (fun _ _ => by simp) (x := x) (by simp)
    have b : (Mat.pair (.pull id) f).app x ∈ ψ (.prod ⊤ X) := by simpa using m
    simpa using ψ.le_comap (f := .fst) (Y := X.comap f) (fun _ => by simp +contextual [sub_eq_zero]) ((inf _ _).ge ⟨a, b⟩)

theorem exists_pEmb_of_sup {P : Class L} (φ : ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι)
    (r : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → rk (φ X) = rk X)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y}, P X → P Y → X ≤ comap f Y → φ X ≤ (φ Y).comap f)
    (sup : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → φ (X ⊔ Y) = φ X ⊔ φ Y) :
    ∃ ψ : PartialRankEmbedding P Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → ψ X = φ X := by
  obtain ⟨ψ, e⟩ := exists_emb_of_sup (fun X => φ (P.incl X)) (fun X => r (P.incl_mem X)) (fun h => le (P.incl_mem _) (P.incl_mem _) h)
    fun X Y => by simp [sup]
  exact ⟨ψ.compPEmb P.retractEmb, fun x => by simp [e, x]⟩

end GaussianFoundations.Galois
end
end

