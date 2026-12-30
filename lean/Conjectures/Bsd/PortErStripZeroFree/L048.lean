import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L031
import Conjectures.Bsd.PortErStripZeroFree.L041

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- MovingDivisors/Kernel.lean
section
noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z} {P : Class L}
  [i : c.IsSubfield P] {F : c.Point → L.Sheaf ι} {X Y : c.Point → L.Sub ι} {J J' : c.Point → L.Place → ℝ}

theorem exists_of_tendsto {f : ℕ → c.Point → ℝ} {g : c.Point → ℝ} (h : ∀ n, ∃ r, ∀ᶠ y in c.generic, f n y = r)
    (t : ∀ᶠ y in c.generic, Tendsto (f · y) atTop (𝓝 (g y))) : ∃ r, ∀ᶠ y in c.generic, g y = r := by
  choose r e using h
  exact ⟨limUnder atTop r, ((eventually_countable_forall.2 e).and t).mono fun y h => (h.2.congr h.1).limUnder_eq.symm⟩

variable (c P) in
def IsValue (X : c.Point → L.Sub ι) : Prop := ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = X y

namespace IsValue

theorem comap : c.IsValue P X → ∀ f : Mat κ ι, c.IsValue P fun y => (X y).comap f := fun ⟨K, p, e⟩ f =>
  ⟨K.comap f, P.comap p, (e.and (c.eventually_dom (i.alg p))).mono fun y h => by simp [h]⟩

theorem exists_eventually_exc_eq : c.IsValue P X → c.IsValue P Y → ∃ r, ∀ᶠ y in c.generic, exc (X y) (Y y) = r := fun ⟨K, p, e⟩ ⟨K', p', e'⟩ =>
  ⟨exc K K', by filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'; simp [← e, ← e', d, d']⟩

theorem exists_rk : c.IsValue P X → ∃ r, ∀ᶠ y in c.generic, rk (X y) = r := fun h => by simpa using h.exists_eventually_exc_eq (Y := fun _ => ⊥) ⟨⊥, by simp⟩

theorem of_tendsto {Y : ℕ → c.Point → L.Sub ι} (h : ∀ n, c.IsValue P (Y n)) (t : ∀ᶠ y in c.generic, Tendsto (Y · y) atTop (𝓝 (X y))) :
    c.IsValue P X := by
  choose K p e using h
  have d := eventually_countable_forall.2 fun n => c.eventually_dom (i.alg (p n))
  replace t := ((eventually_countable_forall.2 e).and t).mono fun y h => h.2.congr fun n => (h.1 n).symm
  obtain ⟨K', l⟩ := cauchySeq_tendsto_of_complete (u := K) <| by
    obtain ⟨y, d, t⟩ := (d.and t).exists
    simpa only [Metric.cauchySeq_iff, y.emb.dist_eq (d _) (d _)] using t.cauchySeq
  have p' := i.copious.closed.of_tendsto l (.of_forall p)
  refine ⟨K', p', ?_⟩
  filter_upwards [d, t, c.eventually_dom (i.alg p')] with y d t d' using tendsto_nhds_unique ((y.emb.tendsto_iff (.of_forall d) d').2 l) t

end IsValue

namespace MovingIn

theorem isValue (h : c.MovingIn P F) (σ : Sections c.C c.A) (l : ∀ᶠ y in c.generic, Lies σ.sitesᶜ (F y)) (k) :
    c.IsValue P fun y => σ.Γ k (F y) := by
  obtain ⟨μ, _, f, Y, B, r, b, p, o, u, e⟩ := h.exists_off σ.countable l
  refine .of_tendsto (Y := fun n y => ((σ.Γ (n + k) (sheaf (Y ⊓ y B))).map (f.right _)).comap ((Mat.widen (k.le_add_left n)).left ι))
    (fun n => ?_) (e.mono fun y e => ?_)
  · have g := σ.const_Γ (n + k) (sheaf Y)
    refine ⟨((σ.Γ (n + k) (sheaf Y) ⊓ B.right _).map (f.right _)).comap ((Mat.widen (k.le_add_left n)).left ι),
      P.comap (P.map (P.inf (i.const g) (P.right p))), ?_⟩
    filter_upwards [c.eventually_dom (i.alg p), c.eventually_dom (c.alg_of_const g)] with y d d'
    rw [sheaf_inf b (y.isBundle_point_apply B), σ.Γ_inf_const (σ.dom_sheaf r o) (y.const B) (y.on u)]
    simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_comap, PHom.map_map, PHom.map_inf, PHom.map_right, y.map_const g]
  · have d := σ.dom_sheaf (c.Reg.inf r (c.C.regular_const (y.const B))) ((On _).inf o (y.on u))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((σ.tendsto_excess_sections_map f d).comp (tendsto_add_atTop_nat k)))
    rw [← σ.comap_widen (k.le_add_left n), e]
    exact (dist_comap_le ..).trans (by simp [dist_eq_excess_add_excess, excess_eq_zero₂.2 (σ.map_Γ_le f d)])

omit i in
theorem exists_sections (h : c.MovingIn P F) : ∃ σ : Sections c.C c.A, ∀ᶠ y in c.generic, σ.Dom (F y) := by
  obtain ⟨S, n, l⟩ := h.exists_lies
  obtain ⟨g, d⟩ := c.σ.exists_copy n
  exact ⟨c.σ.copy g, (h.auxiliaryTransform.and l).mono fun y h => Sections.dom_of_lies _ h.1 h.2 d⟩

theorem exists_rk_height (h : c.MovingIn P F) :
    (∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r) ∧ ∃ r, ∀ᶠ y in c.generic, height (F y) = r := by
  obtain ⟨σ, d⟩ := h.exists_sections
  choose a e using fun k => (h.isValue σ (d.mono fun _ => And.right) k).exists_rk
  replace e k := ((e k).and d).mono fun y h => (σ.rk_Γ_eq h.2).symm.trans h.1
  have t y := (tendsto_H1 (bot_le (a := F y))).comp tendsto_natCast_atTop_atTop
  obtain ⟨r, h⟩ : ∃ r, ∀ᶠ y in c.generic, rk (sat (F y)) = r :=
    exists_of_tendsto (f := fun k y => rk (sat (F y)) + (H1 ⊥ (F y) (k + 1 : ℕ) - H1 ⊥ (F y) k))
      (fun k => ⟨a (k + 1) - a k, ((e k).and (e (k + 1))).mono fun y h => by push_cast at *; linarith⟩)
      (.of_forall fun y => by simpa using (((t y).comp (tendsto_add_atTop_nat 1)).sub (t y)).const_add (rk (sat (F y))))
  exact ⟨⟨r, h⟩, exists_of_tendsto (f := fun k y => height (F y) - H1 ⊥ (F y) k)
    (fun k => ⟨k * r - a k, ((e k).and h).mono fun y h => by grind⟩) (.of_forall fun y => by simpa using (t y).const_sub (height (F y)))⟩

theorem tr : c.MovingIn P F → ∀ u : Z, c.MovingIn c.Alg fun y => F (u • y) := fun ⟨κ, _, f, Y, _, r, b, p, e⟩ u =>
  ⟨κ, _, f, Y, _, r, b, c.alg_tr u (i.alg p), (c.tendsto_smul u).eventually e⟩

theorem movingDiv_quantile [RegularDivisors L] {t} (h : c.MovingIn P F) (l : ∀ᶠ y in c.generic, sheafCorank (F y) < t) :
    c.MovingDivIn P fun y => Places.quantile (F y) t := by
  have unit {I : c.Point → L.Sheaf Unit} {t} (h : c.MovingIn P I) (l : ∀ᶠ y in c.generic, sheafCorank (I y) < t) :
      c.MovingDivIn P fun y => Places.quantile (I y) t := by
    obtain ⟨S, n, o⟩ := h.exists_lies
    obtain ⟨g, d, -⟩ := exists_copies ℕ Set.countable_empty n n (Set.empty_disjoint S)
    obtain ⟨k, e⟩ := RegularDivisors.sorted (L := L) t
    exact ⟨_, fun m => .sorted (fun a => h.move (g a)) m (k m), (l.and o).mono fun y h =>
      e _ g h.1 fun m => ⟨(g · '' S), fun a _ => Lies.image h.2 _, fun _ _ _ l => d.pairwise l.ne⟩⟩
  cases isEmpty_or_nonempty ι
  · refine (MovingDivIn.const c.C.regularLaws.zero).congr (l.mono fun y l => .of_forall fun v => ?_)
    exact (quantile_le le_rfl ((tail_le_card ..).trans (by simpa using (sheafCorank_nonneg _).trans l.le))).antisymm (quantile_nonneg ..)
  obtain ⟨S, n, o⟩ := h.exists_lies
  obtain ⟨Φ, p, k, u⟩ := c.C.ample.exists_packing ι n
  have a := o.mono fun y o => Lies.apart_compl o (lies_sheaf u)
  have m : c.MovingIn P fun _ => sheaf Φ := .const (c.C.sheaves_const k)
  refine (unit (I := fun y => pack (sheaf Φ) (F y)) (t := t / Nat.card ι) ?_ ((a.and l).mono fun y h => ?_)).congr
    (a.mono fun y a => by rw [p.quantile_pack (c.C.neutral k) a])
  · first | exact (m.inf (h.comap _)).map _ | exact ((h.comap _).inf m).map _
  · rw [p.corank_pack_sheaf (c.C.neutral k) h.1]; exact div_lt_div_of_pos_right h.2 (Nat.cast_pos.2 Nat.card_pos)

end MovingIn

namespace MovingDivIn

theorem tr : c.MovingDivIn P J → ∀ u : Z, c.MovingDivIn c.Alg fun y => J (u • y) := fun ⟨_, m, t⟩ u =>
  ⟨_, fun n => (m n).tr u, (c.tendsto_smul u).eventually t⟩

variable [RegularDivisors L]

theorem isValue (h : c.MovingDivIn P J) (σ : Sections c.C c.A) (k) : c.IsValue P fun y => σ.van k (J y) := by
  obtain ⟨I, m, t⟩ := h
  obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
  obtain ⟨g, d⟩ := Site.exists_disjoint s σ.countable
  replace l := l.mono fun _ l n => Lies.compl (Lies.image (l n) g) d
  suffices c.IsValue P fun y => (σ.van k (J y)).left Unit by convert this.comap (.pull Prod.fst); apply GaussianFoundations.Lin.Sub.ext; intro; simp
  refine .of_tendsto (fun n => ((m n).move g).isValue σ (l.mono fun _ l => l n) k) ?_
  filter_upwards [t, l, eventually_countable_forall.2 fun n => ((m n).move g).auxiliaryTransform] with y t l s
  exact σ.vanLaws.tendsto (fun n => ⟨s n, l n⟩) (t.copy g) k

theorem exists_dist (h : c.MovingDivIn P J) (h' : c.MovingDivIn P J') : ∃ r, ∀ᶠ y in c.generic, ∫ v, |J y v - J' y v| = r := by
  refine exists_of_tendsto (f := fun k y => dist (c.σ.van k (J y)) (c.σ.van k (J' y))) (fun k => ?_)
    ((h.regular.and h'.regular).mono fun y h => tendsto_nhds_of_eventually_eq (c.σ.eventually_dist_van h.1 h.2))
  obtain ⟨a, e⟩ := (h.isValue c.σ k).exists_eventually_exc_eq (h'.isValue c.σ k)
  obtain ⟨b, e'⟩ := (h'.isValue c.σ k).exists_eventually_exc_eq (h.isValue c.σ k)
  exact ⟨a + b, EventuallyEq.add e e'⟩

theorem exists_integral (h : c.MovingDivIn P J) : ∃ r, ∀ᶠ y in c.generic, ∫ v, J y v = r :=
  (h.exists_dist (.const c.C.regularLaws.zero)).imp fun r e => (e.and h.regular).mono fun y h =>
    .trans (integral_congr_ae (h.2.nonneg.mono fun v (h : 0 ≤ J y v) => by simp [abs_of_nonneg h])) h.1

theorem exists_lenMod (h : c.MovingDivIn P J) (m : c.MovingIn P F) : ∃ r, ∀ᶠ y in c.generic, lenMod (J y) (F y) = r := by
  obtain ⟨σ, d⟩ := m.exists_sections
  refine exists_of_tendsto (f := fun k y => exc (σ.Γ k (F y)) ((σ.van k (J y)).left ι)) (fun k => ?_) ((d.and h.regular).mono fun y ⟨d, r⟩ => ?_)
  · obtain ⟨K, p, e⟩ := h.isValue σ k
    exact (m.isValue σ (d.mono fun _ => And.right) k).exists_eventually_exc_eq
      ⟨K.left ι, P.left p, (e.and (c.eventually_dom (i.alg p))).mono fun y h => by simp [h]⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun k => sub_le_iff_le_add.2 (σ.vanLaws.lenMod_le d r k))
      (σ.vanLaws.excess_le_lenMod d r)
    simpa [sub_eq_add_neg] using ((tendsto_H1 (bot_le (a := F y))).comp
      (tendsto_atTop_add_const_right _ (-∫ v, J y v) tendsto_natCast_atTop_atTop)).const_sub (lenMod (J y) (F y))

theorem of_tendsto {D : ℕ → c.Point → L.Place → ℝ} (h : ∀ n, c.MovingDivIn P (D n))
    (t : ∀ᶠ y in c.generic, c.Regular (J y) ∧ Tendsto (fun n => ∫ v, |D n y v - J y v|) atTop (𝓝 0)) : c.MovingDivIn P J := by
  have near (n : ℕ) : ∃ I, c.MovingIn P I ∧ ∀ᶠ y in c.generic, Integrable (D n y) ∧ err (D n y) (I y) ≤ 1 / (n + 1) := by
    have ⟨I, m, t⟩ := h n
    have steady k : ∃ r, ∀ᶠ y in c.generic, err (D n y) (I k y) = r := by
      obtain ⟨⟨a, ea⟩, b, eb⟩ := (m k).exists_rk_height
      obtain ⟨l, el⟩ := (h n).exists_lenMod (m k)
      obtain ⟨d, ed⟩ := (h n).exists_integral
      exact ⟨1 - a + l + |b - d|, by filter_upwards [ea, eb, el, ed] with y ea eb el ed; rw [err, sheafCorank_unit, ea, eb, el, ed]⟩
    choose r e using steady
    obtain ⟨y, t', e'⟩ := (t.and (eventually_countable_forall.2 e)).exists
    obtain ⟨k, l⟩ := (t'.err.eventually_le_const (Nat.one_div_pos_of_nat (n := n))).exists
    exact ⟨I k, m k, (t.and (e k)).mono fun y h => ⟨h.1.1, by rwa [h.2, ← e']⟩⟩
  choose I m e using near
  refine ⟨I, m, (t.and (eventually_countable_forall.2 e)).mono fun y ⟨⟨r, t⟩, e⟩ => tendsTo_iff_err.2 ⟨r.integrable, r.nonneg, ?_⟩⟩
  refine squeeze_zero (by simp) (fun n => (err_le r.integrable (e n).1 _).trans (add_le_add (e n).2 le_rfl)) ?_
  simpa [abs_sub_comm] using tendsto_one_div_add_atTop_nhds_zero_nat.add (t.const_mul 2)

end MovingDivIn
end GaussianFoundations.Curve
end
end

-- MovingDivisors/Construction.lean
section
noncomputable section
namespace GaussianFoundations.Curve.Build
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) {J : c.Point → L.Place → ℝ}

theorem exists_divisor (K : ∀ k, L.Sub (Fin k)) : ∃ J, (0 ≤ J ∧ Measurable J ∧ c.Regular J) ∧
    ∀ J', c.Regular J' → (∀ k, K k = c.σ.van k J') → J =ᵐ[volume] J' := by
  by_cases h : ∃ J, c.Regular J ∧ ∀ k, K k = c.σ.van k J
  · obtain ⟨J, r, e⟩ := h
    obtain ⟨M, m, p, a⟩ := r.integrable.aemeasurable.exists_measurable_nonneg r.nonneg
    exact ⟨M, ⟨p, m, c.C.regularLaws.congr r a⟩, fun J' r' e' => a.symm.trans (c.σ.ae_eq_of_van r r' fun k => (e k).symm.trans (e' k))⟩
  · exact ⟨0, ⟨le_rfl, measurable_const, c.C.regularLaws.zero⟩, fun J r e => (h ⟨J, r, e⟩).elim⟩

def germs : AddSubmonoid (Germ (c.generic.curry (ae (volume : Measure L.Place))) ℝ) :=
  { carrier := {g | ∃ J, c.MovingDivIn c.Alg J ∧ ↑(Function.uncurry J) = g}
    zero_mem' := ⟨_, .const c.C.regularLaws.zero, rfl⟩, add_mem' := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.add h', rfl⟩ }

variable {c}

scoped instance : Lattice (germs c) := Subtype.lattice (by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.sup h', rfl⟩)
  (by rintro _ _ ⟨_, h, rfl⟩ ⟨_, h', rfl⟩; exact ⟨_, h.inf h', rfl⟩)

variable (D D' : germs c)

def kernel (k : ℕ) : L.Sub (Fin k) := (D.2.choose_spec.1.isValue c.σ k).choose
def rule (y : c.Point) : L.Place → ℝ := (exists_divisor c fun k => y (kernel D k)).choose

theorem alg_kernel (k) : c.Alg (kernel D k) := (D.2.choose_spec.1.isValue c.σ k).choose_spec.1

theorem rule_spec : ∀ᶠ y in c.generic, rule D y =ᵐ[volume] D.2.choose y ∧ ∀ k, y (kernel D k) = c.σ.van k (rule D y) := by
  have m := D.2.choose_spec.1
  filter_upwards [m.regular, eventually_countable_forall.2 fun k => (m.isValue c.σ k).choose_spec.2] with y r e
  have a := (exists_divisor c fun k => y (kernel D k)).choose_spec.2 _ r e
  exact ⟨a, fun k => (e k).trans (c.σ.vanLaws.congr a.symm k)⟩

theorem moving : c.MovingDivIn c.Alg (rule D) := D.2.choose_spec.1.congr ((rule_spec D).mono fun _ => And.left)

theorem germ_rule : D.1 = ↑(Function.uncurry (rule D)) :=
  .symm (.trans (Germ.coe_eq.2 (eventually_curry_iff.2 ((rule_spec D).mono fun _ => And.left))) D.2.choose_spec.2)

theorem rule_eq_iff : (∀ᶠ y in c.generic, rule D y =ᵐ[volume] J y) ↔ D.1 = ↑(Function.uncurry J) := by rw [germ_rule D, Germ.coe_eq]; rfl

def mk (h : c.MovingDivIn c.Alg J) : germs c := ⟨_, J, h, rfl⟩

theorem rule_mk (h : c.MovingDivIn c.Alg J) : ∀ᶠ y in c.generic, rule (mk h) y =ᵐ[volume] J y := (rule_eq_iff _).2 rfl

theorem regular (y) : c.Regular (rule D y) := (exists_divisor c _).choose_spec.1.2.2

theorem kernel_tr (u : Z) (k) : kernel (mk ((moving D).tr u)) k = c.tr u (kernel D k) := by
  have m := (moving D).tr u
  obtain ⟨y, e, a, b, d, d'⟩ := ((rule_mk m).and ((rule_spec (mk m)).and ((c.eventually_smul (rule_spec D)).and
    ((c.eventually_dom (alg_kernel (mk m) k)).and (c.eventually_dom (alg_kernel D k)))))).exists
  rw [← y.emb.eq_iff d (y.dom_tr u d'), a.2, c.σ.vanLaws.congr e, ← (b u).2]; rfl

def distance : ℝ := ((moving D).exists_dist (moving D')).choose

theorem distance_eq : ∀ᶠ y in c.generic, distance D D' = ∫ v, |rule D y v - rule D' y v| :=
  ((moving D).exists_dist (moving D')).choose_spec.mono fun _ => .symm

theorem integrable (y) : Integrable fun v => |rule D y v - rule D' y v| := ((regular D y).integrable.sub (regular D' y).integrable).abs

scoped instance : MetricSpace (germs c) where
  dist := distance
  dist_self D := by simpa using distance_eq D D
  dist_comm D D' := by
    obtain ⟨y, a, b⟩ := ((distance_eq D D').and (distance_eq D' D)).exists
    simp only [a, b, abs_sub_comm]
  dist_triangle D E D' := by
    obtain ⟨y, a, b, e⟩ := ((distance_eq D D').and ((distance_eq D E).and (distance_eq E D'))).exists
    rw [a, b, e, ← integral_add (integrable _ _ y) (integrable _ _ y)]
    exact integral_mono (integrable _ _ y) ((integrable _ _ y).add (integrable _ _ y)) fun v => abs_sub_le ..
  eq_of_dist_eq_zero {D D'} z := Subtype.ext <| by
    rw [germ_rule D', ← rule_eq_iff]
    filter_upwards [distance_eq D D'] with y e
    exact ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (integrable _ _ y)).1 (e.symm.trans z)).mono (by simp [sub_eq_zero])

scoped instance : CompleteSpace (germs c) := Metric.complete_of_cauchySeq_tendsto fun D cauchy => by
  obtain ⟨J, t⟩ := ((eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => distance_eq (D m) (D n)).mono
    fun y => Constants.Regular.exists_limit (fun n => regular (D n) y) cauchy).choice
  have m := MovingDivIn.of_tendsto (fun n => moving (D n)) t
  obtain ⟨y, t, e, d⟩ := (t.and ((rule_mk m).and (eventually_countable_forall.2 fun n => distance_eq (D n) (mk m)))).exists
  exact ⟨mk m, tendsto_iff_dist_tendsto_zero.2 (t.2.congr fun n => .trans (integral_congr_ae (e.mono fun v e => by simp only [e])) (d n).symm)⟩

theorem rule_add : ∀ᶠ y in c.generic, rule (D + D') y =ᵐ[volume] rule D y + rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· + ·) (germ_rule D) (germ_rule D')
theorem rule_sup : ∀ᶠ y in c.generic, rule (D ⊔ D') y =ᵐ[volume] rule D y ⊔ rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· ⊔ ·) (germ_rule D) (germ_rule D')
theorem rule_inf : ∀ᶠ y in c.generic, rule (D ⊓ D') y =ᵐ[volume] rule D y ⊓ rule D' y := by
  rw [rule_eq_iff]; exact congrArg₂ (· ⊓ ·) (germ_rule D) (germ_rule D')

theorem rule_tr (u : Z) (y) : rule (mk ((moving D).tr u)) y = rule D (u • y) :=
  have e : (fun k => y (kernel (mk ((moving D).tr u)) k)) = fun k => (u • y) (kernel D k) := funext fun k => congrArg (y ·) (kernel_tr D u k)
  (congrArg (fun K => (exists_divisor c K).choose) e :)

theorem small : Small.{0} (germs c) := small_of_injective (f := kernel) fun D D' e => Subtype.ext <| by
  have : rule D = rule D' := funext fun y => (congrArg (fun K : ∀ k, L.Sub (Fin k) => (exists_divisor c fun k => y (K k)).choose) e :)
  rw [germ_rule D, germ_rule D', this]

variable (c) in
theorem nonempty : Nonempty (MovingDivisors c) := by
  obtain ⟨T, ⟨e⟩⟩ := small (c := c)
  replace e := e.symm
  let _ := e.lattice; let _ := e.addCommMonoid; let _ := MetricSpace.induced e e.injective inferInstance
  have := (IsometryEquiv.mk e fun _ _ => rfl).completeSpace
  let _ : c.Divisors := { Div := T, order D := rule (e D), K D := kernel (e D), tr D u := e.symm (mk ((moving (e D)).tr u)) }
  have back {p : germs c → Prop} {D} (h : p D) : p (e (e.symm D)) := by rwa [e.apply_symm_apply]
  exact ⟨{
    exists_kernel := MovingIn.isValue
    exists_rk h := h.exists_rk_height.1
    exists_height h := h.exists_rk_height.2
    exists_lenMod h D := (moving (e D)).exists_lenMod h
    quantile := MovingIn.movingDiv_quantile
    coe_of {P i J} m := by
      unfold Div.of; split
      next h => exact h.choose_spec
      next h => exact (h ⟨_, back (p := fun D => ∀ᶠ y in c.generic, rule D y =ᵐ[volume] J y) (rule_mk (m.mono i.alg))⟩).elim
    moving D := moving (e D)
    nonneg D y := (exists_divisor c _).choose_spec.1.1
    measurable D y := (exists_divisor c _).choose_spec.1.2.1
    regular D := regular (e D)
    alg_K D := alg_kernel (e D)
    good D := ((eventually_countable_forall.2 fun k => c.eventually_dom (alg_kernel (e D) k)).and (rule_spec (e D))).mono fun _ h => ⟨h.1, h.2.2⟩
    coe_eq D y J := (exists_divisor c _).choose_spec.2 J
    coe_add D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y + D' y) (rule_add (e D) (e D'))
    coe_sup D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y ⊔ D' y) (rule_sup (e D) (e D'))
    coe_inf D D' := back (p := fun E => ∀ᶠ y in c.generic, rule E y =ᵐ[volume] D y ⊓ D' y) (rule_inf (e D) (e D'))
    dist_eq D D' := distance_eq (e D) (e D')
    coe_tr D u y := back (p := fun E => rule E y = D (u • y)) (rule_tr (e D) u y)
    K_tr D u k := back (p := fun E => kernel E k = c.tr u (D.K k)) (kernel_tr (e D) u k) }⟩

end GaussianFoundations.Curve.Build
end
end

-- MovingDivisors/Parts.lean
section
noncomputable section
namespace GaussianFoundations.Curve
end GaussianFoundations.Curve
section
open GaussianFoundations GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set TopologicalSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {S : Set Z}

theorem GaussianFoundations.tendsto_integral_abs_sub {α : Type*} [MeasureSpace α] {f : ℕ → α → ℝ} {g b : α → ℝ} (i : ∀ n, Integrable (f n))
    (j : Integrable g) (k : Integrable b) (l : ∀ n, ∀ᵐ v, |f n v - g v| ≤ b v) (t : ∀ᵐ v, ∀ᶠ n in atTop, f n v = g v) :
    Tendsto (fun n => ∫ v, |f n v - g v|) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (F := fun n v => |f n v - g v|) (f := fun _ => 0) b (fun n => ((i n).sub j).abs.1) k
    (by simpa using l) (t.mono fun v h => tendsto_nhds_of_eventually_eq (h.mono fun n h => by simp [h]))

theorem GaussianFoundations.eventually_le_nat_mul {b : ℝ} (p : 0 < b) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n * b :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop a

namespace GaussianFoundations.Curve.Div
end GaussianFoundations.Curve.Div
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.Div

structure GaussianFoundations.Curve.Div.Cuts (D : c.Div) (E : c.Point → Set L.Place) : Prop where
  measurable (y) : MeasurableSet (E y)
  moving : c.MovingDivIn c.Alg fun y => (E y).indicator (D y)

namespace GaussianFoundations.Curve.Div.Cuts
end GaussianFoundations.Curve.Div.Cuts
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.Div GaussianFoundations.Curve.Div.Cuts
variable {D : c.Div} {E E' : c.Point → Set L.Place} {U : ℕ → c.Point → Set L.Place}

theorem GaussianFoundations.Curve.Div.Cuts.union (h : D.Cuts E) (h' : D.Cuts E') : D.Cuts fun y => E y ∪ E' y :=
  ⟨fun y => (h.1 y).union (h'.1 y), (h.2.sup h'.2).congr (.of_forall fun y => .of_forall fun v => by
    by_cases v ∈ E y <;> by_cases v ∈ E' y <;> simp [*])⟩

theorem GaussianFoundations.Curve.Div.Cuts.inter (h : D.Cuts E) (h' : D.Cuts E') : D.Cuts fun y => E y ∩ E' y :=
  ⟨fun y => (h.1 y).inter (h'.1 y), (h.2.inf h'.2).congr (.of_forall fun y => .of_forall fun v => by
    by_cases v ∈ E y <;> by_cases v ∈ E' y <;> simp [*])⟩

theorem GaussianFoundations.Curve.Div.Cuts.of_limit {J : ℕ → c.Point → L.Place → ℝ} (m : ∀ y, MeasurableSet (E y)) (h : ∀ n, c.MovingDivIn c.Alg (J n))
    (l : ∀ n y v, J n y v ∈ Icc 0 (D y v)) (t : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ᶠ n in atTop, J n y v = (E y).indicator (D y) v) : D.Cuts E := by
  refine ⟨m, .of_tendsto h ?_⟩
  filter_upwards [t, eventually_countable_forall.2 fun n => (h n).regular] with y t r
  have i := (D.integrable y).indicator (m y)
  replace t := tendsto_integral_abs_sub (fun n => (r n).integrable) i (D.integrable y)
    (fun n => .of_forall fun v => by have := l n y v; by_cases h : v ∈ E y <;> simp [h] <;> grind) t
  refine ⟨c.C.regularLaws.closed i fun ε p => ?_, t⟩
  obtain ⟨n, l⟩ := (t.eventually_lt_const p).exists
  exact ⟨_, r n, by simpa only [abs_sub_comm] using l⟩

private theorem GaussianFoundations.Curve.Div.Cuts.of_sets (m : ∀ y, MeasurableSet (E y)) (h : ∀ n, D.Cuts (U n)) (t : ∀ y v, ∀ᶠ n in atTop, v ∈ U n y ↔ v ∈ E y) : D.Cuts E :=
  of_limit m (fun n => (h n).2) (fun n y v => by by_cases h : v ∈ U n y <;> simp [h])
    (.of_forall fun y => .of_forall fun v => (t y v).mono fun n h => indicator_eq_indicator h rfl)

theorem GaussianFoundations.Curve.Div.Cuts.biInter (h : ∀ n, D.Cuts (U n)) (n) : D.Cuts fun y => ⋂ i ≤ n, U i y := by
  induction n with
  | zero => simpa using h 0
  | succ n ih => simpa only [biInter_le_succ] using ih.inter (h (n + 1))

theorem GaussianFoundations.Curve.Div.Cuts.iInter (h : ∀ n, D.Cuts (U n)) : D.Cuts fun y => ⋂ n, U n y :=
  of_sets (fun y => .iInter fun n => (h n).1 y) (biInter h) fun y v => by
    by_cases! a : ∀ n, v ∈ U n y
    · simp [a]
    · obtain ⟨k, a⟩ := a; exact (eventually_ge_atTop k).mono fun n l => by simp only [mem_iInter]; grind

theorem GaussianFoundations.Curve.Div.Cuts.iUnion (h : ∀ n, D.Cuts (U n)) : D.Cuts fun y => ⋃ n, U n y := by
  refine of_sets (U := fun n y => ⋃ i ≤ n, U i y) (fun y => .iUnion fun n => (h n).1 y) (fun n => ?_) fun y v => ?_
  · induction n with
    | zero => simpa using h 0
    | succ n ih => simpa only [biUnion_le_succ] using ih.union (h (n + 1))
  by_cases! a : ∀ n, v ∉ U n y
  · simp [a]
  · obtain ⟨k, a⟩ := a; exact (eventually_ge_atTop k).mono fun n l => by simp only [mem_iUnion]; grind

end

variable (D : c.Div)

theorem GaussianFoundations.Curve.Div.cuts_near {r} (l : r < c.gap) (z z') : D.Cuts fun y => {v | dist (val v (c.A z)) (val v (y (c.A z'))) < r} := by
  refine .of_limit (J := fun n y => D y ⊓ (n • c.N r z z') y) (fun y => (isOpen_lt (continuous_dist_val _ _) continuous_const).measurableSet)
    (fun n => D.moving.inf (moving _)) (by simp) ?_
  filter_upwards [c.N_pos l z z', eventually_countable_forall.2 fun n => coe_nsmul n (c.N r z z')] with y pos e
  filter_upwards [pos, ae_all_iff.2 e] with v pos e
  simp only [Pi.inf_apply, e, indicator_apply, mem_ofPred, ← pos]
  obtain h | h := ((c.N r z z').nonneg y v).eq_or_lt
  · simp [← h]
  · exact (eventually_le_nat_mul h (D y v)).mono fun n l => by simpa [h]

theorem GaussianFoundations.Curve.Div.cuts_compact (h : IsCompact S) : D.Cuts (·.Ω S) := by
  obtain rfl | n := S.eq_empty_or_nonempty
  · exact ⟨by simp, (MovingDivIn.const c.C.regularLaws.zero).congr (by simp [Pi.zero_def])⟩
  have := n.to_subtype
  obtain ⟨r, -, pos, t⟩ := exists_seq_strictAnti_tendsto' c.gap_pos
  obtain ⟨z, dz⟩ := exists_dense_seq Z
  obtain ⟨s, ds⟩ := exists_dense_seq S
  convert Cuts.iInter fun n => .iUnion fun j => .biInter (fun i => D.cuts_near (pos n).2 (z i) (z i * s j)) n with y
  ext v; simp only [mem_iInter, mem_iUnion, mem_ofPred]
  have k i : Continuous fun s => dist (val v (c.A (z i))) (val v (y (c.A (z i * s)))) :=
    continuous_dist_val₂ continuous_const continuous_const (y.continuous_code.comp (by fun_prop))
  refine ⟨fun ⟨a, m, p⟩ n => ?_, fun a => ?_⟩
  · simpa using ds.exists_mem_open ((finite_Iic n).isOpen_biInter fun i _ =>
      isOpen_lt ((k i).comp continuous_subtype_val) (continuous_const (y := r n))) ⟨⟨a, m⟩, by simp [p.dist_code, (pos n).1]⟩
  choose j a using a
  obtain ⟨x, m, φ, mono, l⟩ := h.tendsto_subseq fun n => (s (j n)).2
  refine ⟨x, m, isClosed_property dz (isClosed_eq ((val v).continuous.comp c.continuous)
    ((val v).continuous.comp (y.continuous_code.comp (by fun_prop)))) fun i => dist_le_zero.1 ?_⟩
  exact le_of_tendsto_of_tendsto (((k i).tendsto x).comp l) (t.comp mono.tendsto_atTop)
    ((mono.tendsto_atTop.eventually_ge_atTop i).mono fun n l => (a _ i l).le)

theorem GaussianFoundations.Curve.Div.cuts (h : MeasurableSet S) : D.Cuts (·.Ω S) := by
  have union {S : ℕ → Set Z} (h : ∀ n, D.Cuts (·.Ω (S n))) : D.Cuts (·.Ω (⋃ n, S n)) := by simpa only [Point.Ω_iUnion] using Cuts.iUnion h
  have closed {S : Set Z} (h : IsClosed S) : D.Cuts (·.Ω S) :=
    Metric.iUnion_inter_closedBall_nat S 1 ▸ union fun n => D.cuts_compact ((isCompact_closedBall _ _).inter_left h)
  suffices D.Cuts (·.Ω S) ∧ D.Cuts (·.Ω Sᶜ) from this.1
  induction S, h using MeasurableSet.induction_on_open with
  | isOpen U o =>
    obtain ⟨F, k, -, e, -⟩ := o.exists_iUnion_isClosed
    exact ⟨e ▸ union fun n => closed (k n), closed o.isClosed_compl⟩
  | compl S _ h => simpa using h.symm
  | iUnion S _ _ h =>
    refine ⟨union fun n => (h n).1, ?_⟩
    convert Cuts.iInter fun n => (h n).2 with y
    rw [y.Ω_eq, compl_iUnion, preimage_iInter, inter_iInter]; simp only [← Point.Ω_eq]

theorem GaussianFoundations.Curve.Div.part_eq (h : MeasurableSet S) : ∀ᶠ y in c.generic, D.part S y =ᵐ[volume] (y.Ω S).indicator (D y) := (D.cuts h).2.coe_of

theorem GaussianFoundations.Curve.Div.part_le (h : MeasurableSet S) : D.part S ≤ D :=
  le_iff.2 ((D.part_eq h).mono fun y e => e.trans_le (.of_forall (indicator_le_self' fun v _ => D.nonneg y v)))

theorem GaussianFoundations.Curve.Div.pureOn_part (h : MeasurableSet S) : (D.part S).PureOn S := by
  filter_upwards [D.part_eq h, coe_zero] with y a b
  filter_upwards [a, b] with v a b n; simp [a, b, n]

theorem GaussianFoundations.Curve.Div.eventually_mass_part : ∀ᶠ y in c.generic, ∀ S, MeasurableSet S → (D.part S).mass = ∫ v in y.Ω S, D y v := by
  have one {S} (h : MeasurableSet S) : ∀ᶠ y in c.generic, (D.part S).mass = ∫ v in y.Ω S, D y v := by
    filter_upwards [D.part_eq h, (D.part S).mass_eq] with y a b
    rw [← b, integral_congr_ae a, integral_indicator (y.measurableSet_Ω h)]
  let μ (y : c.Point) := ((volume.withDensity fun v => .ofReal (D y v)).restrict (y.Ω univ)).map y.offset
  have e y {S} (h : MeasurableSet S) : μ y S = .ofReal (∫ v in y.Ω S, D y v) := by
    rw [Measure.map_apply y.measurable_offset h, Measure.restrict_apply (y.measurable_offset h), inter_comm, ← y.Ω_eq,
      withDensity_apply _ (y.measurableSet_Ω h), ofReal_integral_eq_lintegral_ofReal (D.integrable y).integrableOn (.of_forall (D.nonneg y))]
  let 𝓑 := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Z)
  have gen : _ = MeasurableSpace.generateFrom 𝓑 :=
    (generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet).symm
  have m S (h : S ∈ 𝓑) : MeasurableSet S := gen.ge _ (.basic S h)
  have alg : IsSetAlgebra 𝓑 := isSetAlgebra_generateSetAlgebra
  have all := (eventually_countable_ball (countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet)).2 fun S h => one (m S h)
  filter_upwards [all] with y a S h
  obtain ⟨x, b, k⟩ := (all.and (one h)).exists
  have : IsFiniteMeasure (μ x) := ⟨by simp [e]⟩
  have same S (h : S ∈ 𝓑) : μ x S = μ y S := by rw [e _ (m S h), e _ (m S h), ← a S h, ← b S h]
  have := (let hCongr1 := ext_of_generate_finite 𝓑 gen (fun _ h _ h' _ => alg.inter_mem h h') same (same _ alg.univ_mem); congr(($hCongr1) S))
  rwa [e _ h, e _ h, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (D.nonneg x)) (integral_nonneg (D.nonneg y)), ← k] at this

end

theorem GaussianFoundations.Curve.exists_pureOn {U : Set Z} {z} (h : U ∈ 𝓝 z) : ∃ (D : c.Div) (S : Set Z), 0 < D.mass ∧ IsCompact S ∧ S ⊆ U ∧ D.PureOn S := by
  obtain ⟨ρ, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  obtain ⟨τ, n⟩ : ∃ τ, (c.N (c.gap / 2) 1 τ).part (Metric.closedBall τ ρ) ≠ 0 := by
    by_contra! zero
    obtain ⟨τ, d⟩ := exists_dense_seq Z
    apply c.frequently_pure
    filter_upwards [Div.coe_zero, eventually_countable_forall.2 fun n => c.N_pos (half_lt_self c.gap_pos) 1 (τ n),
      eventually_countable_forall.2 fun n => (c.N (c.gap / 2) 1 (τ n)).part_eq (measurableSet_closedBall (x := τ n) (ε := ρ))] with y a b e
    rw [not_not, measure_eq_zero_iff_ae_notMem]
    filter_upwards [a, ae_all_iff.2 b, ae_all_iff.2 e] with v a b e ⟨s, _, pure⟩
    obtain ⟨n, l, l'⟩ := d.mem_nhds (inter_mem (Metric.closedBall_mem_nhds s p) (c.continuous.tendsto s (Metric.ball_mem_nhds _ (half_pos c.gap_pos))))
    specialize e n
    rw [zero, a, indicator_of_mem (pure.mem_Ω.2 (Metric.mem_closedBall_comm.1 l))] at e
    exact ((b n).2 (by simpa [pure.dist_code, dist_comm] using l')).ne e
  refine ⟨_, _, ?_, isCompact_closedBall z ρ, sub,
    (((c.N (c.gap / 2) 1 τ).pureOn_part (measurableSet_closedBall (x := τ) (ε := ρ))).tr (τ⁻¹ * z)).trans (by simp [Div.EqOff.rfl]) |>.mono ?_⟩
  · rw [Div.mass_tr]; exact dist_pos.2 n
  · rintro _ ⟨s, m, rfl⟩; rwa [Metric.mem_closedBall, ← dist_mul_right _ _ (τ⁻¹ * z), mul_inv_cancel_left] at m

end
end
end

-- MovingDivisors/ThinLayers.lean
section
noncomputable section
namespace GaussianFoundations.Curve.Div
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set TopologicalSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {S : Set Z}
  {ι : Type} [Finite ι] {B X Y : L.Sub ι} {D' D E : c.Div} {𝒟 : Set c.Div} {ε η : ℝ}

theorem layer_nonneg (k) : 0 ≤ D'.layer D B X k := exc_nonneg _ _

theorem layer_le_dist (k) : D'.layer D B X k ≤ Nat.card ι * dist D' D := by
  grw [layer, excess_mono₃ inf_le_right le_sup_left, excess_left₂, excess_le_dist₂, dist_K_le]

theorem layer_le_add (l : D' ≤ D) (x : On c.σ.sitesᶜ X) (y : On c.σ.sitesᶜ Y) (k) :
    D'.layer D B Y k ≤ D'.layer D B X k + exc X Y * dist D' D := by
  have i (D : c.Div) {X : L.Sub ι} (x : On c.σ.sitesᶜ X) := On.indep_compl (D.on_K k) x
  have e := (isProduct_tens (L := L) (ι := Fin k) (κ := ι)).flip.excess_layer₂ (i D' x) (i D x) (i D' y) (i D y) (K_anti l k)
  have inside X : D'.layer D B X k = exc (c.σ.Γ k (sheaf B) ⊓ (D'.K k).left ι) ((D.K k).tens ⊤ ⊔ (D'.K k).tens X) := by
    rw [tens_top, tens, inf_comm _ (X.right _), ← sup_inf_assoc_of_le _ (left_mono (K_anti l k)), layer, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  rw [← GaussianFoundations.dist_of_le (K_anti l k), dist_comm] at e
  grw [inside, inside, ← dist_K_le D' D k, ← e]
  exacts [excess_triangle₄ _ _ _, exc_nonneg _ _]

theorem layer_le_integral (a : c.Alg B) (o : On c.σ.sitesᶜ B) (l : D' ≤ D) : ∀ᶠ y : c.Point in c.generic, ∀ s w, Integrable w →
    (∀ᵐ v, (D y v - D' y v) * (Nat.card ι - tail (sheaf B ⊔ sheaf (y (c.tr s B))) v (D y v - D' y v) - rk B) ≤ w v) →
      ∀ k, D'.layer D B (c.tr s B) k ≤ ∫ v, w v := by
  filter_upwards [D.good, D'.good, le_iff.1 l, c.eventually_dom a,
    eventually_countable_forall.2 fun k => c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf B)))] with y g g' l d γ s w i h k
  have := g.dom k; have := g'.dom k; have t := y.dom_tr s d
  rw [layer, ← y.emb.exc_apply_apply (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_inf, PHom.map_sup, PHom.map_left, PHom.map_right, g.apply_K, g'.apply_K, y.map_const (c.σ.const_Γ _ _)]
  refine (c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg a) o) (y.const _) (y.on (c.on_tr s o)) (D'.regular y) (D.regular y) l k).trans ?_
  have j := (D.integrable y).sub (D'.integrable y)
  rw [lenMod, ← integral_const_mul, ← integral_sub (integrable_lenTo _ j) (j.const_mul _), y.emb.rk_eq t, rk_tr]
  refine integral_mono_ae ((integrable_lenTo _ j).sub (j.const_mul _)) i ?_
  filter_upwards [h, l] with v h l
  simp only [Pi.sub_apply]; linarith [lenTo_le (sheaf B ⊔ sheaf (y (c.tr s B))) v (sub_nonneg.2 l)]

theorem tendsto_inf_add (off : D.EqOff D' S) (pos : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω S → 0 < E y v) :
    Tendsto (fun n : ℕ => dist (D ⊓ (D' + n • E)) D) atTop (𝓝 0) := by
  have e (n : ℕ) : ∀ᶠ y in c.generic, ∀ᵐ v, (D ⊓ (D' + n • E)) y v = min (D y v) (D' y v + n * E y v) := by
    filter_upwards [D.coe_inf (D' + n • E), D'.coe_add (n • E), coe_nsmul n E] with y a b c
    filter_upwards [a, b, c] with v a b c; simp [a, b, c]
  obtain ⟨y, off, pos, e⟩ := (off.and (pos.and (eventually_countable_forall.2 fun n => (e n).and (dist_eq (D ⊓ (D' + n • E)) D)))).exists
  refine (tendsto_integral_abs_sub (fun _ => integrable _ y) (D.integrable y) (D.integrable y) (fun n => ?_) ?_).congr fun n => (e n).2.symm
  · filter_upwards [(e n).1] with v h; have := (D ⊓ (D' + n • E)).nonneg y v; grind
  filter_upwards [off, pos, ae_all_iff.2 fun n => (e n).1] with v off pos e
  simp only [e, min_eq_left_iff]
  by_cases h : v ∈ y.Ω S
  · exact (eventually_le_nat_mul (pos h) _).mono fun _ => le_add_of_nonneg_of_le (D'.nonneg y v)
  · simp [off h, mul_nonneg]

theorem ae_tendsto_zero {M : ℕ → c.Div} (h : Summable fun n => (M n).mass) : ∀ᶠ y in c.generic, ∀ᵐ v, Tendsto (M · y v) atTop (𝓝 0) := by
  filter_upwards [eventually_countable_forall.2 fun n => (M n).mass_eq] with y e
  have m n := ((M n).measurable y).ennreal_ofReal
  have : ∫⁻ v, ∑' n, .ofReal (M n y v) ≠ ⊤ := by
    simpa only [lintegral_tsum fun n => (m n).aemeasurable, ← e,
      ofReal_integral_eq_lintegral_ofReal (integrable _ y) (.of_forall (nonneg _ y))] using h.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (by fun_prop) this] with v l
  simpa using (ENNReal.summable_toReal l.ne).tendsto_atTop_zero

variable (𝒟 B S) in
def Reach (D' D : c.Div) (ε : ℝ) : Prop := ∃ (n : ℕ) (E : ℕ → c.Div) (s : ℕ → Z) (b : ℕ → ℝ), Monotone E ∧ E 0 = D' ∧ E n = D ∧ (∀ a, E a ∈ 𝒟) ∧
  (∀ a < n, s a ∈ S ∧ ∀ k, (E a).layer (E (a + 1)) B (c.tr (s a) B) k ≤ b a) ∧ ∑ a ∈ Finset.range n, b a ≤ ε

theorem Reach.refl (m : D ∈ 𝒟) (p : 0 ≤ ε) : Reach S B 𝒟 D D ε := ⟨0, fun _ => D, 1, 0, monotone_const, by simp [m, p]⟩

theorem Reach.step {u} (h : Reach S B 𝒟 D' D η) (l : D ≤ E) (m : E ∈ 𝒟) (s : u ∈ S) (b : ∀ k, D.layer E B (c.tr u B) k ≤ ε - η) :
    Reach S B 𝒟 D' E ε := by
  obtain ⟨n, F, t, e, mono, rfl, rfl, mem, h, sum⟩ := h
  refine ⟨n + 1, fun a => if a ≤ n then F a else E, fun a => if a < n then t a else u, fun a => if a < n then e a else ε - η,
    fun a b k => ?_, by simp, by simp, by grind, fun a k => ?_, ?_⟩
  · dsimp only; split_ifs with x; exacts [mono k, (mono x).trans l, by omega, le_rfl]
  · obtain k | rfl := Nat.lt_succ_iff_lt_or_eq.1 k
    · simpa [k, k.le] using h a k
    · simp [s, b]
  · rw [Finset.sum_range_succ, Finset.sum_ite_of_true (by simp), ite_eq_right n.lt_irrefl]; linarith

theorem reach_of_thin {α : Type} [Fintype α] [Nonempty α] {τ : α → Z} {M : ℕ → α → c.Div} (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B)
    (le : D' ≤ D) (off : D.EqOff D' S) (mem : ∀ i, τ i ∈ S) (small : ∀ i, Summable fun n => (M n i).mass)
    (near : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v, ∀ n i, 0 < M n i y v → dist (val v B) (val v (y (c.tr (τ i) B))) ≤ η)
    (cover : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ n, v ∈ y.Ω S → ∃ i, 0 < M n i y v)
    (last : D ∈ 𝒟) (all : ∀ n (l : Multiset α), D ⊓ (D' + (l.map (M n)).sum) ∈ 𝒟) (p : 0 ≤ η) (lt : D.mass * η < ε) : Reach S B 𝒟 D' D ε := by
  let E n (l : Multiset α) := D ⊓ (D' + (l.map (M n)).sum)
  have next n i l : E n (i ::ₘ l) = D ⊓ (D' + (l.map (M n)).sum + M n i) := by simp [E, add_comm (M n i), add_assoc]
  have mono n i l : E n l ≤ E n (i ::ₘ l) := next n i l ▸ inf_le_inf_left D (by simp)
  have thin n i l : ∀ᶠ y in c.generic, ∀ᵐ v, E n (i ::ₘ l) y v - E n l y v ∈ Icc 0 (M n i y v) ∧ E n l y v ≤ D y v := by
    simp only [next]; dsimp only [E]; generalize D' + (l.map (M n)).sum = R
    filter_upwards [D.coe_inf R, D.coe_inf (R + M n i), R.coe_add (M n i)] with y a b c
    filter_upwards [a, b, c] with v a b c
    have := (M n i).nonneg y v; simp only [a, b, c, Pi.inf_apply, Pi.add_apply]; clear * - this; grind
  obtain ⟨y, ⟨mass, dom⟩, near, zero, h⟩ := ((D.mass_eq.and (c.eventually_dom a)).and (near.and ((eventually_all.2 fun i => ae_tendsto_zero (small i)).and
    (eventually_countable_forall.2 fun n => eventually_all.2 fun i => eventually_countable_forall.2 fun l =>
      (thin n i l).and (layer_le_integral a o (mono n i l)))))).exists
  let F i := sheaf B ⊔ sheaf (y (c.tr (τ i) B))
  let w n v := η + ∑ i, (tail (F i) v 0 - tail (F i) v (M n i y v))
  have drop n v i : 0 ≤ tail (F i) v 0 - tail (F i) v (M n i y v) := sub_nonneg.2 (antitone_tail _ _ (nonneg _ _ _))
  have w0 n v : 0 ≤ w n v := add_nonneg p (Finset.sum_nonneg fun i _ => drop n v i)
  have w1 n v : ‖w n v‖ ≤ η + ∑ _ : α, (Nat.card ι : ℝ) := (Real.norm_of_nonneg (w0 n v)).trans_le
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (sub_le_self _ (tail_nonneg _ _ _)).trans (tail_le_card _ _ _)))
  have int n (E : c.Div) : Integrable fun v => E y v * w n v := (E.integrable y).mul_bdd
    (Measurable.aestronglyMeasurable (by (have mathRule0 := @Measurable.tail; (have mo := fun i => (M n i).measurable y; unfold w; fun_prop)))) (.of_forall (w1 n))
  obtain ⟨n, lt⟩ : ∃ n, ∫ v, D y v * w n v < ε := by
    rw [← mass, ← integral_mul_const] at lt
    refine ((tendsto_integral_of_dominated_convergence _ (fun n => (int n D).1) ((D.integrable y).norm.mul_const _)
      (fun n => .of_forall fun v => norm_mul_le_of_le le_rfl (w1 n v)) ?_).eventually_lt_const lt).exists
    filter_upwards [ae_all_iff.2 zero] with v t
    simpa only [sub_self, Finset.sum_const_zero, add_zero] using! ((tendsto_finsetSum .univ fun i _ => ((continuousWithinAt_tail (F i) v 0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨t i, by simp⟩)).const_sub (tail (F i) v 0)).const_add η).const_mul (D y v)
  have reach l : Reach S B 𝒟 D' (E n l) (∫ v, E n l y v * w n v) := by
    induction l using Multiset.induction with
    | empty =>
      have e : E n 0 = D' := by simpa [E]
      rw [e]; exact .refl (e ▸ all n 0) (integral_nonneg fun v => mul_nonneg (nonneg _ _ _) (w0 n v))
    | cons i l ih =>
      refine ih.step (mono n i l) (all n _) (mem i) ?_
      rw [← integral_sub (int n _) (int n _)]
      refine (h n i l).2 _ _ ((int n _).sub (int n _)) ?_
      filter_upwards [(h n i l).1, near, ae_tail_zero (F i)] with v ⟨d, _⟩ near t
      simp only [Pi.sub_apply, ← sub_mul]
      obtain z | z := d.1.eq_or_lt
      · simp [← z]
      rw [share_sup v b (y.isBundle_point_apply _), show rk (y (c.tr (τ i) B)) = rk B by simp [dom]] at t
      refine mul_le_mul_of_nonneg_left ?_ d.1
      linarith [near n i (z.trans_le d.2), antitone_tail (F i) v d.2, Finset.single_le_sum (fun i _ => drop n v i) (Finset.mem_univ i)]
  have t := tendsto_inf_add (E := ∑ i, M n i) off <| by
    filter_upwards [cover, coe_sum .univ (M n)] with y a b
    filter_upwards [a, b] with v a b m using b ▸ Finset.sum_pos' (by simp) (by simpa using a n m)
  obtain ⟨j, close⟩ := ((t.const_mul (Nat.card ι : ℝ)).eventually_le_const ((mul_zero _).trans_lt (sub_pos.2 lt))).exists
  obtain ⟨i⟩ := ‹Nonempty α›
  refine (reach (j • Finset.univ.val)).step inf_le_left last (mem i) fun k => (layer_le_dist k).trans (le_trans ?_ (close.trans ?_))
  · simp [E, Multiset.map_nsmul, Multiset.sum_nsmul]
  · exact sub_le_sub_left (integral_mono_ae (int n _) (int n _) ((h n i _).1.mono fun v h => mul_le_mul_of_nonneg_right h.2 (w0 n v))) _

theorem exists_reach (le : D' ≤ D) (k : IsCompact S) (off : D.EqOff D' S) : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧
    ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε → Reach S B 𝒟 D' D ε := by
  obtain rfl | n := S.eq_empty_or_nonempty
  · obtain rfl : D = D' := ext (Eventually.mono off fun _ h => h.mono (by simp))
    exact ⟨{D}, by simp, fun _ _ _ p => .refl rfl p.le⟩
  have := n.to_subtype
  obtain ⟨τ, dense⟩ := exists_dense_seq S
  have half := half_lt_self c.gap_pos
  let N (n i : ℕ) := c.N (c.gap / 2) (Z.real (-n)) (Z.real (-n) * τ i)
  let M (ρ : ℚ) n i := (N n i).part (Metric.ball (τ i) ρ)
  refine ⟨insert D (range fun p : ℚ × ℕ × Multiset ℕ => D ⊓ (D' + (p.2.2.map (M p.1 p.2.1)).sum)), (countable_range _).insert D, ?_⟩
  intro ι _ B ε a b o p
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p D.mass
  obtain ⟨ρ₁, p₁, code⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous _ (half_pos c.gap_pos)
  obtain ⟨ρ₂, p₂, vary⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr B) η q
  obtain ⟨ρ, pos, l⟩ := exists_rat_btwn (lt_min p₁ p₂)
  rw [lt_min_iff] at l
  obtain ⟨t, cover⟩ := k.elim_finite_subcover (fun i => Metric.ball (τ i : Z) ρ) (fun _ => Metric.isOpen_ball)
    fun s m => mem_iUnion.2 (dense.exists_dist_lt ⟨s, m⟩ pos)
  replace cover s (m : s ∈ S) : ∃ i : t, dist s (τ i) < ρ := by simpa using cover m
  have := (cover _ n.some_mem).nonempty
  have support : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ n i, 0 < M ρ n i y v ↔ v ∈ y.Ω (Metric.ball (τ i) ρ) := by
    simp only [eventually_countable_forall]; intro n i
    filter_upwards [(N n i).part_eq (measurableSet_ball (x := (τ i : Z)) (ε := ρ)), c.N_pos half (Z.real (-n)) (Z.real (-n) * τ i)] with y a b
    filter_upwards [a, b] with v a b
    refine ⟨fun p => mem_of_indicator_ne_zero (a ▸ p.ne'), fun m => ?_⟩
    rw [a, indicator_of_mem m, b]
    obtain ⟨s, m, pure⟩ := m
    rw [pure.dist_code]; exact code (by rw [dist_mul_left]; exact l.1.trans' m)
  refine reach_of_thin (τ := fun i : t => τ i) (M := fun n i => M ρ n i) a b o le off (fun i => (τ i).2) (fun i => ?_) ?_ ?_ (.inl rfl)
    (fun n l => .inr ⟨(ρ, n, l.map (↑)), by simp only [Multiset.map_map]; rfl⟩) q.le lt
  · obtain ⟨C, h⟩ := c.ht_le
    refine ((Real.summable_exp_neg_nat.mul_left C).div_const ((c.gap - c.gap / 2) / 2)).of_nonneg_of_le (by simp) fun n => ?_
    exact (mass_mono (part_le _ measurableSet_ball)).trans ((c.mass_N_le half _ _).trans
      (div_le_div_of_nonneg_right (by simpa using h (Z.real (-n))) (by linarith)))
  · filter_upwards [support, c.eventually_dom a] with y h d
    filter_upwards [h] with v h n i p
    obtain ⟨s, m, pure⟩ := (h n i).1 p
    rw [pure.dist_eq d (y.dom_tr _ d)]; exact (vary (l.2.trans' m)).le
  · exact support.mono fun y h => h.mono fun v h n ⟨s, m, pure⟩ => (cover s m).imp fun i l => (h n i).2 ⟨s, l, pure⟩

variable (c) in
theorem exists_thin_layer : ∃ 𝒟 : Set c.Div, 𝒟.Countable ∧ ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {ε}, c.Alg B → Bdl B → On c.σ.sitesᶜ B → 0 < ε →
    ∃ D' ∈ 𝒟, ∃ D ∈ 𝒟, D' ≤ D ∧ D'.mass < D.mass ∧ ∀ k, D'.layer D B B k ≤ ε * (D.mass - D'.mass) := by
  obtain ⟨U, basis⟩ := (𝓝 (1 : Z)).exists_antitone_basis
  choose D S pos k sub pure using fun m => exists_pureOn (c := c) (basis.mem m)
  choose 𝒟 count reach using fun m => exists_reach (D m).zero_le (k m) (pure m)
  refine ⟨⋃ m, 𝒟 m, countable_iUnion count, fun {ι} _ B ε a b o p => ?_⟩
  obtain ⟨m, near⟩ := basis.mem_iff.1 ((c.continuous_tr B).tendsto' 1 B (by simp) (Metric.closedBall_mem_nhds _ (half_pos p)))
  have q := mul_pos (half_pos p) (pos m)
  obtain ⟨n, E, s, e, mono, first, last, mem, h, sum⟩ := reach m a b o (half_pos q)
  obtain ⟨i, l, best⟩ := Finset.exists_lt_of_sum_lt (g := fun i => ε / 2 * ((E (i + 1)).mass - (E i).mass)) <| sum.trans_lt <| by
    rw [← Finset.mul_sum, Finset.sum_range_sub fun i => (E i).mass]; simpa [first, last] using half_lt_self q
  replace h := h i (Finset.mem_range.1 l)
  refine ⟨E i, mem_iUnion.2 ⟨m, mem _⟩, E (i + 1), mem_iUnion.2 ⟨m, mem _⟩, mono i.le_succ, by nlinarith [(layer_nonneg 0).trans (h.2 0)], fun k => ?_⟩
  have := layer_le_add (B := B) (mono (i.le_add_right 1)) (c.on_tr (s i) o) o k
  grw [excess_le_dist₂, Metric.mem_closedBall.1 (near (sub m h.1)), h.2 k, dist_of_le (mono (i.le_add_right 1))] at this
  linarith

end GaussianFoundations.Curve.Div
end
end

-- MovingDivisors/GenericPoint.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {F : L.Sheaf ι} {X Y : L.Sub ι} {P : Class L}

theorem Places.tail_zero_le {v : L.Place} {a} (p : 0 < a) (h : rk (sat F) * a ≤ lenTo F v a) : tail F v 0 ≤ sheafCorank F := by
  by_contra! l
  obtain ⟨b, q, l⟩ := exists_lt_tail l
  have m := lt_min p q
  replace l := l.trans_le (antitone_tail F v (min_le_right a b))
  unfold sheafCorank at l; nlinarith [lenTo_le F v m.le, lenTo_sub_le_rk F v (min_le_left a b)]

theorem Places.exists_pEmb (v : L.Place) (h : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → dist (val v X) (val v Y) = dist X Y) :
    ∃ φ : PartialRankEmbedding P (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X := by
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : P X) (y : P Y) : rk (val v X ⊓ val v Y) = rk (X ⊓ Y) := by
    simp [rk_inf_eq_dist, h x y]
  refine ⟨⟨⟨fun X => val v X, fun x y => eq_of_le_of_rk_le (Lax.inf_le _ _ _) (by simp [inf x y]), fun f X x => ?_, fun f X x => ?_⟩,
    fun _ => Spec.rk_eq _ _⟩, fun _ => rfl⟩
  · have := inf x (P.comap (f := f) P.bot)
    rw [val_comap v f Neutral.bot, Lax.map_bot] at this
    refine (eq_of_le_of_rk_le (Lax.map_le _ _ _) ?_).symm
    linarith [rk_exact f X, rk_exact f (val v X), (val v).rk_eq X, (val v).rk_eq (X.map f)]
  · have := inf (P.map (f := f) P.top) x
    have e : map f ⊤ = val v (map f ⊤) := by rw [val_map v f Neutral.top, Lax.map_top]
    exact eq_of_le_of_rk_le (Lax.comap_le _ _ _) (by simp [rk_comap, excess_eq_rank_sub_rank_inf₂, e, this])

namespace Curve
variable (c : Curve L Z)

theorem eventually_close {ε} (h : c.Alg X) (p : 0 < ε) : ∃ (s : Finset Z) (δ : ℝ), 0 < δ ∧ ∀ᶠ y : c.Point in c.generic, ∀ v z z',
    (∀ u ∈ s, dist (val v (c.A (u * z))) (val v (y (c.A (u * z')))) ≤ δ) → dist (val v (c.tr z X)) (val v (y (c.tr z' X))) ≤ ε := by
  classical
  let d {ι : Type} [Finite ι] (X : L.Sub ι) (y : c.Point) (v : L.Place) z := dist (val v (c.tr z X)) (val v (y X))
  have two {ι : Type} [Finite ι] {X : L.Sub ι} {y : c.Point} (h : y.Dom X) v z :
      d X y v z = 2 * exc (val v (c.tr z X)) (val v (y X)) ∧ d X y v z = 2 * exc (val v (y X)) (val v (c.tr z X)) :=
    ⟨by simp [d, dist_eq_two_mul_excess, h], (dist_comm _ _).trans (by simp [dist_eq_two_mul_excess, h])⟩
  obtain ⟨Y, e, near⟩ := Class.closure_iff.1 h (ε / 3) (by positivity)
  obtain ⟨l, bound⟩ : ∃ l : List Z, ∀ᶠ y in c.generic, y.Dom Y ∧ ∀ v z, d Y y v z ≤ (l.map fun u => d (c.A u) y v z).sum := by
    refine Class.adjoin_induction e
      (p := fun Y => ∃ l : List Z, ∀ᶠ y in c.generic, y.Dom Y ∧ ∀ v z, d Y y v z ≤ (l.map fun u => d (c.A u) y v z).sum)
      (fun X k => ⟨[], (c.eventually_dom (c.alg_of_const k)).mono fun y m => by simp [d, k, m]⟩)
      (fun g => ⟨[g.2], (c.eventually_dom (c.alg_of_expr (c.expr_copy g.1 g.2))).mono fun y m => by simp [d, m, dist_val_perm]⟩)
      (fun X Y x y ⟨l, h⟩ ⟨l', h'⟩ => ⟨l ++ l', (h.and h').mono fun p ⟨⟨m, h⟩, m', h'⟩ => ⟨p.Dom.inf m m', fun v z => ?_⟩⟩)
      (fun f X x ⟨l, h⟩ => ⟨l, h.mono fun p ⟨m, h⟩ => ⟨p.Dom.map m, fun v z => le_trans ?_ (h v z)⟩⟩)
      fun f X x ⟨l, h⟩ => ⟨l, h.mono fun p ⟨m, h⟩ => ⟨p.Dom.comap m, fun v z => le_trans ?_ (h v z)⟩⟩
    · rw [List.map_append, List.sum_append]; refine le_trans ?_ (add_le_add (h v z) (h' v z))
      rw [(two m v z).1, (two m' v z).1, (two (p.Dom.inf m m') v z).1, p.emb.map_inf m m', val_inf v (p.neutral _) (p.neutral _),
        (c.tr z).map_inf (c.alg_of_expr x) (c.alg_of_expr y), ← mul_add]
      grw [excess_mono₃ (Lax.inf_le ..) le_rfl, excess_inf_inf]
    · rw [(two m v z).2, (two (p.Dom.map m) v z).2, p.emb.map_map f m, val_map v f (p.neutral _), (c.tr z).map_map f (c.alg_of_expr x)]
      grw [excess_mono₃ le_rfl (Lax.map_le ..), excess_map_le₃]
    · rw [(two m v z).1, (two (p.Dom.comap m) v z).1, p.emb.map_comap f m, val_comap v f (p.neutral _), (c.tr z).map_comap f (c.alg_of_expr x)]
      grw [excess_mono₃ (Lax.comap_le ..) le_rfl, excess_comap_le₄]
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 3) l.length
  refine ⟨l.toFinset, δ, q, (c.eventually_smul (bound.and (c.eventually_dom h))).mono fun y g v z z' hyp => ?_⟩
  obtain ⟨⟨m, b⟩, m'⟩ := g z'
  replace b := (b v z).trans (List.sum_le_length_nsmul _ δ (by simpa [d] using hyp))
  rw [List.length_map, nsmul_eq_mul] at b
  have a := ((val v).dist_le _ _).trans ((c.tr z).dist_eq h (c.alg_of_expr e)).le
  have a' := (Point.dist_val v m m').trans (dist_comm _ _)
  refine (dist_triangle4 _ (val v (c.tr z Y)) (val v ((z' • y) Y)) (val v ((z' • y) X))).trans (by linarith)

variable [RegularDivisors L] [MovingDivisors c]

theorem eventually_ae_share (h : c.CurveSheaves F) (z z') : ∀ᶠ y : c.Point in c.generic, ∀ᵐ v,
    dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2 → share F v = sheafCorank F := by
  have pos := c.N_pos (half_lt_self c.gap_pos) z z'
  generalize c.N (c.gap / 2) z z' = D at pos
  let U (y : c.Point) := {v : L.Place | dist (val v (c.A z)) (val v (y (c.A z'))) < c.gap / 2}
  have mU y : MeasurableSet (U y) := (isOpen_lt (continuous_dist_val _ _) continuous_const).measurableSet
  let f y v := rk (sat F) * D y v - lenTo F v (D y v)
  have i y : Integrable (f y) := ((D.integrable y).const_mul _).sub (integrable_lenTo F (D.integrable y))
  obtain ⟨m, e⟩ : ∃ m, ∀ᶠ y in c.generic, ∫ v, f y v = m := by
    obtain ⟨r, e⟩ := (MovingIn.const h).exists_lenMod D
    exact ⟨rk (sat F) * D.mass - r, (e.and D.mass_eq).mono fun y h => by
      rw [integral_sub ((D.integrable y).const_mul _) (integrable_lenTo F (D.integrable y)), integral_const_mul, h.2, ← h.1]; rfl⟩
  have le : ∀ᶠ y in c.generic, m ≤ ∫ v in U y, locLen F v := by
    filter_upwards [e, pos] with y e pos
    rw [← e, ← integral_indicator (mU y)]
    refine integral_mono_ae (i y) ((integrable_locLen F).indicator (mU y)) ?_
    filter_upwards [pos, ae_rk_mul_le F] with v pos l
    by_cases u : v ∈ U y
    · simpa [u, f, add_comm] using l (D y v)
    · simp [u, f, (not_lt.1 (mt pos.1 u)).antisymm (D.nonneg y v)]
  have apart x : ∀ᶠ y in c.generic, Disjoint (U x) (U y) := (c.eventually_dom (c.alg_of_const (x.const (c.A z')))).mono fun y d =>
    Set.disjoint_left.2 fun v a b => by
      simp only [U, Set.mem_ofPred] at a b
      have := Point.dist_val v (y.dom_code z') d
      rw [y.map_const (x.const _)] at this
      linarith [c.gap_le z' (x.const (c.A z')), dist_triangle_left (val v (y (c.A z'))) (val v (x (c.A z'))) (val v (c.A z))]
  have many (n : ℕ) : ∃ E, n * m ≤ ∫ v in E, locLen F v ∧ ∀ᶠ y in c.generic, Disjoint E (U y) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨E, l, d⟩ := ih
      obtain ⟨y, d', l'⟩ := (d.and le).exists
      refine ⟨E ∪ U y, ?_, by simpa only [Set.disjoint_union_left] using d.and (apart y)⟩
      rw [setIntegral_union d' (mU y) (integrable_locLen F).integrableOn (integrable_locLen F).integrableOn]; push_cast; linarith
  have zero : m ≤ 0 := le_of_not_gt fun p => by
    obtain ⟨n, l⟩ := exists_lt_nsmul p (∫ v, locLen F v)
    obtain ⟨E, l', -⟩ := many n
    exact l.not_ge (by simpa using l'.trans (setIntegral_le_integral (integrable_locLen F) (.of_forall (locLen_nonneg F))))
  filter_upwards [e, pos] with y e pos
  have p : 0 ≤ f y := fun v => sub_nonneg.2 (lenTo_le_rk F v (D.nonneg y v))
  filter_upwards [(integral_eq_zero_iff_of_nonneg p (i y)).1 ((e ▸ zero).antisymm (integral_nonneg p)), pos, ae_tail_zero F] with v e pos t u
  exact t ▸ (tail_zero_le (pos.2 u) (sub_eq_zero.1 e).le).antisymm (corank_le_tail F v 0)

theorem eventually_share (h : c.CurveSheaves F) : ∀ᶠ y in c.generic, ∀ v, y.Near v → share F v = sheafCorank F := by
  refine (eventually_closed (p := fun (y : c.Point) (z : Z × Z) => ∀ v, dist (val v (c.A z.1)) (val v (y (c.A z.2))) < c.gap / 2 → share F v = sheafCorank F)
    (.of_forall fun y => ?_) fun z => (c.eventually_ae_share h z.1 z.2).mono fun y h => ?_).mono fun y h v ⟨z, z', l⟩ => h (z, z') v l
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_imp
      (isOpen_lt (continuous_dist_val₂ continuous_const c.continuous.fst' y.continuous_code.snd') continuous_const) isClosed_const
  · have o := isOpen_lt (continuous_dist_val (c.A z.1) (y (c.A z.2))) (continuous_const (y := c.gap / 2))
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' o.measurableSet).2 h) o (continuous_share F).continuousOn continuousOn_const

theorem eventually_regular {J} (h : c.Regular J) : ∀ᶠ y in c.generic, ∀ᵐ v, y.Near v → J v = 0 := by
  obtain ⟨I, s, t⟩ := h
  filter_upwards [eventually_countable_forall.2 fun n => c.eventually_share (s n)] with y h
  have m := y.isOpen_near.measurableSet
  have l n : rk (sat (I n)) * ∫ v in {v | y.Near v}, J v ≤ lenMod J (I n) := by
    have i := integrable_lenTo (I n) t.integrable
    rw [← integral_const_mul]
    refine (setIntegral_mono_on_ae (t.integrable.const_mul _).integrableOn i.integrableOn m (t.nonneg.mono fun v (p : 0 ≤ J v) u => ?_)).trans
      (setIntegral_le_integral i (.of_forall fun _ => lenTo_nonneg _ _ _))
    have := (tail_le_share (I n) v 0).trans (h n v u).le
    unfold sheafCorank at this; nlinarith [le_lenTo (I n) v p]
  exact (ae_restrict_iff' m).1 ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae t.nonneg) t.integrable.integrableOn).1
    (le_antisymm (by simpa using le_of_tendsto_of_tendsto' (t.rk.mul_const _) t.lenMod l) (setIntegral_nonneg_of_ae t.nonneg)))

theorem eventually_dist_val (h : c.Reg X) (h' : c.Reg Y) : ∀ᶠ y in c.generic, ∀ v, y.Near v → dist (val v X) (val v Y) = dist X Y := by
  have seq {X : L.Sub ι} (h : c.Reg X) := (Class.closure_iff_seq (P := c.Reg ⊓ Bdl)).1 (Class.closure_iff.2 fun _ => c.C.exists_regular_subbundle_near c.bdl h)
  obtain ⟨A, a, s⟩ := seq h
  obtain ⟨B, b, t⟩ := seq h'
  filter_upwards [eventually_countable_forall.2 fun n => c.eventually_share (c.CurveSheaves.sup (c.C.sheaves_sheaf (a n).1) (c.C.sheaves_sheaf (b n).1))]
    with y h v u
  refine tendsto_nhds_unique (((((val v).continuous.tendsto _).comp s).dist (((val v).continuous.tendsto _).comp t)).congr fun n => ?_) (s.dist t)
  have := h n v u
  rw [share_sup v (a n).2 (b n).2, sheafCorank, Hom.map_sup, sat_sheaf (a n).2, sat_sheaf (b n).2, rk_sup_eq_dist] at this
  simp only [Function.comp]; linarith

theorem eventually_exact (l : P ≤ c.Reg) (n : P.IsCountable) : ∀ᶠ y in c.generic, ∀ v, y.Near v →
    ∃ φ : PartialRankEmbedding P.closure (Fib v), ∀ {ι : Type} [Finite ι] (X : L.Sub ι), φ X = val v X := by
  filter_upwards [eventually_countable_forall.2 fun k => (eventually_countable_ball (n (Fin k))).2 fun X x =>
    (eventually_countable_ball (n (Fin k))).2 fun Y y => c.eventually_dist_val (l x) (l y)] with y h v u
  refine exists_pEmb v fun {ι} _ X Y x y => eqOn_closure₂ (f := fun X Y => dist (val v X) (val v Y)) (fun X x Y y => ?_)
    (continuous_dist_val₂ continuous_const continuous_fst continuous_snd) continuous_dist X x Y y
  simpa using h _ _ (P.reindex (e := Finite.equivFin ι) x) _ (P.reindex (e := Finite.equivFin ι) y) v u

end Curve
end GaussianFoundations
end
end

-- MovingDivisors/Main.lean
section
noncomputable section
namespace GaussianFoundations.Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z)

instance : MovingDivisors c := (Build.nonempty c).some

instance [MovingDivisors c] : PurePlaces c where
  share_near := c.eventually_share
  regular_near := c.eventually_regular
  exact_near := c.eventually_exact
  close_near := c.eventually_close
  coe_part D _ := D.part_eq
  mass_part := Div.eventually_mass_part
  exists_pure := exists_pureOn
  exists_chain l k off := (Div.exists_reach l k off).imp fun _ ⟨n, h⟩ => ⟨n, fun a b o p =>
    have ⟨n, E, s, _, mono, first, last, mem, h, sum⟩ := h a b o p
    ⟨n, E, s, mono, first, last, mem, fun a l => (h a l).1, fun k => (Finset.sum_le_sum fun a l => (h a (Finset.mem_range.1 l)).2 k).trans sum⟩⟩
  exists_layer := Div.exists_thin_layer c

end GaussianFoundations.Curve
end
end

-- Fibres/BoundedWidth.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset Equiv

theorem exists_levels {p γ : ℝ} (p0 : 0 ≤ p) (γ0 : 0 < γ) (p1 : γ ≤ 1 - p) (n : ℕ) : ∃ q a : ℕ, a ≤ q ∧
    Summable (fun i => 1 - binTail (p + γ / 4) (q * i) (a * i + i)) ∧ Summable fun i => binTail (p + γ / 8 / 2) (q * i) (a * i - n) := by
  obtain ⟨q, big⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop γ0).eventually_ge_atTop 32).exists
  have q0 : (0 : ℝ) < q := by nlinarith
  have lo := Nat.le_ceil ((p + γ / 8) * q)
  have hi := (Nat.ceil_lt_add_one (a := (p + γ / 8) * q) (by positivity)).le
  generalize ⌈(p + γ / 8) * q⌉₊ = a at lo hi
  have s : Summable fun i : ℕ => Real.exp (-2 * (γ / 32) ^ 2 * (q * i : ℕ)) :=
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (show 0 < 2 * (γ / 32) ^ 2 * q by positivity))).congr fun i => by push_cast; ring_nf
  refine ⟨q, a, by rify; nlinarith, s.of_nonneg_of_le (fun i => sub_nonneg.2 (binTail_le_one (by positivity) (by linarith) ..)) fun i => ?_,
    s.of_norm_bounded_eventually_nat ((eventually_ge_atTop n).mono fun i l => ?_)⟩
  · refine one_sub_binTail_hoeffding (by positivity) (by linarith) (by positivity) ?_
    push_cast; nlinarith [i.cast_nonneg (α := ℝ)]
  · rw [Real.norm_of_nonneg (binTail_nonneg (by positivity) (by linarith) ..)]
    refine binTail_hoeffding (by positivity) (by linarith) (by positivity) ?_
    have : (a * i : ℝ) ≤ (a * i - n : ℕ) + i := by norm_cast; omega
    rw [Nat.cast_mul]; nlinarith [i.cast_nonneg (α := ℝ)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {v : L.Place} {ε : ℝ}

variable (c) in
theorem corank_widen {j k : ℕ} (h : j ≤ k) {N : (Fib v).Sub (Fin j)} {N' : (Fib v).Sub (Fin k)} (l : N ≤ N'.comap (.widen h)) :
    corank N' ≤ corank (val v (c.σ.T k j) ⊔ N') + corank N := by
  refine (corank_le_corank_add_excess₂ _ N').trans (add_le_add le_rfl ?_)
  grw [excess_sup_le₂, excess_self₃, add_zero, c.σ.T_nat h, val_map v _ (Class.top _), Lax.map_top, excess_mono₃ le_rfl (map_le_iff.2 l), excess_map_le₃, corank_eq_excess_top]

theorem corank_le_sum {K : ∀ k, L.Sub (Fin k)} (hK : ∀ {j k} (h : j ≤ k), K j ≤ (K k).comap (.widen h)) {H : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i k, H * i ≤ k → k ≤ H * i + H → corank (val v (c.σ.T k (H * i : ℕ)) ⊔ val v (K k)) ≤ f i) (i₀ n k : ℕ) (l : k ≤ H * (i₀ + n)) :
    corank (val v (c.σ.T k (H * i₀ : ℕ)) ⊔ val v (K k)) ≤ ∑ i ∈ range n, f (i₀ + i) := by
  induction n generalizing k with
  | zero => rw [c.σ.T_eq_top (mod_cast l)]; simp
  | succ n ih =>
    rw [sum_range_succ]
    obtain h | h := le_total k (H * (i₀ + n))
    · exact le_add_of_le_of_nonneg (ih k h) ((corank_nonneg _).trans (hf _ _ le_rfl le_self_add))
    grw [← ih _ le_rfl, ← hf _ k h l, add_comm (corank _)]
    refine (corank_widen c h (sup_le ?_ ?_)).trans (add_le_add (corank_anti (by order)) le_rfl)
    · exact ((val v).le_comap (map_le_iff.1 (c.σ.map_T h (by gcongr; omega)).le)).trans (Lin.Sub.comap_mono _ le_sup_left)
    · exact ((val v).le_comap (hK h)).trans (Lin.Sub.comap_mono _ le_sup_right)

structure Twist (c : Curve L Z) {Q : Class L} (ψ : PartialRankEmbedding Q L) : Prop where
  const {ι : Type} [Finite ι] {X : L.Sub ι} : c.C X → ψ X = X
  map_perm (g) (X : L.Sub Unit) : ψ (perm g X) = perm g (ψ X)
  letter (z) : Letter c (ψ (c.A z))

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] (β : Type) [Fintype β]

theorem stage (n : ℕ) : ∃ (H : ℕ) (f : ℕ → ℝ), 0 < H ∧ Summable f ∧ ∀ i k, H * i ≤ k → k ≤ H * i + H → ∀ᶠ y in c.generic,
    ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ v : L.Place,
      corank (val v (c.σ.T k (H * i : ℕ)) ⊔ val v (univ.inf fun b => ψ b ((n • c.N (c.gap / 8) 1 1).K k))) ≤ f i := by
  classical
  have γ := c.gap_pos
  obtain ⟨T, lT, cT, o⟩ : ∃ T ⊆ c.σ.sitesᶜ, T.Countable ∧ ∀ z, On T (c.A z) := by
    obtain ⟨T, n, o⟩ := exists_on_of_continuous c.continuous
    exact ⟨_, Set.inter_subset_right, n.mono Set.inter_subset_left, fun z => On.inter (o z) (c.off z)⟩
  obtain ⟨g, cp, -⟩ := exists_copies (β × ℕ) c.σ.countable cT cT (by grind)
  obtain ⟨q, a, la, s, s'⟩ := exists_levels (rk_nonneg _) γ (c.gap_le_one_sub_rk 1) n
  set m := Fintype.card β
  have sq : IsSubbundlePair ⊥ (c.A 1) := ⟨Bdl.bot, c.bdl 1, bot_le⟩
  obtain ⟨h, small⟩ : ∃ h : ℕ, (1 + 2 * (rk (c.A 1) - rk (step ⊥ (c.A 1) (-h)))) ^ (m * q) < 2 :=
    ((((by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop) : Continuous fun X : L.Sub Unit => (1 + 2 * (rk (c.A 1) - rk X)) ^ (m * q)).tendsto _).comp <|
      (tendsto_step_atBot sq).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually_lt_const (by simp)).exists
  have r0 := sub_nonneg.2 (rk_mono (step_le sq (-h)))
  refine ⟨m * q * h + 1, _, by omega, (((s.mul_left (m : ℝ)).add (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one two_pos).2 small))).mul_left (m * q * h + 1 : ℝ)).add ((s'.mul_right (n • c.N (c.gap / 8) 1 1).mass).mul_left (m : ℝ)),
    fun i k lo hi => ?_⟩
  choose G alg van le using fun b : β => words_vanish (cp.comp (Prod.mk_right_injective b)) (o 1) (r := c.gap / 8) (by positivity) (by linarith)
    (Nat.mul_le_mul_right i la) n k
  set D := n • c.N (c.gap / 8) 1 1
  filter_upwards [eventually_all.2 fun b => c.eventually_dom (alg b), c.eventually_dom (D.alg_K k),
    eventually_countable_forall.2 fun p => c.eventually_dom (c.alg_perm (g := g p) |>.2 (c.alg_code 1)),
    eventually_all.2 fun b => eventually_countable_forall.2 fun s : Finset ℕ =>
      c.eventually_dom (c.alg_of_const (const_sec c.σ k (s.inf fun l => perm (g (b, l)) (c.A 1))))] with y dG dK dA dS ψ tw v
  let B (b : β) : Finset (β × Fin (q * i)) := {b} ×ˢ univ
  have lead := leading (B := B) (j := q * i) (cp.comp (Function.injective_id.prodMap Fin.val_injective)) o (fun p => (tw p.1).letter 1)
    (fun b b' n => disjoint_product.2 (.inl (disjoint_singleton.2 n))) (by simp [B]) cT (a * i) i (w₀ := ((m * q * h + 1) * i : ℕ))
    h.cast_nonneg (by norm_cast; rw [Fintype.card_prod, Fintype.card_fin]; nlinarith) (Nat.cast_le.2 lo) v
  refine (corank_le_corank_add_excess₂ _ _).trans (add_le_add (lead.trans ?_) ?_)
  · have := binTail_le_one (p := rk (c.A 1) + c.gap / 4) (by linarith [rk_nonneg (c.A 1)]) (by linarith [c.gap_le_one_sub_rk 1]) (q * i) (a * i + i)
    rw [← sub_nonneg] at this
    rw [Fintype.card_prod, Fintype.card_fin, div_pow, ← pow_mul, mul_assoc m q i]
    refine mul_le_mul_of_nonneg_right (c := (m * q * h + 1 : ℝ)) ?_ ?_
    · rify at hi; push_cast; linarith
    · positivity
  grw [excess_sup_sup, excess_self₃, zero_add, Spec.excess_spec_le]
  refine (excess_mono₃ (c := univ.inf fun b => ψ b (G b)) ?_ le_rfl).trans ((exc_finsetInf_le_sum₂ ..).trans ?_)
  swap; · rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun b _ => ((ψ b).exc_apply_apply (dG b) dK).trans_le (van b)
  refine Finset.le_inf fun b _ => Finset.sup_le fun u hu => ?_
  let cut (s : Finset (β × Fin (q * i))) := (s ∩ B b).image fun p => p.2.1
  have sub s : cut s ⊆ range (q * i) := image_subset_iff.2 (by simp)
  have f p : Off c.σ (perm (g p) (c.A 1)) := Off.copy ⟨by simp, c.bdl 1, c.off 1⟩ (cp.fix p)
  refine le_trans ?_ ((ψ b).mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (dG b) (le b _ (sub u.1) _ (sub u.2) (((mem_level.1 hu).2 b).trans ?_)))
  · rw [(ψ b).map_inf (dS ..) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), (tw b).const (const_sec ..), (ψ b).map_pow (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), (ψ b).map_finsetInf fun _ _ => dA _]
    refine inf_le_inf (sec_mono (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) ?_) (pow_mono ?_) <;>
      refine Finset.le_inf (forall_mem_image.2 fun ⟨b', l⟩ h => inf_le_of_le (mem_inter.1 h).1 ?_) <;>
      obtain rfl : b' = b := mem_singleton.1 (mem_product.1 (mem_inter.1 h).2).1
    exacts [le_rfl, ((tw _).map_perm ..).ge]
  · rw [← image_union, ← union_inter_distrib_right, card_image_of_injOn]
    intro p h p' h' e
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, B, mem_product, mem_singleton] at h h'
    exact Prod.ext (h.2.1.trans h'.2.1.symm) (Fin.ext e)

theorem width_multiple (n : ℕ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ᶠ y in c.generic, ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ (v : L.Place) k,
    corank (val v (c.σ.T k k₀) ⊔ val v (univ.inf fun b => ψ b ((n • c.N (c.gap / 8) 1 1).K k))) ≤ ε := by
  obtain ⟨H, f, H0, s, e⟩ := stage (c := c) β n
  generalize n • c.N (c.gap / 8) 1 1 = D at e ⊢
  obtain ⟨i₀, tail⟩ := Metric.cauchySeq_iff'.1 s.tendsto_sum_tsum_nat.cauchySeq ε hε
  simp only [← eventually_imp_distrib_left, ← eventually_countable_forall] at e
  refine ⟨H * i₀, ?_⟩
  filter_upwards [e, eventually_countable_forall.2 fun k => c.eventually_dom (D.alg_K k)] with y e d ψ tw v k
  refine (corank_le_sum (K := fun k => univ.inf fun b => ψ b (D.K k)) (fun h => ?_) (fun i k l l' => e i k l l' ψ tw v) i₀ k k
    (by nlinarith)).trans ?_
  · simp only [comap_finsetInf, ← PHom.map_comap _ _ (d _), D.comap_widen, le_rfl]
  · have := tail (i₀ + k) le_self_add
    rw [sum_range_add, dist_self_add_left] at this
    exact (le_abs_self _).trans this.le

theorem width_pure {D : c.Div} {S : Set Z} (k : IsCompact S) (p : D.PureOn S) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ᶠ y in c.generic,
    ∀ ψ : β → PartialRankEmbedding y.Dom L, (∀ b, Twist c (ψ b)) → ∀ (v : L.Place) k,
      corank (val v (c.σ.T k k₀) ⊔ val v (univ.inf fun b => ψ b (D.K k))) ≤ ε := by
  have γ := c.gap_pos
  have η : 0 < ε / (Fintype.card β + 1) := by positivity
  obtain ⟨U, n, cover⟩ := exists_cover k p (r := c.gap / 8) (by positivity) (by linarith) η
  obtain ⟨k₀, e⟩ := width_multiple (c := c) (β × U) n η
  generalize n • c.N (c.gap / 8) 1 1 = N at e cover
  refine ⟨k₀, ?_⟩
  filter_upwards [e, eventually_countable_forall.2 fun k => (c.eventually_dom (D.alg_K k)).and (c.eventually_dom (N.alg_K k))]
    with y e d ψ tw v k
  specialize e (fun p => (ψ p.1).comp ((c.tr p.2).restrict fun _ _ _ => y.alg) fun _ _ _ => y.dom_tr _)
    (fun p => ⟨fun h => show ψ _ (c.tr _ _) = _ by simp [h, (tw _).const h],
      fun g X => show ψ _ (c.tr _ _) = perm g (ψ _ (c.tr _ X)) by simp [(tw _).map_perm],
      fun z => show Letter c (ψ _ (c.tr _ _)) by simp [(tw _).letter]⟩) v k
  refine (corank_le_corank_add_excess₂ _ _).trans ((add_le_add e (d := ∑ _ : β, ε / (Fintype.card β + 1)) ?_).trans_eq (by simp; field_simp; ring))
  grw [excess_sup_sup, excess_self₃, zero_add, Spec.excess_spec_le, ← univ_product_univ, inf_product_left, exc_finsetInf_le_sum₂]
  refine sum_le_sum fun b _ => (cover k).trans_eq' ?_
  have t u (_ : u ∈ U) := y.dom_tr u (d k).2
  rw [← (ψ b).exc_apply_apply (Class.finsetInf _ t) (d k).1, (ψ b).map_finsetInf t, ← inf_attach]; rfl

theorem width {D : c.Div} {S : Set Z} (β β' : Type) [Finite β] [Finite β'] {ε} (k : IsCompact S) (p : D.PureOn S) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ᶠ y : c.Point in c.generic, ∀ (z : β → Z) (z' : β' → Z) (v : L.Place) (k : ℕ),
      corank (val v (c.σ.T k k₀) ⊔ val v ((inter fun i => c.tr (z i) (D.K k)) ⊓ inter fun i => y (c.tr (z' i) (D.K k)))) ≤ ε := by
  have := Fintype.ofFinite (β ⊕ β')
  refine (width_pure (β ⊕ β') k p hε).imp fun k₀ h => h.mono fun y h z z' v k => ?_
  convert h (Sum.elim (fun i => (c.tr (z i)).restrict fun _ _ _ => y.alg) fun i => (z' i • y).emb) ?_ v k using 4
  · apply GaussianFoundations.Lin.Sub.ext; intro; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_inter, mem_finsetInf, mem_univ, forall_const, Sum.forall]; rfl
  rintro (i | i)
  exacts [⟨by simp +contextual, by simp, fun u => ⟨u * z i, by simp⟩⟩,
    ⟨(z' i • y).map_const, (z' i • y).map_perm, fun u => ⟨u, .inr ⟨z' i • y, rfl⟩⟩⟩]

end GaussianFoundations.Fibres
end
end

-- Fibres/Main.lean
section
noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Places Filter Topology Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ε r : ℝ} {ι : Type} [Finite ι]

theorem dist_offset {s s' : Z} (z z' : Z) (h : s ∈ Metric.ball 1 (r / 2)) (h' : s' ∈ Metric.ball 1 (r / 2)) :
    dist ((s * z)⁻¹ * (s' * z')) (z⁻¹ * z') < r := by
  rw [show z⁻¹ * z' = (s * z)⁻¹ * (s * z') by group, dist_mul_left, dist_mul_right]
  linarith [dist_triangle_right s' s 1, Metric.mem_ball.1 h, Metric.mem_ball.1 h']

variable (c) in
def Separates (K : L.Sub ι) (δ r : ℝ) : Prop :=
  (∀ (v : L.Place) (z z'), dist (val v (c.tr z K)) (val v (c.tr z' K)) ≤ δ → ∃ u ∈ c.stab v, dist u (z⁻¹ * z') < r) ∧
    ∀ᶠ y : c.Point in c.generic, ∀ v z z', dist (val v (c.tr z K)) (val v (y (c.tr z' K))) ≤ δ → ∃ s, y.Pure v s ∧ dist s (z⁻¹ * z') < r

theorem Separates.mono {κ : Type} [Finite κ] {K : L.Sub ι} {K' : L.Sub κ} {δ δ'} (h : Separates c K δ r)
    (H : ∀ᶠ y in c.generic, ∀ (v : L.Place) (x : c.Valued (Fib v)) (x' : PPoint (y.Dom ⊓ c.C.toClass) y.Dom (Fib v)), Agree x x' →
      dist (x K') (x' K') ≤ δ' → dist (x K) (x' K) ≤ δ) : Separates c K' δ' r := by
  obtain ⟨y, e⟩ := H.exists
  refine ⟨fun v z z' l => h.1 v z z' (e v (shift z (c.place v)) ((shift z' (c.place v)).restrict inf_le_left inf_le_right fun _ _ _ => y.alg)
    (fun _ _ _ h => by simp [h]) l), ?_⟩
  filter_upwards [h.2, H] with y h e v z z' l
  exact h v z z' (e v (shift z (c.place v)) (genericAt (z' • y) v) (fun _ _ X h => show _ = val v (y (c.tr z' X)) by simp [h]) l)

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem remainders {β : Type} [Fintype β] {D : β → c.Div} {S : β → Set Z} (k : ∀ i, IsCompact (S i)) (p : ∀ i, (D i).PureOn (S i)) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (v : L.Place) (z : β → Z), (Pairwise fun i j => ∀ s ∈ S i, ∀ s' ∈ S j, (s * z i)⁻¹ * (s' * z j) ∉ c.stab v) →
      corank (inter fun i => val v (c.tr (z i) ((D i).K k))) ∈ Set.Icc (∑ i, (D i).mass - ε) (∑ i, (D i).mass) := by
  obtain ⟨k₀, e⟩ := width (D := univ.sup D) β Empty (isCompact_iUnion k) (sup_induction (p := (Curve.Div.PureOn · _)) .rfl
    (fun _ h _ h' => by simpa using h.sup h') fun i _ => (p i).mono (Set.subset_iUnion S i)) hε
  obtain ⟨y, e⟩ := e.exists
  filter_upwards [eventually_ge_atTop k₀] with w big v z h
  have t := corank_points (x := fun i => shift (z i) (c.place v)) (fun _ _ _ _ _ h => by simp [h]) k p
    (fun i j n s m s' m' e => h n s m s' m' (c.meet_self.1 fun _ _ B a => by simpa using e B a)) univ
  rw [inter_eq_inf]
  refine ⟨sub_le_iff_le_add'.2 (le_of_tendsto t ((eventually_ge_atTop w).mono fun k l => ?_)), (corank_finsetInf_le ..).trans <|
    sum_le_sum fun i _ => (corank_K (shift (z i) (c.place v)) ((D i).alg_K w)).trans_le (min_le_left ..)⟩
  refine (corank_widen c l ?_).trans (add_le_add (le_trans (corank_anti (sup_le_sup ?_ ?_)) (e z nofun v k)) le_rfl)
  · rw [comap_finsetInf]
    exact inf_mono_fun fun i _ => (shift (z i) (c.place v)).le_comap (by simp) (by simp) ((D i).comap_widen l).ge
  · exact (val v).mono (c.σ.T_mono k (mod_cast big))
  · exact Finset.le_inf fun i m => (val v).mono <| inf_le_of_left_le <| (inter_le _ i).trans <|
      (c.tr (z i)).mono (by simp) (by simp) (Curve.Div.K_anti (le_sup m) k)

theorem separates_K {D : c.Div} {S : Set Z} (m : 0 < D.mass) (k : IsCompact S) (near : S ⊆ Metric.ball 1 (r / 2)) (p : D.PureOn S) :
    ∀ᶠ w in atTop, Separates c (D.K w) (D.mass / 2) r := by
  have key {v} {C P C' P'} (x : PPoint C P (Fib v)) (x' : PPoint C' P' (Fib v)) (d : ∀ k, P (D.K k)) (d' : ∀ k, P' (D.K k)) {w k₀ : ℕ} (l : k₀ ≤ w)
      (h : dist (x (D.K w)) (x' (D.K w)) ≤ D.mass / 2) (e : ∀ k, corank (val v (c.σ.T k k₀) ⊔ x (D.K k) ⊓ x' (D.K k)) ≤ D.mass / 4) :
      ¬Tendsto (fun k => overlap ⊤ (x (D.K k)) ⊤ (x' (D.K k))) atTop (𝓝 0) := fun t => by
    obtain ⟨k, small, lk, big⟩ := ((t.eventually_lt_const (half_pos m)).and <|
      (eventually_ge_atTop w).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop D.mass)).exists
    have a := corank_widen c lk (N' := x (D.K k) ⊓ x' (D.K k))
      (inf_le_inf (x.le_comap (d w) (d k) (D.comap_widen lk).ge) (x'.le_comap (d' w) (d' k) (D.comap_widen lk).ge))
    grw [corank_anti (sup_le_sup ((Places.val v).mono (c.σ.T_mono k (Nat.cast_le.2 l))) le_rfl), e k] at a
    have b := corank_sup_add_inf (x (D.K k)) (x' (D.K k))
    rw [corank_K x (d k), corank_K x' (d' k), min_eq_left big] at b
    have u := (corank_K x (d w)).trans_le (min_le_left ..)
    have u' := (corank_K x' (d' w)).trans_le (min_le_left ..)
    rw [overlap_top, rk_top] at small
    unfold corank at a b u u'
    linarith [rk_inf_eq_dist (x (D.K w)) (x' (D.K w))]
  obtain ⟨k₁, e₁⟩ := width Bool Empty k p (ε := D.mass / 4) (by positivity)
  obtain ⟨k₂, e₂⟩ := width Unit Unit k p (ε := D.mass / 4) (by positivity)
  obtain ⟨_, e₁⟩ := e₁.exists
  filter_upwards [eventually_ge_atTop k₁, eventually_ge_atTop k₂] with w l₁ l₂
  refine ⟨fun v z z' h => by_contra fun n => key (shift z (c.place v)) (shift z' (c.place v)) D.alg_K D.alg_K l₁ h (fun k => ?_) ?_, ?_⟩
  · refine le_trans (corank_anti (sup_le_sup_left (le_trans ((val v).mono ?_) ((val v).inf_le ..)) _)) (e₁ (cond · z z') nofun v k)
    exact inf_le_of_left_le (le_inf (inter_le _ true) (inter_le _ false))
  · refine (overlap_points (x := shift z (c.place v)) (x' := shift z' (c.place v)) (fun _ _ _ h => by simp [h]) D.zero_le D.zero_le k k p p
      (fun s m s' m' e => n ⟨_, c.meet_self.1 fun _ _ B a => ?_, dist_offset z z' (near m) (near m')⟩) (isFlat_top _)).congr (by simp)
    simpa using e B a
  filter_upwards [e₂, overlap_generic D.zero_le D.zero_le k k p p, eventually_countable_forall.2 fun k => c.eventually_dom (D.alg_K k)]
    with y e t d v z z' h
  refine by_contra fun n => key (shift z (c.place v)) (genericAt (z' • y) v) D.alg_K d l₂ h (fun k => ?_)
    ((t v z z' fun s m s' m' e => n ⟨_, e, dist_offset z z' (near m) (near m')⟩).congr (by simp))
  refine le_trans (corank_anti (sup_le_sup_left (le_trans ((val v).mono ?_) ((val v).inf_le ..)) _)) (e (fun _ => z) (fun _ => z') v k)
  exact inf_le_inf (inter_le _ ()) (inter_le _ ())

variable (c)

theorem exists_separates (r0 : 0 < r) : ∃ (K : L.Sub Unit) (δ : ℝ), c.Expr K ∧ On c.σ.sitesᶜ K ∧ 0 < δ ∧ Separates c K δ r := by
  obtain ⟨D, S, m, k, near, p⟩ := c.exists_pure (Metric.ball_mem_nhds 1 (half_pos r0))
  obtain ⟨w, s, w0⟩ := ((separates_K m k near p).and (eventually_gt_atTop 0)).exists
  obtain ⟨K, e, close⟩ := Class.closure_iff.1 (D.alg_K w) (D.mass / 8) (by positivity)
  obtain ⟨T, cT, o⟩ := exists_on K
  have := Fin.pos_iff_nonempty.1 w0
  obtain ⟨Φ, pk, cΦ, oΦ⟩ := c.C.ample.exists_packing (Fin w) cT
  obtain ⟨g, off⟩ := exists_on_compl c.σ.countable (pack Φ K)
  have a := c.alg_of_expr e
  have i := On.indep_compl o oΦ
  have e' := c.Expr.pack (c.C.expr_const cΦ) e
  refine ⟨_, D.mass / 4 / w, c.C.expr_perm g e', off, by positivity, s.mono ?_⟩
  filter_upwards [c.eventually_dom (D.alg_K w), c.eventually_dom a, c.eventually_dom (c.alg_of_const cΦ)] with y d dK dΦ v x x' ag h
  rw [x.map_perm g (c.alg_of_expr e'), x'.map_perm g (y.Dom.pack dΦ dK), Emb.dist_eq, x.map_pack cΦ pk a i, x'.map_pack ⟨dΦ, cΦ⟩ pk dK i,
    ← ag _ cΦ, (x.isPacking cΦ pk).dist_pack (x.indep a (x.le cΦ) i) (ag _ cΦ ▸ x'.indep dK dΦ i), Nat.card_fin,
    div_le_div_iff_of_pos_right (by positivity)] at h
  linarith [dist_triangle4_right (x (D.K w)) (x' (D.K w)) (x K) (x' K), x.dist_le (D.alg_K w) a, x'.dist_le d dK]

instance inst : Fibres c where
  enough_sections r b o hε := (enough (σ := c.σ) ⟨r, b, o⟩ hε).mono fun _ h v => h (c.place v)
  tendsto_overlap a l l' k k' e e' h := by simpa using overlap_points a l l' k k' e e' h (isFlat_top _)
  tendsto_corank a k p h := by simpa only [inter_eq_inf] using corank_points a k p h univ
  bounded_width := width
  chinese_remainders := remainders
  exists_near_recurrence := exists_separates c
  isolation r0 := by
    classical
    obtain ⟨K, δ, e, -, δ0, -, h⟩ := exists_separates c r0
    obtain ⟨U, η, η0, H⟩ := c.close_near (c.alg_of_expr e) δ0
    refine ⟨insert 1 U, η, by simp, η0, ?_⟩
    filter_upwards [h, H] with y h H v z z' l using h v z z' (H v z z' fun u m => l u (by simp [m]))

end GaussianFoundations.Fibres
end
end

-- RiemannRoch/Stage/Hull.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι : Type} [Finite ι] {a : ℝ}

theorem cost_card_sub_rk_add_mul_exc_nonneg (p : 0 ≤ a) (K R : L.Sub ι) : 0 ≤ Nat.card ι - rk K + a * exc K R := add_nonneg (sub_nonneg.2 (rk_le_card K)) (mul_nonneg p (exc_nonneg ..))

theorem hull_le {K R : L.Sub ι} (p : 0 ≤ a) (h : Neutral K) : hull a R ≤ Nat.card ι - rk K + a * exc K R :=
  csInf_le ⟨0, Set.forall_mem_image.2 fun K _ => cost_card_sub_rk_add_mul_exc_nonneg p K R⟩ ⟨K, h, rfl⟩

theorem le_hull {R : L.Sub ι} {H : ℝ} (h : ∀ K, Neutral K → H ≤ Nat.card ι - rk K + a * exc K R) : H ≤ hull a R :=
  le_csInf ⟨_, ⊤, Neutral.top, rfl⟩ (Set.forall_mem_image.2 h)

theorem hull_nonneg (p : 0 ≤ a) (R : L.Sub ι) : 0 ≤ hull a R := le_hull fun K _ => cost_card_sub_rk_add_mul_exc_nonneg p K R

theorem exists_minimiser {R : L.Sub ι} {H : ℝ} (p : 0 ≤ a) (h : hull a R < H) :
    ∃ K, Neutral K ∧ Nat.card ι - rk K ≤ H ∧ a * exc K R ≤ H := by
  obtain ⟨_, ⟨K, n, rfl⟩, l⟩ := exists_lt_of_csInf_lt (by exact ⟨_, ⊤, Neutral.top, rfl⟩) h
  exact ⟨K, n, by linarith [mul_nonneg p (exc_nonneg K R)], by linarith [rk_le_card K]⟩

theorem hull_mono {R R' : L.Sub ι} {b : ℝ} (p : 0 ≤ a) (l : a ≤ b) (h : R' ≤ R) : hull a R ≤ hull b R' :=
  le_hull fun K n => (hull_le p n).trans (by have := p.trans l; have := exc_nonneg K R; gcongr; exact excess_mono₃ le_rfl h)

theorem hull_perm (p : 0 ≤ a) (g) (R : L.Sub ι) : hull a (perm g R) = hull a R := by
  have h g (R : L.Sub ι) : hull a (perm g R) ≤ hull a R :=
    le_hull fun K n => by simpa using hull_le (R := perm g R) p ((neutral_perm g).2 n)
  exact (h g R).antisymm (by simpa using h g⁻¹ (perm g R))

theorem hull_inf_le (p : 0 ≤ a) (R R' : L.Sub ι) : hull a (R ⊓ R') ≤ hull a R + hull a R' := by
  refine sub_le_iff_le_add.1 (le_hull fun K n => sub_le_comm.1 (le_hull fun K' n' => ?_))
  linarith [hull_le (R := R ⊓ R') p (Neutral.inf n n'), rk_sup_add_inf K K', rk_le_card (K ⊔ K'),
    mul_le_mul_of_nonneg_left (excess_inf_inf K K' R R') p]

theorem hull_sup_pow {R : L.Sub ι} {Y : L.Sub Unit} (p : 0 ≤ a) (i : Indep R Y) : (1 - rk Y) * hull a R ≤ hull a (R ⊔ Y.pow ι) := by
  refine le_hull fun X n => ?_
  obtain ⟨S, T, hS, hT, d, oR, oY⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ hS hT hS d
  have key ε (e : ε > 0) : hull a R - ((rk Y + ε) * hull a R + ε * (a * Nat.card ι)) ≤ Nat.card ι - rk X + a * exc X (R ⊔ Y.pow ι) := by
    obtain ⟨j, large, j0⟩ := ((eventually_sum_min_binTail e).and (eventually_gt_atTop 0)).exists
    specialize large (rk Y) (hull a R) (a * Nat.card ι) (rk_nonneg _) (rk_le_one _) (hull_nonneg p _) (by positivity)
    have ranks := sum_rk_sorted (fun i => perm (g i) X) j
    have errors := sum_excess_sorted_le₂ (fun i => perm (g i) X) (fun i => perm (g i) (R ⊔ Y.pow ι)) j
    simp only [Emb.excess_hom_eq, Emb.rk_eq] at ranks errors
    simp only [Hom.map_sup, Lax.map_pow, On.fixed oR (c.fix _)] at errors
    set K := sorted (fun i => perm (g i) X) j
    set B := sorted (fun i => R ⊔ (perm (g i) Y).pow ι) j with hB
    have := sum_le_sum fun r (m : r ∈ range j) => show hull a R - min (hull a R) (a * Nat.card ι * binTail (rk Y) j (r + 1)) ≤
        Nat.card ι - rk (K (r + 1)) + a * exc (K (r + 1)) (B (r + 1)) by
      have : exc (B (r + 1)) R ≤ Nat.card ι * binTail (rk Y) j (r + 1) := by
        rw [hB, sorted_sup_pow (fun i _ => c.indep_shared oR oY i) (mem_range.1 m), ← c.rk_sorted oY, ← rk_pow, exc, sup_right_comm, sup_idem]
        exact sub_le_iff_le_add'.2 (rk_sup_le ..)
      refine sub_le_comm.1 (le_min (by linarith [cost_card_sub_rk_add_mul_exc_nonneg p (K (r + 1)) (B (r + 1))]) ?_)
      nlinarith [hull_le (K := K (r + 1)) (R := R) p (Neutral.sorted fun i _ => (neutral_perm _).2 n), excess_triangle₄ (K (r + 1)) (B (r + 1)) R]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this ranks errors
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 j0)
    linarith [mul_le_mul_of_nonneg_left errors p]
  refine le_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds ?_) (eventually_nhdsWithin_of_forall key)
  exact Continuous.tendsto' (by fun_prop) _ _ (by ring)

theorem hull_sup {R Y : L.Sub Unit} (p : 0 ≤ a) (i : Indep R Y) : (1 - rk Y) * hull a R ≤ hull a (R ⊔ Y) := by
  simpa using hull_sup_pow p i

theorem hull_pow_sup {R : L.Sub Unit} {Y : L.Sub ι} (p : 0 ≤ a) (i : Indep Y R) : (Nat.card ι - rk Y) * hull a R ≤ hull a (R.pow ι ⊔ Y) := by
  cases isEmpty_or_nonempty ι
  · exact (mul_nonpos_of_nonpos_of_nonneg (by simp) (hull_nonneg p _)).trans (hull_nonneg p _)
  refine le_hull fun X n => ?_
  obtain ⟨S, hS, oR, oY, oX⟩ := Site.exists_large ((eventually_on R).and ((eventually_on Y).and (eventually_on X)))
  obtain ⟨Φ, h, b, e, o⟩ := exists_fresh_packing L ι hS
  have k := (hull_sup (R := R) (Y := pack Φ Y) p (Indep.symm (by unfold pack; (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))))).trans (hull_le p (Neutral.pack ⟨b, e⟩ n))
  have ob := (On _).packBase o
  have : R ⊔ pack Φ Y = pack Φ (R.pow ι ⊔ Y) := by rw [h.packs.pack_sup (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), h.packs.pack_pow (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; simp
  rw [this, h.excess_pack_eq_div_card (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), h.rk_pack (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), h.rk_pack (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), Nat.card_unique (α := Unit)] at k
  have c : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  field_simp at k
  simpa using k

theorem excess_le_of_slopes₃ {R : L.Sub Unit} {X Y' Y : L.Sub ι} {s b δ : ℝ} (n : Neutral X) (hR : Bdl R) (h : IsSubbundlePair Y' Y) (i' : Indep Y' R)
    (i : Indep Y R) (sR : SlopesLe 0 R ⊤ s) (sY : SlopesLe 0 Y ⊤ b) (sY' : SlopesLe 0 Y' Y (-s - δ)) :
    δ * exc X (R.pow ι ⊔ Y') ≤ (δ + s + b) * exc X (R.pow ι ⊔ Y) := by
  have key {Y' Y : L.Sub ι} {b} (h : IsSubbundlePair Y' Y) (i' : Indep Y' R) (i : Indep Y R) (H : SlopesLe 0 Y' Y b) :
      ht (X ⊓ (Y' ⊔ R.pow ι)) - ht (X ⊓ (Y ⊔ R.pow ι)) ≤ (b + s) * (rk (X ⊓ (Y ⊔ R.pow ι)) - rk (X ⊓ (Y' ⊔ R.pow ι))) := by
    have p := adds_sup_pow h hR
    obtain ⟨b', b, l⟩ := p.isSubbundlePair_tensor
    exact slopesLe_zero.1 ((p.le H sR).of_inf p.isSubbundlePair_tensor (Bdl.inf n.1 b) inf_le_right (by rw [inf_assoc, inf_eq_right.2 l])) _
      (Bdl.inf n.1 b) (inf_le_inf_left _ l) le_rfl
  have low := key h i' i sY'
  have high := key (isSubbundlePair_top h.2) i .top_left sY
  rw [top_sup_eq, inf_top_eq, n.2] at high
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sup_comm _ Y, sup_comm _ Y']
  linarith [ht_nonneg (Bdl.inf n.1 (Bdl.sup h.1 (Bdl.pow hR)))]

theorem hull_sup_perm {R Y : L.Sub Unit} {g} (p : 0 ≤ a) (i : Indep R Y) (i' : Indep R (perm g Y)) :
    hull a (R ⊔ perm g Y) = hull a (R ⊔ Y) := by
  obtain ⟨S, T, hS, hT, d, oR, oY⟩ := i.exists_countable
  obtain ⟨U, oR', oY'⟩ := i'
  obtain ⟨k, fix, move⟩ := Site.exists_glue₂ (S := S ∩ U) (T := T ∩ g ⁻¹' Uᶜ) (hS.mono Set.inter_subset_left)
    (hT.mono Set.inter_subset_left) 1 g (d.mono Set.inter_subset_left Set.inter_subset_left)
    (by rw [Set.image_inter_preimage]; exact disjoint_compl_right.mono (by simp) Set.inter_subset_right)
  rw [← hull_perm p k (R ⊔ Y), Hom.map_sup, On.fixed (On.inter oR oR') fix, On.congr (On.inter oY (on_perm.1 oY')) move]

end GaussianFoundations.RiemannRochFamily
end
end

-- RiemannRoch/Stage/MultiplicityStabilisation.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Real Filter Topology
variable {L : Lin} [World L] {η Q s D a : ℝ}

theorem Block.le_hull {R I : L.Sub Unit} (h : Block η Q s D I) (η0 : 0 < η) (η5 : η ≤ 1 / 5) (Q0 : 0 < Q) (s0 : 0 < s) (b : Bdl R)
    (sR : SlopesLe 0 R ⊤ s) (i : Indep R I) (p : 0 ≤ a) : D / s * hull a R ≤ (1 + 5 * η) * hull ((η + 1 + Q) / η * a) (R ⊔ I) := by
  obtain ⟨S, T, hS, hT, d, oR, oI⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ hS hT hS d
  have D0 := h.pos
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, (1 + 2 * η) * s / D ≤ j ∧ j < (1 + 2 * η) * s / D + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  rw [div_le_iff₀ D0] at lo
  replace hi : j * D ≤ (1 + 3 * η) * s := by grw [hi, add_mul, div_mul_cancel₀ _ D0.ne']; linarith [h.le]
  have p' : 0 ≤ (η + 1 + Q) / η * a := by positivity
  have iR (d : Finset ℕ) : Indep (d.inf fun k => perm (g k) I) R := .finsetInf fun k _ => (c.indep_shared oR oI k).symm
  have cuts (j : ℕ) : hull ((η + 1 + Q) / η * a) (R ⊔ (range j).inf fun k => perm (g k) I) ≤ j * hull ((η + 1 + Q) / η * a) (R ⊔ I) := by
    induction j with
    | zero => simpa using hull_le (R := (⊤ : L.Sub Unit)) p' Neutral.top
    | succ j ih =>
      have := inf_sup_pow (c.indep_shared oR oI j).symm (iR (range j))
      simp only [show R.pow Unit = R by simp, sup_comm _ R] at this
      grw [range_add_one, inf_insert, this, hull_inf_le p', ih, hull_sup_perm p' i (c.indep_shared oR oI j)]
      push_cast; linarith
  have small := h.rk_step_le η0 (by linarith) s0 (c.indep oI oI) (d := range j) (by rw [card_range]; nlinarith only [hi, η5, s0])
  have high := SlopesLe.finsetInf (s := range j) (fun k _ => h.slopes.perm (isSubbundlePair_top h.bdl) (g k)) fun k _ => (isSubbundlePair_top h.bdl).perm (g k)
  simp only [Lax.map_top, Finset.inf_top, card_range] at high small
  have q := isSubbundlePair_bot (Bdl.finsetInf (s := range j) fun k _ => (subbundle_perm_iff (g k)).2 h.bdl)
  specialize cuts j; specialize iR (range j)
  generalize ((range j).inf fun k => perm (g k) I) = Y at *
  have i' := Indep.step .bot_left iR q (η * s - j * D)
  have : hull a (R ⊔ step ⊥ Y (η * s - j * D)) ≤ hull ((η + 1 + Q) / η * a) (R ⊔ Y) := RiemannRochFamily.le_hull fun X n => by
    have := excess_le_of_slopes₃ (δ := η * s) n b (subquotient_step_right q _) i' iR sR high ((slopesLe_step q _).mono (by linarith))
    rw [show R.pow Unit = R by simp, ← le_div_iff₀' (by positivity)] at this
    grw [hull_le p n, this]; apply le_of_eq; field_simp
  have H := hull_nonneg p R
  have H' := hull_nonneg p' (R ⊔ I)
  grw [← hull_sup p i'.symm, small, cuts] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 - η)
  linear_combination D * this + hull ((η + 1 + Q) / η * a) (R ⊔ I) * (hi + 5 * η * s * η5)

theorem hull_sup_subset {R : L.Sub Unit} {Y : ℕ → L.Sub Unit} {d t : Finset ℕ} {e : ℝ} (p : 0 ≤ a) (e0 : 0 ≤ e) (i : ∀ j, Indep R (Y j))
    (iY : Pairwise fun j k => Indep (Y j) (Y k)) (r : ∀ j ∈ d, e ≤ 1 - rk (Y j)) (l : t ⊆ d) :
    e ^ #(d \ t) * hull a (R ⊔ t.sup Y) ≤ hull a (R ⊔ d.sup Y) := by
  have := hull_sup (R := R ⊔ t.sup Y) (Y := (d \ t).sup Y) p <| .symm <| .finsetSup fun j m =>
    .symm <| (i j).sup_left <| .finsetSup fun k n => iY (ne_of_mem_of_not_mem n (mem_sdiff.1 m).2)
  rw [sup_assoc, ← sup_union, union_sdiff_of_subset l, rk_finsetSup_indep (iY.set_pairwise _), sub_sub_cancel] at this
  refine (mul_le_mul_of_nonneg_right ?_ (hull_nonneg p _)).trans this
  rw [← prod_const]; gcongr with j m; exact r j (mem_sdiff.1 m).1

variable {Z : Flow} {F : Family Z} {B : Bounds} {g : ℕ → Equiv.Perm Site}

structure GaloisData (F : Family Z) (S : Set Site) (g : ℕ → Equiv.Perm Site) (p q : ℕ) (lo hi s : ℝ) (R : F.L.Sub Unit) : Prop where
  le : p ≤ q
  bdl : Bdl R
  sites : On (⋃ k ∈ Set.Ico p q, g k '' S) R
  slopes : SlopesLe 0 R ⊤ s
  members (k) : p ≤ k → k < q → ∃ z, lo ≤ Z.pos z ∧ Z.pos z ≤ hi ∧ perm (g k) (F.A z) ≤ R

namespace GaloisData
variable {S : Set Site} {p q p' q' : ℕ} {lo hi lo' hi' s' : ℝ} {R T : F.L.Sub Unit}

theorem bot (h : 0 ≤ s) : GaloisData F S g p p lo hi s ⊥ := ⟨le_rfl, Bdl.bot, (On _).bot, (slopesLe_bot _).mono h, by omega⟩

theorem mono (h : GaloisData F S g p q lo hi s R) (l : lo' ≤ lo) (l' : hi ≤ hi') (k : s ≤ s') : GaloisData F S g p q lo' hi' s' R :=
  { h with slopes := h.slopes.mono k, members k a b := (h.members k a b).imp fun _ z => ⟨l.trans z.1, z.2.1.trans l', z.2.2⟩ }

variable (d : Pairwise fun j k => Disjoint (g j '' S) (g k '' S)) (h : GaloisData F S g p q lo hi s R)
include d h

protected theorem indep (h' : GaloisData F S g p' q' lo' hi' s' T) (l : q ≤ p') : Indep R T :=
  On.indep h.sites h'.sites <| Set.disjoint_iUnion₂_left.2 fun _ j => Set.disjoint_iUnion₂_right.2 fun _ k => d (j.2.trans_le (l.trans k.1)).ne

theorem sup (h' : GaloisData F S g q q' lo hi s' T) : GaloisData F S g p q' lo hi (s + s') (R ⊔ T) where
  le := h.le.trans h'.le
  bdl := Bdl.sup h.bdl h'.bdl
  sites := by rw [← Set.Ico_union_Ico_eq_Ico h.le h'.le, Set.biUnion_union]; exact (On _).sup (On.inl h.sites) (On.inr h'.sites)
  slopes := (adds_quot_quot h.bdl h'.bdl (h.indep d h' le_rfl)).le h.slopes h'.slopes
  members k a b := (lt_or_ge k q).elim (fun l => (h.members k a l).imp fun _ z => ⟨z.1, z.2.1, le_sup_of_le_left z.2.2⟩)
    fun l => (h'.members k l b).imp fun _ z => ⟨z.1, z.2.1, le_sup_of_le_right z.2.2⟩

end GaloisData

theorem exists_slow (h : F.Obeys B) (d : Pairwise fun j k => Disjoint (g j '' B.S) (g k '' B.S)) {k : ℝ → ℕ} {T : ℝ → ℕ → F.L.Sub Unit}
    {k₁ : ℕ} {G θ N w : ℝ} (G1 : 1 ≤ G) (θ1 : 1 < θ) (N0 : 0 < N) (w0 : 0 ≤ w) (hk : ∀ ξ, 0 < k ξ ∧ k ξ ≤ k₁)
    (hT : ∀ ξ p, GaloisData F B.S g p (p + k ξ) (ξ - w) (ξ + w) ((G - 1) * exp ξ) (T ξ p)) :
    ∃ ξ p Λ R, 0 < Λ ∧ GaloisData F B.S g 0 p (-w) (ξ + w) (exp ξ) R ∧ 0 < hull Λ R ∧
      hull (N * Λ) (R ⊔ T ξ p) ≤ θ * G * (1 - B.r) ^ k ξ * hull Λ R := by
  by_contra! fast
  have E0 := h.corank_pos
  obtain ⟨ℓ, ℓ0, rfl⟩ : ∃ ℓ ≥ 0, exp ℓ = G := ⟨_, log_nonneg G1, exp_log (by positivity)⟩
  have stages (i : ℕ) : ∃ p R, i ≤ p ∧ p ≤ i * k₁ ∧ GaloisData F B.S g 0 p (-w) (i * ℓ + w) (exp (i * ℓ)) R ∧
      (θ * exp ℓ) ^ i * (1 - B.r) ^ p ≤ hull (N ^ i) R := by
    induction i with
    | zero => exact ⟨0, ⊥, le_rfl, by simp, .bot (exp_pos _).le, le_hull (by simp)⟩
    | succ i ih =>
      obtain ⟨p, R, lo, hi, r, l⟩ := ih
      have iℓ : 0 ≤ i * ℓ := by positivity
      refine ⟨p + k (i * ℓ), _, by linarith [(hk (i * ℓ)).1], by linarith [(hk (i * ℓ)).2],
        (r.sup d ((hT (i * ℓ) p).mono (by linarith) le_rfl le_rfl)).mono le_rfl (by push_cast; linarith) ?_, ?_⟩
      · rw [Nat.cast_succ, add_one_mul, exp_add]; linarith
      · grw [pow_succ' N, ← fast _ p _ R (by positivity) r (lt_of_lt_of_le (by positivity) l), ← l]
        apply le_of_eq; ring
  obtain ⟨δ, ⟨δθ, δN⟩, δ0 : 0 < δ⟩ := ((((Continuous.tendsto' (f := fun δ => exp (k₁ * δ)) (by fun_prop) 0 1 (by simp)).eventually_lt_const θ1
    |>.filter_mono nhdsWithin_le_nhds).and ((tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop N)).and self_mem_nhdsWithin).exists
  obtain ⟨i, big⟩ := pow_unbounded_of_one_lt (|B.Γ δ| * exp (2 * w) + 1) ((one_lt_div (exp_pos _)).2 δθ)
  obtain ⟨p, R, lo, hi, r, l⟩ := stages i
  choose! z z0 z1 zR using fun j => r.members j j.zero_le
  obtain ⟨K, n, rK, eK⟩ := h.growth δ δ0 (range p) g z (exp (-w)) (exp (2 * w + i * ℓ)) d (exp_pos _) (one_le_exp (by positivity)) fun j m =>
    ⟨exp_le_exp.2 (z0 j (mem_range.1 m)), by rw [← exp_add]; exact exp_le_exp.2 (by linarith [z1 j (mem_range.1 m)])⟩
  rw [card_range] at rK eK
  have price : N ^ i * exp (-(p / δ)) ≤ exp (i * ℓ) * exp (i * (k₁ * δ)) := by
    grw [show N ≤ exp δ⁻¹ from δN, ← lo, ← exp_nat_mul, ← exp_add, ← exp_add, ← div_eq_mul_inv, add_neg_cancel, exp_le_exp]; positivity
  have size : exp (δ * p) ≤ exp (i * (k₁ * δ)) := by grw [hi]; push_cast; apply le_of_eq; ring_nf
  grw [le_abs_self (B.Γ δ), size, exp_add] at rK
  replace eK := (excess_mono₃ (le_refl K) (Finset.sup_le fun j m => zR j (mem_range.1 m))).trans eK
  grw [hull_le (by positivity) n, Nat.card_unique, Nat.cast_one, rK, eK, ← mul_assoc (N ^ i), price, mul_pow, ← exp_nat_mul] at l
  rw [div_pow, lt_div_iff₀ (by positivity), ← exp_nat_mul] at big
  linarith [mul_lt_mul_of_pos_left big (by positivity : 0 < exp (i * ℓ) * (1 - B.r) ^ p)]

structure Trims (η : ℝ) (A Y : L.Sub Unit) : Prop where
  bdl : Bdl Y
  le : A ≤ Y
  sites {S} : On S A → On S Y
  rk_le : rk Y - rk A ≤ η
  ht_le : ht Y ≤ ht A

theorem trims_step {A : L.Sub Unit} (b : Bdl A) (p : 0 < a) (l : ht A ≤ a * η) : Trims η A (step A ⊤ a) :=
  have q := isSubbundlePair_top b
  ⟨bundle_step q _, le_step q _, fun o => on_step q o (On _).top _, le_of_mul_le_mul_left ((mul_step_le_ht q a).trans l) p,
    (ht_step_le_left q a).trans (sub_le_self _ (mul_nonneg p.le (sub_nonneg.2 (rk_mono (le_step q _)))))⟩

theorem exists_sharp (h : F.Obeys B) (robust : F.HasRobustPositions) {ε : ℝ} (ε0 : 0 < ε) (z : ℕ → Z) (n : ℕ) : ∃ Q > 0, ∃ M : ℝ, ∀ N > 0,
    ∃ (ξ Λ D : ℝ) (R I : F.L.Sub Unit), 0 < Λ ∧ Bdl R ∧ SlopesLe 0 R ⊤ ξ.exp ∧ Indep R I ∧ Block ε Q ξ.exp D I ∧ ξ.exp / D ≤ M ∧ 0 < hull Λ R ∧
      hull (N * Λ) (R ⊔ I) ≤ (1 + ε) * (D / ξ.exp * hull Λ R) ∧ ∀ j < n, ∃ Y g, Trims ε (F.A (z j * Z.real ξ)) Y ∧ Indep (R ⊔ I) (perm g Y) ∧
        hull (N * Λ) (R ⊔ I ⊔ perm g Y) ≤ (1 - B.r) * ((1 + ε) * (D / ξ.exp * hull Λ R)) := by
  have E0 := h.corank_pos
  have E1 := sub_le_self 1 h.r_pos.le
  obtain ⟨η, η0, ηε, η2, ηn⟩ : ∃ η > (0 : ℝ), η ≤ ε ∧ η ≤ 1 / 2 ∧ (1 + η) ^ 2 < (1 + ε) * (1 - η) ^ (n + 1) :=
    ((eventually_le_nhds ε0).and <| (eventually_le_nhds one_half_pos).and <| ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  have η1 : 0 < 1 - η := by linarith
  obtain ⟨t, t0, large⟩ := ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_all_finset (range n)).2 fun j _ =>
    (eventually_ge_atTop |Z.pos (z j)|).and (eventually_ge_atTop (B.C * Z.exp (z j) / (η * (1 - B.r))))).exists
  obtain ⟨Q, Q0, hQ⟩ : ∃ Q > 0, η * Q = 1 + n * t := ⟨(1 + n * t) / η, by positivity, by field_simp⟩
  obtain ⟨k₁, blocks⟩ := exists_blocks h robust η0 η2 Q0
  choose x k hx k0 hk blocks using blocks
  obtain ⟨g, ⟨-, -, d⟩, -⟩ := exists_copies ℕ Set.countable_empty B.countable B.countable (Set.empty_disjoint _)
  replace blocks ξ p : ∃ I, Block η Q ξ.exp ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k ξ) I ∧
      GaloisData F B.S g p (p + k ξ) (ξ - (k₁ + t)) (ξ + (k₁ + t)) (Q * ξ.exp) I := by
    have q := isSubbundlePair_top (Bdl.finsetSup (s := Ico p (p + k ξ)) fun j _ => (subbundle_perm_iff (g j)).2 (h.bdl (Z.real (x ξ))))
    refine ⟨_, blocks ξ g (Ico p (p + k ξ)) (by simp) d, by simp, bundle_step q _, on_step q ((On _).finsetSup fun j m => ?_) (On _).top _,
      slopesLe_step q _, fun j a b => ⟨Z.real (x ξ), ?_, ?_, le_trans (le_sup_of_le (mem_Ico.2 ⟨a, b⟩) le_rfl) (le_step q _)⟩⟩
    · exact On.mono (On.image (h.on_A _) _) (Set.subset_iUnion₂_of_subset j (mem_Ico.1 m) le_rfl)
    all_goals linarith [abs_le.1 (hx ξ), Z.pos_real (x ξ)]
  choose I block hI using blocks
  let Y (ξ : ℝ) j := step (F.A (z j * Z.real ξ)) ⊤ (t * ξ.exp)
  have oY ξ j : On B.S (Y ξ j) := on_step (isSubbundlePair_top (h.bdl _)) (h.on_A _) (On _).top _
  have trims ξ j (m : j ∈ range n) : Trims (η * (1 - B.r)) (F.A (z j * Z.real ξ)) (Y ξ j) := trims_step (h.bdl _) (by positivity) <| by
    grw [h.ht_le, ← (large j m).2, Z.exp_mul, Z.exp_real]; apply le_of_eq; field_simp
  have hY ξ p m (l : m ≤ n) : GaloisData F B.S g p (p + m) (ξ - (k₁ + t)) (ξ + (k₁ + t)) (m * (t * ξ.exp))
      ((range m).sup fun j => perm (g (p + j)) (Y ξ j)) := by
    induction m with
    | zero => exact .bot (by simp)
    | succ m ih =>
      have y := trims ξ m (mem_range.2 l)
      rw [range_add_one, sup_insert, sup_comm, Nat.cast_succ, add_one_mul]
      refine (ih (by omega)).sup d ⟨by simp, (subbundle_perm_iff _).2 y.bdl, On.mono (On.image (oY ξ m) _) (Set.subset_iUnion₂_of_subset (p + m) (by simp) le_rfl),
        by simpa using (slopesLe_step (isSubbundlePair_top (h.bdl _)) _).perm (isSubbundlePair_top y.bdl) (g (p + m)),
        fun j a b => ⟨z m * Z.real ξ, ?_, ?_, by simpa [show j = p + m by omega] using y.le⟩⟩
      all_goals rw [Z.pos_mul, Z.pos_real]; linarith [abs_le.1 (large m (mem_range.2 l)).1, k₁.cast_nonneg (α := ℝ)]
  refine ⟨Q, Q0, 1 / ((1 - η) * Q * (1 - B.r) ^ k₁), fun N N0 => ?_⟩
  obtain ⟨ξ, p, Λ, R, Λ0, r, H0, slow⟩ := exists_slow h d (k := fun ξ => k ξ + n) (k₁ := k₁ + n) (G := (1 + η) * Q) (θ := 1 + η) (w := k₁ + t)
    (T := fun ξ p => I ξ p ⊔ (range n).sup fun j => perm (g (p + k ξ + j)) (Y ξ j))
    (by linarith [show 0 ≤ n * t by positivity]) (by linarith) N0 (by positivity) (fun ξ => by simp [k0, hk]) fun ξ p => add_assoc p _ n ▸ ((hI ξ p).sup d (hY ξ _ n le_rfl)).mono le_rfl le_rfl (by linear_combination ξ.exp * hQ.ge)
  have i j : Indep (R ⊔ I ξ p) (perm (g (p + k ξ + j)) (Y ξ j)) := by
    refine .sup_left (On.indep r.sites (On.image (oY ξ j) _) ?_) (On.indep (hI ξ p).sites (On.image (oY ξ j) _) ?_) <;>
      exact Set.disjoint_iUnion₂_left.2 fun _ ⟨_, _⟩ => d (by omega)
  have sharp u (l : u ⊆ range n) : hull (N * Λ) (R ⊔ I ξ p ⊔ u.sup fun j => perm (g (p + k ξ + j)) (Y ξ j)) ≤
      (1 - B.r) ^ #u * ((1 + ε) * ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k ξ / ξ.exp * hull Λ R)) := by
    have := hull_sup_subset (a := N * Λ) (e := (1 - η) * (1 - B.r)) (by positivity) (by positivity) i
      (fun a b n => On.indep (On.image (oY ξ a) _) (On.image (oY ξ b) _) (d (by simpa)))
      (fun j m => by rw [Emb.rk_eq]; linarith [(trims ξ j m).rk_le, h.rk_eq (z j * Z.real ξ)]) l
    have c := card_range n ▸ card_sdiff_add_card_eq_card l
    generalize #(range n \ u) = v at this c
    refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
    grw [sup_assoc, slow, ← mul_assoc (1 + η), ← sq, ηn, mul_pow, ← pow_le_pow_of_le_one η1.le (by linarith) (by omega : v ≤ n)]
    rw [← c]; apply le_of_eq; field_simp; ring
  refine ⟨ξ, Λ, _, R, _, Λ0, r.bdl, r.slopes, r.indep d (hI ξ p) le_rfl, (block ξ p).mono η0 (exp_pos _) ηε, ?_, H0,
    by simpa using sharp ∅ (by simp), fun j l => ⟨_, _, ?_, i j, by simpa using sharp {j} (by simpa)⟩⟩
  · grw [← pow_le_pow_of_le_one E0.le E1 (hk ξ)]; apply le_of_eq; field_simp
  · have y := trims ξ j (mem_range.2 l)
    exact { y with rk_le := y.rk_le.trans ((mul_le_of_le_one_right η0.le E1).trans ηε) }

end GaussianFoundations.RiemannRochFamily
end
end

-- RiemannRoch/Stage/Main.lean
section
namespace GaussianFoundations.RiemannRochFamily

theorem exists_stage {L : Lin} [World L] {R I : L.Sub Unit} {η ε Q c s D u Λ M N P : ℝ} {m : ℕ} (η0 : 0 < η) (η8 : η ≤ 1 / 8) (ηε : 8 * η * s ≤ ε)
    (Q0 : 0 < Q) (c0 : 0 < c) (u0 : 0 < u) (Λ0 : 0 < Λ) (hs : m + 1 ≤ s) (M1 : 1 ≤ M) (MQ : Q * s ≤ M) (MD : s / D ≤ M)
    (hN : N = (η + 1 + Q) / η) (hP : P = 16 * s * M * (M ^ m * (N * Λ))) (b : Bdl R) (sR : SlopesLe 0 R ⊤ (c * s)) (i : Indep R I)
    (h : Block η Q (c * s) (c * D) I) (low : hull Λ R = u * s) (high : hull (N * P) (R ⊔ I) ≤ (1 + η) * (u * D)) :
    ∃ p : Stage L c ε m, ∀ A Y g, Trims η A Y → Indep (R ⊔ I) (perm g Y) →
      hull (N * P) (R ⊔ I ⊔ perm g Y) ≤ (1 - rk A) * ((1 + η) * (u * D)) → p.Resolves A := by
  have s1 : 1 ≤ s := le_trans (by simp) hs
  have N1 : 1 ≤ N := hN ▸ (one_le_div η0).2 (by linarith)
  have D0 : 0 < D := pos_of_mul_pos_right h.pos c0.le
  have Ds : D ≤ η * s := le_of_mul_le_mul_left (by linarith [h.le]) c0
  have P0 : 0 < P := hP ▸ by positivity
  have NP : 0 ≤ N * P := by positivity
  have ηε' : 8 * η ≤ ε := (le_mul_of_one_le_right (by positivity) s1).trans ηε
  have cut a (p : 0 ≤ a) : D / s * hull a R ≤ (1 + 5 * η) * hull (N * a) (R ⊔ I) := by
    rw [hN, ← mul_div_mul_left D s c0.ne']; exact h.le_hull η0 (by linarith) Q0 (by positivity) b sR i p
  have lowestRankIdeal : u * D * (1 - 5 * η) ≤ hull (N * Λ) (R ⊔ I) := by
    refine le_of_mul_le_mul_left (le_trans ?_ (cut Λ Λ0.le)) (by positivity)
    rw [low]; field_simp; linarith [sq_nonneg η]
  have highR : hull P R < (1 + 8 * η) * (u * s) := by
    refine lt_of_mul_lt_mul_left ((cut P P0.le).trans_lt ?_) (by positivity)
    grw [high]; field_simp; nlinarith only [η0, η8]
  have tiny {X Y : L.Sub Unit} (l : P * exc X Y ≤ 4 * (u * s)) : 4 * M * (M ^ m * (N * Λ) * exc X Y) ≤ u :=
    le_of_mul_le_mul_left (by rw [hP] at l; linarith only [l]) (by positivity : 0 < s)
  have small {X Y : L.Sub Unit} (l : P * exc X Y ≤ 4 * (u * s)) : M ^ m * (N * Λ) * exc X Y ≤ u :=
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (exc_nonneg ..)) (by linarith)).trans (tiny l)
  have drop {X Y : L.Sub Unit} (l : N * P * exc X Y ≤ (1 + 2 * η) * (u * D)) : P * exc X Y ≤ 2 * (u * s) := by
    have := exc_nonneg X Y
    grw [← N1, Ds, η8, η8] at l; linarith only [l, show 0 < u * s by positivity]
  obtain ⟨S, T, hS, hT, d, oR, oI⟩ := i.exists_countable
  obtain ⟨g, copies, -⟩ := exists_copies ℕ hS hT hS d
  have same {a} (p : 0 ≤ a) j := hull_sup_perm p i (copies.indep_shared oR oI j)
  obtain ⟨K₀, n₀, r₀, e₀⟩ := exists_minimiser P0.le highR
  choose K n r e using fun j => exists_minimiser (H := (1 + 2 * η) * (u * D)) NP (((same NP j).trans_le high).trans_lt (by gcongr; linarith))
  simp only [Nat.card_unique, Nat.cast_one] at r₀ r
  grw [η8] at e₀
  replace e j : P * exc (K₀ ⊔ K j) (R ⊔ perm (g j) I) ≤ 4 * (u * s) := by
    grw [excess_sup_le₂, excess_mono₃ (le_refl K₀) le_sup_left]; linarith only [e₀, drop (e j)]
  obtain ⟨U, hU, SU, TU, o₀, o⟩ := Site.exists_large <| (Site.eventually_subset hS).and <|
    (eventually_countable_forall.2 fun j => Site.eventually_subset (hT.image (g j))).and <|
      (eventually_on K₀).and <| eventually_countable_forall.2 fun j => eventually_on (K₀ ⊔ K j)
  refine ⟨{
    s, D, M, u, R, K₀, price := N * Λ, sites := U, base := S, point j := g j '' T, I j := perm (g j) I, K j := K₀ ⊔ K j
    le_s := hs, D_pos := D0, le_M := MD, u_pos := u0, countable := hU, base_subset := SU, point_subset := TU, disjoint := copies.shared
    pairwise := copies.pairwise, isBundle_R := b, on_R := oR, slopes_R := sR, isBundle_I j := (subbundle_perm_iff _).2 h.bdl, on_I j := On.image oI _
    neutral_K₀ := n₀, on_K₀ := o₀, neutral_K j := Neutral.sup n₀ (n j), on_K := o, K₀_le _ := le_sup_left, exc_K j := small (e j)
    D_le := by linarith
    price_pos := by positivity
    slopes_I j := by simpa using (h.slopes.perm (isSubbundlePair_top h.bdl) (g j)).mono (b := c * M) (by linear_combination c * MQ)
    ht_I j := by linarith only [ht_perm (g j) h.bdl, h.ht_le]
    alike j k := ⟨g k * (g j)⁻¹, by simp [Set.image_image], by simp [perm_mul]⟩
    block d l := by
      have := h.rk_step_le η0 (by linarith) (by positivity) (copies.indep oI oI) (d := d) (by linear_combination c * l)
      have ηs : 0 < η * s := by positivity
      grw [rk_mono (step_anti (isSubbundlePair_bot (Bdl.finsetInf fun j _ => (subbundle_perm_iff (g j)).2 h.bdl))
        (show η * (c * s) - d.card * (c * D) ≤ c * (ε - d.card * D) by linear_combination c * (ηε + 7 * ηs.le))), this]
      linarith
    rk_K₀ := by linear_combination r₀ + u * ηε
    mul_excess_K0_le := small (e₀.trans (by gcongr; norm_num))
    K_ne_top j top := by
      have l := hull_le (R := R ⊔ perm (g j) I) (a := N * Λ) (by positivity) Neutral.top
      have t := tiny (e j)
      rw [same (by positivity), rk_top, sub_self, zero_add] at l
      have := exc_nonneg ⊤ (R ⊔ perm (g j) I)
      grw [top, ← one_le_pow₀ M1, one_mul, ← l, ← lowestRankIdeal, η8] at t
      linarith only [t, u0, mul_le_mul_of_nonneg_left (s1.trans ((div_le_iff₀ D0).1 MD)) u0.le]
    rk_K j := by
      grw [← rk_mono (le_sup_right (a := K₀)), r, ← ηε]; field_simp; linarith
    le_hull := by
      grw [← hull_mono Λ0.le (le_mul_of_one_le_left Λ0.le N1) le_rfl, low]; gcongr; linarith
    le_hull_I j := by grw [same (by positivity), ← lowestRankIdeal]; gcongr; linarith }, fun A Y f y iY l k (ok : On Uᶜ _) => ?_⟩
  have oY {S} (o : On S (perm k A)) := on_perm.2 (y.sites (on_perm.1 o))
  have fix : perm (g 0) (R ⊔ I) = R ⊔ perm (g 0) I := by rw [Hom.map_sup, On.fixed oR (copies.fix 0)]
  have move : perm (k * f⁻¹ * (g 0)⁻¹) (perm (g 0) (perm f Y)) = perm k Y := by simp [perm_mul]
  rw [← hull_perm NP (g 0), Hom.map_sup, ← hull_sup_perm NP (iY.perm (g 0)) (g := k * f⁻¹ * (g 0)⁻¹) (by
    rw [fix, move]; exact ⟨U, (On _).sup (On.mono oR SU) (On.mono (On.image oI _) (TU 0)), oY ok⟩), fix, move] at l
  obtain ⟨X, n, r, e⟩ := exists_minimiser (H := (1 - rk A + 2 * η) * (u * D)) NP
    (l.trans_lt (by rw [← mul_assoc]; gcongr; nlinarith only [η0, rk_nonneg A]))
  rw [Nat.card_unique, Nat.cast_one] at r
  refine ⟨perm k Y, X, (subbundle_perm_iff _).2 y.bdl, fun _ => oY, ?_, (ht_perm k y.bdl).trans_le y.ht_le, n, ?_, small (le_trans (drop ?_) ?_)⟩
  · rw [Emb.dist_eq, dist_comm, dist_of_le y.le]; linarith [y.rk_le]
  · dsimp only; linear_combination r + u * D * (ηε' + 6 * η0.le)
  · exact e.trans (by gcongr; simp)
  · gcongr; norm_num

theorem exists_stage_resolves_of_robust {Z : Flow} {G : Family Z} {B} (h : G.Obeys B) (robust : G.HasRobustPositions) {ε : ℝ} (ε0 : 0 < ε) (m : ℕ) (l : Finset Z) :
    ∃ (ξ : ℝ) (P : Stage G.L ξ.exp ε m), ∀ z ∈ l, P.Resolves (G.A (z * Z.real ξ)) := by
  obtain ⟨η, η0, η8, ηε⟩ : ∃ η > (0 : ℝ), η ≤ 1 / 8 ∧ 8 * η * Real.exp m < ε :=
    ((eventually_le_nhds (by norm_num)).and <| ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨Q, Q0, M₀, sharp⟩ := exists_sharp h robust η0 (fun j => l.toList.getD j 1 * Z.real (-m)) l.toList.length
  obtain ⟨M, M1, MQ, MD⟩ : ∃ M, 1 ≤ M ∧ Q * Real.exp m ≤ M ∧ M₀ ≤ M := ⟨max 1 (max (Q * Real.exp m) M₀), by simp⟩
  obtain ⟨N, N0, hN⟩ : ∃ N > 0, N = (η + 1 + Q) / η := ⟨_, by positivity, rfl⟩
  obtain ⟨ξ, Λ, D, R, I, Λ0, b, sR, i, block, ratio, H0, high, list⟩ := sharp (N * (16 * Real.exp m * M * (M ^ m * N))) (by positivity)
  obtain ⟨ξ, rfl⟩ : ∃ x, ξ = x + m := ⟨ξ - m, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ x, D = ξ.exp * x := ⟨D / ξ.exp, by field_simp⟩
  obtain ⟨u, u0, low⟩ : ∃ u > 0, hull Λ R = u * Real.exp m := ⟨hull Λ R / Real.exp m, by positivity, by field_simp⟩
  rw [Real.exp_add] at sR block ratio high list
  rw [mul_div_mul_left _ _ ξ.exp_ne_zero] at ratio high list
  rw [low, show D / Real.exp m * (u * Real.exp m) = u * D by field_simp, mul_assoc N] at high list
  obtain ⟨P, resolves⟩ := exists_stage (m := m) η0 η8 ηε.le Q0 ξ.exp_pos u0 Λ0 (Real.add_one_le_exp _) M1 MQ (ratio.trans MD) hN (by ring)
    b sR i block low high
  refine ⟨ξ, P, fun z mem => ?_⟩
  obtain ⟨j, lt, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 mem)
  obtain ⟨Y, g, y, i, le⟩ := list j lt
  rw [List.getD_eq_getElem _ _ lt, e, mul_assoc, ← Z.real_add, neg_add_cancel_comm_assoc] at y
  exact resolves _ Y g y i (by rwa [h.rk_eq])

theorem exists_stages [HasLimits] {Z : Flow} {F : Family Z} (h : F.Linear) :
    ∃ G, F.Derived G ∧ ((Neutral : Class F.L).HasSwaps → (Neutral : Class G.L).HasSwaps) ∧ G.Linear ∧
    ∀ ε > 0, ∀ (m : ℕ) (l : Finset Z), ∃ (ξ : ℝ) (P : Stage G.L ξ.exp ε m), ∀ z ∈ l, P.Resolves (G.A (z * Z.real ξ)) := by
  obtain ⟨B, h⟩ := h.obeys
  obtain ⟨G, d, swaps, h, robust⟩ := exists_derived_robust h
  exact ⟨G, d, swaps, h.linear, fun _ => exists_stage_resolves_of_robust h robust⟩

end GaussianFoundations.RiemannRochFamily
end

