import Conjectures.Bsd.PortErStripZeroFree.L014
import Conjectures.Bsd.PortErStripZeroFree.L015

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/Reductions/Order.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {V U : L.Div} {v : L.Place} {a s t c : ℝ}

theorem mem_of_ae_place {α : Type*} [TopologicalSpace α] {f : L.Place → α} {S : Set α} (c : ContinuousAt f v) (k : IsClosed S)
    (h : ∀ᵐ w, f w ∈ S) : f v ∈ S :=
  k.closure_subset (c.continuousWithinAt.mem_closure (Measure.dense_of_ae h v) fun _ m => m)

theorem eq_of_ae_place {α : Type*} [TopologicalSpace α] [T2Space α] {f g : L.Place → α} (c : ContinuousAt f v) (c' : ContinuousAt g v)
    (h : ∀ᵐ w, f w = g w) : f v = g v := mem_of_ae_place (f := fun w => (f w, g w)) (c.prodMk c') isClosed_diagonal h

def ordAt (V : L.Div) : L.Place → ℝ≥0∞ := (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose

theorem continuous_ordAt (V : L.Div) : Continuous (ordAt V) :=
  (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose_spec.1
theorem ae_ordAt (V : L.Div) : ∀ᵐ v, ordAt V v = .ofReal (order V v) :=
  (Orders.exists_continuous (measurable_order V).ennreal_ofReal).choose_spec.2.mono fun _ => Eq.symm

theorem law_ideal_eq (h : 0 ≤ V) (v : L.Place) : law (ideal V) v = .dirac (ordAt V v) :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => by
    rw [integral_dirac]
    refine eq_of_ae_place (g := fun w => g (ordAt V w)) (continuous_law _ g.continuous).continuousAt (g.continuous.comp (continuous_ordAt V)).continuousAt ?_
    filter_upwards [law_ideal h, ae_ordAt V] with w l e; rw [l, e, integral_dirac]

theorem ordAt_add (h : 0 ≤ V) (k : 0 ≤ U) (v) : ordAt (V + U) v = ordAt V v + ordAt U v := by
  refine eq_of_ae_place (g := fun w => ordAt V w + ordAt U w) (continuous_ordAt _).continuousAt ((continuous_ordAt V).add (continuous_ordAt U)).continuousAt ?_
  filter_upwards [order_add h k, ae_ordAt V, ae_ordAt U, ae_ordAt (V + U)] with w a b c d
  rw [b, c, d, a, ENNReal.ofReal_add (order_nonneg ..) (order_nonneg ..)]

theorem ordAt_inf (h : 0 ≤ V) (k : 0 ≤ U) (v) : ordAt (V ⊓ U) v = min (ordAt V v) (ordAt U v) := by
  refine eq_of_ae_place (g := fun w => min (ordAt V w) (ordAt U w)) (continuous_ordAt _).continuousAt ((continuous_ordAt V).min (continuous_ordAt U)).continuousAt ?_
  filter_upwards [order_inf h k, ae_ordAt V, ae_ordAt U, ae_ordAt (V ⊓ U)] with w a b c d
  rw [b, c, d, a, ENNReal.ofReal_min]

theorem ordAt_smul (h : 0 ≤ V) (p : 0 ≤ c) (v) : ordAt (c • V) v = .ofReal c * ordAt V v := by
  refine eq_of_ae_place (g := fun w => .ofReal c * ordAt V w) (continuous_ordAt _).continuousAt
    ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (continuous_ordAt V)).continuousAt ?_
  filter_upwards [order_smul h p, ae_ordAt V, ae_ordAt (c • V)] with w a b d
  rw [b, d, a, ENNReal.ofReal_mul p]

theorem hasOrder_iff : HasOrder v V t ↔ 0 ≤ V ∧ 0 ≤ t ∧ ordAt V v = .ofReal t :=
  ⟨fun h => ⟨h.1, h.2, injective_dirac ((law_ideal_eq h.1 v).symm.trans h.law)⟩, fun h => ⟨h.1, h.2.1, h.2.2 ▸ law_ideal_eq h.1 v⟩⟩

theorem hasOrder_toReal (h : 0 ≤ V) (n : ordAt V v ≠ ∞) : HasOrder v V (ordAt V v).toReal := hasOrder_iff.2 ⟨h, by simp [n]⟩

theorem ae_hasOrder (h : 0 ≤ V) : ∀ᵐ v, HasOrder v V (order V v) := (law_ideal h).mono fun _ e => ⟨h, order_nonneg .., e⟩

namespace HasOrder

theorem ordAt (h : HasOrder v V t) : ordAt V v = .ofReal t := (hasOrder_iff.1 h).2.2
theorem unique (h : HasOrder v V s) (k : HasOrder v V t) : s = t := (ENNReal.ofReal_eq_ofReal_iff h.2 k.2).1 (h.ordAt ▸ k.ordAt)
theorem congr (h : HasOrder v V s) (e : s = t) : HasOrder v V t := e ▸ h

protected theorem zero (v : L.Place) : HasOrder v 0 0 := hasOrder_iff.2 ⟨le_rfl, le_rfl, by simpa using ordAt_smul le_rfl le_rfl v⟩

protected theorem add (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V + U) (s + t) :=
  hasOrder_iff.2 ⟨add_nonneg h.1 k.1, add_nonneg h.2 k.2, by rw [ordAt_add h.1 k.1, h.ordAt, k.ordAt, ENNReal.ofReal_add h.2 k.2]⟩

protected theorem smul (h : HasOrder v V t) (p : 0 ≤ c) : HasOrder v (c • V) (c * t) :=
  hasOrder_iff.2 ⟨smul_div_nonneg p h.1, mul_nonneg p h.2, by rw [ordAt_smul h.1 p, h.ordAt, ENNReal.ofReal_mul p]⟩

protected theorem inf (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V ⊓ U) (min s t) :=
  hasOrder_iff.2 ⟨le_inf h.1 k.1, le_min h.2 k.2, by rw [ordAt_inf h.1 k.1, h.ordAt, k.ordAt, ENNReal.ofReal_min]⟩

protected theorem sum {α : Type*} {S : Finset α} {V : α → L.Div} {t : α → ℝ} (h : ∀ i ∈ S, HasOrder v (V i) (t i)) :
    HasOrder v (∑ i ∈ S, V i) (∑ i ∈ S, t i) := by
  induction S using Finset.cons_induction with
  | empty => exact .zero v
  | cons i S m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem le (h : HasOrder v V s) (k : HasOrder v U t) (l : V ≤ U) : s ≤ t := min_eq_left_iff.1 ((inf_eq_left.2 l ▸ h.inf k).unique h)

protected theorem sub (h : HasOrder v V s) (k : HasOrder v U t) (l : U ≤ V) : HasOrder v (V - U) (s - t) := by
  have e := ordAt_add (sub_nonneg.2 l) k.1 v
  rw [sub_add_cancel, h.ordAt, k.ordAt] at e
  exact hasOrder_iff.2 ⟨sub_nonneg.2 l, sub_nonneg.2 (k.le h l), by simp [ENNReal.ofReal_sub _ k.2, e]⟩

protected theorem sup (h : HasOrder v V s) (k : HasOrder v U t) : HasOrder v (V ⊔ U) (max s t) := by
  convert (h.add k).sub (h.inf k) (inf_le_left.trans (le_add_of_nonneg_right k.1)) using 1
  · exact eq_sub_of_add_eq (Subtype.ext (funext fun _ => max_add_min ..))
  · exact eq_sub_of_add_eq (max_add_min ..)

theorem regular (h : HasOrder v V t) (p : 0 < t) : RegularPlace v := ⟨_, (h.smul (inv_nonneg.2 p.le)).congr (inv_mul_cancel₀ p.ne')⟩

theorem tail_ideal (h : HasOrder v V t) (p : 0 ≤ a) : tail (ideal V) v a = if a < t then 1 else 0 := by
  by_cases l : a < t <;> simp [tail, h.law, Measure.real, ENNReal.ofReal_lt_ofReal_iff_of_nonneg p, l]

theorem tail_smul (h : HasOrder v V t) (F : L.Sheaf ι) (p : 0 ≤ a) :
    tail (ideal V • F) v a = if a < t then (Nat.card ι : ℝ) else tail F v (a - t) := by
  rw [tail, law_smul .ideal_left, h.law, Measure.dirac_conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  split_ifs with l
  · rw [← law_real_univ F v]; congr 1
    exact eq_univ_of_forall fun e => ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg p).2 l).trans_le le_self_add
  · rw [tail]; congr 1; ext e
    rw [mem_Ioi, ENNReal.ofReal_sub _ h.2, ENNReal.sub_lt_iff_lt_left (by simp) (ENNReal.ofReal_le_ofReal (not_lt.1 l))]; rfl

theorem lenTo_smul (h : HasOrder v V t) (F : L.Sheaf ι) (a) : lenTo (ideal V • F) v a = lenTo F v (a - t) := by
  have z {a} (l : a ≤ t) : lenTo (ideal V • F) v a = 0 := by
    rw [lenTo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun b m => by simp [h.tail_smul F m.1.le, m.2.trans_le l]
  obtain l | l := le_total a t
  · rw [z l, lenTo_of_nonpos (sub_nonpos.2 l)]
  rw [← sub_zero (lenTo _ v a), ← z le_rfl, lenTo_sub _ _ h.2 l, lenTo, ← intervalIntegral.integral_of_le (sub_nonneg.2 l), ← sub_self t,
    ← intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_of_le l]
  exact setIntegral_congr_fun measurableSet_Ioc fun b m => by simp [h.tail_smul F (h.2.trans m.1.le), m.1.not_gt]

end HasOrder

theorem RegularPlace.exists_order (r : RegularPlace v) (p : 0 ≤ t) : ∃ V, HasOrder v V t := ⟨_, (r.choose_spec.smul p).congr (mul_one t)⟩

theorem HasOrder.tendsto (h : HasOrder v V t) : Tendsto (fun w => (Motives.ordAt V w).toReal) (𝓝 v) (𝓝 t) := by
  simpa [h.ordAt, h.2, Function.comp_def] using (ENNReal.tendsto_toReal (by simp [h.ordAt])).comp ((continuous_ordAt V).tendsto v)

theorem HasOrder.eventually (h : HasOrder v V t) : ∀ᶠ w in 𝓝 v, HasOrder w V (Motives.ordAt V w).toReal :=
  ((continuous_ordAt V).continuousAt.eventually_ne (by simp [h.ordAt])).mono fun _ => hasOrder_toReal h.1

theorem isOpen_regularPlace : IsOpen {v : L.Place | RegularPlace v} := isOpen_iff_eventually.2 fun _ ⟨_, h⟩ =>
  (h.eventually.and (h.tendsto.eventually_const_lt one_pos)).mono fun _ k => k.1.regular k.2

theorem continuous_lenTo_place (F : L.Sheaf ι) {α : Type*} [TopologicalSpace α] {v : α → L.Place} {a : α → ℝ}
    (hv : Continuous v) (ha : Continuous a) : Continuous fun x => lenTo F (v x) (a x) := by
  refine (continuous_prod_of_continuous_lipschitzWith' (fun x : L.Place × ℝ => lenTo F x.1 x.2) (rk (sat F)).toNNReal
    (fun v => .of_dist_le' (abs_lenTo_sub_le F v)) fun a => ?_).comp (hv.prodMk ha)
  have n (e : ℝ≥0∞) : min e (.ofReal (max a 0)) < ∞ := (min_le_right ..).trans_lt ENNReal.ofReal_lt_top
  have c : Continuous fun e : ℝ≥0∞ => (min e (.ofReal (max a 0))).toReal := ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun e => (n e).ne
  refine ((continuous_const (y := Nat.card ι * max a 0)).sub (continuous_law F c)).congr fun w => ?_
  have := (lenTo_le_rk F w (le_max_right a 0)).trans (mul_le_mul_of_nonneg_right (rk_le_card _) (le_max_right a 0))
  rw [Pi.sub_apply, integral_toReal (by fun_prop) (.of_forall n), lintegral_min_law F w (le_max_right ..), ENNReal.toReal_ofReal (sub_nonneg.2 this),
    lenTo_max_zero, sub_sub_cancel]

theorem HasOrder.lenTo_sup_add_inf (h : HasOrder v V a) {F G : L.Sheaf ι} (l : (ideal V).pow ι ≤ G) :
    lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a = lenTo F v a + lenTo G v a := by
  have i (F : L.Sheaf ι) := integrable_lenTo F (integrable_order V)
  have e (F : L.Sheaf ι) : ∫ w, lenTo F w (order V w) = _ := lenMod_order h.1 F
  have H := (integral_eq_iff_of_ae_le ((i (F ⊔ G)).add (i (F ⊓ G))) ((i F).add (i G)) (.of_forall fun w => Places.lenTo_sup_add_inf F G w _)).1 (by
    rw [integral_add' (i _) (i _), integral_add' (i _) (i _), e, e, e, e, len_sup_eq, sup_eq_left.2 l]
    have := len_inf_eq F G ((ideal V).pow ι); rw [inf_eq_right.2 l] at this; linarith)
  have k : IsClosed {x : L.Place × ℝ | lenTo (F ⊔ G) x.1 x.2 + lenTo (F ⊓ G) x.1 x.2 = lenTo F x.1 x.2 + lenTo G x.1 x.2} :=
    isClosed_eq ((continuous_lenTo_place (F ⊔ G) continuous_fst continuous_snd).add (continuous_lenTo_place (F ⊓ G) continuous_fst continuous_snd))
      ((continuous_lenTo_place F continuous_fst continuous_snd).add (continuous_lenTo_place G continuous_fst continuous_snd))
  have o : (Motives.ordAt V v).toReal = a := by simp [h.ordAt, h.2]
  refine o ▸ mem_of_ae_place (f := fun w => (w, (Motives.ordAt V w).toReal)) (continuousAt_id.prodMk (by rw [ContinuousAt, o]; exact h.tendsto)) k ?_
  filter_upwards [H, ae_ordAt V] with w e o
  simpa [o, order_nonneg] using e

variable {D : PrimeDivisors L Nat.Primes} {p q : Nat.Primes}

structure LiesOver (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (v : L.Place) : Prop where
  pos : 0 < D.ord p v
  hasOrder : HasOrder v (D.div p) (D.ord p v)

theorem ae_liesOver (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, LiesOver D p v := by
  filter_upwards [Integers.ae_order_pos D p, Integers.placesOver_ac D p |>.ae_le (ae_hasOrder (D.div_nonneg p))] with v a b using ⟨a, b⟩

namespace LiesOver
variable (h : LiesOver D p v)
include h

theorem regular : RegularPlace v := h.hasOrder.regular h.pos
theorem smul (k : 0 ≤ c) : HasOrder v (c • D.div p) (c * D.ord p v) := h.hasOrder.smul k

theorem other (n : q ≠ p) : HasOrder v (D.div q) 0 := by
  have := ordAt_inf (D.div_nonneg q) (D.div_nonneg p) v
  rw [D.div_inf n, (HasOrder.zero v).ordAt, h.hasOrder.ordAt, eq_comm] at this
  exact hasOrder_iff.2 ⟨D.div_nonneg q, le_rfl, by simpa [h.pos.not_ge] using this⟩

theorem sum {S : Finset Nat.Primes} {Δ : Nat.Primes → ℝ} (k : ∀ q ∈ S, 0 ≤ Δ q) :
    HasOrder v (∑ q ∈ S, Δ q • D.div q) (if p ∈ S then Δ p * D.ord p v else 0) := by
  refine (HasOrder.sum (t := fun q => if q = p then Δ p * D.ord p v else 0) fun q m => ?_).congr (by simp)
  split_ifs with e
  · exact e ▸ (e ▸ h : LiesOver D q v).smul (k q m)
  · simpa using (h.other e).smul (k q m)

end LiesOver
end GaussianFoundations.Motives
end
end

-- Motives/Reductions/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {v : L.Place} {a s t : ℝ}
  {S : Set Site} {X X' : L.Sub ι} {Y : L.Sub κ} {Q R : L.Sub Unit} {F G : L.Sheaf ι}

theorem GaussianFoundations.Motives.twistAt_anti (h : s ≤ t) : twistAt v a t ≤ twistAt v a s := antitone_twistAt v a h

theorem GaussianFoundations.Motives.twistAt_eq_top (p : 0 < a) (h : t ≤ 0) : twistAt v a t = ⊤ :=
  top_le_iff.1 ((rk_eq_card.1 (by simp [rk_twistAt v le_rfl p.le])).ge.trans (twistAt_anti h))

theorem GaussianFoundations.Motives.twistAt_eq_bot (p : 0 < a) (h : a ≤ t) : twistAt v a t = ⊥ :=
  le_bot_iff.1 ((twistAt_anti h).trans (rk_eq_zero.1 (by simp [rk_twistAt v p.le le_rfl, p.ne'])).le)

theorem GaussianFoundations.Motives.twistAt_inf (s t) : twistAt v a s ⊓ twistAt v a t = twistAt v a (max s t) := ((antitone_twistAt v a).map_sup s t).symm
theorem GaussianFoundations.Motives.twistAt_sup (s t) : twistAt v a s ⊔ twistAt v a t = twistAt v a (min s t) := ((antitone_twistAt v a).map_inf s t).symm

theorem GaussianFoundations.Motives.twistAt_clamp (p : 0 < a) (t) : twistAt v a (min a (max 0 t)) = twistAt v a t := by
  rw [← twistAt_sup, ← twistAt_inf, twistAt_eq_top p le_rfl, twistAt_eq_bot p le_rfl, bot_sup_eq, top_inf_eq]

theorem GaussianFoundations.Motives.rk_twistAt_eq (p : 0 < a) (t) : rk (twistAt v a t) = 1 - min a (max 0 t) / a := by
  rw [← twistAt_clamp p, rk_twistAt v (by positivity) (min_le_left ..)]

theorem GaussianFoundations.Motives.dist_twistAt_le (p : 0 < a) (s t) : dist (twistAt v a s) (twistAt v a t) ≤ |s - t| / a := by
  wlog l : t ≤ s
  · rw [dist_comm, abs_sub_comm]; exact this p t s (by linarith)
  rw [dist_of_le (twistAt_anti l), rk_twistAt_eq p, rk_twistAt_eq p, sub_sub_sub_cancel_left, ← sub_div]; gcongr ?_ / _; grind

theorem GaussianFoundations.Motives.continuous_twistAt (p : 0 < a) : Continuous (twistAt v a) :=
  (LipschitzWith.of_dist_le' (K := a⁻¹) fun s t => (dist_twistAt_le p s t).trans_eq (div_eq_inv_mul ..)).continuous

theorem GaussianFoundations.Motives.on_redAt (h : On S X) : On S (redAt v a X) := let ⟨T, s, c, e⟩ := h; ⟨T, s, c, fun g f => by simp [e g f]⟩
theorem GaussianFoundations.Motives.on_imAt (h : Lies S F) : On S (imAt v a F) := let ⟨T, s, c, e⟩ := h; ⟨T, s, c, fun g f => by simp [e g f]⟩
@[simp] theorem GaussianFoundations.Motives.on_twistAt : On S (twistAt v a t) := ⟨∅, by simp⟩

theorem GaussianFoundations.Motives.rk_inf_pow_redAt {Z : (Loc v a).Sub ι} (z : On S Z) (q : On Sᶜ Q) : rk (Z ⊓ (redAt v a Q).pow ι) = rk Z * rk Q := by
  rw [← rk_tens_redAt z q, ← rk_reindex (.prodPUnit ι)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem GaussianFoundations.Motives.rk_redAt_inf_pow {Z : (Loc v a).Sub Unit} (z : On S Z) (y : On Sᶜ Y) : rk (redAt v a Y ⊓ Z.pow κ) = rk Z * rk Y := by
  rw [← rk_tens_redAt z y, ← rk_reindex (.punitProd κ)]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_comm]

theorem GaussianFoundations.Motives.rk_inf_redAt {Z : (Loc v a).Sub Unit} (z : On S Z) (q : On Sᶜ Q) : rk (Z ⊓ redAt v a Q) = rk Z * rk Q := by
  simpa using rk_inf_pow_redAt z q

theorem GaussianFoundations.Motives.rk_redAt_inf_twistAt (X : L.Sub ι) (t) : rk (redAt v a X ⊓ (twistAt v a t).pow ι) = rk (twistAt v a t) * rk X :=
  rk_redAt_inf_pow (S := ∅) on_twistAt (by simp)

theorem GaussianFoundations.Motives.rk_twistAt_inf_redAt (t) (Q : L.Sub Unit) : rk (twistAt v a t ⊓ redAt v a Q) = rk (twistAt v a t) * rk Q :=
  rk_inf_redAt (S := ∅) on_twistAt (by simp)

theorem GaussianFoundations.Motives.redAt_sup_iff : redAt v a (X ⊔ X') = redAt v a X ⊔ redAt v a X' ↔ redAt v a (X ⊓ X') = redAt v a X ⊓ redAt v a X' := by
  have := rk_sup_add_inf X X'; have k := rk_sup_add_inf (redAt v a X) (redAt v a X')
  refine ⟨fun e => eq_of_le_of_rk_le (Lax.inf_le ..) ?_, fun e => (eq_of_le_of_rk_le (Lax.sup_le ..) ?_).symm⟩ <;>
    rw [← e] at k <;> simp only [Spec.rk_eq] at k ⊢ <;> linarith

theorem GaussianFoundations.Motives.redAt_tens (h : Indep X Y) : redAt v a (X.tens Y) = (redAt v a X).tens (redAt v a Y) := by
  obtain ⟨S, x, y⟩ := id h
  exact eq_of_le_of_rk_le ((Lax.inf_le ..).trans_eq (by simp [tens])) (by simp [rk_tens_redAt (on_redAt x) y, rk_tens h])

theorem GaussianFoundations.Motives.redAt_inf_pow (h : Indep X Q) : redAt v a (X ⊓ Q.pow ι) = redAt v a X ⊓ (redAt v a Q).pow ι := by
  obtain ⟨S, x, y⟩ := id h
  exact eq_of_le_of_rk_le ((Lax.inf_le ..).trans_eq (by simp)) (by simp [rk_inf_pow_redAt (on_redAt x) y, rk_inf_pow h])

theorem GaussianFoundations.Motives.redAt_inf_indep (h : Indep R Q) : redAt v a (R ⊓ Q) = redAt v a R ⊓ redAt v a Q := by simpa using redAt_inf_pow (v := v) (a := a) h
theorem GaussianFoundations.Motives.redAt_sup_indep (h : Indep R Q) : redAt v a (R ⊔ Q) = redAt v a R ⊔ redAt v a Q := redAt_sup_iff.2 (redAt_inf_indep h)

theorem GaussianFoundations.Motives.sup_inf_redAt {Z Z' : (Loc v a).Sub Unit} (z : On S Z) (z' : On S Z') (q : On Sᶜ Q) :
    (Z ⊔ Z') ⊓ redAt v a Q = Z ⊓ redAt v a Q ⊔ Z' ⊓ redAt v a Q := by
  refine (eq_of_le_of_rk_le (by order) ?_).symm
  have := rk_sup_add_inf (Z ⊓ redAt v a Q) (Z' ⊓ redAt v a Q)
  rw [← inf_inf_distrib_right, rk_inf_redAt ((On S).inf z z') q, rk_inf_redAt z q, rk_inf_redAt z' q] at this
  rw [rk_inf_redAt ((On S).sup z z') q]; linear_combination rk Q * rk_sup_add_inf Z Z' - this

theorem GaussianFoundations.Motives.inf_sup_redAt {Z Z' : (Loc v a).Sub Unit} (z : On S Z) (z' : On S Z') (q : On Sᶜ Q) :
    Z ⊓ Z' ⊔ redAt v a Q = (Z ⊔ redAt v a Q) ⊓ (Z' ⊔ redAt v a Q) := by
  have e {Z : (Loc v a).Sub Unit} (z : On S Z) : rk (Z ⊔ redAt v a Q) = rk Q + (1 - rk Q) * rk Z := by
    linear_combination rk_sup_add_inf Z (redAt v a Q) - rk_inf_redAt z q + (redAt v a).rk_eq Q
  refine eq_of_le_of_rk_le (by order) ?_
  have := rk_sup_add_inf (Z ⊔ redAt v a Q) (Z' ⊔ redAt v a Q)
  rw [← sup_sup_distrib_right, e ((On S).sup z z'), e z, e z'] at this
  rw [e ((On S).inf z z')]; linear_combination this - (1 - rk Q) * rk_sup_add_inf Z Z'

theorem GaussianFoundations.Motives.redAt_map (f : Mat ι κ) (h : Neutral X) : redAt v a (X.map f) = (redAt v a X).map f := by
  rw [← imAt_sheaf v a (Neutral.bdl (Neutral.map h)), sheaf_map f h, imAt_map, imAt_sheaf v a (Neutral.bdl h)]

theorem GaussianFoundations.Motives.keeps_redAt (f : Mat ι κ) (h : Neutral X) : Reduction.Keeps (redAt v a) f X := by rw [Reduction.Keeps, ← redAt_map f h, Spec.rk_eq]

theorem GaussianFoundations.Motives.redAt_sup (h : Neutral X) (h' : Neutral X') : redAt v a (X ⊔ X') = redAt v a X ⊔ redAt v a X' := by
  rw [Lin.Sub.sup_eq_map, redAt_map _ (Neutral.prod h h'), Lax.map_prod, ← Lin.Sub.sup_eq_map]

theorem GaussianFoundations.Motives.redAt_inf (h : Neutral X) (h' : Neutral X') : redAt v a (X ⊓ X') = redAt v a X ⊓ redAt v a X' := redAt_sup_iff.1 (redAt_sup h h')

theorem GaussianFoundations.Motives.redAt_comap (f : Mat ι κ) (h : Neutral Y) : redAt v a (Y.comap f) = (redAt v a Y).comap f := by
  refine eq_of_le_of_rk_le (Lax.comap_le ..) ?_
  have := redAt_sup (v := v) (a := a) (Neutral.map (f := f) Neutral.top) h
  rw [redAt_map f Neutral.top, Lax.map_top] at this
  simp only [Spec.rk_eq, rk_comap, exc, ← this, le_refl]

variable (v a) in
def GaussianFoundations.Motives.redConst : PHom (Neutral : Class L) (Loc v a) := ⟨fun X => redAt v a X, redAt_inf, fun f _ => redAt_map f, fun f _ => redAt_comap f⟩

@[simp] theorem GaussianFoundations.Motives.imAt_sup (F G : L.Sheaf ι) : imAt v a (F ⊔ G) = imAt v a F ⊔ imAt v a G := by simp [Lin.Sub.sup_eq_map]

@[simp] theorem GaussianFoundations.Motives.imAt_finsetSup {α : Type*} (s : Finset α) (F : α → L.Sheaf ι) : imAt v a (s.sup F) = s.sup fun i => imAt v a (F i) := by
  induction s using Finset.cons_induction <;> simp [*]

theorem GaussianFoundations.Motives.imAt_le_redAt (h : sat F ≤ X) : imAt v a F ≤ redAt v a X :=
  ((imAt v a).mono (le_sheaf_sat F)).trans (by simpa using (redAt v a).mono h)

@[simp] theorem GaussianFoundations.Lax.map_box {L L' : Lin} (φ : Lax L L') (Q : ι → L.Sub Unit) : φ (box Q) = box fun i => φ (Q i) := by simp [box_eq_pi]

namespace GaussianFoundations.Motives.RegularPlace
end GaussianFoundations.Motives.RegularPlace
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.RegularPlace
variable (r : RegularPlace v) (p : 0 < a)
include r p

theorem GaussianFoundations.Motives.RegularPlace.imAt_inf (o : HasOrder v V t) (l : t ≤ a) (F) (k : (ideal V).pow ι ≤ G) : imAt v a (F ⊓ G) = imAt v a F ⊓ imAt v a G := by
  obtain ⟨U, u⟩ := r.exists_order (sub_nonneg.2 l)
  have := ((o.add u).congr (add_sub_cancel ..)).lenTo_sup_add_inf (F := F) (le_trans (Lin.Sub.pow_mono (Sheaf.ideal_anti (le_add_of_nonneg_right u.1))) k)
  simp only [← r.rk_imAt p, ← mul_add, mul_right_inj' p.ne', imAt_sup] at this
  exact eq_of_le_of_rk_le (Lax.inf_le ..) (by linarith [rk_sup_add_inf (imAt v a F) (imAt v a G)])

theorem GaussianFoundations.Motives.RegularPlace.imAt_comap (o : HasOrder v V t) (l : t ≤ a) (f : Mat κ ι) (k : (ideal V).pow ι ≤ G) : imAt v a (G.comap f) = (imAt v a G).comap f := by
  have e : (imAt v a (G.comap f)).map f = map f ⊤ ⊓ imAt v a G := by
    rw [← imAt_map, ← top_inf_eq (G.comap f), map_inf_comap, r.imAt_inf p o l _ k]; simp
  have n : ker f ≤ imAt v a (G.comap f) := le_trans
    (by rw [← sheaf_bot, ← sheaf_comap f Bdl.bot, imAt_sheaf v a (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), redAt_comap f Neutral.bot, Lax.map_bot]) ((imAt v a).mono (comap_mono f bot_le))
  rw [← sup_eq_left.2 n, ← Lin.Sub.comap_map, e, Lin.Sub.comap_inf, Lin.Sub.comap_map]; simp

theorem GaussianFoundations.Motives.RegularPlace.imAt_finsetInf {α : Type*} {s : Finset α} {G : α → L.Sheaf ι} (h : ∀ i ∈ s, ∃ V, ∃ t ≤ a, HasOrder v V t ∧ (ideal V).pow ι ≤ G i) (F) :
    imAt v a (F ⊓ s.inf G) = imAt v a F ⊓ s.inf fun i => imAt v a (G i) := by
  induction s using Finset.cons_induction generalizing F with
  | empty => simp
  | cons i s _ ih =>
    obtain ⟨V, t, l, o, k⟩ := h i (by simp)
    rw [Finset.inf_cons, Finset.inf_cons, ← inf_assoc, ih fun j m => h j (by simp [m]), r.imAt_inf p o l _ k, inf_assoc]

theorem GaussianFoundations.Motives.RegularPlace.imAt_inf_ideals {V : ι → L.Div} {t : ι → ℝ} (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ a) (F) :
    imAt v a (F ⊓ ideals V) = imAt v a F ⊓ box fun i => twistAt v a (t i) := by
  rw [ideals, box, Lin.Sub.inter, r.imAt_finsetInf p fun i _ => ⟨_, _, l i, o i, fun x m => by simpa using mem_pow.1 m i⟩]
  simp only [fun i => r.imAt_comap (G := ideal (V i)) p (o i) (l i) (.pull fun _ => i) (pow_unit _).le, fun i => r.imAt_ideal p (o i)]; rfl

theorem GaussianFoundations.Motives.RegularPlace.imAt_inf_ideal (o : HasOrder v V t) (F : L.Sheaf ι) : imAt v a (F ⊓ (ideal V).pow ι) = imAt v a F ⊓ (twistAt v a t).pow ι := by
  obtain l | l := le_total t a
  · simpa using r.imAt_inf_ideals p (fun _ => o) (fun _ => l) F
  · exact le_antisymm ((Lax.inf_le ..).trans (by rw [Lax.map_pow, r.imAt_ideal p o])) (by simp [twistAt_eq_bot p l])

theorem GaussianFoundations.Motives.RegularPlace.locDist_eq (X Y : L.Sub ι) : locDist v a X Y = dist (redAt v a X) (redAt v a Y) := by
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (Integers.continuous_locDist v a continuous_id continuous_const) ((redAt v a).continuous.dist continuous_const)
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (Integers.continuous_locDist v a continuous_const continuous_id) (continuous_const.dist (redAt v a).continuous)
  have := mul_left_cancel₀ p.ne' ((Integers.mul_locRk v p.le x y).trans (r.rk_imAt p _).symm)
  rw [Integers.locDist_eq, this]; simp [x, y, rk_sup_eq_dist]; ring

theorem GaussianFoundations.Motives.RegularPlace.reductionLE_iff_redAt_le : ReductionLE v a R Q ↔ redAt v a R ≤ redAt v a Q := by
  rw [ReductionLE, r.locDist_eq p, dist_eq_two_mul_excess]; simp

end

theorem GaussianFoundations.Motives.ReductionLE.le (h : ReductionLE v a R Q) (r : RegularPlace v) (p : 0 < a) : redAt v a R ≤ redAt v a Q := (r.reductionLE_iff_redAt_le p).1 h

omit [Locals L] in
theorem GaussianFoundations.Motives.reductionLE_iff_locDist_le : ReductionLE v a R Q ↔ locDist v a R Q ≤ rk Q - rk R := ⟨le_of_eq, fun h => h.antisymm <| by
  simpa using (le_abs_self _).trans ((abs_rk_sub_le (val v Q) (val v R)).trans (dist_comm (val v R) _ ▸ Integers.le_locDist v a R Q))⟩

namespace GaussianFoundations.Motives.ReductionLE
end GaussianFoundations.Motives.ReductionLE
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.ReductionLE
omit [Locals L]

theorem GaussianFoundations.Motives.ReductionLE.of_le (h : R ≤ Q) : ReductionLE v a R Q := reductionLE_iff_locDist_le.2 (dist_of_le h ▸ Integers.locDist_le v a R Q)

theorem GaussianFoundations.Motives.ReductionLE.mono (h : ReductionLE v a R Q) (l : s ≤ a) : ReductionLE v s R Q := reductionLE_iff_locDist_le.2 ((Integers.monotone_locDist v R Q l).trans_eq h)

theorem GaussianFoundations.Motives.ReductionLE.trans {P} (h : ReductionLE v a P Q) (k : ReductionLE v a Q R) (p : 0 < a) : ReductionLE v a P R :=
  reductionLE_iff_locDist_le.2 (by unfold ReductionLE at *; linarith [Integers.locDist_triangle v P Q R p])

end

theorem GaussianFoundations.Motives.RegularPlace.rk_val_sup_le (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : rk (val v X ⊔ val v Y) ≤ rk (redAt v a X ⊔ redAt v a Y) := by
  simp only [rk_sup_eq_dist, Spec.rk_eq, ← r.locDist_eq p]; linarith [Integers.le_locDist v a X Y]

theorem GaussianFoundations.Motives.RegularPlace.sup_eq_top (r : RegularPlace v) (p : 0 < a) (h : val v X ⊔ val v X' = ⊤) : redAt v a X ⊔ redAt v a X' = ⊤ :=
  eq_of_le_of_rk_le le_top (by simpa [h] using r.rk_val_sup_le p X X')

variable (v a) in
def GaussianFoundations.Motives.redMap : Flag.Map (L.Sub Unit) ((Loc v a).Sub Unit) :=
  .ofRk (fun X => redAt v a X) (fun _ _ => (redAt v a).mono) (by simp) (redAt v a).rk_eq

@[simp] theorem GaussianFoundations.Motives.redMap_apply : redMap v a Q = redAt v a Q := rfl

variable (v a) in
theorem GaussianFoundations.Motives.isSpec_redMap : (redMap v a).IsSpec := ⟨(redAt v a).rk_eq⟩

theorem GaussianFoundations.Motives.RegularPlace.flagDist_eq (r : RegularPlace v) (p : 0 < a) (y z : L.SubspaceFlag) :
    flagDist v a y z = dist (y.map (redMap v a)) (z.map (redMap v a)) := by
  simp only [flagDist, r.locDist_eq p, ← (Flag.integrates_dist _ _).eq, Flag.map_apply, redMap_apply]

end
end
end

-- Motives/Reductions/Layer.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} (v : L.Place) {a s b t c : ℝ}
  {S : Set Site} (h : IsLayer a s b) (Z Z' : (Loc v a).Sub ι)

theorem IsLayer.pos' (h : IsLayer a s b) : 0 < a := by linarith [h.1, h.2, h.3]

theorem IsLayer.lower (p : 0 < b) (l : b ≤ a) : IsLayer a 0 b := ⟨le_rfl, p, by simpa⟩

theorem layerAt_inf_top : layerAt v h (Z ⊓ (twistAt v a s).pow ι) = layerAt v h Z := by
  have : (twistAt v a (s + b)).pow ι ≤ (twistAt v a s).pow ι := Lin.Sub.pow_mono (twistAt_anti (by linarith [h.pos]))
  exact eq_of_le_of_rk_le (Lax.mono _ inf_le_left) (le_of_mul_le_mul_left (by simp [rk_layerAt, inf_assoc, inf_eq_right.2 this]) h.pos)

theorem layerAt_sup {Z} (l : Z ≤ (twistAt v a s).pow ι) (Z') : layerAt v h (Z ⊔ Z') = layerAt v h Z ⊔ layerAt v h Z' := by
  rw [← layerAt_inf_top, sup_inf_assoc_of_le _ l, Lin.Sub.sup_eq_map, layerAt_map, Lax.map_prod, ← Lin.Sub.sup_eq_map, layerAt_inf_top]
  exact fun x m => mem_pow.2 (Sum.rec (mem_pow.1 (l (mem_prod.1 m).1)) (mem_pow.1 (mem_prod.1 m).2.2))

theorem layerAt_sup_bot : layerAt v h (Z ⊔ (twistAt v a (s + b)).pow ι) = layerAt v h Z := by
  rw [sup_comm, layerAt_sup v h (Lin.Sub.pow_mono (twistAt_anti (by linarith [h.pos])))]; simp [twistAt_eq_bot h.pos]

def liftAt (Y : (Loc v b).Sub ι) : (Loc v a).Sub ι := (layerAt_surjective v h Y).choose ⊓ (twistAt v a s).pow ι ⊔ (twistAt v a (s + b)).pow ι

variable (Y Y' : (Loc v b).Sub ι)

@[simp] theorem layerAt_liftAt : layerAt v h (liftAt v h Y) = Y := by
  rw [liftAt, layerAt_sup_bot, layerAt_inf_top, (layerAt_surjective v h Y).choose_spec]

theorem le_liftAt : (twistAt v a (s + b)).pow ι ≤ liftAt v h Y := le_sup_right
theorem liftAt_le : liftAt v h Y ≤ (twistAt v a s).pow ι := sup_le inf_le_right (Lin.Sub.pow_mono (twistAt_anti (by linarith [h.pos])))

theorem excess_layerAt₂ {Z Z' : (Loc v a).Sub ι} (l : Z ≤ (twistAt v a s).pow ι) (k : (twistAt v a (s + b)).pow ι ≤ Z') :
    b * exc (layerAt v h Z) (layerAt v h Z') = a * exc Z Z' := by
  have := rk_sup_add_inf Z (Z' ⊓ (twistAt v a s).pow ι)
  rw [← inf_assoc, inf_eq_left.2 (inf_le_of_left_le l)] at this
  rw [exc, ← layerAt_sup v h l, mul_sub, rk_layerAt, rk_layerAt, inf_eq_right.2 k, inf_eq_right.2 (le_sup_of_le_right k), sup_inf_assoc_of_le _ l, excess_eq_rank_sub_rank_inf₂]
  linear_combination a * this

theorem mul_excess_layerAt_eq : b * exc (layerAt v h Z) (layerAt v h Z') = a * exc (Z ⊓ (twistAt v a s).pow ι) (Z' ⊔ (twistAt v a (s + b)).pow ι) := by
  rw [← excess_layerAt₂ v h inf_le_right le_sup_right, layerAt_inf_top, layerAt_sup_bot]

theorem mul_excess_layerAt_le : b * exc (layerAt v h Z) (layerAt v h Z') ≤ a * exc Z Z' := by
  have := h.pos'; rw [mul_excess_layerAt_eq]; exact mul_le_mul_of_nonneg_left (excess_mono₃ inf_le_left le_sup_left) h.pos'.le

theorem dist_layerAt_le : b * dist (layerAt v h Z) (layerAt v h Z') ≤ a * dist Z Z' := by
  simp only [dist_eq_excess_add_excess]; linarith [mul_excess_layerAt_le v h Z Z', mul_excess_layerAt_le v h Z' Z]

theorem continuous_layerAt : Continuous fun Z : (Loc v a).Sub ι => layerAt v h Z :=
  (LipschitzWith.of_dist_le' (K := a / b) fun Z Z' => by rw [div_mul_eq_mul_div, le_div_iff₀' h.pos]; exact dist_layerAt_le v h Z Z').continuous

theorem layerAt_le_iff {Z Z' : (Loc v a).Sub ι} :
    layerAt v h Z ≤ layerAt v h Z' ↔ Z ⊓ (twistAt v a s).pow ι ≤ Z' ⊔ (twistAt v a (s + b)).pow ι := by
  simpa [h.pos.ne', h.pos'.ne'] using congrArg (· = 0) (mul_excess_layerAt_eq v h Z Z')

theorem layerAt_inf {Z'} (k : (twistAt v a (s + b)).pow ι ≤ Z') : layerAt v h (Z ⊓ Z') = layerAt v h Z ⊓ layerAt v h Z' := by
  have l : (twistAt v a (s + b)).pow ι ≤ (twistAt v a s).pow ι := Lin.Sub.pow_mono (twistAt_anti (by linarith [h.pos]))
  refine eq_of_le_of_rk_le (Lax.inf_le ..) (le_of_mul_le_mul_left ?_ h.pos)
  have := mul_excess_layerAt_eq v h Z Z'
  rw [sup_eq_left.2 k, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, mul_sub, rk_layerAt, inf_right_comm] at this
  rw [rk_layerAt, inf_assoc Z Z' ((twistAt v a (s + b)).pow ι), inf_eq_right.2 k]; linarith

theorem liftAt_layerAt : liftAt v h (layerAt v h Z) = Z ⊓ (twistAt v a s).pow ι ⊔ (twistAt v a (s + b)).pow ι := by
  have e := layerAt_liftAt v h (layerAt v h Z)
  have l := (layerAt_le_iff v h).1 e.le; have k := (layerAt_le_iff v h).1 e.ge
  rw [inf_eq_left.2 (liftAt_le ..)] at l; rw [sup_eq_left.2 (le_liftAt ..)] at k
  refine le_antisymm ?_ (sup_le k (le_liftAt ..))
  rw [sup_comm, ← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono (twistAt_anti (by linarith [h.pos]))), sup_comm]; exact le_inf l (liftAt_le ..)

theorem layerAt_comap (f : Mat κ ι) {Z} (k : (twistAt v a (s + b)).pow ι ≤ Z) : layerAt v h (Z.comap f) = (layerAt v h Z).comap f := by
  refine (Lax.comap_le ..).antisymm ((layerAt_liftAt v h _).ge.trans (Lax.mono _ (map_le_iff.1 ?_)))
  have l := liftAt_le v h ((layerAt v h Z).comap f)
  have := (layerAt_le_iff v h (Z' := Z)).1 ((layerAt_map v h f l).trans_le (map_le_iff.2 (layerAt_liftAt ..).le))
  rwa [sup_eq_left.2 k, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f)))] at this

theorem dist_liftAt : a * dist (liftAt v h Y) (liftAt v h Y') = b * dist Y Y' := by
  simp only [dist_eq_excess_add_excess, mul_add, ← excess_layerAt₂ v h (liftAt_le v h _) (le_liftAt v h _), layerAt_liftAt]

theorem rk_liftAt : a * rk (liftAt v h Y) = b * rk Y + Nat.card ι * (a - s - b) := by
  have := rk_layerAt v h (liftAt v h Y); have p := h.pos'
  rw [layerAt_liftAt, inf_eq_left.2 (liftAt_le ..), inf_eq_right.2 (le_liftAt ..), rk_pow, rk_twistAt v (add_nonneg h.1 h.2.le) h.le] at this
  rw [this]; field_simp; ring

@[simp] theorem liftAt_le_iff {Y Y' : (Loc v b).Sub ι} : liftAt v h Y ≤ liftAt v h Y' ↔ Y ≤ Y' := by
  simpa [inf_eq_left.2 (liftAt_le v h Y), sup_eq_left.2 (le_liftAt v h Y')] using (layerAt_le_iff v h (Z := liftAt v h Y) (Z' := liftAt v h Y')).symm

theorem continuous_liftAt : Continuous (liftAt (ι := ι) v h) :=
  (LipschitzWith.of_dist_le' (K := b / a) fun Y Y' => by rw [div_mul_eq_mul_div, le_div_iff₀' h.pos', dist_liftAt]).continuous

theorem on_layerAt {Z : (Loc v a).Sub ι} (o : On S Z) : On S (layerAt v h Z) :=
  let ⟨T, s, c, e⟩ := o; ⟨T, s, c, fun g f => by rw [← layerAt_perm, e g f]⟩

def layerMap : Flag.Map ((Loc v a).Sub Unit) ((Loc v b).Sub Unit) :=
  .ofQuot (fun Z => layerAt v h Z) (fun _ _ => (layerAt v h).mono) (by simp) (twistAt v a (s + b)) (twistAt v a s) (div_pos h.pos h.pos') fun Z => by
    rw [div_mul_eq_mul_div, rk_layerAt]; simp [h.pos'.ne']

@[simp] theorem layerMap_apply (Z) : layerMap v h Z = layerAt v h Z := rfl

theorem isQuot_layerMap : (layerMap v h).IsQuot (twistAt v a (s + b)) (twistAt v a s) (b / a) :=
  ⟨twistAt_anti (by linarith [h.pos]), div_pos h.pos h.pos', fun Z => by rw [div_mul_eq_mul_div, layerMap_apply, rk_layerAt]; simp [h.pos'.ne'],
    fun Z Z' l _ => layerAt_sup v h (by simpa) Z'⟩

@[simp] theorem map_layerMap (y : L.SubspaceFlag) : (y.map (redMap v a)).map (layerMap v h) = y.map (redMap v b) := by apply GaussianFoundations.Flag.ext; intro; simp

variable {v}

theorem RegularPlace.layerAt_imAt (r : RegularPlace v) (h : IsLayer a 0 b) (F : L.Sheaf ι) : layerAt v h (imAt v a F) = imAt v b F := by
  simpa using r.layerAt_smul h (.zero v) F

theorem lower_le_iff (h : IsLayer a 0 b) {Z Z' : (Loc v a).Sub ι} : layerAt v h Z ≤ layerAt v h Z' ↔ Z ≤ Z' ⊔ (twistAt v a b).pow ι := by
  simp [layerAt_le_iff, twistAt_eq_top h.pos']

theorem lower_sup (h : IsLayer a 0 b) : layerAt v h (Z ⊔ Z') = layerAt v h Z ⊔ layerAt v h Z' :=
  layerAt_sup v h (by simp [twistAt_eq_top h.pos']) _

theorem RegularPlace.reductionLE_iff_twistAt (r : RegularPlace v) (p : 0 < s) (l : s ≤ a) {X Y : L.Sub Unit} :
    ReductionLE v s X Y ↔ redAt v a X ≤ redAt v a Y ⊔ twistAt v a s := by
  simpa [r.reductionLE_iff_redAt_le p] using lower_le_iff (.lower p l) (Z := redAt v a X) (Z' := redAt v a Y)

theorem ReductionLE.le_sup_twistAt {X Y : L.Sub Unit} (k : ReductionLE v s X Y) (r : RegularPlace v) (p : 0 < a) : redAt v a X ≤ redAt v a Y ⊔ twistAt v a s := by
  obtain q | q := le_or_gt s 0
  · simp [twistAt_eq_top p q]
  obtain l | l := le_total s a
  exacts [(r.reductionLE_iff_twistAt q l).1 k, le_sup_of_le_left ((k.mono l).le r p)]

end GaussianFoundations.Motives
end
end

-- Motives/Reductions/Stalks/RegularStalk.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Filter Topology Places Growing MeasureTheory Set
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {a s t N : ℝ}

def power (V : L.Div) (t : ℝ) : L.Sheaf Unit := ideal (max t 0 • V)

theorem power_eq (p : 0 ≤ t) : power V t = ideal (t • V) := by rw [power, max_eq_left p]

theorem power_anti (h : 0 ≤ V) (l : s ≤ t) : power V t ≤ power V s := ideal_anti fun x => mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (h x)

theorem mul_power_le (h : 0 ≤ V) (p : 0 ≤ t) (s) : ideal (t • V) * power V s ≤ power V (s + t) := by
  rw [power, ← ideal_add (smul_div_nonneg p h) (smul_div_nonneg (le_max_right ..) h), ← add_smul, ← power_eq (by positivity)]
  exact power_anti h (by linarith [le_max_left s 0])

def twists (h : 0 ≤ V) (F : L.Sheaf ι) : (Growing V).Sub ι := Growing.mk (fun N => power V N • F)
  ⟨fun N _ p => (mul_smul ..).ge.trans (smul_le_smul_left .ideal_left (mul_power_le h p N)),
    (exists_lies F).imp fun _ m => ⟨m.1, fun _ => Lies.smul (lies_ideal _) m.2⟩⟩

@[simp] theorem member_twists (h : 0 ≤ V) (F : L.Sheaf ι) (N) : member N (twists h F) = power V N • F := member_mk ..
@[simp] theorem move_power (g) : move g (power V t) = power V t := move_ideal ..

variable [Places L] {v : L.Place} {F G : L.Sheaf ι}

theorem lenTo_of_le (h : HasOrder v V t) (l : F ≤ (ideal V).pow ι) : lenTo F v t = 0 :=
  ((lenTo_mono l v le_rfl).trans (by rw [← Sheaf.smul_top, h.lenTo_smul]; simp)).antisymm (lenTo_nonneg ..)

theorem lenTo_map_of_ker (f : Mat ι κ) (l : ker f ≤ F) (p : 0 ≤ a) : lenTo (F.map f) v a = lenTo F v a - rk (ker f : L.Sub ι) * a := by
  have r := rk_exact f (sat F); rw [inf_eq_right.2 (by simpa using sat.mono l)] at r
  have e x : Nat.card κ - tail (F.map f) v x = Nat.card ι - tail F v x - rk (ker f : L.Sub ι) := by
    have := tail_map_of_neutral (F := F) f Neutral.top (by simp) (by simpa) v x
    simp only [sheafCorank, Hom.map_map] at this; linarith
  simp only [lenTo, e]; rw [integral_sub (integrableOn_sub_tail ..) (integrable_const _)]; simp [p, mul_comm]

theorem lenTo_exact (h : HasOrder v V t) (f : Mat ι κ) (F : L.Sheaf ι) :
    lenTo (F ⊓ ((ideal V).pow κ).comap f) v t + lenTo (F.map f) v t = lenTo F v t := by
  have m := h.lenTo_sup_add_inf (F := F) (pow_le_comap _ f)
  have z := lenTo_of_le h ((gc f).l_u_le ((ideal V).pow κ))
  have k : ker f ≤ ((ideal V).pow κ).comap f := Lin.Sub.comap_mono f bot_le
  generalize ((ideal V).pow κ).comap f = G at *
  have := lenTo_map_of_ker (v := v) f (k.trans (le_sup_right (a := F))) h.nonneg; rw [Lin.Sub.map_sup] at this
  linarith [lenTo_map_of_ker (v := v) f k h.nonneg, lenTo_sup_add_inf (F.map f) (G.map f) v t, lenTo_nonneg (F.map f ⊓ G.map f) v t,
    lenTo_mono (le_sup_left (a := F.map f) (b := G.map f)) v (le_refl t)]

variable (v) in
def lenFrom (F : (Growing V).Sub ι) (a N : ℝ) : ℝ := lenTo (member N F) v (N + a) - lenTo (member N F) v N

theorem lenTo_sub_mono (l : F ≤ G) (p : 0 ≤ s) (q : s ≤ t) : lenTo F v t - lenTo F v s ≤ lenTo G v t - lenTo G v s := by
  rw [lenTo_sub _ _ p q, lenTo_sub _ _ p q]
  exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun x => sub_le_sub_left (tail_anti l v x) _

variable (v) in
def farLen (F : (Growing V).Sub ι) (a : ℝ) : ℝ := limUnder atTop (lenFrom v F a)

variable (o : HasOrder v V 1)
include o

theorem order_smul_one (p : 0 ≤ t) : HasOrder v (t • V) t := by simpa using o.smul p

theorem tendsto_lenFrom (F : (Growing V).Sub ι) (p : 0 ≤ a) : Tendsto (lenFrom v F a) atTop (𝓝 (farLen v F a)) := by
  have m {N M} (q : 0 ≤ N) (l : N ≤ M) : lenFrom v F a N ≤ lenFrom v F a M := by
    obtain ⟨t, r, rfl⟩ := exists_nonneg_add_of_le l
    refine le_trans ?_ (lenTo_sub_mono ((grows F).1 N t r) (by positivity) (by linarith))
    simp [(order_smul_one o r).lenTo_smul, lenFrom, add_right_comm N t a]
  refine tendsto_nhds_limUnder ⟨_, (tendsto_atTop_ciSup (f := fun N => lenFrom v F a (max N 0))
    (fun _ _ l => m (le_max_right ..) (max_le_max_right 0 l)) ⟨Nat.card ι * a, ?_⟩).congr' ((eventually_ge_atTop 0).mono fun N q => by simp [q])⟩
  rintro _ ⟨N, rfl⟩
  exact (lenTo_sub_le_rk _ v (by linarith)).trans (by rw [add_sub_cancel_left]; gcongr; exact rk_le_card _)

theorem farLen_eq {F : (Growing V).Sub ι} (p : 0 ≤ a) {f : ℝ → ℝ} {c} (l : Tendsto f atTop (𝓝 c)) (e : ∀ N ≥ 0, lenFrom v F a N = f N) : farLen v F a = c :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_lenFrom o F p) l ((eventually_ge_atTop 0).mono e)

def regularStalk : Stalk L where
  lin := Growing V
  sites := sites
  O t := shift t (twists o.effective ⊤)
  tw s := shift (-s)
  len := farLen v
  gen X := const (sheaf X)
  loc := twists o.effective
  antitone s t l := le_iff.2 fun N => by simpa [← mul_def] using power_anti o.effective (by linarith : N + s ≤ N + t)
  tw_O s t := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_tw s t F := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_gen _ _ := Growing.ext (by simp)
  act_O _ _ := Growing.ext (by simp [Growing.sites])
  act_tw _ _ _ := Growing.ext (by simp [Growing.sites])
  act_loc _ _ := Growing.ext (by simp [Growing.sites])
  loc_top := Growing.ext (by simp)
  loc_mono l := le_iff.2 fun N => by simpa [power] using smul_le_smul_right .ideal_left l
  loc_map f F := Growing.ext fun N => by simpa [power] using smul_map f .ideal_left
  loc_sheaf X := Growing.ext fun N => by simpa [power] using smul_sheaf .ideal_left
  len_mono p l := le_of_tendsto_of_tendsto (tendsto_lenFrom o _ p) (tendsto_lenFrom o _ p) <|
    (eventually_ge_atTop 0).mono fun N q => lenTo_sub_mono (le_iff.1 l N) q (by linarith)
  len_tw F s a q p := farLen_eq o p (((tendsto_lenFrom o F (add_nonneg q p)).sub (tendsto_lenFrom o F q)).comp
    (tendsto_atTop_add_const_right _ (-s) tendsto_id)) fun N _ => by simp [lenFrom, ← add_assoc]
  len_gen p b := farLen_eq o p tendsto_const_nhds fun N q => by
    rw [lenFrom, member_const, lenTo_sheaf b v q, lenTo_sheaf b v (add_nonneg q p)]; ring
  len_cut F a p := farLen_eq o p (tendsto_lenFrom o F p) fun N q => by
    simp only [lenFrom, lenTo_sub _ v q (le_add_of_nonneg_right p), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x m => ?_
    have r := add_nonneg q p
    simp [power_eq q, power_eq r, tail_sup_pow, tail_inf_pow, (order_smul_one o q).tail_ideal (le_trans q m.1.le),
      (order_smul_one o r).tail_ideal (le_trans q m.1.le), m.2, m.1.not_gt]
  len_exact {ι κ _ _} f F a p l := eq_sub_iff_add_eq.1 <| farLen_eq o p ((tendsto_lenFrom o F p).sub (tendsto_lenFrom o (F.map f) p)) fun N q => by
    have r := add_nonneg q p
    have l : member N F ≤ (ideal (N • V)).pow ι := by simpa [power_eq q] using le_iff.1 l N
    have h := order_smul_one o q
    simpa [lenFrom, power_eq r, lenTo_of_le h l, lenTo_of_le h (inf_le_of_left_le l), lenTo_of_le h (Lin.Sub.map_le_iff.2 (l.trans (pow_le_comap _ f))),
      eq_sub_iff_add_eq] using lenTo_exact (order_smul_one o r) f (member N F)
  len_act g F a := congrArg (limUnder atTop) (funext fun N => by simp [Growing.sites, lenFrom])
  len_tens {_ _ _ _ S F Y a} p c f y b := farLen_eq o p ((tendsto_lenFrom o F p).mul_const _) fun N _ => by
    have k : Sheaf.Apart (sheaf Y) (member N F) := (Lies.apart_compl (lies c f N) (lies_sheaf y)).symm
    have e : member N (F.tens (const (sheaf Y))) = (member N F).tens (sheaf Y) := by simp [tens]
    rw [lenFrom, e, ← tens_comm, lenTo_reindex, ← sheaf_product k, lenTo_sheaf_product b k, lenTo_sheaf_product b k, lenFrom]; ring

theorem regularStalk_isAt : (regularStalk o).IsAt v where
  tw_zero (F : (Growing V).Sub _) := show shift (-0) F = F from Growing.ext (by simp)
  len_loc F _ p := farLen_eq o p.le (F := twists o.effective F) tendsto_const_nhds fun N q => by simp [lenFrom, power_eq q, (order_smul_one o q).lenTo_smul]
  len_box _ _ n := (n ⟨V, o⟩).elim
  loc_smul {ι _ U t} a s F _ h := by
    let A := shift (-s) (twists o.effective (ideal U • F))
    let B := shift (-(s - t)) (twists o.effective F)
    have key : ∀ᶠ N in atTop, lenFrom v A (depth a) N = lenFrom v (A ⊔ B) (depth a) N ∧ lenFrom v B (depth a) N = lenFrom v (A ⊔ B) (depth a) N := by
      filter_upwards [eventually_ge_atTop s] with N l
      have q : 0 ≤ N + -s := by linarith
      have x := (order_smul_one o q).add h
      have y := order_smul_one o x.nonneg
      have eA : member N A = ideal ((N + -s) • V + U) • F := by
        rw [member_shift, member_twists, power_eq q, ideal_add (order_smul_one o q).effective h.effective, mul_smul]
      have eB : member N B = ideal ((N + -s + t) • V) • F := by rw [member_shift, member_twists, ← power_eq x.nonneg]; ring_nf
      simp only [lenFrom, Hom.map_sup, eA, eB]
      rw [← Apart.sup_smul .ideal_left .ideal_left, ← ideal_inf x.effective y.effective]
      simp only [x.lenTo_smul, y.lenTo_smul, (x.inf y).lenTo_smul, min_self, and_self]
    have e {A B : (Growing V).Sub ι} := tendsto_nhds_unique_of_eventuallyEq (tendsto_lenFrom o A (depth_pos a).le) (tendsto_lenFrom o B (depth_pos a).le)
    exact ((regularStalk o).cut_eq (F := A) (G := A ⊔ B) le_sup_left (e (key.mono fun _ => And.left))).trans
      ((regularStalk o).cut_eq (F := B) (G := A ⊔ B) le_sup_right (e (key.mono fun _ => And.right))).symm

end GaussianFoundations.Motives.Local.Build
end
end

-- Motives/Ramps/Flags.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y : Flag α} {s t : ℝ}

theorem lawSupportedIn_Icc_iff₄ : y.LawSupportedIn (Icc s t) ↔ const s ≤ y ∧ y ≤ const t := by
  simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
  refine and_congr ⟨fun h t => ?_, fun h => by simpa using h s⟩ (forall_congr' fun r => ?_) <;> split_ifs with k
  exacts [h ▸ y.step_le k, bot_le, by simp [k.not_gt], by simp [not_le.1 k]]

theorem isLat_steps (y : Flag α) : IsLat (· ∈ insert ⊥ (insert ⊤ (range y))) ∧ IsChain (· ≤ ·) (insert ⊥ (insert ⊤ (range y))) := by
  have c : IsChain (· ≤ ·) (insert ⊥ (insert ⊤ (range y))) := (y.antitone.isChain_range.insert (by simp)).insert (by simp)
  refine ⟨⟨by simp, by simp, fun a b => ?_, fun a b => ?_⟩, c⟩ <;> obtain h | h := c.total a b
  exacts [by rwa [inf_of_le_left h], by rwa [inf_of_le_right h], by rwa [sup_of_le_right h], by rwa [sup_of_le_left h]]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] (v : L.Place) (N a : ℝ) (y z : L.SubspaceFlag)

abbrev hat : (Loc v N).SubspaceFlag := y.map (redMap v N)

def base : (Loc v N).SubspaceFlag :=
  if h : 0 < N ∧ 0 < a then ofSteps (fun t => twistAt v N (a * t + N / 2))
    (.of_bounded (a := -N / a) (b := N / a) (fun s t l => twistAt_anti (by have := h.2; gcongr))
      (twistAt_eq_top h.1 (by rw [mul_div_cancel₀ _ h.2.ne']; linarith)) (twistAt_eq_bot h.1 (by rw [mul_div_cancel₀ _ h.2.ne']; linarith)))
    fun _ => tendsto_rk ((continuous_twistAt h.1).comp (by fun_prop)).continuousWithinAt
  else 0

def rampFlag : (Loc v N).SubspaceFlag := base v N a + hat v N y

@[simp] theorem rampFlag_zero : rampFlag v N a 0 = base v N a := by simp [rampFlag]
@[simp] theorem ramp_const_eq_base_shift (c) : rampFlag v N a (const c) = (base v N a).shift c := by simp [rampFlag]
@[simp] theorem rampFlag_shift (c) : rampFlag v N a (y.shift c) = (rampFlag v N a y).shift c := by simp [rampFlag, add_shift]
@[simp] theorem norm_hat : ‖hat v N y‖ = ‖y‖ := (isSpec_redMap v N).norm y
@[simp] theorem mean_hat : (hat v N y).mean = y.mean := (isSpec_redMap v N).mean y
@[simp] theorem d2_ramp_base_eq_norm : d2 (rampFlag v N a y) (base v N a) = ‖y‖ := by simp [rampFlag]

theorem d2_ramp_ramp_le : d2 (rampFlag v N a y) (rampFlag v N a z) ≤ d2 y z := (d2_add_add_le ..).trans (by simpa using (isSpec_redMap v N).d2_le y z)
theorem dist_ramp_ramp_le_dist_hat : dist (rampFlag v N a y) (rampFlag v N a z) ≤ dist (hat v N y) (hat v N z) := (Flag.dist_add_add_le ..).trans (by simp)
theorem dist_ramp_ramp_le : dist (rampFlag v N a y) (rampFlag v N a z) ≤ dist y z := (dist_ramp_ramp_le_dist_hat ..).trans ((isSpec_redMap v N).dist_le y z)

theorem excess_ramp_ramp_le (c) : excess (rampFlag v N a y) (rampFlag v N a z) c ≤ excess y z c := by
  refine le_trans ?_ ((isSpec_redMap v N).excess_le y z c)
  simpa [rampFlag, excess_self _ le_rfl] using excess_add_le (base v N a) (hat v N y) (base v N a) (hat v N z) 0 c

variable {v N a y z} {w : L.SubspaceFlag} {S : Set Site} {b c s t : ℝ}

theorem ramp_le_ramp_of_le (h : y ≤ z) : rampFlag v N a y ≤ rampFlag v N a z := by unfold rampFlag hat; gcongr; exact Flag.map_mono _ h

theorem factors_red {C : L.Sub Unit → Prop} (l : IsLat C) (o : ∀ X, C X → On Sᶜ X)
    (e : ∀ X Y, C X → C Y → redAt v N (X ⊓ Y) = redAt v N X ⊓ redAt v N Y) :
    ∃ Q, Factors (On S ·) Q ∧ ∀ w : L.SubspaceFlag, w.In C → (hat v N w).In Q := by
  refine ⟨(· ∈ closure ((redAt v N ·) '' {X | C X})), ⟨isLat_class _, ⟨subset_closure ⟨_, l.bot, by simp⟩, subset_closure ⟨_, l.top, by simp⟩,
    fun a b => map_mem_closure₂ continuous_inf a b ?_, fun a b => map_mem_closure₂ continuous_sup a b ?_⟩, On.closed S _,
    isClosed_closure (s := (redAt v N ·) '' {X | C X}),
    fun {A B} a b => ?_⟩, fun w h t => subset_closure ⟨_, h t, rfl⟩⟩
  · rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.inf x y, e X Y x y⟩
  · rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.sup x y, redAt_sup_iff.2 (e X Y x y)⟩
  · exact closure_minimal (t := {B | rk (A ⊓ B) = rk A * rk B}) (image_subset_iff.2 fun X x => by simpa using rk_inf_redAt a (o X x))
      (isClosed_eq (continuous_rk.comp (continuous_const.inf continuous_id)) (continuous_const.mul continuous_rk)) b

variable (v N) in
theorem factors_hat (h : w.In (On Sᶜ ·)) : ∃ Q, Factors (On S ·) Q ∧ (hat v N w).In Q :=
  (factors_red (v := v) (N := N) (S := S) (isLat_steps w).1 (by rintro _ (rfl | rfl | ⟨t, rfl⟩); exacts [by simp, by simp, h t]) fun X Y x y => by
    obtain l | l := (isLat_steps w).2.total x y <;> simp [l, (redAt v N).mono l]).imp fun _ k => ⟨k.1, k.2 w fun t => by simp⟩

theorem in_univ (y : L.SubspaceFlag) : y.In (On (∅ : Set Site)ᶜ ·) := fun t => by simp

variable (p : 0 < N) (q : 0 < a)
include p q

theorem base_apply (t) : base v N a t = twistAt v N (a * t + N / 2) := by simp [base, p, q]
theorem on_base : (base v N a).In (On S ·) := fun t => by simp [base_apply p q]
theorem rk_base_inf (t) (X : L.Sub Unit) : rk (base v N a t ⊓ redAt v N X) = rk (base v N a t) * rk X := by rw [base_apply p q, rk_twistAt_inf_redAt]

theorem base_eq_top (h : t ≤ -(N / (2 * a))) : base v N a t = ⊤ := by
  rw [le_neg, div_le_iff₀ (by positivity)] at h; rw [base_apply p q, twistAt_eq_top p (by linarith)]

theorem base_eq_bot (h : N / (2 * a) ≤ t) : base v N a t = ⊥ := by
  rw [div_le_iff₀ (by positivity)] at h; rw [base_apply p q, twistAt_eq_bot p (by linarith)]

theorem lawSupportedIn_base : (base v N a).LawSupportedIn (Icc (-(N / (2 * a))) (N / (2 * a))) :=
  lawSupportedIn_Icc_iff.2 ⟨base_eq_top p q le_rfl, fun _ h => base_eq_bot p q h.le⟩

theorem mean_base : (base v N a).mean = 0 := by
  rw [← CharZero.eq_neg_self_iff, ← (integrates_mean _).eq, ← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae ((volume.ae_ne 0).mono fun t n => ?_)
  have : min N (max 0 (a * -t + N / 2)) = N - min N (max 0 (a * t + N / 2)) := by grind
  simp only [base_apply p q, rk_twistAt_eq p, this, sub_div, div_self p.ne']
  obtain h | h := n.lt_or_gt <;> simp [h.le, h.not_ge]

theorem mean_ramp_eq_mean (y : L.SubspaceFlag) : (rampFlag v N a y).mean = y.mean := by simp [rampFlag, mean_base p q]

theorem pair_base (z : L.SubspaceFlag) : pair (base v N a) (hat v N z) = 0 := by
  rw [pair_eq_mul (by simp [rk_base_inf p q]), mean_base p q, zero_mul]

theorem pair_le_pair_ramp_hat (y z : L.SubspaceFlag) : pair y z ≤ pair (rampFlag v N a y) (hat v N z) :=
  le_trans (by simpa [pair_base p q] using (isSpec_redMap v N).pair_le y z) (le_pair_add_left ..)

theorem abs_pair_hat_sub (u : (Loc v N).SubspaceFlag) (z z' : L.SubspaceFlag) : |pair u (hat v N z) - pair u (hat v N z')| ≤ d2 u (base v N a) * d2 z z' := by
  simpa [pair_base p q] using (abs_pair_cross_le u (base v N a) _ _).trans (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le z z') (by simp))

theorem smul_base (h : 0 < c) : c • base v N (c * a) = base v N a := Flag.ext fun t => by
  rw [Flag.smul_apply _ h, base_apply p q, base_apply p (mul_pos h q)]; congr 2; field_simp

theorem ramp_smul_eq_smul_ramp (h : 0 < c) (y : L.SubspaceFlag) : rampFlag v N a (c • y) = c • rampFlag v N (c * a) y := by
  simp [rampFlag, Flag.smul_add _ _ h.le, smul_base p q h]

theorem ramp_eq_ramp_add_smul_base (h : a ≤ b) (y : L.SubspaceFlag) : rampFlag v N a y = rampFlag v N b y + (b / a - 1) • base v N b := by
  obtain ⟨Q, f, m⟩ := factors_hat v N (in_univ y)
  have r := q.trans_le h
  have e := Flag.add_smul (base v N b) zero_le_one (sub_nonneg.2 ((one_le_div q).2 h))
  rw [Flag.one_smul, add_sub_cancel] at e
  rw [rampFlag, rampFlag, f.add_right_comm (on_base p r) m ((on_base p r).smul f.left _), ← e, ← smul_base p q (div_pos r q), div_mul_cancel₀ _ q.ne']

theorem ramp_in_on_of_in_on (h : y.In (On S ·)) : (rampFlag v N a y).In (On S ·) := (on_base p q).add (fun t => on_redAt (h t)) (isLat_class _) (On.closed S _)

theorem rampFlag_add (h : y.In (On S ·)) (k : w.In (On Sᶜ ·)) : rampFlag v N a (y + w) = rampFlag v N a y + hat v N w := by
  obtain ⟨Q, f, m⟩ := factors_hat v N k
  rw [rampFlag, hat, (isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, h s, k t⟩]
  simpa [rampFlag] using f.add_add_add_comm (z := hat v N y) (on_base p q) f.right.zero (fun t => on_redAt (h t)) m

omit p q in
theorem pair_add_hat_eq {u : (Loc v N).SubspaceFlag} (o : u.In (On S ·)) (h : z.In (On S ·)) (k : w.In (On Sᶜ ·)) :
    pair u (hat v N (z + w)) = pair u (hat v N z) + u.mean * w.mean := by
  obtain ⟨Q, f, m⟩ := factors_hat v N k
  rw [hat, (isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, h s, k t⟩, Flag.pair_comm,
    f.pair_add_left (y := hat v N z) (fun t => on_redAt (h t)) m o, Flag.pair_comm, mul_comm, mean_hat]

omit p

theorem base_layer (h : IsLayer N s b) : (base v N a).map (layerMap v h) = (base v b a).shift ((s + b / 2 - N / 2) / a) := Flag.ext fun t => by
  simp only [map_apply, base_apply h.pos' q, base_apply h.pos q, layerMap_apply, layerAt_twistAt, shift_apply]; congr 1; field_simp; ring

theorem map_layerMap_ramp_eq_shift (h : IsLayer N s b) (y : L.SubspaceFlag) : (rampFlag v N a y).map (layerMap v h) = (rampFlag v b a y).shift ((s + b / 2 - N / 2) / a) := by
  have e (t) := meanOn_add_of_pair (y := base v N a) (y' := hat v N y) (z := base v N a)
    (by rw [pair_add_self, pair_self, Flag.pair_comm]) ((t - N / 2) / a)
  simp only [base_apply h.pos' q, mul_div_cancel₀ _ q.ne', sub_add_cancel] at e
  rw [rampFlag, (isQuot_layerMap v h).map_add (e _) (e _), base_layer q, map_layerMap, shift_add, rampFlag]

theorem dist_ramp_le_dist_ramp_mul (p : 0 < b) {n : ℕ} (k : 0 < n) (y z : L.SubspaceFlag) :
    dist (rampFlag v b a y) (rampFlag v b a z) ≤ dist (rampFlag v (n * b) a y) (rampFlag v (n * b) a z) := by
  have h (i : Fin n) : IsLayer (n * b) (i * b) b := ⟨by positivity, p, by rw [← add_one_mul]; gcongr; exact_mod_cast i.2⟩
  have r : 0 < n * b := by positivity
  have g : Grades .univ (fun _ => b / (n * b)) fun i => layerMap v (h i) := ⟨fun _ => by positivity, fun X => by
    simp only [(isQuot_layerMap v _).rk_eq]
    simpa [add_one_mul, twistAt_eq_top r, twistAt_eq_bot r, Finset.sum_range] using
      Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ twistAt v (n * b) (i * b))) n⟩
  refine le_of_eq_of_le ?_ (g.dist_le _ _)
  simp [map_layerMap_ramp_eq_shift q]; field_simp

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Reductions/LocalVolume.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (placesOver)
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem Local.mem_Icc (t : ι → ℝ) (i) : (∑ᶠ i, |t i|) - t i ∈ Icc 0 (2 * ∑ᶠ i, |t i|) := by
  have := abs_le.1 (single_le_finsum i (f := fun i => |t i|) (toFinite _) fun _ => abs_nonneg _)
  constructor <;> linarith

theorem Local.exists_range (t t' : ι → ℝ) : ∃ N > 0, ∀ i, N - t i ∈ Icc 0 (2 * N) ∧ N - t' i ∈ Icc 0 (2 * N) := by
  obtain ⟨N, h⟩ := Finite.exists_le fun i => max |t i| |t' i|
  exact ⟨max N 1, by simp, fun i => by have := h i; grind⟩

theorem Local.dist_box [Ranked L] [Fintype κ] (Q Q' : κ → L.Sub Unit) : dist (box Q) (box Q') = ∑ i, dist (Q i) (Q' i) := by simp [box_eq_pi]

variable [World L] [Sheaves L] [Places L] [Locals L] {v : L.Place} {a b s N : ℝ} {t t' : ι → ℝ} (X : L.Sub ι)

private def volIn (v : L.Place) (a N : ℝ) (t : ι → ℝ) (X : L.Sub ι) : ℝ :=
  a * rk (redAt v a X ⊓ box fun i => twistAt v a (N - t i)) - (a - N) * rk X

private theorem volIn_layer (h : IsLayer a s b) (m : ∀ i, N - t i ∈ Icc 0 b) : volIn v a (N + s) t X = volIn v b N t X := by
  have k : (twistAt v a (s + b)).pow ι ≤ box fun i => twistAt v a (N + s - t i) := by rw [← box_const]; refine box_mono fun i => twistAt_anti ?_; linarith [(m i).2]
  have l : (box fun i => twistAt v a (N + s - t i)) ≤ (twistAt v a s).pow ι := by rw [← box_const]; refine box_mono fun i => twistAt_anti ?_; linarith [(m i).1]
  have := rk_layerAt v h (redAt v a X ⊓ box fun i => twistAt v a (N + s - t i)); have p := h.pos'
  rw [layerAt_inf v h _ k, inf_assoc, inf_assoc, inf_eq_left.2 l, inf_eq_right.2 k, rk_redAt_inf_twistAt, rk_twistAt v (add_nonneg h.1 h.2.le) h.le] at this
  simp only [layerAt_redAt, Lax.map_box, layerAt_twistAt, sub_right_comm _ _ s, add_sub_cancel_right] at this
  rw [volIn, volIn, this]; field_simp; ring

private theorem volIn_eq {M} (p : 0 < a) (q : 0 < b) (m : ∀ i, N - t i ∈ Icc 0 a) (n : ∀ i, M - t i ∈ Icc 0 b) : volIn v a N t X = volIn v b M t X := by
  rw [← volIn_layer X (a := a + b + |N - M|) (s := max N M - N) ⟨by simp, p, by grind⟩ m,
    ← volIn_layer X (a := a + b + |N - M|) (s := max N M - M) ⟨by simp, q, by grind⟩ n]; simp

theorem locVol_eq (p : 0 < a) (m : ∀ i, N - t i ∈ Icc 0 a) :
    locVol v t X = a * rk (redAt v a X ⊓ box fun i => twistAt v a (N - t i)) - (a - N) * rk X := by
  have n := Local.mem_Icc t
  have z : 0 ≤ ∑ᶠ i, |t i| := finsum_nonneg fun _ => abs_nonneg _
  unfold locVol; generalize ∑ᶠ i, |t i| = M at n z
  have e (X : L.Sub ι) {b} (l : 2 * M < b) := volIn_eq (v := v) X p (b := b) (by linarith) m fun i => ⟨(n i).1, (n i).2.trans l.le⟩
  have q : 0 < 2 * M + 1 := by positivity
  change _ = volIn v a N t X; dsimp only; split_ifs with r
  · have c : Continuous (volIn v a N t) := by unfold volIn; exact (continuous_const.mul (continuous_rk.comp ((redAt v a).continuous.inf continuous_const))).sub (continuous_const.mul continuous_rk)
    refine extendFrom_eq (Degrees.dense X) (tendsto_nhdsWithin_congr (fun B (x : Bdl B) => ?_) c.continuousWithinAt)
    set F := sheaf B ⊓ ideals fun i => (M - t i) • r.choose
    have e {b} (l : 2 * M < b) : volIn v a N t B = lenTo F v b - (b - M) * rk B := by
      have q : 0 < b := by linarith
      rw [e B l, ← r.rk_imAt q, r.imAt_inf_ideals q (fun i => (r.choose_spec.smul (n i).1).congr (mul_one _)) fun i => (n i).2.trans l.le, imAt_sheaf _ _ x]; rfl
    have k : sheafCorank F = Nat.card ι - rk B := by simp [sheafCorank, F, x]
    rw [e (lt_add_one _), locLen, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 (2 * M + 1)) measurableSet_Ioi Ioc_subset_Ioi_self,
      integral_sub (integrableOn_tail ..) (by simp), lenTo_eq _ _ q.le, k]
    · simp [q.le]; ring
    · intro b m
      have l : 2 * M + 1 < b := by grind
      have := lenTo_sub_le F v q.le l.le
      nlinarith [e (lt_add_one _), e ((lt_add_one _).trans l), corank_le_tail F v b]
  · let g (s : ℝ) := rk (X ⊓ box fun i => if -t i ≤ s then ⊤ else ⊥)
    have mono : Monotone g := fun s s' l => rk_mono (inf_le_inf_left _ (box_mono fun i => by split_ifs <;> first | linarith | simp))
    have k : (2 * M + 1) * rk (redAt v (2 * M + 1) X ⊓ box fun i => twistAt v _ (M - t i)) = ∫ s in (0 : ℝ)..2 * M + 1, g (s - M) :=
      ((Locals.model v).rk_trivial _ X r q).trans (by simp only [g, le_sub_iff_add_le, neg_add_eq_sub])
    have c : ∫ s in M..2 * M + 1 - M, g s = ∫ _ in M..2 * M + 1 - M, rk X := intervalIntegral.integral_congr fun s m => by
      rw [uIcc_of_le (by linarith)] at m
      simp [g, fun i => show -t i ≤ s by linarith [(n i).2, m.1]]
    rw [e X (lt_add_one _), volIn, k, intervalIntegral.integral_comp_sub_right g, zero_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (b := M) (c := 2 * M + 1 - M) mono.intervalIntegrable mono.intervalIntegrable, c]
    simp only [g, intervalIntegral.integral_const, smul_eq_mul]; ring

theorem rk_redAt_inf_box (p : 0 < a) (m : ∀ i, t i ∈ Icc 0 a) :
    a * rk (redAt v a X ⊓ box fun i => twistAt v a (t i)) = a * rk X + locVol v (fun i => -t i) X := by
  rw [locVol_eq X p (N := 0) (by simpa using m)]; simp

theorem redAt_graph (f : Mat ι κ) : redAt v a (X.map (.pair (1 : Mat ι ι) f)) = (redAt v a X).map (.pair (1 : Mat ι ι) f) :=
  Reduction.Keeps.map_eq <| (rk_map_le ..).trans_eq <| by rw [rk_map_eq (fun x _ e => funext fun i => by simpa using congrFun e (.inl i)), Spec.rk_eq]

theorem redAt_graph_inf_box (p : 0 < a) (t : ι → ℝ) (f : Mat ι κ) :
    (redAt v a (X.map (.pair (1 : Mat ι ι) f)) ⊓ box fun i => twistAt v a (Sum.elim t (fun _ => a) i)) =
      ((redAt v a X ⊓ box fun i => twistAt v a (t i)) ⊓ ker f).map (.pair (1 : Mat ι ι) f) := by
  rw [redAt_graph, ← map_inf_comap, inf_assoc]; congr 2; apply GaussianFoundations.Lin.Sub.ext; intro; simp [twistAt_eq_bot p le_rfl, funext_iff]

theorem rk_map_redAt_inf_box (p : 0 < a) (m : ∀ i, t i ∈ Icc 0 a) (f : Mat ι κ) : a * rk ((redAt v a X ⊓ box fun i => twistAt v a (t i)).map f) =
    locVol v (fun i => -t i) X - locVol v (fun i => -Sum.elim t (fun _ => a) i) (X.map (.pair (1 : Mat ι ι) f)) := by
  have := rk_redAt_inf_box (v := v) (X.map (.pair (1 : Mat ι ι) f)) (t := Sum.elim t fun _ => a) p (Sum.rec m fun _ => ⟨p.le, le_rfl⟩)
  have i {K : Lin} [Ranked K] (Z : K.Sub ι) : rk (Z.map (.pair (1 : Mat ι ι) f)) = rk Z :=
    rk_map_eq fun x _ e => funext fun i => by simpa using congrFun e (.inl i)
  rw [redAt_graph_inf_box X p, i, i] at this
  linear_combination a * rk_exact f (redAt v a X ⊓ box fun i => twistAt v a (t i)) + rk_redAt_inf_box (v := v) X p m - this

variable (v t t')

@[simp] theorem locVol_const (c : ℝ) : locVol v (fun _ => c) X = c * rk X := by
  rw [locVol_eq X one_pos (N := c) (by simp)]; simp [twistAt_eq_top]; ring

theorem locVol_add (c : ℝ) : locVol v (fun i => t i + c) X = locVol v t X + c * rk X := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  rw [locVol_eq X (by positivity) fun i => (m i).1, locVol_eq X (a := 2 * N) (N := N + c) (by positivity) fun i => by simpa using (m i).1]; simp; ring

@[simp] theorem locVol_bot : locVol v t (⊥ : L.Sub ι) = 0 := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  rw [locVol_eq _ (by positivity) fun i => (m i).1]; simp

@[simp] theorem locVol_perm (g) : locVol v t (perm g X) = locVol v t X := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  simp only [locVol_eq _ (by positivity) fun i => (m i).1]
  rw [← (perm g).rk_eq (redAt v _ X ⊓ _), Hom.map_inf]; simp

theorem locVol_prod (u : κ → ℝ) (Y : L.Sub κ) : locVol v (Sum.elim t u) (X.prod Y) = locVol v t X + locVol v u Y := by
  obtain ⟨N, p, m⟩ := Local.exists_range (Sum.elim t u) 0
  have q : 0 < 2 * N := by positivity
  rw [locVol_eq _ q fun i => (m i).1, locVol_eq (t := t) _ q fun i => (m (.inl i)).1, locVol_eq (t := u) _ q fun i => (m (.inr i)).1,
    show (redAt v (2 * N) (X.prod Y) ⊓ box fun i => twistAt v _ (N - Sum.elim t u i)) =
      (redAt v _ X ⊓ box fun i => twistAt v _ (N - t i)).prod (redAt v _ Y ⊓ box fun i => twistAt v _ (N - u i)) by apply GaussianFoundations.Lin.Sub.ext; intro; simp; tauto, rk_prod, rk_prod]
  ring

theorem monotone_locVol : Monotone (locVol v · X) := fun t t' l => by
  obtain ⟨N, p, m⟩ := Local.exists_range t t'
  have q : 0 < 2 * N := by positivity
  dsimp only; rw [locVol_eq _ q fun i => (m i).1, locVol_eq _ q fun i => (m i).2]; exact sub_le_sub (mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_left _ (box_mono fun i => twistAt_anti (sub_le_sub_left (l i) _)))) q.le) le_rfl

theorem dist_locVol_le [Fintype κ] (t t' : κ → ℝ) (X : L.Sub κ) : dist (locVol v t X) (locVol v t' X) ≤ ∑ i, |t i - t' i| := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t'
  have q : 0 < 2 * N := by positivity
  rw [locVol_eq _ q fun i => (m i).1, locVol_eq _ q fun i => (m i).2, dist_sub_right, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos q, ← le_div_iff₀' q,
    Finset.sum_div]
  refine (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans ?_)
  rw [dist_self, zero_add, Local.dist_box]; gcongr with i
  exact (dist_twistAt_le q ..).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])

theorem abs_locVol_le [Fintype κ] (t : κ → ℝ) (X : L.Sub κ) : |locVol v t X| ≤ ∑ i, |t i| := by simpa using dist_locVol_le v t (fun _ => 0) X

theorem dist_locVol_le_dist {t : ι → ℝ} (z : 0 ≤ N) (m : ∀ i, |t i| ≤ N) (Y : L.Sub ι) : dist (locVol v t X) (locVol v t Y) ≤ 3 * N * dist X Y := by
  obtain rfl | p := z.eq_or_lt
  · simp [show t = fun _ => 0 by simpa [funext_iff] using m]
  simp only [locVol_eq (t := t) (N := N) _ (show 0 < 2 * N by positivity) fun i => by have := m i; grind]
  generalize (box fun i => twistAt v (2 * N) (N - t i)) = B
  have := abs_le.1 <| (abs_rk_sub_le ..).trans <| (dist_inf_inf (redAt v _ X) B (redAt v _ Y) B).trans <| by simpa using (redAt v _).dist_le X Y
  have k := abs_le.1 (abs_rk_sub_le X Y)
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem continuous_locVol : Continuous (locVol v t) :=
  (LipschitzWith.of_dist_le' fun X => dist_locVol_le_dist v X (finsum_nonneg fun _ => abs_nonneg _)
    fun i => single_le_finsum i (f := fun i => |t i|) (toFinite _) fun _ => abs_nonneg _).continuous

theorem tendsto_locVol_of {α : Type*} {l : Filter α} {v : α → L.Place} {t u : α → ι → ℝ} {t₀ c} (ht : Tendsto t l (𝓝 t₀)) (hu : Tendsto u l (𝓝 t₀))
    (h : Tendsto (fun x => locVol (v x) (t x) X) l (𝓝 c)) : Tendsto (fun x => locVol (v x) (u x) X) l (𝓝 c) :=
  have := Fintype.ofFinite ι
  h.congr_dist <| squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_locVol_le ..) <| by
    simpa using tendsto_finsetSum Finset.univ fun i _ => ((ht.apply_nhds i).sub (hu.apply_nhds i)).abs

theorem continuous_locVol_twist : Continuous (locVol v · X) :=
  continuous_iff_continuousAt.2 fun _ => tendsto_locVol_of X tendsto_const_nhds tendsto_id tendsto_const_nhds

variable {v t}

theorem RegularPlace.locVol_eq (r : RegularPlace v) (p : 0 < a) {V : ι → L.Div} (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ a) {X : L.Sub ι}
    (x : Bdl X) : locVol v (fun i => -t i) X = lenTo (sheaf X ⊓ ideals V) v a - a * rk X := by
  rw [← r.rk_imAt p, r.imAt_inf_ideals p o l, imAt_sheaf _ _ x, rk_redAt_inf_box X p fun i => ⟨(o i).2, l i⟩, add_sub_cancel_left]

theorem RegularPlace.continuousAt_locVol (r : RegularPlace v) (t : ι → ℝ) (X : L.Sub ι) : ContinuousAt (locVol · t X) v := by
  obtain ⟨N, p, m⟩ := Local.exists_range t t
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u h => ?_
  obtain ⟨ε, q, h⟩ := Metric.mem_uniformity_dist.1 h
  obtain ⟨B, x, d⟩ := Degrees.dense.exists_dist_lt X (ε := ε / (3 * N)) (by positivity)
  refine ⟨univ, univ_mem, (locVol · t B), ?_, fun w _ => h <|
    (dist_locVol_le_dist w X p.le (fun i => by have := m i; grind) B).trans_lt ((lt_div_iff₀' (by positivity)).1 d)⟩
  obtain ⟨U, o⟩ := r
  let g (y : L.Place × ℝ) := lenTo (sheaf B ⊓ ideals fun i => (N - t i) • U) y.1 (2 * N * y.2) - N * y.2 * rk B
  have e {w c} (o : HasOrder w U c) (q : 0 < c) : locVol w (c • t) B = g (w, c) := by
    have := locVol_add w (fun i => -((N - t i) * c)) B (N * c)
    rw [(o.regular q).locVol_eq (a := 2 * N * c) (by positivity) (fun i => o.smul (m i).1.1) (fun i => by gcongr; exact (m i).1.2) x] at this
    convert this using 1
    · congr 1; ext; simp; ring
    · simp only [g]; ring
  refine tendsto_locVol_of B (v := id) (t := fun w => (ordAt U w).toReal • t) (by simpa using o.tendsto.smul_const t) tendsto_const_nhds ?_
  have c : Continuous g := by unfold g; exact (continuous_lenTo_place _ continuous_fst (continuous_const.mul continuous_snd)).sub ((continuous_const.mul continuous_snd).mul continuous_const)
  have := (c.tendsto (v, 1)).comp (tendsto_id.prodMk_nhds o.tendsto)
  rw [← e o one_pos, one_smul] at this
  exact this.congr' ((o.eventually.and (o.tendsto.eventually_const_lt one_pos)).mono fun w k => (e k.1 k.2).symm)

theorem measurable_locVol {α : Type*} [MeasurableSpace α] {v : α → L.Place} {t : α → ι → ℝ} (hv : Measurable v) (ht : Measurable t) :
    Measurable fun x => locVol (v x) (t x) X := by
  classical
  refine (measurable_uncurry_of_continuous_of_measurable (u := fun t v => locVol v t X) (fun v => continuous_locVol_twist v X) fun t => ?_).comp (ht.prodMk hv)
  rw [← piecewise_same {v | RegularPlace v} fun v => locVol v t X]
  exact ContinuousOn.measurable_piecewise (fun v r => (RegularPlace.continuousAt_locVol r t X).continuousWithinAt)
    (continuousOn_const.congr fun v (r : ¬RegularPlace v) => dite_eq_right r) isOpen_regularPlace.measurableSet

theorem integrable_locVol {μ : Measure L.Place} {t : ι → L.Place → ℝ} (m : ∀ i, Measurable (t i)) (h : ∀ i, Integrable (t i) μ) :
    Integrable (fun v => locVol v (t · v) X) μ :=
  have := Fintype.ofFinite ι
  (integrable_finsetSum Finset.univ fun i _ => (h i).abs).mono' (measurable_locVol X measurable_id (measurable_pi_iff.2 m)).aestronglyMeasurable
    (.of_forall fun v => abs_locVol_le v _ X)

theorem integrable_locVol_order (V : ι → L.Div) : Integrable fun v => locVol v (fun i => -order (V i) v) X :=
  integrable_locVol X (t := fun i v => -order (V i) v) (fun i => (measurable_order (V i)).neg) fun i => (integrable_order (V i)).fun_neg

theorem integral_locVol {V : ι → L.Div} (h : ∀ i, 0 ≤ V i) : ∫ v, locVol v (fun i => -order (V i) v) X = vol (fun i => -V i) X := by
  have := Fintype.ofFinite ι
  obtain ⟨U, u, l⟩ : ∃ U : L.Div, 0 ≤ U ∧ ∀ i, V i ≤ U := ⟨∑ i, V i, Finset.sum_nonneg fun i _ => h i, fun i => Finset.single_le_sum (fun i _ => h i) (by simp)⟩
  have o := (ae_hasOrder u).and (ae_all_iff.2 fun i => ae_hasOrder (h i))
  revert X; refine isBundle_induction (isClosed_eq ?_ (continuous_vol _)) fun X x => ?_
  · exact continuous_of_dominated (F := fun X v => locVol v (fun i => -order (V i) v) X) (fun X => (integrable_locVol_order X V).1)
      (fun X => .of_forall fun v => (Real.norm_eq_abs _).trans_le (abs_locVol_le v _ X))
      (integrable_finsetSum _ fun i _ => (integrable_order (V i)).fun_neg.abs) (.of_forall fun v => continuous_locVol v _)
  have k : (ideal U).pow ι ≤ ideals V := by rw [← ideals_const]; exact ideals_anti l
  rw [integral_congr_ae (g := fun v => lenTo (sheaf X ⊓ ideals V) v (order U v) - order U v * rk X),
    integral_sub (integrable_lenTo _ (integrable_order U)) ((integrable_order U).mul_const _), ← lenMod, lenMod_order u, integral_mul_const, integral_order u,
    len_eq, inf_assoc, inf_eq_right.2 k, height_inf_ideal u x, height_inf_ideals h x, deg]
  · ring
  filter_upwards [o] with v ⟨o, o'⟩
  obtain e | p := o.2.eq_or_lt
  · simp [← e, fun i => le_antisymm (e ▸ (o' i).le o (l i)) (o' i).2]
  · exact (o.regular p).locVol_eq p o' (fun i => (o' i).le o (l i)) x

theorem integral_locVol_placesOver (D : PrimeDivisors L Nat.Primes) (p) (Δ : ι → ℝ) :
    ∫ v, locVol v (fun i => Δ i * D.ord p v) X / D.ord p v ∂placesOver D p = vol (fun i => Δ i • D.div p) X := by
  obtain ⟨N, _, m⟩ := Local.exists_range Δ Δ
  have := Degrees.vol_add (fun i => -((N - Δ i) • D.div p)) (N • D.div p) X
  rw [← integral_locVol X fun i => smul_div_nonneg (m i).1.1 (D.div_nonneg p), ← ddeg, map_smul, ← integral_order (D.div_nonneg p), ← integral_smul,
    ← integral_const_mul, ← integral_add (integrable_locVol_order X _)
      (by exact ((integrable_order _).smul N).const_mul _)] at this
  rw [Integers.integral_placesOver]
  refine .trans (integral_congr_ae ?_) (this.symm.trans (congrArg (vol · X) (funext fun i => by module)))
  filter_upwards [ae_all_iff.2 fun i => order_smul (D.div_nonneg p) (m i).1.1] with v e
  rw [mul_comm (rk X), ← locVol_add]; simp only [e]
  by_cases z : order (D.div p) v = 0 <;> simp [PrimeDivisors.ord, z, sub_mul, mul_div_cancel₀]

end GaussianFoundations.Motives
end
end

-- Motives/Ramps/Lattice.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
end GaussianFoundations.Motives.RampLaws
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

theorem GaussianFoundations.Motives.RampLaws.integrates_box {r : ℝ} (h : 0 ≤ r) : Integrates (fun t => if |t| ≤ r then 1 else 0) (2 * r) :=
  Integrates.congr (f := (Icc (-r) r).indicator 1) ⟨(integrableOn_const (by simp)).integrable_indicator measurableSet_Icc,
    integral_indicator_one measurableSet_Icc⟩ (by simp [indicator_apply, abs_le]) (by simp [h, two_mul])

theorem GaussianFoundations.Flag.Integrates.abs_le_of_le {f g : ℝ → ℝ} {u w : ℝ} (h : Integrates f u) (k : Integrates g w) (l : ∀ t, |f t| ≤ g t) : |u| ≤ w :=
  h.eq ▸ k.eq ▸ norm_integral_le_of_norm_le (f := f) k.integrable (.of_forall l)

theorem GaussianFoundations.Motives.RampLaws.abs_sub_le_of_flat {f : ℝ → ℝ} {I g H B : ℝ} (i : Integrates f I) (p : 0 < B) (l : B ≤ H) (small : ∀ t, |f t| ≤ B / H)
    (far : ∀ t, H + B < |t| → f t = 0) (flat : ∀ t, |t| ≤ H - B → f t = g / (2 * H)) : |I - g| ≤ 8 * B ^ 2 / H := by
  have q := p.trans_le l
  have k := flat 0 (by simpa) ▸ small 0
  convert (i.sub ((integrates_box q.le).mul (g / (2 * H)))).abs_le_of_le
    (((integrates_box (add_pos q p).le).sub (integrates_box (sub_nonneg.2 l))).mul (2 * (B / H))) fun t => ?_ using 1
  · congr 2; field_simp
  · ring
  · specialize small t; specialize far t; specialize flat t
    generalize g / (2 * H) = x, B / H = e, |t| = r at *
    rw [abs_le] at small k ⊢; split_ifs <;> grind

variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {v : L.Place} {N a b B t : ℝ} {y z : L.SubspaceFlag} {u u' : ∀ N, (Loc v N).SubspaceFlag}

structure GaussianFoundations.Motives.RampLaws.IsLattice (a B : ℝ) (u : ∀ N, (Loc v N).SubspaceFlag) : Prop where
  pos : 0 < a
  wide : 0 < B
  lower (N t : ℝ) : base v N a (t + B) ≤ u N t
  upper (N t : ℝ) : u N t ≤ base v N a (t - B)
  layer {N t : ℝ} (h : IsLayer N (a * (t - B) + N / 2) (2 * a * B)) : layerAt v h (u N t) = u (2 * a * B) 0

theorem GaussianFoundations.Motives.RampLaws.ramp_between_base_shifts (h : y.LawSupportedIn (Icc (-b) b)) : (base v N a).shift (-b) ≤ rampFlag v N a y ∧ rampFlag v N a y ≤ (base v N a).shift b := by
  simpa using (lawSupportedIn_Icc_iff₄.1 h).imp (ramp_le_ramp_of_le (v := v) (N := N) (a := a)) (ramp_le_ramp_of_le (v := v) (N := N) (a := a))

theorem GaussianFoundations.Motives.RampLaws.layerAt_ramp_eq_ramp (q : 0 < a) (h : IsLayer N (a * (t - B) + N / 2) (2 * a * B)) (y : L.SubspaceFlag) (x) :
    layerAt v h (rampFlag v N a y x) = rampFlag v (2 * a * B) a y (x - t) := by
  refine (DFunLike.congr_fun (map_layerMap_ramp_eq_shift q h y) x).trans ?_
  rw [shift_apply]; congr 2; field_simp; ring

theorem GaussianFoundations.Motives.RampLaws.isLattice_ramp_of_lawSupportedIn (v : L.Place) (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) : IsLattice a B (rampFlag v · a y) :=
  ⟨q, p, fun N t => by simpa using (ramp_between_base_shifts h).1 t, fun N t => by simpa using (ramp_between_base_shifts h).2 t, fun l => by simp [layerAt_ramp_eq_ramp q]⟩

theorem GaussianFoundations.Motives.RampLaws.IsLattice.sup (h : IsLattice a B u) (k : IsLattice a B u') : IsLattice a B fun N => u N ⊔ u' N :=
  ⟨h.pos, h.wide, fun N t => le_sup_of_le_left (h.lower N t), fun N t => sup_le (h.upper N t) (k.upper N t), fun {N t} l => by
    rw [Flag.sup_apply, layerAt_sup v l (by simpa [base_apply l.pos' h.pos] using h.upper N t), h.layer, k.layer]; rfl⟩

theorem GaussianFoundations.Motives.RampLaws.mid_apply {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (y z : Flag α) (t) : mid y z t = (y + z) (2 * t) := by
  rw [mid, Flag.smul_apply _ (by norm_num), div_inv_eq_mul, mul_comm]

theorem GaussianFoundations.Motives.RampLaws.mid_within (h : y.LawSupportedIn (Icc (-b) b)) (k : z.LawSupportedIn (Icc (-b) b)) (t) :
    base v N a (t + b) ≤ mid (rampFlag v N a y) (rampFlag v N a z) t ∧ mid (rampFlag v N a y) (rampFlag v N a z) t ≤ base v N a (t - b) :=
  ⟨by simpa [← mid_apply] using add_le_add (ramp_between_base_shifts (v := v) (N := N) (a := a) h).1 (ramp_between_base_shifts (a := a) k).1 (2 * t),
    by simpa [← mid_apply] using add_le_add (ramp_between_base_shifts (v := v) (N := N) (a := a) h).2 (ramp_between_base_shifts (a := a) k).2 (2 * t)⟩

theorem GaussianFoundations.Motives.RampLaws.isLattice_mid (v : L.Place) (q : 0 < a) (p : 0 < b) (w : 3 * b ≤ B) (h : y.LawSupportedIn (Icc (-b) b)) (k : z.LawSupportedIn (Icc (-b) b)) :
    IsLattice a B fun N => mid (rampFlag v N a y) (rampFlag v N a z) := by
  refine ⟨q, by linarith, fun N t => (Flag.step_le _ (by linarith : t + b ≤ t + B)).trans (mid_within h k t).1,
    fun N t => (mid_within h k t).2.trans (Flag.step_le _ (by linarith : t - B ≤ t - b)), fun {N t} l => ?_⟩
  obtain ⟨lo, hi⟩ := mid_within (v := v) (N := N) (a := a) h k t
  have top : (twistAt v N (a * (t - B) + N / 2)).pow Unit = base v N a (t - B) := by simp [base_apply l.pos' q]
  have bot : (twistAt v N (a * (t - B) + N / 2 + 2 * a * B)).pow Unit = base v N a (t + B) := by simp [base_apply l.pos' q]; ring_nf
  simp only [mid_apply] at lo hi ⊢
  refine le_antisymm (le_glb fun x => ?_) ?_
  · rw [← add_sub_cancel_right (2 * 0 - x : ℝ) t, ← layerAt_ramp_eq_ramp q l]
    nth_rw 1 [← add_sub_cancel_right (x : ℝ) t, ← layerAt_ramp_eq_ramp q l]
    obtain c | c := le_total (x : ℝ) (-2 * b)
    · exact le_sup_of_le_left ((layerAt v l).mono (hi.trans (le_trans (by simp only [shift_apply]; exact Flag.step_le _ (by linarith)) ((ramp_between_base_shifts h).1 _))))
    · rw [← layerAt_sup v l (top ▸ ((ramp_between_base_shifts h).2 _).trans (by simp only [shift_apply]; exact Flag.step_le _ (by linarith)))]
      exact (layerAt v l).mono (add_le_sup _ _ (by linarith))
  · refine ge_of_tendsto' (((continuous_layerAt v l).tendsto _).comp (tendsto_finset_inf_glb fun x : ℚ => rampFlag v N a y x ⊔ rampFlag v N a z (2 * t - x))) fun S => ?_
    induction S using Finset.cons_induction with
    | empty => simp
    | cons x S _ ih =>
      rw [Function.comp, Finset.inf_cons, inf_comm, layerAt_inf v l _ (bot ▸ (Flag.step_le _ (by linarith)).trans (lo.trans (add_le_sup _ _ (by simp))))]
      refine le_inf ih (le_trans ?_ ((layerMap v l).le_sup ..))
      simp only [layerMap_apply, layerAt_ramp_eq_ramp q]; exact add_le_sup _ _ (by linarith)

def GaussianFoundations.Motives.RampLaws.lenIn (B : ℝ) (A : (Loc v N).Sub Unit) (X : L.Sub Unit) : ℝ := B * (2 * rk (A ⊓ redAt v N X) - rk X)

namespace GaussianFoundations.Motives.RampLaws.IsLattice
end GaussianFoundations.Motives.RampLaws.IsLattice
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws GaussianFoundations.Motives.RampLaws.IsLattice
variable (h : IsLattice a B u) (k : IsLattice a B u')
include h

theorem GaussianFoundations.Motives.RampLaws.IsLattice.isLayer (l : |t| ≤ N / (2 * a) - B) : IsLayer N (a * (t - B) + N / 2) (2 * a * B) := by
  have := h.pos; have := h.wide
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at l
  exact ⟨by nlinarith [neg_abs_le t], by positivity, by nlinarith [le_abs_self t]⟩

theorem GaussianFoundations.Motives.RampLaws.IsLattice.between (p : 0 < N) (t) : twistAt v N (a * (t - B) + N / 2 + 2 * a * B) ≤ u N t ∧ u N t ≤ twistAt v N (a * (t - B) + N / 2) :=
  ⟨le_of_eq_of_le (by rw [base_apply p h.pos]; ring_nf) (h.lower N t), base_apply (v := v) p h.pos _ ▸ h.upper N t⟩

protected theorem GaussianFoundations.Motives.RampLaws.IsLattice.base : IsLattice a B (base v · a) := by
  simpa using isLattice_ramp_of_lawSupportedIn (y := 0) v h.pos h.wide (lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply, h.wide.le], fun t l => by
    simp [Flag.zero_apply, (h.wide.trans l).not_ge]⟩)

theorem GaussianFoundations.Motives.RampLaws.IsLattice.rk_inf (l : |t| ≤ N / (2 * a) - B) (X : L.Sub Unit) :
    N * rk (u N t ⊓ redAt v N X) = (N / 2 - a * t) * rk X + a * lenIn B (u (2 * a * B) 0) X := by
  have i := h.isLayer l
  obtain ⟨lo, hi⟩ := h.between i.pos' t
  have e := rk_layerAt v i (redAt v N X ⊓ u N t)
  rw [layerAt_inf v i _ (by simpa), h.layer] at e
  simp only [layerAt_redAt, Lin.Sub.pow_unit, inf_assoc, inf_of_le_left hi, inf_of_le_right lo] at e
  simp only [inf_comm (redAt v _ X), rk_twistAt_inf_redAt, rk_twistAt v (add_nonneg i.nonneg i.pos.le) i.le] at e
  have := i.pos'; unfold lenIn; field_simp at e; linarith

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.dist_eq (l : |t| ≤ N / (2 * a) - B) : N * dist (u N t) (u' N t) = 2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) := by
  have i := h.isLayer l
  have e {u : ∀ N, (Loc v N).SubspaceFlag} (h : IsLattice a B u) : liftAt v i (u (2 * a * B) 0) = u N t := by
    simp [← h.layer i, liftAt_layerAt, h.between i.pos' t]
  rw [← dist_liftAt v i, e h, e k]

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.dist_le (p : 0 < N) (t) : dist (u N t) (u' N t) ≤ B / (N / (2 * a)) := by
  obtain ⟨lo, hi⟩ := h.between p t
  obtain ⟨lo', hi'⟩ := k.between p t
  have := h.pos; have := h.wide
  rw [dist_eq_rk]
  refine ((sub_le_sub (rk_mono (sup_le hi hi')) (rk_mono (le_inf lo lo'))).trans (le_of_abs_le (abs_rk_sub_le ..))).trans (dist_twistAt_le p ..) |>.trans ?_
  rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]; field_simp; rfl

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.eq_of_far (p : 0 < N) (l : N / (2 * a) + B < |t|) : u N t = u' N t := by
  have e : base v N a (t - B) = base v N a (t + B) := by
    have := h.wide
    obtain l | l := lt_abs.1 l
    · rw [base_eq_bot p h.pos (by linarith), base_eq_bot p h.pos (by linarith)]
    · rw [base_eq_top p h.pos (by linarith), base_eq_top p h.pos (by linarith)]
  exact le_antisymm ((h.upper N t).trans (e ▸ k.lower N t)) ((k.upper N t).trans (e ▸ h.lower N t))

theorem GaussianFoundations.Motives.RampLaws.IsLattice.large (l : 2 * a * B ≤ N) : 0 < N ∧ B ≤ N / (2 * a) := by
  have := h.pos; have := h.wide; exact ⟨lt_of_lt_of_le (by positivity) l, (le_div_iff₀' (by positivity)).2 l⟩

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.abs_dist_sub (l : 2 * a * B ≤ N) : |dist (u N) (u' N) - 2 * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0)| ≤ 16 * a * B ^ 2 / N := by
  obtain ⟨p, l⟩ := h.large l
  have := h.pos
  refine (abs_sub_le_of_flat (integrates_dist ..) h.wide l (by simpa using h.dist_le k p) (fun t l => by simp [h.eq_of_far k p l])
    fun t l => ?_).trans_eq (by field_simp; ring)
  rw [← mul_right_inj' p.ne', h.dist_eq k l]; field_simp

theorem GaussianFoundations.Motives.RampLaws.IsLattice.abs_meanOn_sub (l : 2 * a * B ≤ N) (X : L.Sub Unit) : |(u N).meanOn (redAt v N X) - lenIn B (u (2 * a * B) 0) X| ≤ 16 * a * B ^ 2 / N := by
  obtain ⟨p, l⟩ := h.large l
  have q := h.pos
  have i := (integrates_meanOn (u N) (redAt v N X)).sub (integrates_meanOn (base v N a) (redAt v N X))
  rw [show (base v N a).meanOn (redAt v N X) = 0 by simpa using pair_base (v := v) p q (ind X)] at i
  simp only [sub_sub_sub_cancel_right, sub_zero] at i
  refine (abs_sub_le_of_flat i h.wide l (fun t => (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans (by simpa using h.dist_le h.base p t)))
    (fun t l => by simp [h.eq_of_far h.base p l]) fun t l => ?_).trans_eq (by field_simp; ring)
  have i := h.isLayer l
  rw [← mul_right_inj' p.ne', mul_sub, h.rk_inf l, rk_base_inf p q, base_apply p q, rk_twistAt v (by linarith [i.nonneg, i.pos]) (by linarith [i.le, i.pos])]
  field_simp; ring

omit h in
theorem GaussianFoundations.Motives.RampLaws.tendsto_of_rate {f : ℝ → ℝ} {c C M : ℝ} (h : ∀ N, M ≤ N → |f N - c| ≤ C / N) : Tendsto f atTop (𝓝 c) :=
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨M, h⟩) (tendsto_id.const_div_atTop C))

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.tendsto_dist : Tendsto (fun N => dist (u N) (u' N)) atTop (𝓝 (2 * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0))) :=
  tendsto_of_rate fun _ => h.abs_dist_sub k

theorem GaussianFoundations.Motives.RampLaws.IsLattice.tendsto_meanOn (X : L.Sub Unit) : Tendsto (fun N => (u N).meanOn (redAt v N X)) atTop (𝓝 (lenIn B (u (2 * a * B) 0) X)) :=
  tendsto_of_rate fun _ l => h.abs_meanOn_sub l X

include k in
theorem GaussianFoundations.Motives.RampLaws.IsLattice.le_dist (l : 4 * a * B ≤ N) : B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) ≤ dist (u N) (u' N) := by
  have q := h.pos; have w := h.wide
  have p : 0 < N := lt_of_lt_of_le (by positivity) l
  refine le_of_eq_of_le (by field_simp; ring) (((integrates_box (r := N / (4 * a)) (by positivity)).mul
    (2 * a * B * dist (u (2 * a * B) 0) (u' (2 * a * B) 0) / N)).le (integrates_dist ..) fun t => ?_)
  split_ifs with c
  · rw [← h.dist_eq (N := N) k (c.trans (by field_simp; linarith))]; simp [p.ne']
  · simp

theorem GaussianFoundations.Motives.RampLaws.IsLattice.abs_pair_sub {M : ℝ} (l : 2 * a * B ≤ N) (l' : 2 * a * B ≤ M) (p : 0 ≤ b) (s : z.LawSupportedIn (Icc (-b) b)) :
    |pair (u N) (hat v N z) - pair (u M) (hat v M z)| ≤ 4 * b * (16 * a * B ^ 2 / N + 16 * a * B ^ 2 / M) := by
  refine (((integrates_pair (u N) (hat v N z)).sub (integrates_pair (u M) (hat v M z))).abs_le_of_le
    ((integrates_box p).mul (2 * (16 * a * B ^ 2 / N + 16 * a * B ^ 2 / M))) fun t => ?_).trans_eq (by ring)
  obtain ⟨top, bot⟩ := lawSupportedIn_Icc_iff.1 s
  by_cases c : |t| ≤ b
  · have e (X) := And.intro (abs_le.1 (h.abs_meanOn_sub l X)) (abs_le.1 (h.abs_meanOn_sub l' X))
    obtain ⟨⟨_, _⟩, _, _⟩ := e (z t)
    have f := e ⊤
    simp only [Lax.map_top, meanOn_top] at f
    obtain ⟨⟨_, _⟩, _, _⟩ := f
    simp only [c, ite_true, map_apply, redMap_apply]
    rw [abs_le]; split_ifs <;> constructor <;> linarith
  · obtain x | x := lt_abs.1 (not_le.1 c)
    · simp [c, bot t x, (p.trans_lt x).not_ge]
    · simp [c, top_le_iff.1 (top ▸ z.step_le (lt_neg.1 x).le), show t ≤ 0 by linarith]

end
end
end
end

-- Motives/Reductions/ConstantMaps.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem Local.image_le {K K' : Lin} (φ : Lax K K') {R : K.Sub (ι ⊕ κ)} {f : K'.Map ι κ} {X : K.Sub ι} {Y : K.Sub κ} (g : φ R ≤ f.graph)
    (x : φ X ≤ (φ R).map .fst) (y : R ≤ Y.comap .snd) : f.image (φ X) ≤ φ Y := fun _ h => by
  obtain ⟨u, k, rfl⟩ := Lin.Map.mem_image.1 h
  obtain ⟨z, m, rfl⟩ := x k
  simpa [Lin.Map.mem_graph.1 (g m)] using φ.le_comap y m

theorem Local.graph_inf_le (f : L.Map ι κ) (X : L.Sub ι) : f.graph ⊓ X.comap .fst ≤ (f.image X).comap .snd := fun z m =>
  Lin.Map.mem_image.2 ⟨_, mem_comap.1 m.2, by simpa using Lin.Map.mem_graph.1 m.1⟩

variable [World L] [Sheaves L] [Places L] [Locals L] (v : L.Place) (a : ℝ) {s b : ℝ} {S : Set Site}

def mapAt (f : L.Map ι κ) : (Loc v a).Map ι κ := (redConst v a).onMap f

variable {v a} {f : L.Map ι κ}

theorem graph_mapAt (n : Neutral.HasMap f) : (mapAt v a f).graph = redAt v a f.graph := PHom.graph_onMap _ n

theorem mapAt_redAt (n : Neutral.HasMap f) (X : L.Sub ι) : (mapAt v a f).image (redAt v a X) ≤ redAt v a (f.image X) := by
  refine Local.image_le (redAt v a).toLax (graph_mapAt (v := v) n ▸ Lax.mono _ inf_le_left) ?_ (Local.graph_inf_le f X)
  rw [(keeps_redAt .fst n).inf_comap (by simp), map_inf_comap, ← graph_mapAt n]; simp

theorem mapAt_twistAt (n : Neutral.HasMap f) (t) : (mapAt v a f).image ((twistAt v a t).pow ι) ≤ (twistAt v a t).pow κ := by
  suffices ((mapAt v a f).graph ⊓ (twistAt v a t).pow _).map .fst = (twistAt v a t).pow ι from
    Local.image_le (Hom.id _).toLax (R := (mapAt v a f).graph ⊓ (twistAt v a t).pow _) inf_le_left this.ge (inf_le_right.trans (pow_le_comap ..))
  refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_right.trans (pow_le_comap ..))) ?_
  rw [rk_map_eq, graph_mapAt n, rk_redAt_inf_twistAt, Reduction.rk_graph (u := f) fun _ _ => Lin.Map.rel_graph, rk_pow, mul_comm]
  intro z m e
  have := Lin.Map.mem_graph.1 m.1
  simp_all [funext_iff, eq_comm]

theorem mapAt_layerAt (n : Neutral.HasMap f) (h : IsLayer a s b) (Z : (Loc v a).Sub ι) :
    (mapAt v b f).image (layerAt v h Z) ≤ layerAt v h ((mapAt v a f).image Z) := by
  refine Local.image_le (layerAt v h) (R := (mapAt v a f).graph ⊓ (Z ⊓ (twistAt v a s).pow ι).comap .fst)
    ((Lax.mono _ inf_le_left).trans (by simp [graph_mapAt n])) ?_ (fun z m => Local.graph_inf_le (mapAt v a f) Z ⟨m.1, mem_comap.2 (mem_comap.1 m.2).1⟩)
  rw [← layerAt_map, map_inf_comap, Lin.Map.graph_total, top_inf_eq, layerAt_inf_top]
  intro z m
  have x := (mem_comap.1 m.2).2
  have y := mapAt_twistAt n s (Local.graph_inf_le _ _ ⟨m.1, x⟩)
  exact mem_pow.2 (Sum.rec (by simpa using mem_pow.1 x) (by simpa using mem_pow.1 y))

namespace Aut
open Lin.Map
variable (τ : Aut L) (Z Z' : (Loc v a).Sub Unit)

instance : MulAction (Aut L) ((Loc v a).Sub Unit) where
  smul τ Z := (mapAt v a τ.1.1).image Z
  one_smul Z := show (mapAt v a 1).image Z = Z by rw [mapAt, PHom.onMap_one, image_one]
  mul_smul σ τ Z := show (mapAt v a (σ.1.1.comp τ.1.1)).image Z = _ by rw [mapAt, PHom.onMap_comp _ σ.2.1 τ.2.1, image_comp]; rfl

theorem smul_loc : τ • Z = (mapAt v a τ.1.1).image Z := rfl

@[simp] theorem loc_smul_le {Z Z' : (Loc v a).Sub Unit} : τ • Z ≤ τ • Z' ↔ Z ≤ Z' :=
  ⟨fun h => by simpa using show τ⁻¹ • τ • Z ≤ τ⁻¹ • τ • Z' from image_mono _ h, image_mono _⟩

variable (v a) in
def locIso : (Loc v a).Sub Unit ≃o (Loc v a).Sub Unit := ⟨MulAction.toPerm τ, loc_smul_le τ⟩

@[simp] theorem loc_smul_inf : τ • (Z ⊓ Z') = τ • Z ⊓ τ • Z' := (locIso v a τ).map_inf Z Z'
@[simp] theorem loc_smul_sup : τ • (Z ⊔ Z') = τ • Z ⊔ τ • Z' := (locIso v a τ).map_sup Z Z'
@[simp] theorem loc_smul_top : τ • (⊤ : (Loc v a).Sub Unit) = ⊤ := (locIso v a τ).map_top
@[simp] theorem loc_smul_bot : τ • (⊥ : (Loc v a).Sub Unit) = ⊥ := (locIso v a τ).map_bot

@[simp] theorem rk_loc_smul : rk (τ • Z) = rk Z :=
  have h (τ : Aut L) (Z : (Loc v a).Sub Unit) : rk (τ • Z) ≤ rk Z := rk_image_le ..
  (h τ Z).antisymm (by simpa using h τ⁻¹ (τ • Z))

@[simp] theorem dist_loc_smul : dist (τ • Z) (τ • Z') = dist Z Z' := by simp only [dist_eq_rk, ← loc_smul_inf, ← loc_smul_sup, rk_loc_smul]

theorem loc_smul_eq {α : Type*} [MulAction (Aut L) α] (φ : α → (Loc v a).Sub Unit) (h : ∀ (τ : Aut L) x, τ • φ x ≤ φ (τ • x)) (x) :
    τ • φ x = φ (τ • x) := (h τ x).antisymm ((loc_smul_le τ⁻¹).1 ((h ..).trans_eq (by simp)))

@[simp] theorem smul_redAt (X : L.Sub Unit) : τ • redAt v a X = redAt v a (τ • X) :=
  loc_smul_eq τ (fun X : L.Sub Unit => redAt v a X) (fun τ => mapAt_redAt τ.2.1) X

@[simp] theorem smul_twistAt (t) : τ • twistAt v a t = twistAt v a t :=
  have h (τ : Aut L) : τ • twistAt v a t ≤ twistAt v a t := by simpa only [pow_unit, smul_loc] using mapAt_twistAt (v := v) (a := a) τ.2.1 t
  (h τ).antisymm ((loc_smul_le τ⁻¹).1 ((h _).trans_eq (inv_smul_smul ..).symm))

theorem smul_layerAt (h : IsLayer a s b) : τ • layerAt v h Z = layerAt v h (τ • Z) :=
  loc_smul_eq τ (fun Z : (Loc v a).Sub Unit => layerAt v h Z) (fun τ => mapAt_layerAt τ.2.1 h) Z

theorem on_loc_smul {τ : Aut L} {Z : (Loc v a).Sub Unit} (o : On S (graph τ)) (z : On S Z) : On S (τ • Z) :=
  Class.HasMap.image (by rw [Class.HasMap, graph_mapAt τ.2.1]; exact on_redAt o) z

variable (v a) in
def locMap : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) := .ofRk (τ • ·) (locIso v a τ).monotone (loc_smul_top τ) (rk_loc_smul τ)

@[simp] theorem locMap_apply : locMap v a τ Z = τ • Z := rfl

variable (v a) in
theorem isEmb_locMap : (locMap v a τ).IsEmb := ⟨⟨rk_loc_smul τ⟩, loc_smul_inf τ⟩

theorem map_locMap (y : L.SubspaceFlag) : (y.map (redMap v a)).map (locMap v a τ) = (τ • y).map (redMap v a) := by apply GaussianFoundations.Flag.ext; intro; simp

end Aut

variable (v a) in
def permAt (g : Equiv.Perm Site) : Flag.Map ((Loc v a).Sub Unit) ((Loc v a).Sub Unit) :=
  .ofRk (fun Z => perm g Z) (fun _ _ => Lax.mono _) (by simp) (by simp)

@[simp] theorem permAt_apply (g Z) : permAt v a g Z = perm g Z := rfl

variable (v a) in
theorem isEmb_permAt (g) : (permAt v a g).IsEmb := ⟨⟨by simp⟩, by simp⟩

namespace RegularPlace
variable (r : RegularPlace v) (p : 0 < a) (τ : Aut L)
include r p

theorem locDist_smul (X Y : L.Sub Unit) : Integers.locDist v a (τ • X) (τ • Y) = Integers.locDist v a X Y := by
  simp only [r.locDist_eq p, ← Aut.smul_redAt, Aut.dist_loc_smul]

theorem flagDist_smul (y z : L.SubspaceFlag) : flagDist v a (τ • y) (τ • z) = flagDist v a y z := by simp [flagDist, r.locDist_smul p]

end RegularPlace
end GaussianFoundations.Motives
end
end

-- Motives/Reductions/Measurable.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  (v : Ω → L.Place) (a : Ω → ℝ)

namespace Local

def Normal (Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (t : κ → Ω → ℝ) (f : Mat κ ι),
  (∀ k, Measurable (t k)) ∧ ∀ ω, 0 < a ω → Z ω = (redAt _ _ X ⊓ box fun k => twistAt _ _ (t k ω)).map f

variable {v a} in
theorem Normal.fibre (m : Measurable a) (g : Mat ι κ) {Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {Y : ∀ ω, (Loc (v ω) (a ω)).Sub κ} :
    Normal v a Z → Normal v a Y → Normal v a fun ω => Z ω ⊓ (Y ω).comap g := by
  rintro ⟨α, _, X, t, f, h, e⟩ ⟨β, _, X', t', f', h', e'⟩
  refine ⟨_, inferInstance, (X.prod X').map (.pair (1 : Mat _ (α ⊕ β)) (f'.comp .snd - (g.comp f).comp .fst)),
    fun k ω => Sum.elim (Sum.elim (t · ω) (t' · ω)) (fun _ => a ω) k, (f.comp .fst).comp .fst, by simp [*], fun ω p => ?_⟩
  dsimp only; rw [e ω p, e' ω p, redAt_graph_inf_box _ p, Lin.Sub.map_map, Lax.map_prod]
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero, mem_box,
    Sum.forall, Mat.pair_app, Sum.elim_inl, Sum.elim_inr, Mat.one_app]
  exact ⟨fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [h, e, h', e']⟩,
    fun ⟨z, ⟨⟨x, t⟩, k⟩, e⟩ => ⟨⟨_, ⟨x.1, t.1⟩, e⟩, _, ⟨x.2, t.2⟩, e ▸ k⟩⟩

def Spliced (Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι) : Prop := Measurable v → Measurable a → ∀ ε > 0,
  ∃ (B : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι) (n : {ω // 0 < a ω} → ℕ), (∀ k, Normal v a (B k)) ∧ Measurable n ∧ ∀ ω, dist (Z ω.1) (B (n ω) ω.1) ≤ ε

variable {v a} {Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {Y : ∀ ω, (Loc (v ω) (a ω)).Sub κ}

theorem Normal.spliced (h : Normal v a Z) : Spliced v a Z := fun _ _ _ p => ⟨fun _ => Z, 0, fun _ => h, measurable_const, by simp [p.le]⟩

theorem spliced_redAt (X : L.Sub ι) : Spliced v a fun _ => redAt _ _ X :=
  Normal.spliced ⟨ι, ‹_›, X, 0, 1, fun _ => measurable_const, fun ω p => by simp [twistAt_eq_top p]⟩

theorem Spliced.fibre (g : Mat ι κ) (z : Spliced v a Z) (y : Spliced v a Y) : Spliced v a fun ω => Z ω ⊓ (Y ω).comap g := fun hv ha ε p => by
  obtain ⟨B, n, b, m, d⟩ := z hv ha _ (half_pos p); obtain ⟨B', n', b', m', d'⟩ := y hv ha _ (half_pos p)
  refine ⟨_, fun ω => (n ω).pair (n' ω), fun k => (b k.unpair.1).fibre ha g (b' k.unpair.2),
    (measurable_of_countable (Function.uncurry Nat.pair)).comp (m.prodMk m'), fun ω => (dist_inf_inf ..).trans ?_⟩
  simp only [Nat.unpair_pair]; linarith [d ω, d' ω, dist_comap_le g (Y ω.1) (B' (n' ω) ω.1)]

theorem measurable_splice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : ℕ → α → β} {n : α → ℕ} (h : ∀ k, Measurable (f k)) (m : Measurable n) :
    Measurable fun x => f (n x) x := (measurable_from_prod_countable_right (f := Function.uncurry f) h).comp (m.prodMk measurable_id)

end Local
open Local

def Meas : Families fun ω => Loc (v ω) (a ω) where
  Mem := Spliced v a
  top := by simpa using fun {ι} [Finite ι] => spliced_redAt (v := v) (a := a) (⊤ : L.Sub ι)
  inf z y := by simpa using z.fibre 1 y
  comap {_ _ _ _ f _} y := by simpa using (spliced_redAt ⊤).fibre f y
  map {_ _ _ _ g _} z hv ha ε p := by
    obtain ⟨B, n, b, m, d⟩ := z hv ha ε p
    refine ⟨fun k ω => (B k ω).map g, n, fun k => ?_, m, fun ω => (dist_map_le ..).trans (d ω)⟩
    obtain ⟨κ, _, X, t, f, h, e⟩ := b k
    exact ⟨κ, ‹_›, X, t, g.comp f, h, fun ω p => by simp only [e ω p, Lin.Sub.map_map]⟩

namespace Meas
variable {v a} {Z Y : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {μ : Measure Ω}

protected theorem redAt (X : L.Sub ι) : Meas v a fun _ => redAt _ _ X := spliced_redAt X

protected theorem twistAt {t : Ω → ℝ} (m : Measurable t) : Meas v a fun ω => twistAt (v ω) (a ω) (t ω) :=
  Normal.spliced (Z := fun ω => twistAt (v ω) (a ω) (t ω)) ⟨Unit, inferInstance, ⊤, fun _ => t, 1, fun _ => m, fun ω _ => by
    rw [Lin.Sub.map_one, Lax.map_top, top_inf_eq, box_const, pow_unit]⟩

protected theorem box {Q : ∀ ω, ι → (Loc (v ω) (a ω)).Sub Unit} (h : ∀ i, Meas v a (Q · i)) : Meas v a fun ω => box (Q ω) :=
  (Meas v a).inter fun i => (Meas v a).comap (h i)

theorem congr (z : Meas v a Z) (e : ∀ ω, 0 < a ω → Z ω = Y ω) : Meas v a Y := fun hv ha ε p =>
  let ⟨B, n, b, m, d⟩ := z hv ha ε p; ⟨B, n, b, m, fun ω => e _ ω.2 ▸ d ω⟩

theorem measurable_rk_pos (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) : Measurable fun ω : {ω // 0 < a ω} => rk (Z ω.1) := by
  choose B n b m d using fun k : ℕ => z hv ha (1 / (k + 1)) (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun k ω => rk (B k (n k ω) ω.1)) (fun k => measurable_splice (f := fun j ω => rk (B k j ω.1)) (fun j => ?_) (m k))
    (tendsto_pi_nhds.2 fun ω => tendsto_const_nhds.congr_dist <|
      squeeze_zero (fun _ => dist_nonneg) (fun k => (abs_rk_sub_le ..).trans (d k ω)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨κ, _, X, t, f, h, e⟩ := b k j
  have E (ω : {ω // 0 < a ω}) := rk_map_redAt_inf_box (v := v ω.1) (t := fun i => min (a ω.1) (max 0 (t i ω.1))) X ω.2 (by simp [ω.2.le]) f
  simp only [fun ω : {ω // 0 < a ω} => twistAt_clamp (v := v ω.1) ω.2, ← fun ω : {ω // 0 < a ω} => e ω.1 ω.2] at E
  simp only [fun ω => (eq_inv_mul_iff_mul_eq₀ ω.2.ne').2 (E ω)]
  refine Measurable.mul (ha.comp measurable_subtype_coe).inv (.sub (measurable_locVol _ (hv.comp measurable_subtype_coe) (measurable_pi_iff.2 fun i => by fun_prop)) (measurable_locVol _ (hv.comp measurable_subtype_coe) (measurable_pi_iff.2 ?_)))
  rintro (i | i) <;> dsimp <;> fun_prop

theorem measurable_dist_pos (z : Meas v a Z) (y : Meas v a Y) (hv : Measurable v) (ha : Measurable a) :
    Measurable fun ω : {ω // 0 < a ω} => dist (Z ω.1) (Y ω.1) := by
  simp only [dist_eq_rk]; exact (measurable_rk_pos ((Meas v a).sup z y) hv ha).sub (measurable_rk_pos ((Meas v a).inf z y) hv ha)

theorem measurable_rk_ite (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) : Measurable fun ω => if 0 < a ω then rk (Z ω) else 0 :=
  Measurable.dite (s := {ω | 0 < a ω}) (measurable_rk_pos z hv ha) (measurable_const (a := 0)) (measurableSet_lt measurable_const ha)

theorem measurable_rk (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ ω, 0 < a ω) : Measurable fun ω => rk (Z ω) := by
  simpa [p] using measurable_rk_ite z hv ha

theorem aemeasurable_rk (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) : AEMeasurable (fun ω => rk (Z ω)) μ :=
  ⟨_, measurable_rk_ite z hv ha, p.mono fun ω p => by simp [p]⟩

theorem integrable_rk [IsFiniteMeasure μ] (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) :
    Integrable (fun ω => rk (Z ω)) μ :=
  .of_mem_Icc 0 (Nat.card ι) (aemeasurable_rk z hv ha p) (.of_forall fun _ => ⟨rk_nonneg _, rk_le_card _⟩)

theorem integrable_dist [IsFiniteMeasure μ] (z : Meas v a Z) (y : Meas v a Y) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) :
    Integrable (fun ω => dist (Z ω) (Y ω)) μ := by
  simp only [dist_eq_rk]; exact (integrable_rk ((Meas v a).sup z y) hv ha p).sub (integrable_rk ((Meas v a).inf z y) hv ha p)

private theorem of_near {Z : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ k, Meas v a (Z k))
    (h : Measurable v → Measurable a → ∀ ε > 0, ∃ k : {ω // 0 < a ω} → ℕ, Measurable k ∧ ∀ ω, dist (Y ω.1) (Z (k ω) ω.1) ≤ ε) : Meas v a Y := fun hv ha ε p => by
  choose B n b m d using fun k => z k hv ha _ (half_pos p)
  obtain ⟨k, hk, l⟩ := h hv ha _ (half_pos p)
  refine ⟨fun j => B j.unpair.1 j.unpair.2, fun ω => (k ω).pair (n (k ω) ω), fun _ => b _ _,
    (measurable_of_countable (Function.uncurry Nat.pair)).comp (hk.prodMk (measurable_splice m hk)), fun ω => ?_⟩
  simpa using (dist_triangle ..).trans (add_le_add (l ω) (d (k ω) ω))

theorem splice {I : Type*} [Countable I] {Z : I → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ i, Meas v a (Z i)) {n : Ω → I}
    (m : ∀ i, MeasurableSet (n ⁻¹' {i})) : Meas v a fun ω => Z (n ω) ω := by
  obtain _ | _ := isEmpty_or_nonempty I
  · exact congr (Meas v a).top fun ω => isEmptyElim (n ω)
  obtain ⟨f, s⟩ := exists_surjective_nat I
  choose g e using s
  let _ : MeasurableSpace I := ⊤
  exact of_near (fun k => z (f k)) fun _ _ ε p => ⟨fun ω => g (n ω.1),
    (measurable_from_top.comp (measurable_to_countable' m)).comp measurable_subtype_coe, by simp [e, p.le]⟩

theorem of_tendsto {Z : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ k, Meas v a (Z k)) (h : ∀ ω, 0 < a ω → Tendsto (Z · ω) atTop (𝓝 (Y ω))) :
    Meas v a Y := of_near z fun hv ha ε p => by
  have e (ω : {ω // 0 < a ω}) : ∃ k, dist (Y ω.1) (Z k ω.1) ≤ ε := by
    simpa [dist_comm] using ((h _ ω.2).eventually (Metric.closedBall_mem_nhds _ p)).exists
  refine ⟨_, measurable_find e fun k => measurableSet_le ?_ measurable_const, fun ω => Nat.find_spec (e ω)⟩
  exact measurable_of_tendsto_metrizable (fun j => measurable_dist_pos (z j) (z k) hv ha) (tendsto_pi_nhds.2 fun ω => (h _ ω.2).dist tendsto_const_nhds)

theorem redAt_of {X : Ω → L.Sub ι} (m : StronglyMeasurable X) : Meas v a fun ω => redAt _ _ (X ω) :=
  of_tendsto (fun k => splice (I := (m.approx k).range) (fun B => Meas.redAt B.1) (n := fun ω => ⟨m.approx k ω, by simp⟩) fun B => by
    simpa [preimage, Subtype.ext_iff] using (m.approx k).measurableSet_fiber B.1) fun ω _ => ((redAt _ _).continuous.tendsto _).comp (m.tendsto_approx ω)

variable {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {Δ : ℝ} {Z Y : ∀ v : L.Place, (Loc v (Δ * D.ord p v)).Sub ι}

theorem integrable_rk_over (z : Meas (fun v => v) (fun v => Δ * D.ord p v) Z) (q : 0 < Δ) : Integrable (fun v => rk (Z v)) (Integers.placesOver D p) :=
  integrable_rk z measurable_id ((measurable_order _).const_mul _) ((ae_liesOver D p).mono fun _ h => mul_pos q h.pos)

theorem integrable_dist_over (z : Meas (fun v => v) (fun v => Δ * D.ord p v) Z) (y : Meas (fun v => v) (fun v => Δ * D.ord p v) Y) (q : 0 < Δ) :
    Integrable (fun v => dist (Z v) (Y v)) (Integers.placesOver D p) :=
  integrable_dist z y measurable_id ((measurable_order _).const_mul _) ((ae_liesOver D p).mono fun _ h => mul_pos q h.pos)

end Meas

theorem RegularPlace.imAt_sheaf_inf_ideals {v : L.Place} {a b : ℝ} (r : RegularPlace v) (h : IsLayer b 0 a) {V : ι → L.Div} {t : ι → ℝ}
    (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ b) {X : L.Sub ι} (x : Bdl X) :
    imAt v a (sheaf X ⊓ ideals V) = layerAt v h (redAt v b X ⊓ box fun i => twistAt v b (t i)) := by
  rw [← r.layerAt_imAt h, r.imAt_inf_ideals h.pos' o l, imAt_sheaf _ _ x]

theorem Meas.imAt {v : Ω → L.Place} {a} {F : L.Sheaf ι} {P} (h : images P F) : Meas v a fun _ => imAt _ _ F := by
  obtain ⟨κ, _, X, f, -, x, rfl⟩ := h
  simpa only [imAt_map, imAt_sheaf _ _ x] using (Meas v a).map (f := f) (Meas.redAt X)

end GaussianFoundations.Motives
end
end

-- Motives/Ramps/Measurable.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {N : ℝ} {a c : Ω → ℝ}
  {u u' : ∀ ω, (Loc (v ω) N).SubspaceFlag}

variable (v N) in
def MeasFlag (u : ∀ ω, (Loc (v ω) N).SubspaceFlag) : Prop := ∀ t, Meas v (fun _ => N) fun ω => u ω t

namespace MeasFlag

theorem hat (y : L.SubspaceFlag) : MeasFlag v N fun ω => hat (v ω) N y := fun t => Meas.redAt (y t)
theorem sup (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => u ω ⊔ u' ω := fun t => (Meas v _).sup (h t) (k t)

theorem add (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => u ω + u' ω := fun t => by
  obtain ⟨S, s⟩ := (atTop : Filter (Finset ℚ)).exists_seq_tendsto
  refine Meas.of_tendsto (Z := fun n ω => (S n).inf fun x => u ω x ⊔ u' ω (t - x)) (fun n => ?_) fun ω _ => (tendsto_finset_inf_glb _).comp s
  induction S n using Finset.cons_induction with
  | empty => exact (Meas v _).top
  | cons x S _ ih => simp only [Finset.inf_cons]; exact (Meas v _).inf ((Meas v _).sup (h _) (k _)) ih

theorem mid (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => mid (u ω) (u' ω) := fun t => by
  simpa only [Flag.mid, Flag.smul_apply _ (inv_pos.2 two_pos)] using h.add k _

theorem measFlag_rampFlag_shift (p : 0 < N) (q : ∀ ω, 0 < a ω) (m : Measurable a) (m' : Measurable c) (y : L.SubspaceFlag) :
    MeasFlag v N fun ω => rampFlag (v ω) N (a ω) (y.shift (c ω)) := by
  simp only [RampLaws.rampFlag_shift]; simp only [RampLaws.rampFlag, ← shift_add]
  exact add (fun t => by simp only [shift_apply, base_apply p (q _)]; exact Meas.twistAt (by fun_prop)) (hat y)

theorem measFlag_rampFlag (p : 0 < N) (q : ∀ ω, 0 < a ω) (m : Measurable a) (y : L.SubspaceFlag) : MeasFlag v N fun ω => rampFlag (v ω) N (a ω) y := by
  simpa using measFlag_rampFlag_shift (v := v) p q m (measurable_const (a := 0)) y

theorem integral (h : MeasFlag v N u) (k : MeasFlag v N u') (m : Measurable v) (p : 0 < N) {f : ℝ × ℝ → ℝ} (c : Measurable f) :
    Measurable fun ω => ∫ x, f x ∂joint (u ω) (u' ω) := by
  have e := (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)).symm
  have s : IsCountablySpanning (range (Ici : ℝ → _)) :=
    ⟨fun n => Ici (-n), fun _ => mem_range_self _, iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (-x)).imp fun _ => neg_le.1⟩
  refine (c.stronglyMeasurable.integral_kernel (κ := ⟨fun ω => joint (u ω) (u' ω), ?_⟩)).measurable
  refine .measure_of_isPiSystem (generateFrom_eq_prod e e s s).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    simp only [← ofReal_measureReal (measure_ne_top (joint _ _) _), joint_quadrant]
    exact (Meas.measurable_rk ((Meas v _).inf (h s) (k t)) m measurable_const fun _ => p).ennreal_ofReal
  · simp only [← ofReal_measureReal (measure_ne_top (joint _ _) _), joint_univ]; simp

end MeasFlag

theorem measurable_limit {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (t : ∀ ω, Tendsto (f · ω) atTop (𝓝 (g ω))) (m : ∀ N > 0, Measurable (f N)) : Measurable g :=
  measurable_of_tendsto_metrizable' atTop (fun x => m _ (Real.exp_pos x)) (tendsto_pi_nhds.2 fun ω => (t ω).comp Real.tendsto_exp_atTop)

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Reductions/Stalks/TrivialValuation.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Places Growing MeasureTheory Set
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {a : ℝ}

def jump (t : ℝ) (F : L.Sheaf ι) : (Growing (0 : L.Div)).Sub ι := Growing.mk (fun N => if t ≤ N then F else ⊥)
  ⟨fun N s p => if l : t ≤ N then by simp [l, l.trans (le_add_of_nonneg_right p)] else by simp [l],
    (exists_lies F).imp fun _ m => ⟨m.1, fun N => by by_cases l : t ≤ N <;> simp [l, m.2]⟩⟩

@[simp] theorem member_jump (t) (F : L.Sheaf ι) (N) : member N (jump t F) = if t ≤ N then F else ⊥ := member_mk ..

theorem integrable_member (F : (Growing (0 : L.Div)).Sub ι) (a b) : IntervalIntegrable (fun N => rk (sat (member N F))) volume a b :=
  Monotone.intervalIntegrable fun N M l => rk_mono (sat.mono (by simpa using (grows F).1 N (M - N) (sub_nonneg.2 l)))

theorem integral_congr_below {f g : ℝ → ℝ} (p : 0 ≤ a) (h : ∀ s, 0 ≤ s → ¬a ≤ s → f s = g s) : ∫ s in (0 : ℝ)..a, f s = ∫ s in (0 : ℝ)..a, g s := by
  simp only [intervalIntegral.integral_of_le p, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s m => h s m.1.le m.2.not_ge

variable (L) in
def trivialStalk : Stalk L where
  lin := Growing (0 : L.Div)
  sites := sites
  O t := jump t ⊤
  tw := shift
  len F a := ∫ N in (0 : ℝ)..a, rk (sat (member N F))
  gen X := const (sheaf X)
  loc := jump 0
  antitone s t l := le_iff.2 fun N => if k : t ≤ N then by simp [l.trans k] else by simp [k]
  tw_O _ _ := Growing.ext (by simp)
  tw_tw s t F := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_gen _ _ := Growing.ext (by simp)
  act_O _ t := Growing.ext fun N => by by_cases l : t ≤ N <;> simp [Growing.sites, l]
  act_tw _ _ _ := Growing.ext (by simp [Growing.sites])
  act_loc _ _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [Growing.sites, l]
  loc_top := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  loc_mono h := le_iff.2 fun N => by by_cases l : 0 ≤ N <;> simp [l, h]
  loc_map _ _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  loc_sheaf _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  len_mono p l := intervalIntegral.integral_mono p (integrable_member ..) (integrable_member ..) fun N => rk_mono (sat.mono (le_iff.1 l N))
  len_tw F s a _ _ := by
    simp only [member_shift]
    rw [intervalIntegral.integral_interval_sub_left (integrable_member ..) (integrable_member ..),
      intervalIntegral.integral_comp_add_right fun N => rk (sat (member N F)), zero_add, add_comm]
  len_gen _ b := by simp [b]
  len_cut F a p := integral_congr_below p fun s q l => by simp [q, l]
  len_exact f F a p _ := by
    rw [← intervalIntegral.integral_add (integrable_member ..) (integrable_member ..)]
    exact integral_congr_below p fun s _ l => by simp [l, rk_exact]
  len_act := by simp [Growing.sites]
  len_tens {_ _ _ _ S F Y a} p c f y b := by
    rw [← intervalIntegral.integral_mul_const]
    exact integral_congr_below p fun N _ _ => by simpa [tens, b] using Tensor.rk_tens (Lies.on_sat (lies c f N)) y

theorem trivialStalk_isAt [Places L] {v : L.Place} (n : ¬RegularPlace v) : (trivialStalk L).IsAt v where
  tw_zero (F : (Growing _).Sub _) := show shift 0 F = F from Growing.ext (by simp)
  len_loc _ r := (n r).elim
  loc_smul _ _ _ r := (n r).elim
  len_box {ι _ a} t X _ p b := integral_congr_below p.le fun s _ l => by
    change rk (sat (member s (const (sheaf X) ⊓ (box (fun i => jump (t i) ⊤) ⊔ (jump a ⊤).pow ι)))) = _
    simp [l, b, apply_ite (sat (L := L)).toFun]

end GaussianFoundations.Motives.Local.Build
end
end

-- Motives/Reductions/Main.lean
section
namespace GaussianFoundations.Motives
open Local.Build
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem Local.exists_model (v : L.Place) : ∃ M : Model v, ∀ a, Complete (M.lin a) :=
  (em (RegularPlace v)).elim (fun ⟨_, o⟩ => (regularStalk_isAt o).exists_model) fun n => (trivialStalk_isAt n).exists_model

noncomputable instance : Locals L := Classical.choice <| by choose M c using Local.exists_model (L := L); exact ⟨M, c⟩

end GaussianFoundations.Motives
end

-- Motives/Ramps/DistancePairing.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag Places Filter RampLaws
variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ)

def RampLaws.unit : ℝ := if 0 < a then a else 1

def rampDist (y z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => d2 (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)

def rampDist₁ (y z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => dist (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)

def response (m z : L.SubspaceFlag) : ℝ := limUnder atTop fun N => pair (rampFlag v N (unit a) m) (hat v N z)

def midRampPairing (y y' z : L.SubspaceFlag) : ℝ :=
  limUnder atTop fun N => pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N z)

end GaussianFoundations.Motives
end
end

-- Motives/Ramps/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places
open Integers (locDist placesOver)
variable (L : Lin) [World L] [Sheaves L] [Places L]

class GaussianFoundations.Motives.RampLaws.Distances : Prop where
  measurable_rampDist (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => rampDist x.1 x.2 y z
  rampDist_nonneg (v a) (y z : L.SubspaceFlag) : 0 ≤ rampDist v a y z
  rampDist_comm (v a) (y z : L.SubspaceFlag) : rampDist v a y z = rampDist v a z y
  rampDist_triangle (v a) (x y z : L.SubspaceFlag) : rampDist v a x z ≤ rampDist v a x y + rampDist v a y z
  rampDist_four_point (v a) (x x' y y' : L.SubspaceFlag) : rampDist v a x y' ^ 2 + rampDist v a x' y ^ 2 ≤
    rampDist v a x y ^ 2 + rampDist v a x' y' ^ 2 + 2 * rampDist v a x x' * rampDist v a y y'
  rampDist_le_l2Dist (v a) (y z : L.SubspaceFlag) : rampDist v a y z ≤ d2 y z
  rampDist_mono (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → rampDist v a y z ≤ rampDist v b y z
  rampDist_neutral (v a) {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → rampDist v a y z = d2 y z
  rampDist_zero (v a) (y : L.SubspaceFlag) : rampDist v a y 0 = ‖y‖
  rampDist_smul (v) {a c : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < c → rampDist v a (c • y) (c • z) = c * rampDist v (c * a) y z
  rampDist_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : rampDist v a (τ • y) (τ • z) = rampDist v a y z
  rampDist_perm (v a g) (y z : L.SubspaceFlag) : rampDist v a (y.map (.ofEmb (perm g))) (z.map (.ofEmb (perm g))) = rampDist v a y z
  rampDist_add_apart (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    rampDist v a (y + w) (z + w) = rampDist v a y z
  measurable_rampDist₁ (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => rampDist₁ x.1 x.2 y z
  rampDist₁_nonneg (v a) (y z : L.SubspaceFlag) : 0 ≤ rampDist₁ v a y z
  rampDist₁_comm (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z = rampDist₁ v a z y
  rampDist₁_triangle (v a) (x y z : L.SubspaceFlag) : rampDist₁ v a x z ≤ rampDist₁ v a x y + rampDist₁ v a y z
  rampDist₁_le_dist (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z ≤ dist y z
  rampDist₁_mono (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → rampDist₁ v a y z ≤ rampDist₁ v b y z
  rampDist₁_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : rampDist₁ v a (τ • y) (τ • z) = rampDist₁ v a y z
  rampDist₁_le (v a) (y z : L.SubspaceFlag) : rampDist₁ v a y z ≤ rampDist v a y z
  rampDist_sq_le (v a) {s t : ℝ} {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc s t) → z.LawSupportedIn (Icc s t) → rampDist v a y z ^ 2 ≤ (t - s) * rampDist₁ v a y z
  rampDist₁_le_reduced {v : L.Place} (r : RegularPlace v) {a b s t : ℝ} {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc s t) → z.LawSupportedIn (Icc s t) → 0 < a → 0 < b → 2 * (t - s) * a ≤ b →
    rampDist₁ v a y z ≤ 2 * ∫ τ, locDist v b (y τ) (z τ)
  rampDist_le_reduced {v : L.Place} (r : RegularPlace v) {a b R : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < R → 4 * R * a ≤ b →
    rampDist v a y z ≤ √(y.sqTail (R ^ 2)) + √(z.sqTail (R ^ 2)) + √(4 * R * ∫ τ, locDist v b (y τ) (z τ))
  reduced_le_rampDist₁ {v : L.Place} (r : RegularPlace v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < b →
    ∫ τ, locDist v b (y τ) (z τ) ≤ b / a + rampDist₁ v a y z

class GaussianFoundations.Motives.RampLaws.Responses : Prop where
  measurable_rampPairing (y z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => response x.1 x.2 y z
  pair_le_rampPairing (v a) (y z : L.SubspaceFlag) : pair y z ≤ response v a y z
  rampPairing_anti (v) {a b : ℝ} (y z : L.SubspaceFlag) : 0 < a → a ≤ b → response v b y z ≤ response v a y z
  rampPairing_neutral (v a) {y z : L.SubspaceFlag} : y.In (Neutral ·) → z.In (Neutral ·) → response v a y z = pair y z
  abs_rampPairing_le (v a) (y z : L.SubspaceFlag) : |response v a y z| ≤ ‖y‖ * ‖z‖
  abs_rampPairing_sub_left (v a) (y y' z : L.SubspaceFlag) : |response v a y z - response v a y' z| ≤ rampDist v a y y' * ‖z‖
  abs_rampPairing_sub_right (v a) (y z z' : L.SubspaceFlag) : |response v a y z - response v a y z'| ≤ ‖y‖ * d2 z z'
  response_four_point (v a) (y y' z z' : L.SubspaceFlag) :
    |response v a y z - response v a y' z - response v a y z' + response v a y' z'| ≤ rampDist v a y y' * d2 z z'
  le_rampPairing_add (v a) (y : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) →
    response v a y z + response v a y z' ≤ response v a y (z + z')
  rampPairing_smul_right (v a) {c : ℝ} (y z : L.SubspaceFlag) : 0 ≤ c → response v a y (c • z) = c * response v a y z
  rampPairing_smul_left (v) {a c : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 ≤ c → response v a (c • y) z = c * response v (c * a) y z
  rampPairing_shift_left (v a) (y z : L.SubspaceFlag) (c : ℝ) : response v a (y.shift c) z = response v a y z + c * z.mean
  rampPairing_shift_right (v a) (y z : L.SubspaceFlag) (c : ℝ) : response v a y (z.shift c) = response v a y z + c * y.mean
  integrates_rampPairing (v a) (y z : L.SubspaceFlag) : Integrates (fun t => response v a y (ind (z t)) - if t ≤ 0 then y.mean else 0) (response v a y z)
  rampPairing_aut (v a) (τ : Aut L) (y z : L.SubspaceFlag) : response v a (τ • y) (τ • z) = response v a y z
  rampPairing_perm (v a g) (y z : L.SubspaceFlag) : response v a (y.map (.ofEmb (perm g))) (z.map (.ofEmb (perm g))) = response v a y z
  rampPairing_add_disjoint_left (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    response v a (y + w) z = response v a y z + w.mean * z.mean
  rampPairing_add_disjoint_right (v a) {S} {y z w : L.SubspaceFlag} : y.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    response v a y (z + w) = response v a y z + y.mean * w.mean
  rampPairing_exchange (v) {a ε : ℝ} (y z : L.SubspaceFlag) : 0 < a → 0 < ε → response v a y z ≤ response v (ε * a) z y + ε / 2 * ‖z‖ ^ 2
  rampDist_add_le (v a) (y y' R : L.SubspaceFlag) : rampDist v a (y + R) (y' + R) ≤
    rampDist v a y y' + √(2 * (response v a y R - pair y R)) + √(2 * (response v a y' R - pair y' R))

class GaussianFoundations.Motives.RampLaws.Midpoints : Prop where
  measurable_midRampPairing (y y' z : L.SubspaceFlag) : Measurable fun x : L.Place × ℝ => midRampPairing x.1 x.2 y y' z
  midRampPairing_self (v a) (y z : L.SubspaceFlag) : midRampPairing v a y y z = response v a y z
  midRampPairing_comm (v a) (y y' z : L.SubspaceFlag) : midRampPairing v a y y' z = midRampPairing v a y' y z
  le_midRampPairing (v a) (y y' z : L.SubspaceFlag) : response v a y z + response v a y' z ≤ 2 * midRampPairing v a y y' z
  abs_midRampPairing_le (v a) (y y' z : L.SubspaceFlag) : |midRampPairing v a y y' z| ≤ (‖y‖ + ‖y'‖) / 2 * ‖z‖
  abs_midRampPairing_sub_left (v a) (y y' w w' z : L.SubspaceFlag) :
    |midRampPairing v a y y' z - midRampPairing v a w w' z| ≤ (rampDist v a y w + rampDist v a y' w') / 2 * ‖z‖
  abs_midRampPairing_sub_right (v a) (y y' z z' : L.SubspaceFlag) : |midRampPairing v a y y' z - midRampPairing v a y y' z'| ≤ (‖y‖ + ‖y'‖) / 2 * d2 z z'
  midResponse_four_point (v a) (y y' w w' z z' : L.SubspaceFlag) :
    |midRampPairing v a y y' z - midRampPairing v a w w' z - midRampPairing v a y y' z' + midRampPairing v a w w' z'| ≤
      (rampDist v a y w + rampDist v a y' w') / 2 * d2 z z'
  le_midRampPairing_add (v a) (y y' : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) →
    midRampPairing v a y y' z + midRampPairing v a y y' z' ≤ midRampPairing v a y y' (z + z')
  midRampPairing_smul_right (v a) {c : ℝ} (y y' z : L.SubspaceFlag) : 0 ≤ c → midRampPairing v a y y' (c • z) = c * midRampPairing v a y y' z
  midRampPairing_shift_right (v a) (y y' z : L.SubspaceFlag) (c : ℝ) : midRampPairing v a y y' (z.shift c) = midRampPairing v a y y' z + c * ((y.mean + y'.mean) / 2)
  midRampPairing_aut (v a) (τ : Aut L) (y y' z : L.SubspaceFlag) : midRampPairing v a (τ • y) (τ • y') (τ • z) = midRampPairing v a y y' z
  midRampPairing_add_disjoint_right (v a) {S} {y y' z w : L.SubspaceFlag} : y.In (On S ·) → y'.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) →
    midRampPairing v a y y' (z + w) = midRampPairing v a y y' z + (y.mean + y'.mean) / 2 * w.mean
  sq_rampDist_sub_le (v a) {y y' R : L.SubspaceFlag} : 0 ≤ pair y R → 0 ≤ pair y' R →
    (rampDist v a y y' - rampDist v a (y + R) (y' + R)) ^ 2 ≤ 8 * midRampPairing v a y y' R

class GaussianFoundations.Motives.RampLaws : Prop extends RampLaws.Distances L, RampLaws.Responses L, RampLaws.Midpoints L where
  midRampPairing_add_disjoint_left (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, ∀ (a S) (y y' z w w' : L.SubspaceFlag),
    y.In (On S ·) → y'.In (On S ·) → z.In (On S ·) → w.In (On Sᶜ ·) → w'.In (On Sᶜ ·) →
      midRampPairing v a (y + w) (y' + w') z = midRampPairing v a y y' z + (w.mean + w'.mean) / 2 * z.mean

export RampLaws.Distances (measurable_rampDist rampDist_nonneg rampDist_comm rampDist_triangle rampDist_four_point rampDist_le_l2Dist rampDist_mono
  rampDist_neutral rampDist_zero rampDist_smul rampDist_aut rampDist_perm rampDist_add_apart measurable_rampDist₁ rampDist₁_nonneg rampDist₁_comm
  rampDist₁_triangle rampDist₁_le_dist rampDist₁_mono rampDist₁_aut rampDist₁_le rampDist_sq_le rampDist₁_le_reduced rampDist_le_reduced
  reduced_le_rampDist₁)
export RampLaws.Responses (measurable_rampPairing pair_le_rampPairing rampPairing_anti rampPairing_neutral abs_rampPairing_le abs_rampPairing_sub_left
  abs_rampPairing_sub_right response_four_point le_rampPairing_add rampPairing_smul_right rampPairing_smul_left rampPairing_shift_left rampPairing_shift_right
  integrates_rampPairing rampPairing_aut rampPairing_perm rampPairing_add_disjoint_left rampPairing_add_disjoint_right rampPairing_exchange rampDist_add_le)
export RampLaws.Midpoints (measurable_midRampPairing midRampPairing_self midRampPairing_comm le_midRampPairing abs_midRampPairing_le abs_midRampPairing_sub_left
  abs_midRampPairing_sub_right midResponse_four_point le_midRampPairing_add midRampPairing_smul_right midRampPairing_shift_right midRampPairing_aut
  midRampPairing_add_disjoint_right sq_rampDist_sub_le)
export RampLaws (midRampPairing_add_disjoint_left)

@[simp] alias fgx146_1 := rampDist_nonneg
@[simp] alias fgx146_2 := rampDist₁_nonneg
@[simp] alias fgx146_3 := rampDist_zero
@[simp] alias fgx146_4 := rampDist_aut
@[simp] alias fgx146_5 := rampDist₁_aut
@[simp] alias fgx146_6 := rampPairing_aut
@[simp] alias fgx146_7 := midRampPairing_aut
@[simp] alias fgx146_8 := midRampPairing_self

variable {L} {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} {y y' z : L.SubspaceFlag}

private theorem measurable_at_pair {γ : Type} [MeasurableSpace γ] (R : γ → ℝ → ℝ) {u : α → γ}
    (m : Measurable (fun p : γ × ℝ => R p.1 p.2)) (h : Measurable u) (h' : Measurable a) :
    Measurable fun x => R (u x) (a x) := m.comp (h.prodMk h')

set_option maxHeartbeats 1000000 in
theorem Measurable.rampDist [RampLaws.Distances L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => rampDist (v x) (a x) y z := measurable_at_pair (fun v a => GaussianFoundations.Motives.rampDist v a y z) (measurable_rampDist y z) h h'
set_option maxHeartbeats 1000000 in
theorem Measurable.rampDist₁ [RampLaws.Distances L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => rampDist₁ (v x) (a x) y z := measurable_at_pair (fun v a => GaussianFoundations.Motives.rampDist₁ v a y z) (measurable_rampDist₁ y z) h h'
set_option maxHeartbeats 1000000 in
theorem Measurable.response [RampLaws.Responses L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => response (v x) (a x) y z := measurable_at_pair (fun v a => GaussianFoundations.Motives.response v a y z) (measurable_rampPairing y z) h h'
set_option maxHeartbeats 1000000 in
theorem Measurable.midRampPairing [RampLaws.Midpoints L] (h : Measurable v) (h' : Measurable a) :
    Measurable fun x => midRampPairing (v x) (a x) y y' z := measurable_at_pair (fun v a => GaussianFoundations.Motives.midRampPairing v a y y' z) (measurable_midRampPairing y y' z) h h'

@[simp] theorem GaussianFoundations.Motives.rampDist_self [RampLaws.Distances L] (v a) (y : L.SubspaceFlag) : rampDist v a y y = 0 :=
  le_antisymm (by simpa using rampDist_le_l2Dist v a y y) (by simp)
@[simp] theorem GaussianFoundations.Motives.rampPairing_zero_left [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a 0 y = 0 := by simpa using abs_rampPairing_le v a 0 y
@[simp] theorem GaussianFoundations.Motives.rampPairing_zero_right [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a y 0 = 0 := by simpa using abs_rampPairing_le v a y 0
@[simp] theorem GaussianFoundations.Motives.response_self_eq_norm_sq [RampLaws.Responses L] (v a) (y : L.SubspaceFlag) : response v a y y = ‖y‖ ^ 2 :=
  le_antisymm (sq ‖y‖ ▸ le_of_abs_le (abs_rampPairing_le v a y y)) (by simpa using pair_le_rampPairing v a y y)

end
end
end

