import Conjectures.Bsd.PortErStripZeroFree.L077
import Conjectures.Bsd.PortErStripZeroFree.L082
import Conjectures.Bsd.PortErStripZeroFree.L092
import Conjectures.Bsd.PortErStripZeroFree.L096

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Curves/Basic.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Motives
open Filter Topology MeasureTheory Set Places Graphs Rules Crossings
open Integers (placesOver locDist log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Motives.Curve D Z} {p : Nat.Primes} {v : L.Place}
  {w : ℕ} {χ φ α : Z → ℝ} {a : ℝ}

theorem GaussianFoundations.SlidingFunctions.Curves.excTo_eq_locDist (X Y : L.Sub Unit) (v) (n : 0 ≤ a) : excessUpToDepth X Y v a = a * (locDist v a X Y + rk X - rk Y) / 2 := by
  obtain rfl | p := n.eq_or_lt; · simp
  have e := excessUpToDepth_mul X Y v p 1
  change _ = a * ∫ t in Ioc 0 1, (Integers.sumRk v (a * t) X Y - rk Y) at e
  simp only [mul_one, mul_comm a, ← intervalIntegral.integral_of_le zero_le_one] at e
  rw [intervalIntegral.integral_sub (Integers.integrable_sumRk ..) (by simp), ← Integers.locRk] at e
  rw [Integers.locDist_eq, show excessUpToDepth X Y v a = (Integers.locRk v a X Y - rk Y) * a by simpa using e]; ring

theorem GaussianFoundations.SlidingFunctions.Curves.masses (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass (φ ⊔ α) < a) : mass φ < a ∧ mass α < a :=
  ⟨(mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m, (mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m⟩

namespace GaussianFoundations.Motives.Curve
end GaussianFoundations.Motives.Curve
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Curve
open SlidingFunctions.Curves

@[simp] theorem GaussianFoundations.Motives.Curve.copy_K (C : Motives.Curve D Z) (g : Equiv.Perm Site) (w : ℕ) (ψ : Z → ℝ) :
    (C.copy g).K w ψ = perm g (C.K w ψ) := rfl
@[simp] theorem GaussianFoundations.Motives.Curve.copy_frob (C : Motives.Curve D Z) (g : Equiv.Perm Site) (x) :
    (C.copy g).frob x = C.frob x := rfl

@[simp] theorem GaussianFoundations.Motives.Curve.copy_sites (C : Motives.Curve D Z) (g : Equiv.Perm Site) :
    (C.copy g).sites = g '' C.sites := rfl
@[simp] theorem GaussianFoundations.Motives.Curve.copy_good (C : Motives.Curve D Z) (g : Equiv.Perm Site) :
    (C.copy g).good = C.good := rfl

set_option maxHeartbeats 1600000 in
def GaussianFoundations.Motives.FullCurve.moved (C : FullCurve D Z) (g : Equiv.Perm Site) : FullCurve D Z where
  toCurve := C.copy g
  energy_clopen := C.energy_clopen
  one_class := C.one_class
  crossing_all := by simpa [ReductionLE] using C.crossing_all
  chain_all p k w n := by
    obtain ⟨T, a, b, c, d⟩ := C.chain_all p k w n
    exact ⟨fun a => perm g (T a), fun _ _ l => (perm g).mono (a l), by simpa using b, by simpa using c, by simpa [ReductionLE] using d⟩
  apart_all p k := (C.apart_all p k).mono fun v h w ξ φ ψ a b c d e => by
    simp only [copy_K, val_perm, ← Hom.map_sup, h w ξ φ ψ a b c d e, Lax.map_top]

@[simp] theorem GaussianFoundations.Motives.FullCurve.moved_toCurve (C : FullCurve D Z) (g) : (C.moved g).toCurve = C.copy g := rfl

namespace GaussianFoundations.Motives.Curve.SharpAt
end GaussianFoundations.Motives.Curve.SharpAt
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Curve GaussianFoundations.Motives.Curve.SharpAt
variable (h : C.SharpAt p v)
include h

set_option maxHeartbeats 1600000 in
theorem GaussianFoundations.Motives.Curve.SharpAt.copy (g) : (C.copy g).SharpAt p v where
  ord_pos := h.ord_pos
  period k o m := by simp only [copy_K, copy_frob, val_perm, h.period k o m]
  crossing k o o' m n l := by simpa [ReductionLE] using h.crossing k o o' m n l
  excAt_zero o o' m m' := by simp only [copy_K, excAt_move, h.excAt_zero o o' m m', exc, val_perm, ← Hom.map_sup, Emb.rk_eq]
  twist := by simpa only [copy_K, excAt_move] using @h.twist
  length := by simpa only [copy_K, copy_frob, excessUpToDepth, excAt_move] using @h.length

variable (o : IsOpenProfile φ) (o' : IsOpenProfile α)
include o o'

theorem GaussianFoundations.Motives.Curve.SharpAt.locDist_add (x : IsOpenProfile χ) (m : mass χ + mass (φ ⊔ α) < w) (n : 0 < a) :
    locDist v a (C.K w (χ + φ)) (C.K w (χ + α)) = locDist v a (C.K w φ) (C.K w α) := by
  have l : mass (φ ⊔ α) < w := by linarith [mass_nonneg x.profile]
  have e : excessUpToDepth (C.K w (χ + φ)) (C.K w (χ + α)) v a = excessUpToDepth (C.K w φ) (C.K w α) v a := integral_congr_ae (.of_forall fun b =>
    mul_left_cancel₀ ((mass_nonneg (o.sup o').profile).trans_lt l).ne' (h.twist x o o' m l b))
  have k := masses o o' (lt_sub_iff_add_lt'.2 m)
  have s := mass_add x.profile o.profile; have s' := mass_add x.profile o'.profile
  rw [excTo_eq_locDist _ _ _ n.le, excTo_eq_locDist _ _ _ n.le, C.rk_K (x.add o) (by linarith), C.rk_K (x.add o') (by linarith),
    C.rk_K o (masses o o' l).1, C.rk_K o' (masses o o' l).2, s, s'] at e
  exact mul_left_cancel₀ n.ne' (by linear_combination 2 * e)

variable (m : mass (φ ⊔ α) < w)
include m

theorem GaussianFoundations.Motives.Curve.SharpAt.eventually_length (c : Continuous φ) (c' : Continuous α) (s : ∀ k ≠ (1 : ℤ), ∀ z ∈ tsupport φ, z * C.frob (p, v) ^ k ∉ tsupport α) :
    ∀ᶠ a in atTop, a * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v a = Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  obtain ⟨b, le⟩ := o'.bdd
  obtain ⟨d, le'⟩ := (o.compact.image (f := fun z => Z.exp z * (φ z + b)) (Z.continuous_exp.mul (by fun_prop))).bddAbove
  have pos := mul_pos (log_prime_pos p) h.ord_pos
  filter_upwards [(tendsto_id.atTop_div_const pos).eventually ((eventually_ge_atTop 0).and (eventually_gt_atTop d))] with a l
  have := h.length o o' c c' m s l.1 fun z i y => lt_of_le_of_lt (le_trans (by have := Z.exp_pos z; dsimp; gcongr; exact le ⟨y, rfl⟩) (le' ⟨z, i, rfl⟩)) l.2
  rwa [mul_assoc _ (Real.log p), id, div_mul_cancel₀ _ pos.ne'] at this

theorem GaussianFoundations.Motives.Curve.SharpAt.length_le (s : ∀ k ≠ (1 : ℤ), ∀ z, 0 < φ z → α (z * C.frob (p, v) ^ k) = 0) (n : 0 ≤ a) :
    a * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v a ≤ Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  have seq {ψ : Z → ℝ} (o : IsOpenProfile ψ) (m : mass ψ < w) : ∃ f : ℕ → Z → ℝ, (∀ n, Within (f n) ψ) ∧
      Tendsto (fun n => mass (f n)) atTop (𝓝 (mass ψ)) ∧ Tendsto (fun n => C.K w (f n)) atTop (𝓝 (C.K w ψ)) := by
    obtain ⟨f, mono, i, t⟩ := o.exists_seq
    have t : Tendsto (fun n => mass (f n)) atTop (𝓝 (mass ψ)) := integral_tendsto_of_tendsto_of_monotone (fun n => (i n).profile.integrable)
      o.profile.integrable (.of_forall fun z _ _ l => mono l z) (.of_forall t)
    refine ⟨f, i, t, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    simpa [dist_comm _ (C.K w ψ), C.dist_K_of_le (i _).isOpen o m ((i _).le o)] using (t.const_sub (mass ψ)).div_const w
  obtain ⟨f, i, -, t⟩ := seq o (masses o o' m).1
  obtain ⟨g, j, tm, t'⟩ := seq o' (masses o o' m).2
  refine le_of_tendsto' ((tm.const_mul a).sub ((((continuous_excessUpToDepth continuous_fst continuous_snd (continuous_const (y := a)) v).tendsto _).comp
    (t.prodMk_nhds t')).const_mul (w : ℝ))) fun k => ?_
  have m' : mass (f k ⊔ g k) < w := (mass_mono ((i k).isOpen.sup (j k).isOpen).profile (o.sup o').profile (sup_le_sup ((i k).le o) ((j k).le o'))).trans_lt m
  obtain ⟨b, e, l⟩ := ((h.eventually_length (i k).isOpen (j k).isOpen m' (i k).continuous (j k).continuous fun r ne z x y =>
    (((j k).profile.nonneg _).trans_lt ((j k).lt _ y)).ne' (s r ne z (((i k).profile.nonneg _).trans_lt ((i k).lt _ x)))).and (eventually_ge_atTop a)).exists
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  refine le_trans ?_ (e.trans_le (mul_le_mul_of_nonneg_left ?_ (mul_pos (log_prime_pos p) h.ord_pos).le))
  · have := (excTo_sub (C.K w (f k)) (C.K w (g k)) v n l).trans_le (intervalIntegral.integral_mono l (monotone_excAt ..).intervalIntegrable
      (intervalIntegrable_const (c := mass (g k) / w)) fun x => (excessAt_le_excess ..).trans (by
        rw [exc, C.rk_K (j k).isOpen (masses (i k).isOpen (j k).isOpen m').2]; linarith [rk_le_one (C.K w (f k) ⊔ C.K w (g k))]))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, le_div_iff₀ w0] at this
    simp only [Function.comp]; linarith
  obtain ⟨B, le⟩ := o'.bdd
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (mul_nonneg (Z.exp_pos z).le ((i k).profile.nonneg z)) ((j k).profile.nonneg _))
    ((o.mul Z.continuous_exp Z.exp_pos).profile.integrable.mul_bdd (c := B) (o'.lsc.measurable.comp (measurable_mul_const _)).aestronglyMeasurable
      (.of_forall fun z => (Real.norm_of_nonneg (o'.nonneg _)).trans_le (le ⟨_, rfl⟩))) (.of_forall fun z => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((i k).le o z) (Z.exp_pos z).le) ((j k).le o' _) ((j k).profile.nonneg _) (mul_nonneg (Z.exp_pos z).le (o.nonneg z))

theorem GaussianFoundations.Motives.Curve.SharpAt.apart (s : ∀ (k : ℤ) z, 0 < φ z → α (z * C.frob (p, v) ^ k) = 0) : val v (C.K w φ) ⊔ val v (C.K w α) = ⊤ := by
  have z z : Z.exp z * φ z * α (z * C.frob (p, v)) = 0 := by
    obtain e | l := (o.profile.nonneg z).eq_or_lt
    exacts [by simp [← e], mul_eq_zero_of_right _ (by simpa using s 1 z l)]
  have l := h.length_le o o' m (fun k _ => s k) zero_le_one
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  have : mass α / w ≤ excessAtDepth (C.K w φ) (C.K w α) v 0 := by
    refine ge_of_tendsto ((continuousWithinAt_excessAtDepth ..).mono Ioi_subset_Ici_self) (eventually_nhdsWithin_of_forall fun a (n : 0 < a) => ?_)
    have l := h.length_le o o' m (fun k _ => s k) n.le
    simp only [z, integral_zero] at l
    exact (div_le_iff₀ w0).2 (le_of_mul_le_mul_left (by nlinarith [excessUpToDepth_le_mul (C.K w φ) (C.K w α) v n.le]) n)
  rw [h.excAt_zero o o' (masses o o' m).1 (masses o o' m).2, exc, Spec.rk_eq, C.rk_K o' (masses o o' m).2] at this
  exact eq_of_le_of_rk_le le_top (by linarith [rk_le_one (⊤ : (Fib v).Sub Unit)])

theorem GaussianFoundations.Motives.Curve.SharpAt.corank_le [Locals L] (r : RegularPlace v) {ξ : ℝ} (s : ∀ z, 0 < φ z → Z.pos z ∈ Icc ξ (ξ + 1 / 2))
    (s' : ∀ z, 0 < α (z * C.frob (p, v)) → Z.pos z ∈ Icc ξ (ξ + 1 / 2)) (n : 0 < a) :
    w * a * (1 - rk (redAt v a (C.K w φ) ⊔ redAt v a (C.K w α))) ≤ Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  refine le_trans (le_of_eq ?_) (h.length_le o o' m (fun k ne z l => le_antisymm (not_lt.1 fun l' => ?_) (o'.nonneg _)) n.le)
  · rw [excTo_eq_locDist _ _ _ n.le, r.locDist_eq n, dist_eq_two_mul_excess, exc]
    simp only [Spec.rk_eq, C.rk_K o' (masses o o' m).2]; field_simp; ring
  have a := s z l
  have b := s' (z * C.frob (p, v) ^ k * (C.frob (p, v))⁻¹) (by simpa using l')
  simp only [Z.pos_mul, Z.pos_inv, Z.pos_zpow, C.pos_frob] at b
  have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (mod_cast p.2.two_le : (2 : ℝ) ≤ p))
  obtain i | i : (k : ℝ) ≤ 0 ∨ (2 : ℝ) ≤ k := by norm_cast; omega
  all_goals nlinarith [a.1, a.2, b.1, b.2]

end

instance [C.Sharp] (g) : (C.copy g).Sharp := ⟨fun _ k => (C.sharp k).mono fun _ h => h.copy g⟩
instance (C : FullCurve D Z) [C.Sharp] (g) : (C.moved g).Sharp := inferInstanceAs (C.copy g).Sharp

end
end
end
end

-- SlidingFunctions/Purity/Basic.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Filter
open scoped Classical ComplexConjugate
variable {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {w w' : ℤ} {f g u : GalQ → ℂ} {H H' : Subgroup GalQ}

theorem radius_pos (h : p.Prime) (w) : 0 < radius p w := Real.rpow_pos_of_pos (mod_cast h.pos) _

@[simp] theorem radius_zero : radius p 0 = 1 := by simp [radius]

theorem radius_add (h : p.Prime) (w w') : radius p (w + w') = radius p w * radius p w' := by
  simp only [radius, Int.cast_add, add_div, Real.rpow_add (Nat.cast_pos.2 h.pos)]

theorem radius_neg : radius p (-w) = (radius p w)⁻¹ := by simp [radius, neg_div, Real.rpow_neg]

theorem radius_two_mul : radius p (2 * w) = (p : ℝ) ^ w := by simp [radius]

theorem radius_nat_mul (n : ℕ) : radius p (n * w) = radius p w ^ n := by
  rw [radius, radius, ← Real.rpow_mul_natCast p.cast_nonneg]; push_cast; ring_nf

theorem radius_sq : radius p w ^ 2 = (p : ℝ) ^ w := (radius_nat_mul 2).symm.trans radius_two_mul

theorem strictMono_radius (h : p.Prime) : StrictMono (radius p) := fun a b l =>
  Real.rpow_lt_rpow_of_exponent_lt (mod_cast h.one_lt) (by gcongr)

def WeightAt (H : Subgroup GalQ) (f : GalQ → ℂ) (w : ℤ) (p : ℕ) : Prop :=
  ∀ σ (j : ℕ), IsFrobMod p σ → σ ^ j ∈ H → ∀ z ∈ eigen f (σ ^ j), ‖z‖ = radius p w ^ j

namespace OfWeight

theorem zero : OfWeight 0 w := ⟨0, by simp⟩

theorem add (h : OfWeight f w) (k : OfWeight g w) : OfWeight (f + g) w := by
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro h k
  exact ⟨A + B, (h.and k).mono fun p h σ m j => add_mul A B _ ▸ norm_add_le_of_le (h.1 σ m j) (h.2 σ m j)⟩

theorem mul (h : OfWeight f w) (k : OfWeight g w') : OfWeight (f * g) (w + w') := by
  obtain ⟨⟨A, h⟩, B, k⟩ := And.intro h k
  exact ⟨A * B, (h.and k).mono fun p h σ m j => (norm_mul_le_of_le (h.1 σ m j) (h.2 σ m j)).trans_eq (by rw [radius_add p.2, mul_zpow]; ring)⟩

theorem of_bounded {C : ℝ} (h : ∀ σ, ‖f σ‖ ≤ C) : OfWeight f 0 := ⟨C, by simp [h]⟩

protected theorem unit : OfWeight (unit H) 0 := of_bounded (C := 1) fun σ => by rw [unit_apply]; split_ifs <;> simp

theorem restrict (h : OfWeight f w) : OfWeight (unit H * f) w := by simpa using OfWeight.unit.mul h

theorem smul (h : OfWeight f w) (a : ℂ) : OfWeight (a • f) w := zero_add w ▸ (of_bounded (f := fun _ => a) fun _ => le_rfl).mul h

theorem nsmul (h : OfWeight f w) (n : ℕ) : OfWeight (n • f) w := Nat.cast_smul_eq_nsmul ℂ n f ▸ h.smul n

theorem multiset_sum {s : Multiset (GalQ → ℂ)} (h : ∀ f ∈ s, OfWeight f w) : OfWeight s.sum w := s.sum_induction (OfWeight · w) (fun _ _ => add) zero h

theorem sum {I : Type*} {s : Finset I} {f : I → GalQ → ℂ} (h : ∀ i ∈ s, OfWeight (f i) w) : OfWeight (∑ i ∈ s, f i) w :=
  s.sum_induction f (OfWeight · w) (fun _ _ => add) zero h

theorem pow (h : OfWeight f w) : ∀ n : ℕ, OfWeight (f ^ n) (n * w)
  | 0 => by simpa using OfWeight.unit (H := ⊤)
  | n + 1 => by simpa [pow_succ, add_mul] using (h.pow n).mul h

protected theorem dual (h : OfWeight f w) : OfWeight (dual f) (-w) :=
  h.imp fun _ h => h.mono fun p h σ m j => by simpa [dual, radius_neg] using h σ m (-j)

protected theorem star (h : OfWeight f w) : OfWeight (conj f) w := by simpa [OfWeight] using h

protected theorem conjugate (h : OfWeight f w) (τ) : OfWeight (conjugate τ f) w :=
  h.imp fun _ h => h.mono fun p h σ m j => by have := h _ (m.conj τ⁻¹) j; rwa [conj_zpow, inv_inv] at this

protected theorem induce (h : OfWeight f w) : OfWeight (induce H H' f) w := sum fun τ _ => h.conjugate τ

end OfWeight

theorem Systems.IsChar.ofWeight_iff (c : IsChar H f) : OfWeight f w ↔ ∀ᶠ p : Nat.Primes in cofinite, WeightAt H f w p := by
  have le {f w} (c : IsChar H f) (h : OfWeight f w) : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ σ (j : ℕ), IsFrobMod p σ → σ ^ j ∈ H → ∀ z ∈ eigen f (σ ^ j), ‖z‖ ≤ radius p w ^ j := by
    obtain ⟨C, h⟩ := h
    refine h.mono fun p h σ j m i z => Traces.norm_le_of_sums (pow_pos (radius_pos p.2 w) j) ⟨C, fun n => ?_⟩
    simpa only [← c.apply_pow i, zpow_natCast, pow_mul] using h σ m (j * n : ℕ)
  refine ⟨fun h => ?_, fun h => ⟨dim f, h.mono fun p h σ m j => ?_⟩⟩
  · filter_upwards [le c h, le c.dual h.dual] with p a b σ j m i z e
    obtain ⟨n, d⟩ := c.mem_eigen_dual i e
    have := b σ j m i _ d
    rw [norm_inv, radius_neg, inv_pow, inv_le_inv₀ (norm_pos_iff.2 n) (pow_pos (radius_pos p.2 w) j)] at this
    exact (a σ j m i z e).antisymm this
  by_cases i : σ ^ j ∈ H
  swap; · have := radius_pos p.2 w; rw [c.eq_zero i, norm_zero]; positivity
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact c.norm_le i fun z e => (h σ n m i z e).le
  · simp only [zpow_neg, zpow_natCast, inv_mem_iff] at i ⊢
    simpa [dual, dim] using c.dual.norm_le i (B := (radius p w ^ n)⁻¹) fun z e => by
      simp [← h σ n m i _ (dual_dual f ▸ (c.dual.mem_eigen_dual i e).2)]

namespace OfWeight

theorem unique [H.FiniteIndex] (h : OfWeight u w) (k : OfWeight u w') (i : IsIrr H u) : w = w' := by
  obtain ⟨p, h, k⟩ := ((i.isChar.ofWeight_iff.1 h).and (i.isChar.ofWeight_iff.1 k)).exists
  obtain ⟨j, pos, -, m⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (frobOf p)
  obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 (i.isChar.card_eigen m ▸ i.dim_pos)
  have f := (isFrobenius_frobOf p.2).mod
  exact (strictMono_radius p.2).injective ((pow_left_inj₀ (radius_pos p.2 _).le (radius_pos p.2 _).le pos.ne').1
    ((h _ j f m z e).symm.trans (k _ j f m z e)))

variable [Calculus]

theorem of_mem (h : OfWeight f w) (c : IsChar H f) (m : u ∈ pieces H f) : OfWeight u w :=
  (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (c.ofWeight_iff.1 h).mono fun _ h σ j k i z e =>
    h σ j k i z (c.eigen_eq_bind i ▸ Multiset.mem_bind.2 ⟨u, m, e⟩)

protected theorem cycloPow (ι : ℚ_[ℓ] →+* ℂ) (j) : OfWeight (cycloPow ι j) (2 * j) := by
  refine ⟨1, (eventually_primes_iff.2 ((eventually_ne_atTop ℓ).mono fun _ h _ => h)).mono fun p n σ m i => ?_⟩
  rw [map_zpow, cycloPow_apply, Operations.cyclo_frob p.2 n m]
  simp [radius_two_mul]

theorem twist (h : OfWeight f w) (ι : ℚ_[ℓ] →+* ℂ) (j) : OfWeight (cycloPow ι j * f) (2 * j + w) := (OfWeight.cycloPow ι j).mul h

end OfWeight

theorem mul_cyclo_zpow (j : ℤ) : u * cyclo ι ^ j = cycloPow ι j * u := mul_comm ..

theorem twists_iff : Twists ι f g ↔ ∃ j, g = cycloPow ι j * f := by simp only [Twists, mul_cyclo_zpow]

theorem ofWeight_weightPart : OfWeight (weightPart H f w) w := .multiset_sum fun _ m => (Multiset.mem_filter.1 m).2

theorem pieces_weightPart [Calculus] : pieces H (weightPart H f w) = (pieces H f).filter (OfWeight · w) :=
  Characters.pieces_sum fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m)

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Purity/ConjugationClosed.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Polynomial
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {τ : ℂ ≃+* ℂ}

theorem exists_int (i : IsIntegral ℤ z) (h : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ a : ℤ, z = a := by
  have q : IsIntegral ℚ z := i.tower_top
  have : (minpoly ℚ z).aroots ℂ ≤ {z} := (Multiset.le_iff_subset (nodup_roots (minpoly.irreducible q).separable.map)).2 fun x m => by
    obtain ⟨τ, rfl⟩ := Relations.exists_automorphism_root m
    simp [h]
  have := Multiset.card_le_card this
  rw [IsAlgClosed.card_aroots_eq_natDegree] at this
  obtain ⟨x, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (this.antisymm (minpoly.natDegree_pos q))
  obtain ⟨a, ha⟩ := i.exists_int_iff_exists_rat.1 ⟨x, rfl⟩
  exact ⟨a, ha.symm⟩

theorem usual_of_cofinite {Q : ℕ → Prop} (h : ∀ᶠ p : Nat.Primes in cofinite, Q p) : ∀ᶠ p in usual, Q p :=
  usual_of_eventually (eventually_primes_iff.1 h)

variable [Calculus]

theorem eventually_good (S : GaloisData k ℓ) : ∀ᶠ p : Nat.Primes in cofinite, S.Good p := eventually_primes_iff.2 Links.eventually_good

theorem mem_eigen (c : IsChar H f) (m : u ∈ pieces H f) (i : σ ∈ H) (e : z ∈ eigen u σ) : z ∈ eigen f σ :=
  c.eigen_eq_bind i ▸ Multiset.mem_bind.2 ⟨u, m, e⟩

theorem r_pos (m : u ∈ pieces H (S.char ι)) : 0 < S.r := Nat.pos_of_ne_zero fun z => by
  simp [(S.isChar ι).eq_zero_of_dim (by simpa)] at m

theorem eq_of_traces (S : GaloisData k ℓ) (h : IsIrr H u) (h' : IsIrr H v) (a : u ∈ adic ι) (a' : v ∈ adic ι) {m n : ℕ} (pos : 0 < m)
    (e : ∀ σ, S.FrobPow σ → m * u σ = n * v σ) : u = v ∧ m = n := by
  have : m • u = n • v := eq_of_adic (nsmul_mem a m) (nsmul_mem a' n) <|
    (usual_of_cofinite (eventually_good S)).mono fun p g σ f => by simpa using e σ (g.frobPow f.mod)
  have := congrArg (fun f => (pieces H f).count u) this
  simp only [h.isChar.pieces_nsmul, h'.isChar.pieces_nsmul, h.pieces_eq, h'.pieces_eq, Multiset.count_nsmul,
    Multiset.count_singleton] at this
  grind

theorem conjugates_inj {u' : GalQ → ℂ} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (m' : u' ∈ pieces k.fixingSubgroup (S.char ι))
    (h : S.Conjugates ι τ u v) (h' : S.Conjugates ι τ u' v) : u = u' :=
  (eq_of_traces S (isIrr_of_mem m) (isIrr_of_mem m') (IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩) (IsMotive.mem_adic ⟨_, S.isSystem ι, m'⟩)
    (mult_pos.2 m) fun σ f => τ.injective <| by simpa only [map_mul, map_natCast] using (h.eq f).trans (h'.eq f).symm).1

variable [IntegerFacts]

theorem exists_poly (ι : ℚ_[ℓ] →+* ℂ) (g : S.Good p) (h : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) :
    ∃ Q : ℤ[X], Q.Monic ∧ eigen (S.char ι) (σ ^ j) = Q.aroots ℂ ∧ ∀ β, SmallTraces S.ρ β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ ((p : ℝ) ^ β) ^ j := by
  obtain ⟨Q, e, b⟩ := IntegerFacts.charpoly_pow g h m
  refine ⟨Q, monic_of_injective (RingHom.injective_int _) (e ▸ Matrix.charpoly_monic _), (S.eigen_char ι ⟨_, m⟩).trans ?_, b⟩
  rw [e, Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)]

section
variable (g : S.Good p) (h : IsFrobMod p σ) (m : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen (S.char ι) (σ ^ j))
include g h m e

theorem isIntegral_eigen : IsIntegral ℤ z := by
  obtain ⟨Q, mo, r, -⟩ := exists_poly ι g h m
  exact ⟨Q, mo, (mem_aroots.1 (r ▸ e)).2⟩

theorem map_mem_eigen (τ : ℂ ≃+* ℂ) : τ z ∈ eigen (S.char ι) (σ ^ j) := by
  obtain ⟨Q, -, r, -⟩ := exists_poly ι g h m
  rw [r, mem_aroots] at e ⊢
  exact ⟨e.1, (aeval_algHom_apply τ.toRingHom.toIntAlgHom z Q).trans (by simp [e.2])⟩

theorem norm_eigen_le {β} (s : SmallTraces S.ρ β) : ‖z‖ ≤ ((p : ℝ) ^ β) ^ j := by
  obtain ⟨Q, -, r, b⟩ := exists_poly ι g h m
  exact b β s z (r ▸ e)

end

variable [Relations]

theorem isSystem_filter (S : GaloisData k ℓ) (P : (GalQ → ℂ) → Prop) [DecidablePred P]
    (h : ∀ τ u v, u ∈ pieces k.fixingSubgroup (S.char ι) → S.Conjugates ι τ u v → P u → P v) :
    IsSystem ι k.fixingSubgroup ((pieces k.fixingSubgroup (S.char ι)).filter P).sum := by
  set H := k.fixingSubgroup
  set s := (pieces H (S.char ι)).filter P
  have irr (u) (m : u ∈ s) : IsIrr H u := isIrr_of_mem (Multiset.mem_of_mem_filter m)
  have c : IsChar H s.sum := .multiset_sum fun u m => (irr u m).isChar
  have e : s.sum = ∑ u ∈ s.toFinset, mult H (S.char ι) u • u := (Finset.sum_multiset_count s).trans <| Finset.sum_congr rfl fun u m => by
    rw [Multiset.count_filter_of_pos (Multiset.of_mem_filter (Multiset.mem_toFinset.1 m))]; rfl
  have e' (σ) : ∑ u ∈ s.toFinset, mult H (S.char ι) u * u σ = s.sum σ := by simp [e]
  obtain ⟨β, small⟩ := S.small
  refine e ▸ Operations.part (S.isSystem ι) _ (⌈β⌉₊ + 1) ?_
  filter_upwards [usual_of_cofinite (eventually_good S), usual_le_atTop (eventually_ge_atTop (dim s.sum))] with p g (l : _ ≤ _) σ f
  rw [e']
  by_cases i : σ ∈ H
  swap; · exact ⟨0, by simp [c.eq_zero i], by simp⟩
  have sub (z) (m : z ∈ eigen s.sum σ) : z ∈ eigen (S.char ι) (σ ^ 1) := by
    rw [c.eigen_eq_bind i, Characters.pieces_sum irr, Multiset.mem_bind] at m
    obtain ⟨u, m, e⟩ := m
    simpa using mem_eigen (S.isChar ι) (Multiset.mem_of_mem_filter m) i e
  obtain ⟨a, ha⟩ := exists_int (c.sum_eigen i ▸ IsIntegral.multiset_sum fun z m => isIntegral_eigen g f.mod (pow_mem i 1) (sub z m)) fun τ => by
    choose! π k using (S.relations ι).conjugates τ
    have mem {u} : u ∈ s.toFinset ↔ u ∈ pieces H (S.char ι) ∧ P u := by simp [s]
    have maps : Set.MapsTo π s.toFinset s.toFinset := fun u m => have ⟨a, b⟩ := mem.1 m; mem.2 ⟨(k u a).mem, h _ _ _ a (k u a) b⟩
    have inj : Set.InjOn π s.toFinset := fun u m v n e => conjugates_inj (mem.1 m).1 (mem.1 n).1 (k u (mem.1 m).1) (e ▸ k v (mem.1 n).1)
    rw [← e', map_sum]
    exact Finset.sum_nbij π maps inj (Finset.surjOn_of_injOn_of_card_le π maps inj le_rfl) fun u m => by
      simpa using (k u (mem.1 m).1).eq (g.frobPow f.mod)
  have := c.norm_le i fun z m => norm_eigen_le g f.mod (pow_mem i 1) (sub z m) small
  have one : (1 : ℝ) ≤ p := mod_cast g.prime.pos
  grw [ha, pow_one, Complex.norm_intCast, l, Nat.le_ceil β, Real.rpow_natCast, ← pow_succ'] at this
  exact ⟨a, ha, mod_cast this⟩

theorem exists_without (h : IsSystem ι ⊤ f) : ∃ S : GaloisData ⊥ ℓ, S.char ι = ((pieces ⊤ f).filter (∀ j, · ≠ ⇑(cycloPow ι j))).sum ∧
    ∀ u, u ∈ pieces ⊤ (S.char ι) ↔ u ∈ pieces ⊤ f ∧ ∀ j, u ≠ cycloPow ι j := by
  obtain ⟨S, rfl⟩ := h.exists_rational
  have := isSystem_filter (ι := ι) S (∀ j, · ≠ ⇑(cycloPow ι j)) fun τ u v m c n j e => n j <| by
    simpa [mul_cyclo_zpow, -one_mul] using (S.relations ι).power (τ := τ) j m (by simpa [mul_cyclo_zpow, e, -one_mul] using c)
  rw [IntermediateField.fixingSubgroup_bot] at this
  obtain ⟨S', e⟩ := this.exists_rational
  exact ⟨S', e, fun u => by rw [e, Characters.pieces_sum fun _ m => isIrr_of_mem (Multiset.mem_of_mem_filter m), Multiset.mem_filter]⟩

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Packets/Connected.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Filter Topology Set Relations ComplexConjugate

theorem div_norm_mem_of_neat {A : Submonoid ℂ} {p : ℕ} (neat : HasNoRootOfUnityRatio A) (prime : p.Prime) (mem : ↑p ∈ A) : ∃ B : Submonoid ℂ, HasNoRootOfUnityRatio B ∧
    ∀ a, (∀ τ : ℂ ≃+* ℂ, τ a ∈ A) → IsIntegral ℤ a → ∀ m : ℕ, ‖a‖ ^ 2 = p ^ m → a / ‖a‖ ∈ B := by
  let W : Submonoid ℂ := ⟨⟨{a | (∀ τ : ℂ ≃+* ℂ, τ a ∈ A) ∧ IsIntegral ℤ a ∧ ∃ m : ℕ, ‖a‖ ^ 2 = p ^ m}, fun ⟨a, b, m, c⟩ ⟨d, e, n, f⟩ =>
    ⟨fun τ => by simpa using mul_mem (a τ) (d τ), b.mul e, m + n, by rw [norm_mul, mul_pow, c, f, pow_add]⟩⟩, by simp, isIntegral_one, 0, by simp⟩
  have ne {a} : a ∈ W → a ≠ 0 := by rintro ⟨-, -, m, e⟩ rfl; simp [eq_comm, prime.ne_zero] at e
  have key {z} {n : ℕ} (pos : 0 < n) (h : z ∈ W) (e : z ^ n = ‖z‖ ^ n) : z = ‖z‖ := by
    obtain ⟨all, int, m, norm⟩ := h
    have sq : z ^ 2 = (p ^ m : ℕ) := by
      rw [sq]; nth_rw 2 [← show conj z = z from neat n pos (all starRingAut) (all 1) (by simp only [← map_pow, e]; simp)]
      rw [Complex.mul_conj']; exact mod_cast norm
    obtain ⟨a, rfl⟩ := Rankin.exists_int int fun τ => neat 2 two_pos (all τ) (all 1) (by simp only [← map_pow, sq, map_natCast])
    obtain ⟨j, -, eq⟩ := (Nat.dvd_prime_pow prime (i := a.natAbs) (m := m)).1 (Int.dvd_natCast.1 ⟨a, by rw [← pow_two]; exact mod_cast sq.symm⟩)
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact neat 2 two_pos (all 1) (by simpa [eq] using pow_mem mem j) (by simp [← Complex.ofReal_pow]; simp)
  refine ⟨W.map (⟨⟨fun a => a / ‖a‖, by simp⟩, by simp [div_mul_div_comm]⟩ : ℂ →* ℂ), ?_, fun a x y m z => ⟨a, ⟨x, y, m, z⟩, rfl⟩⟩
  rintro n pos _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩ (e : (a / ‖a‖) ^ n = (b / ‖b‖) ^ n)
  have na := ne i
  have nb := ne j
  have ratio : a * conj b / ‖a * conj b‖ = a / ‖a‖ / (b / ‖b‖) := by
    rw [div_eq_mul_inv _ (b / _), Complex.inv_eq_conj (by simp [nb])]; simp [div_mul_div_comm]
  have := key pos (mul_mem i (show conj b ∈ W from ⟨fun τ => j.1 (τ * starRingAut), j.2.1.map (starRingEnd ℂ).toIntAlgHom, by simpa using j.2.2⟩))
    (eq_of_div_eq_one (by rw [← div_pow, ratio, div_pow, e]; simp [nb]))
  exact eq_of_div_eq_one (ratio.symm.trans ((div_eq_one_iff_eq (by simp [na, nb])).2 this))

theorem exists_roots {B : Submonoid ℂ} (neat : HasNoRootOfUnityRatio B) {s : Set ℂ} (fin : s.Finite) (h : ∀ a ∈ s, a ∈ B ∧ ‖a‖ = 1) {e : ℕ} (pos : 0 < e) :
    ∃ f : Filter ℕ, f.NeBot ∧ ∀ a ∈ s, Tendsto (fun n => (a ^ n) ^ e) f (𝓝 a) := by
  have := fin.fintype
  choose x eq using fun a : s => (AddCircle.homeomorphCircle one_ne_zero).surjective ⟨a, mem_sphere_zero_iff_norm.2 (h a a.2).2⟩
  replace eq (a) : circleCharacter (x a) = a := by rw [circleCharacter, ← AddCircle.homeomorphCircle_apply one_ne_zero, eq]
  have pow (n : ℕ) (y) : circleCharacter (n • y) = circleCharacter y ^ n := mod_cast wave_zsmul_eq_zpow n y
  have free {m : s → ℤ} (z : ∑ j, m j • e • x j = 0) : ∑ j, m j • x j = 0 := by
    have mem (m : s → ℕ) : circleCharacter (∑ j, m j • x j) ∈ B := circleCharacter_sum (fun j => m j • x j) ▸ prod_mem fun j _ => by rw [pow, eq]; exact pow_mem (h j j.2).1 _
    simp only [smul_comm (m _) e, ← Finset.smul_sum] at z
    rw [show ∑ j, m j • x j = ∑ j, (m j).toNat • x j - ∑ j, (-m j).toNat • x j by
      simp only [← Finset.sum_sub_distrib, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]] at z ⊢
    rw [smul_sub, sub_eq_zero] at z
    exact sub_eq_zero.2 (AddCircle.injective_toCircle one_ne_zero (Circle.ext (neat e pos (mem _) (mem _) (by simp only [← circleCharacter.eq_1, ← pow, z]))))
  have : x ∈ closure (range fun n : ℕ => n • e • x) := closure_range_zsmul_eq_nsmul (e • x) ▸ Metric.mem_closure_range_iff.2 fun ε small => by
    obtain ⟨G, near, big⟩ := ((kronecker Unit s).and ((tendsto_natCast_atTop_atTop.atTop_mul_const small).eventually_gt_atTop 1)).exists
    obtain ⟨Q, pos, zero⟩ := ((eventually_gt_atTop 0).and ((finite_Icc (-(G ^ 3) : s → ℤ) (G ^ 3)).eventually_all
      (p := fun m (Q : ℕ) => Q * ‖∑ j, m j • e • x j‖ < 1 → ∑ j, m j • e • x j = 0).2 fun m _ => by
        by_cases z : ∑ j, m j • e • x j = 0
        · simp [z]
        exact ((tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 z)).eventually_ge_atTop 1).mono fun _ a b => (a.not_gt b).elim)).exists
    obtain ⟨q, -, le⟩ := near (fun _ => e • x) x Q pos fun m a b => free (zero m ⟨fun j => (abs_le.1 (a j)).1, fun j => (abs_le.1 (a j)).2⟩ (b ()))
    exact ⟨q (), (dist_pi_lt_iff small).2 fun j => by simpa [dist_comm] using lt_of_mul_lt_mul_left ((le j).trans_lt big) G.cast_nonneg⟩
  refine ⟨(𝓝 x).comap fun n : ℕ => n • e • x, comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 this), fun a m => ?_⟩
  have c : Continuous fun y : s → UnitAddCircle => circleCharacter (y ⟨a, m⟩) :=
    (show Continuous circleCharacter from AddCircle.continuous_toCircle.subtype_val).comp (continuous_apply _)
  simpa only [Function.comp_def, Pi.smul_apply, pow, eq, pow_right_comm a e] using (c.tendsto x).comp (tendsto_comap (f := fun n : ℕ => n • e • x))

open scoped Matrix.Norms.L2Operator in
theorem tendsto_powers_of_roots {d e : ℕ} {A : Matrix.unitaryGroup (Fin d) ℂ} {f : Filter ℕ}
    (h : ∀ a ∈ A.1.charpoly.roots, Tendsto (fun n => (a ^ n) ^ e) f (𝓝 a)) : Tendsto (fun n => (A ^ n) ^ e) f (𝓝 A) := by
  have := tendsto_cfc_fun (a := A.1) (l := f) (F := fun n (a : ℂ) => (a ^ n) ^ e) (f := id) (Metric.tendstoUniformlyOn_iff.2 fun ε pos =>
    A.1.finite_spectrum.eventually_all.2 fun a m => by
      simpa [dist_comm] using Metric.tendsto_nhds.1 (h a ((Polynomial.mem_roots A.1.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m))) ε pos)
    (.of_forall (by fun_prop))
  simp only [← pow_mul, cfc_pow_id (R := ℂ) A.1, cfc_id ℂ A.1] at this ⊢
  exact tendsto_subtype_rng.2 this

theorem preconnected_of_powers {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} (compact : IsCompact (K : Set G))
    (h : ∀ e > 0, ↑K ⊆ closure ((· ^ (e : ℕ)) '' (K : Set G))) : IsPreconnected (K : Set G) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 compact
  suffices ∀ W : Set K, IsClopen W → 1 ∈ W → W = univ from isPreconnected_iff_preconnectedSpace.2 <| preconnectedSpace_iff_clopen.2 fun (W : Set K) c =>
    (em' (1 ∈ W)).imp (fun n => compl_univ_iff.1 (this _ c.compl n)) (this W c)
  intro W c m
  obtain ⟨N, sub⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one c m
  have dense : DenseRange fun g : K => g ^ N.1.1.index := Subtype.dense_iff.2 <| (h _ (Nat.pos_of_ne_zero (N.1.1.index_ne_zero_of_finite))).trans <|
    closure_mono (image_subset_iff.2 fun g m => ⟨_, ⟨⟨g, m⟩, rfl⟩, rfl⟩)
  exact eq_univ_of_forall fun g => dense.induction_on g c.1 fun g => sub (N.1.1.pow_index_mem g)

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Systems/Semisimple.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
end GaussianFoundations.SlidingFunctions.Systems
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
variable {G K n m : Type} [Group G] [Field K] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {H : Subgroup G} {f x : G → K} {r : ℕ}

def GaussianFoundations.SlidingFunctions.Systems.shift : K[H] →ₐ[K] End K (G → K) := lift K _ H ⟨⟨fun g => .funLeft K K (· * g.1), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩

@[simp] theorem GaussianFoundations.SlidingFunctions.Systems.shift_single (g : H) (c : K) (σ) : shift (.single g c) f σ = c * f (σ * g) := by simp [shift]

theorem GaussianFoundations.SlidingFunctions.Systems.shift_apply (a : K[H]) (σ) : shift a f σ = a.coeff.sum fun g c => c * f (σ * g) := by simp [shift, lift_apply, Finsupp.sum]

theorem GaussianFoundations.SlidingFunctions.Systems.mem_translates : x ∈ translates H f ↔ ∃ a : K[H], shift a f = x := by
  refine ⟨fun h => (translates_le (V := (shift.toLinearMap.flip f).range)).2 (fun g m => ⟨.single ⟨g, m⟩ 1, by ext; simp⟩) h, ?_⟩
  rintro ⟨a, rfl⟩
  induction a using induction_linear with
  | zero => simp
  | add a b h k => simpa using add_mem h k
  | single g c => convert Submodule.smul_mem _ c (translate_mem f g.2); ext; simp

section
variable (ρ : H →* Matrix n n K)

def GaussianFoundations.SlidingFunctions.Systems.alg : K[H] →ₐ[K] Matrix n n K := lift K _ H ρ

@[simp] theorem GaussianFoundations.SlidingFunctions.Systems.alg_single (g : H) (c : K) : alg ρ (.single g c) = c • ρ g := lift_single ..

def GaussianFoundations.SlidingFunctions.Systems.entry : Matrix n n K →ₗ[K] G → K where
  toFun A := char fun σ => ρ σ * A
  map_add' A B := char_eq (by simp +contextual [char]) (by simp [mul_add])
  map_smul' c A := char_eq (by simp +contextual [char]) (by simp)

@[simp] theorem GaussianFoundations.SlidingFunctions.Systems.entry_coe (A) (g : H) : entry ρ A g = (ρ g * A).trace := char_coe (ρ · * A) g
theorem GaussianFoundations.SlidingFunctions.Systems.entry_of_notMem (A) {σ} (h : σ ∉ H) : entry ρ A σ = 0 := char_of_notMem (ρ · * A) h
theorem GaussianFoundations.SlidingFunctions.Systems.entry_eq {A} (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g : H, (ρ g * A).trace = f g) : entry ρ A = f := char_eq (ρ := (ρ · * A)) o i
@[simp] theorem GaussianFoundations.SlidingFunctions.Systems.entry_one : entry ρ 1 = char ρ := by simp [entry]

theorem GaussianFoundations.SlidingFunctions.Systems.shift_entry (a : K[H]) (A) : shift a (entry ρ A) = entry ρ (alg ρ a * A) := by
  induction a using induction_linear with
  | zero => simp
  | add a b h k => simp [add_mul, h, k]
  | single g c =>
    refine (entry_eq _ (fun σ h => by simp [entry_of_notMem _ _ (mt (H.mul_mem_cancel_right g.2).1 h)]) fun σ => ?_).symm
    rw [shift_single, ← H.coe_mul, entry_coe]; simp [mul_assoc]

theorem GaussianFoundations.SlidingFunctions.Systems.shift_char (a : K[H]) : shift a (char ρ) = entry ρ (alg ρ a) := by simpa using shift_entry ρ a 1

variable {ρ} in
theorem GaussianFoundations.SlidingFunctions.Systems.entry_eq_zero {A} : entry ρ A = 0 ↔ ∀ a, (alg ρ a * A).trace = 0 := by
  refine ⟨fun h a => ?_, fun h => entry_eq _ (by simp) fun g => by simpa using h (.single g 1)⟩
  simpa [← shift_entry, h] using (entry_coe ρ (alg ρ a * A) 1).symm

def GaussianFoundations.SlidingFunctions.Systems.Tight : Prop := ∀ a, entry ρ (alg ρ a) = 0 → alg ρ a = 0

variable {ρ} in
theorem GaussianFoundations.SlidingFunctions.Systems.tight_iff : Tight ρ ↔ ∀ A, entry ρ A ∈ translates H (char ρ) := by
  simp only [mem_translates, shift_char, ← sub_eq_zero (a := entry ρ _) (b := entry ρ _), ← map_sub, Tight, entry_eq_zero]
  simp only [mul_sub, trace_sub, sub_eq_zero]
  refine ⟨fun h A => ?_, fun h a k => ext_iff_trace_mul_right.2 fun A => ?_⟩
  · let V := (alg ρ).toLinearMap.range
    let B := ((LinearMap.mul K (Matrix n n K)).compr₂ (traceLinearMap n K K) ∘ₗ V.subtype).flip
    obtain ⟨⟨_, a, rfl⟩, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B ∘ₗ V.subtype) (by simp)).1
      ((injective_iff_map_eq_zero _).2 fun ⟨_, a, e⟩ k => by subst e; exact Subtype.ext (h a fun b => LinearMap.congr_fun k ⟨_, b, rfl⟩)) (B A)
    exact ⟨a, fun b => LinearMap.congr_fun e ⟨_, b, rfl⟩⟩
  · obtain ⟨b, e⟩ := h A
    rw [← e, trace_mul_comm, k]; simp

def GaussianFoundations.SlidingFunctions.Systems.resize (e : n ≃ m) : H →* Matrix m m K := (reindexAlgEquiv K K e).toRingEquiv.toMonoidHom.comp ρ

@[simp] theorem GaussianFoundations.SlidingFunctions.Systems.char_resize (e : n ≃ m) : char (resize ρ e) = char ρ := char_eq (fun _ => char_of_notMem _) (by simp [resize, trace_reindex])

theorem GaussianFoundations.SlidingFunctions.Systems.tight_resize (e : n ≃ m) : Tight (resize ρ e) ↔ Tight ρ := by
  have : alg (resize ρ e) = (reindexAlgEquiv K K e).toAlgHom.comp (alg ρ) := (lift K _ H).symm.injective (by ext; simp [resize])
  simp only [Tight, ← shift_char, char_resize]
  simp only [this, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, EmbeddingLike.map_eq_zero_iff]

theorem GaussianFoundations.SlidingFunctions.Systems.tight_iff_single : Tight ρ ↔ ∀ i j, entry ρ (.single i j 1) ∈ translates H (char ρ) := by
  refine tight_iff.trans ⟨fun h _ _ => h _, fun h A => ?_⟩
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B a b => simpa using add_mem a b
  | h_std_basis i j c => simpa [← map_smul] using Submodule.smul_mem _ c (h i j)

theorem GaussianFoundations.SlidingFunctions.Systems.tight_map {K' : Type} [Field K'] (ι : K →+* K') : Tight (ι.mapMatrix.toMonoidHom.comp ρ) ↔ Tight ρ := by
  have e (A : Matrix n n K) : entry (ι.mapMatrix.toMonoidHom.comp ρ) (A.map ι) = along ι (entry ρ A) :=
    entry_eq _ (by simp +contextual [entry_of_notMem]) (by simp [trace, Matrix.mul_apply])
  simp only [tight_iff_single, translates, ← along_mem_span ι (x := entry ρ _), image_image, ← e, Matrix.map_single, map_one]
  rw [show char (ι.mapMatrix.toMonoidHom.comp ρ) = along ι (char ρ) by simpa using e 1]; rfl

end

theorem GaussianFoundations.SlidingFunctions.Systems.nilpotent_of_trace [CharZero K] {A : Matrix n n K} (h : ∀ j, (A ^ (j + 1)).trace = 0) : IsNilpotent A := by
  have c := IsAlgClosed.card_aroots_eq_natDegree (B := AlgebraicClosure K) (p := A.charpoly)
  have : A.charpoly.aroots (AlgebraicClosure K) = .replicate (Fintype.card n) 0 := Motives.Arithmetic.eq_of_power_sums fun j => by
    rw [← Motives.Arithmetic.trace_pow]; cases j <;> simp [h]
  have e : A.charpoly = .X ^ Fintype.card n := Polynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective (by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (A.charpoly_monic.map _), ← Polynomial.aroots, this]; simp)
  exact ⟨Fintype.card n, by simpa [e] using A.aeval_self_charpoly⟩

theorem GaussianFoundations.SlidingFunctions.Systems.entry_alg_eq_zero [CharZero K] {ρ : H →* Matrix n n K} {a} : entry ρ (alg ρ a) = 0 ↔ ∀ b, ∃ j : ℕ, alg ρ ((b * a) ^ j) = 0 := by
  simp only [entry_eq_zero, map_pow, map_mul]
  exact ⟨fun h b => nilpotent_of_trace fun j => by simpa [pow_succ, mul_assoc] using h ((b * a) ^ j * b),
    fun h b => (isNilpotent_trace_of_isNilpotent (h b)).eq_zero⟩

section
variable (ρ : H →* Matrix (Fin r) (Fin r) K)

theorem GaussianFoundations.SlidingFunctions.Systems.isStable_iff {V} : IsStable ρ V ↔ ∃ W : Submodule (alg ρ).range (Fin r → K), W.restrictScalars K = V := by
  refine ⟨fun h => ⟨⟨V.toAddSubmonoid, ?_⟩, rfl⟩, ?_⟩
  · rintro ⟨_, a, rfl⟩ x (m : x ∈ V)
    change alg ρ a *ᵥ x ∈ V
    induction a using induction_linear with
    | zero => simp
    | add a b h k => simpa [add_mulVec] using add_mem h k
    | single g c => simpa [smul_mulVec] using V.smul_mem c (h g x m)
  · rintro ⟨W, rfl⟩ g x m
    exact W.smul_mem ⟨ρ g, .single g 1, by simp⟩ m

theorem GaussianFoundations.SlidingFunctions.Systems.isSemisimple_iff_module : IsSemisimple ρ ↔ IsSemisimpleModule (alg ρ).range (Fin r → K) := by
  simp [IsSemisimple, isStable_iff, isSemisimpleModule_iff, complementedLattice_iff]

variable {ρ}

theorem GaussianFoundations.SlidingFunctions.IsIrreducible.semisimple (h : IsIrreducible ρ) : IsSemisimple ρ := fun V s =>
  (h.2 V s).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, by simp [IsStable], e ▸ isCompl_top_bot⟩

theorem GaussianFoundations.SlidingFunctions.Systems.isSemisimple_iff [CharZero K] : IsSemisimple ρ ↔ Tight ρ := by
  let π := (alg ρ).rangeRestrict
  simp only [isSemisimple_iff_module, Tight, entry_alg_eq_zero]
  refine ⟨fun h a k => ?_, fun h => ?_⟩
  · have : π a ∈ Ring.jacobson _ := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, (alg ρ).rangeRestrict_surjective.forall]
      intro b
      have : IsNilpotent (π b * π a) := (k b).imp fun j e => Subtype.ext (by simpa using! e)
      exact this.isUnit_add_one.exists_left_inv.imp fun z e => by simpa [mul_add, mul_assoc, sub_eq_zero] using e
    exact ext_iff_mulVec.2 fun x => by simpa using! Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator _ (Fin r → K) this) x
  · have : IsArtinianRing (alg ρ).range := .of_finite K _
    have : IsSemisimpleRing (alg ρ).range := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 <| eq_bot_iff.2 <|
      (alg ρ).rangeRestrict_surjective.forall.2 fun a m => Subtype.ext <| h a fun b =>
        (IsSemiprimaryRing.isNilpotent (R := (alg ρ).range)).imp fun j e => by
          simpa using! congrArg Subtype.val (Ideal.mem_bot.1 (e.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ (π b) m) j)))
    infer_instance

theorem GaussianFoundations.SlidingFunctions.Systems.alg_surjective [IsAlgClosed K] (h : IsIrreducible ρ) : Function.Surjective (alg ρ) := fun A => by
  classical
  have : Nonempty (Fin r) := ⟨0, h.1⟩
  have : IsSimpleModule (alg ρ).range (Fin r → K) := (isSimpleModule_iff ..).2 ⟨fun W => by simpa using h.2 _ ((isStable_iff ρ).2 ⟨W, rfl⟩)⟩
  obtain ⟨⟨_, a, rfl⟩, e⟩ := jacobson_density (R := (alg ρ).range) (M := Fin r → K) ⟨A.mulVecLin.toAddHom,
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2.forall.2 fun c x => A.mulVec_smul c x⟩ (Finset.univ.image (Pi.single · 1))
  exact ⟨a, ext_of_mulVec_single fun i => (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm⟩

end

theorem GaussianFoundations.SlidingFunctions.Systems.exists_corner (ρ : H →* Matrix n n K) {P : Matrix n n K} (i : P * P = P) (h : ∀ g g', P * ρ g * P * ρ g' * P = P * ρ g * ρ g' * P) :
    ∃ (d : ℕ) (π : H →* Matrix (Fin d) (Fin d) K), char π = entry ρ P ∧ (d = 0 → P = 0) := by
  obtain ⟨d, A, B, rfl, e⟩ : ∃ (d : ℕ) (A : Matrix n (Fin d) K) (B : Matrix (Fin d) n K), A * B = P ∧ B * A = 1 := by
    let V := P.toLin'.range; let e := (finBasis K V).equivFun
    refine ⟨_, (V.subtype ∘ₗ e.symm.toLinearMap).toMatrix', (e.toLinearMap ∘ₗ P.toLin'.rangeRestrict).toMatrix', ?_, ?_⟩ <;>
      refine toLin'.injective (LinearMap.ext fun x => ?_)
    · simp only [toLin'_mul, toLin'_toMatrix']; exact congrArg Subtype.val (e.symm_apply_apply _)
    · obtain ⟨⟨_, x, rfl⟩, rfl⟩ := e.surjective x
      simp only [toLin'_mul, toLin'_toMatrix', toLin'_one]
      exact congrArg e (Subtype.ext (by simpa using congrArg (· *ᵥ x) i))
  have c {m : Type} (X : Matrix (Fin d) m K) : B * (A * X) = X := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  refine ⟨d, ⟨⟨fun g => B * ρ g * A, by simpa⟩, fun g g' => ?_⟩, char_eq (fun _ => entry_of_notMem _ _) fun g => ?_, ?_⟩
  · simpa [Matrix.mul_assoc, c, e] using congrArg (B * · * A) (h g g').symm
  · simp [Matrix.mul_assoc, trace_mul_comm B]
  · rintro rfl; ext; simp

theorem GaussianFoundations.SlidingFunctions.Systems.exists_projection {V W : Submodule K (n → K)} (c : IsCompl V W) :
    ∃ P : Matrix n n K, (∀ x, P *ᵥ x ∈ V) ∧ (∀ x ∈ V, P *ᵥ x = x) ∧ ∀ x ∈ W, P *ᵥ x = 0 := ⟨(V.projection W c).toMatrix', by simp⟩

variable [CharZero K]

theorem GaussianFoundations.SlidingFunctions.Systems.IsChar.induction {Q : (G → K) → Prop} (h : IsChar H f) (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x + y))
    (irr : ∀ d (ρ : H →* Matrix (Fin d) (Fin d) K), IsIrreducible ρ → Q (char ρ)) : Q f := by
  obtain ⟨d, ρ, rfl⟩ := h
  induction d using Nat.strong_induction_on with | _ d ih
  obtain rfl | pos := d.eq_zero_or_pos
  · rwa [char_eq (f := 0) (by simp) (by simp)]
  by_contra no
  refine no (irr d ρ ⟨pos, fun V s => by_contra fun ne => no ?_⟩)
  obtain ⟨P, a, b, -⟩ := exists_projection V.exists_isCompl.choose_spec
  have k g : P * (ρ g * P) = ρ g * P := ext_iff_mulVec.2 fun x => by simpa using b _ (s g _ (a x))
  have i : P * P = P := by simpa using k 1
  have k' g : (1 - P) * ρ g * (1 - P) = (1 - P) * ρ g := by simp [mul_sub, sub_mul, mul_assoc, k]
  obtain ⟨d₁, π₁, e₁, z₁⟩ := exists_corner ρ i fun g g' => by simp only [mul_assoc]; rw [k g']
  obtain ⟨d₂, π₂, e₂, z₂⟩ := exists_corner ρ (P := 1 - P) (by simpa using k' 1) (by simp [k'])
  have e : char ρ = char π₁ + char π₂ := by simp [e₁, e₂]
  have : (d : K) = d₁ + d₂ := by simpa [char_one] using congrFun e 1
  norm_cast at this
  have : d₁ ≠ 0 := fun z => ne (.inl (eq_bot_iff.2 fun x m => by simpa [z₁ z] using (b x m).symm))
  have : d₂ ≠ 0 := fun z => ne (.inr (eq_top_iff.2 fun x _ => by simpa [← sub_eq_zero.1 (z₂ z)] using a x))
  exact e ▸ add _ _ (ih _ (by omega) _) (ih _ (by omega) _)

theorem GaussianFoundations.SlidingFunctions.Systems.IsChar.exists_tight (h : IsChar H f) : ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), Tight ρ ∧ char ρ = f := by
  refine h.induction (Q := fun f => ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), Tight ρ ∧ char ρ = f)
    ⟨0, 1, fun _ _ => Subsingleton.elim .., char_eq (by simp) (by simp)⟩ ?_ fun d ρ i => ⟨d, ρ, isSemisimple_iff.1 i.semisimple, rfl⟩
  rintro _ _ ⟨d, ρ, t, rfl⟩ ⟨d', ρ', t', rfl⟩
  let π : H →* Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') K := ⟨⟨fun g => fromBlocks (ρ g) 0 0 (ρ' g), by simp⟩, by simp [fromBlocks_multiply]⟩
  have e a : alg π a = fromBlocks (alg ρ a) 0 0 (alg ρ' a) := by
    induction a using induction_linear <;> simp [fromBlocks_add, fromBlocks_smul, *]; simp [π, fromBlocks_smul]
  have z a : alg π a = 0 ↔ alg ρ a = 0 ∧ alg ρ' a = 0 := by rw [e, ← fromBlocks_zero, fromBlocks_inj]; simp
  refine ⟨_, resize π finSumFinEquiv, (tight_resize ..).2 ?_, (char_resize ..).trans (char_eq (by simp +contextual [char]) (by simp [π, trace]))⟩
  simp only [Tight, entry_alg_eq_zero, z] at t t' ⊢
  exact fun a k => ⟨t a fun b => (k b).imp fun _ => And.left, t' a fun b => (k b).imp fun _ => And.right⟩

end
end
end

-- SlidingFunctions/Systems/Characters.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
open scoped Classical
variable {G K : Type} [Group G] [Field K] {H H' : Subgroup G} {d r : ℕ}

section
variable {f x : G → K} {a : K[H]}

theorem IsChar.shift_eq_smul [CharZero K] (h : IsChar H f) {c : K} (e : shift a f = c • f) (m : x ∈ translates H f) : shift a x = c • x := by
  obtain ⟨_, ρ, t, rfl⟩ := h.exists_tight
  obtain ⟨b, rfl⟩ := Systems.mem_translates.1 m
  have : alg ρ a = c • 1 := by simpa [sub_eq_zero] using t (a - c • 1) (by simp [← shift_char, e])
  rw [shift_char, shift_entry, this]; simp

theorem IsChar.shift_eq_zero [CharZero K] (h : IsChar H f) (e : shift a f = 0) (m : x ∈ translates H f) : shift a x = 0 := by
  simpa using h.shift_eq_smul (c := 0) (by simpa) m

theorem unit_mul_mem (o : ∀ σ ∉ H, f σ = 0) (m : x ∈ translates H' f) : unit H * x ∈ translates H f := by
  refine (translates_le (V := (translates H f).comap (.mulLeft K (unit H)))).2 (fun g _ => ?_) m
  change unit H * _ ∈ translates H f
  by_cases k : g ∈ H
  · rw [unit_mul fun σ n => o _ (mt (H.mul_mem_cancel_right k).1 n)]; exact translate_mem f k
  · convert zero_mem (translates H f)
    ext σ; by_cases i : σ ∈ H <;> simp [i, o, H.mul_mem_cancel_left, k]

theorem translates_equiv (o : ∀ σ ∉ H, f σ = 0) (l : H ≤ H') (i : H.relIndex H' ≠ 0) :
    Nonempty ((reps H H' → translates H f) ≃ₗ[K] translates H' f) := by
  let Φ : (reps H H' → translates H f) →ₗ[K] G → K := ∑ g, LinearMap.funLeft K K (· * g.1) ∘ₗ (translates H f).subtype ∘ₗ .proj g
  refine ⟨(LinearEquiv.ofInjective Φ ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (.ofEq _ _ (le_antisymm ?_ (translates_le.2 fun τ m => ?_)))⟩
  · ext g σ
    refine (em (σ ∈ H)).elim (fun m => ?_) (eq_zero_of_mem_translates (x g).2 o)
    have : ∑ a, (x a).1 (σ * (g.1⁻¹ * a)) = 0 := by simpa [Φ, mul_assoc] using congrFun e (σ * g.1⁻¹)
    rw [Fintype.sum_eq_single g fun a ne => eq_zero_of_mem_translates (x a).2 o fun k => ne (Subtype.ext
      ((existsUnique_reps i (mem_of_mem_reps a.2)).unique ⟨a.2, by simp⟩ ⟨g.2, (H.mul_mem_cancel_left m).1 k⟩))] at this
    simpa using this
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.sum_apply]
    exact sum_mem fun g _ => translate_mem_of_mem (translates_mono l (x g).2) (mem_of_mem_reps g.2)
  · obtain ⟨g, ⟨a, b⟩, -⟩ := existsUnique_reps i m
    refine ⟨Pi.single ⟨g, a⟩ ⟨_, translate_mem f b⟩, ?_⟩
    rw [LinearMap.sum_apply, Fintype.sum_eq_single ⟨g, a⟩ fun _ ne => by simp [ne]]
    ext; simp

def spread (a : K[H]) : G →₀ K := a.coeff.embDomain (.subtype _)

theorem support_spread : ↑(spread a).support ⊆ (H : Set G) := by simp +contextual [spread, subset_def]

theorem convolve_spread (h : x ∈ classes K H) : convolve (spread a) x = shift a x := by
  ext; simp [convolve, spread, shift_apply, Finsupp.sum_embDomain, h.2]

end

variable {ρ : H →* Matrix (Fin d) (Fin d) ℂ} {π : H →* Matrix (Fin r) (Fin r) ℂ} {f u : G → ℂ}

private theorem factor {A B C : Type} [Ring A] [Ring B] [Ring C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] C)
    (s : Function.Surjective f) (h : ∀ a, f a = 0 → g a = 0) : ∃ φ : B →ₐ[ℂ] C, ∀ a, φ (f a) = g a :=
  ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g h).comp (Ideal.quotientKerAlgEquivOfSurjective s).symm.toAlgHom, fun _ => by simp; rfl⟩

theorem exists_alg_eq_one (h : IsIrreducible ρ) (k : IsIrreducible π) (ne : char π ≠ char ρ) : ∃ a, alg ρ a = 1 ∧ alg π a = 0 := by
  obtain ⟨a, z, n⟩ : ∃ a, alg π a = 0 ∧ alg ρ a ≠ 0 := by
    contrapose! ne
    have : Nonempty (Fin d) := ⟨0, h.1⟩
    have : Nonempty (Fin r) := ⟨0, k.1⟩
    obtain ⟨φ, e⟩ : ∃ φ : _ →ₐ[ℂ] _, ∀ a, φ (alg π a) = alg ρ a := factor _ _ (alg_surjective k) ne
    refine char_eq (fun _ => char_of_notMem _) fun g => ?_
    rw [← Matrix.trace_map (AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, (alg_surjective h).forall.2 fun a => ⟨_, e a⟩⟩) (π g)]
    simpa [-Matrix.trace_map] using! congrArg trace (e (.single g 1))
  obtain ⟨i, j, n⟩ : ∃ i j, alg ρ a i j ≠ 0 := by simpa [← Matrix.ext_iff] using n
  choose b e using alg_surjective h
  exact ⟨∑ t, b (.single t i (alg ρ a i j)⁻¹) * a * b (.single j t 1), by simp [e, n, sum_single_one], by simp [z]⟩

theorem exists_alg_eq (h : IsIrreducible ρ) (A) (s : Finset (G → ℂ)) : ∃ a, alg ρ a = A ∧ ∀ u ∈ s, IsIrr H u → u ≠ char ρ → shift a u = 0 := by
  induction s using Finset.induction with
  | empty => simpa using alg_surjective h A
  | insert u s _ ih =>
    obtain ⟨a, e, z⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases c : IsIrr H u ∧ u ≠ char ρ
    · obtain ⟨⟨_, π, k, rfl⟩, ne⟩ := c
      obtain ⟨b, o, y⟩ := exists_alg_eq_one h k ne
      exact ⟨b * a, by simp [o, e], fun _ _ => by rw [shift_char]; simp [y], by simp +contextual [z]⟩
    · exact ⟨a, e, by tauto, z⟩

theorem shift_sum {s : Multiset (G → ℂ)} {a : ℂ[H]} (z : ∀ v ∈ s, v ≠ u → shift a v = 0) : shift a s.sum = s.count u • shift a u := by
  rw [map_multiset_sum, Multiset.sum_map_eq_nsmul_single u fun v n m => z v m n]

theorem IsIrr.exists_shift (h : IsIrr H u) (s : Multiset (G → ℂ)) : ∃ a : ℂ[H], shift a u = u ∧ ∀ v ∈ s, IsIrr H v → v ≠ u → shift a v = 0 := by
  obtain ⟨_, ρ, i, rfl⟩ := h
  obtain ⟨a, e, z⟩ := exists_alg_eq i 1 s.toFinset
  exact ⟨a, by simp [shift_char, e], by simpa using z⟩

namespace Proof

theorem pieces_sum {s : Multiset _} (h : ∀ u ∈ s, IsIrr H u) : pieces H s.sum = s := by
  have e : (pieces H s.sum).sum = s.sum := by rw [pieces, dite_eq_left ⟨s, h, rfl⟩]; generalize_proofs k; exact k.choose_spec.2
  ext u
  by_cases i : IsIrr H u
  · obtain ⟨a, o, z⟩ := i.exists_shift (s + pieces H s.sum)
    have := congrArg (shift a) e
    rw [shift_sum fun v m => z v (by simp [m]) (isIrr_of_mem m), shift_sum fun v m => z v (by simp [m]) (h v m), o] at this
    simpa [i.one_ne_zero] using congrFun this 1
  · rw [Multiset.count_eq_zero.2 (mt (h u) i), Multiset.count_eq_zero.2 (mt isIrr_of_mem i)]

theorem sum_pieces (h : IsChar H f) : (pieces H f).sum = f := by
  obtain ⟨s, i, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure (h.induction (Q := (· ∈ AddSubmonoid.closure {u | IsIrr H u})) (zero_mem _)
    (fun _ _ => add_mem) fun d ρ i => AddSubmonoid.subset_closure ⟨d, ρ, i, rfl⟩)
  rw [pieces_sum i]

theorem exists_alg (h : IsChar H f) (i : IsIrreducible ρ) (A) : ∃ a, alg ρ a = A ∧ shift a f = (mult H f (char ρ) : ℂ) • entry ρ A := by
  obtain ⟨a, rfl, z⟩ := exists_alg_eq i A (parts H f)
  refine ⟨a, rfl, ?_⟩
  rw [← shift_char, Nat.cast_smul_eq_nsmul, mult, ← shift_sum fun v m => z v (mem_parts.2 m) (isIrr_of_mem m), sum_pieces h]

theorem mem_pieces_iff (h : IsChar H f) (l : H ≤ H') : u ∈ pieces H f ↔ IsIrr H u ∧ u ∈ translates H' f := by
  rw [← and_iff_right_of_imp isIrr_of_mem]
  refine and_congr_right fun k => ?_
  obtain ⟨_, ρ, i, rfl⟩ := id k
  obtain ⟨a, o, e⟩ := exists_alg h i 1
  refine ⟨fun m => translates_mono l ?_, fun m => by_contra fun n => k.ne_zero ?_⟩
  · rw [entry_one] at e
    exact (Submodule.smul_mem_iff _ (mod_cast (mult_pos.2 m).ne')).1 (mem_translates.2 ⟨a, e⟩)
  · simpa [k.isChar.unit_mul, shift_char, o] using h.shift_eq_zero (e.trans (by simp [mult_eq_zero.2 n])) (unit_mul_mem (fun _ => h.eq_zero) m)

theorem translates_eq (h : IsChar H f) (l : H ≤ H') : translates H' f = ⨆ u ∈ pieces H f, translates H' u := by
  refine le_antisymm (translates_le.2 fun g m => ?_) (iSup₂_le fun u m => translates_le_of_mem ((mem_pieces_iff h l).1 m).2)
  have := multiset_sum_mem (S := (⨆ u ∈ pieces H f, translates H' u).comap (LinearMap.funLeft ℂ ℂ (· * g))) (pieces H f)
    fun u k => le_iSup₂ (f := fun u _ => translates H' u) u k (translate_mem u m)
  rwa [sum_pieces h] at this

theorem exists_smul (h : IsChar H f) {a : ℂ[H]} (c : shift a f ∈ classes ℂ H) (m : u ∈ pieces H f) : ∃ z : ℂ, shift a u = z • u := by
  have z (b : ℂ[H]) : shift (b * a - a * b) f = 0 := by
    obtain ⟨_, ρ, rfl⟩ := h
    rw [shift_char] at c ⊢
    simp only [map_sub, sub_eq_zero, map_mul]
    induction b using induction_linear with
    | zero => simp
    | add _ _ h k => simp [add_mul, mul_add, h, k]
    | single g z =>
      refine entry_eq ρ (fun _ => entry_of_notMem ρ _) fun σ => ?_
      have := c.2 g g.2 σ
      simp only [← H.coe_mul, entry_coe, map_mul, mul_assoc, trace_mul_comm (ρ g)] at this
      simp [this]
  obtain ⟨⟨_, ρ, i, rfl⟩, t⟩ := (mem_pieces_iff h le_rfl).1 m
  obtain ⟨c, e⟩ := (Algebra.IsCentral.mem_center_iff ℂ (x := alg ρ a)).1 <| Subalgebra.mem_center_iff.2 <| (alg_surjective i).forall.2 fun b => by
    have := isSemisimple_iff.1 i.semisimple _ (shift_char ρ _ ▸ h.shift_eq_zero (z b) t)
    rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
  exact ⟨c, by simp [shift_char, e, Algebra.algebraMap_eq_smul_one]⟩

theorem finrank_sup (s : Finset (G → ℂ)) (h : ∀ u ∈ s, IsIrr H u) :
    FiniteDimensional ℂ ↥(s.sup (translates H)) ∧ finrank ℂ ↥(s.sup (translates H)) = ∑ u ∈ s, dim u ^ 2 := by
  induction s using Finset.induction with
  | empty => exact ⟨finiteDimensional_bot .., finrank_bot ..⟩
  | insert u s n ih =>
    obtain ⟨k, h⟩ := Finset.forall_mem_insert .. |>.1 h
    obtain ⟨_, ih⟩ := ih h
    obtain ⟨a, o, z⟩ := k.exists_shift s.1
    have dis : translates H u ⊓ s.sup (translates H) = ⊥ := eq_bot_iff.2 fun x ⟨i, j⟩ => by
      simpa [k.isChar.shift_eq_smul (o.trans (one_smul ..).symm) i] using
        Finset.sup_le (a := (shift a).ker) (fun v m _ => (h v m).isChar.shift_eq_zero (z v m (h v m) (ne_of_mem_of_not_mem m n))) j
    obtain ⟨d, ρ, i, rfl⟩ := k
    have e := (LinearEquiv.ofInjective (entry ρ) ((injective_iff_map_eq_zero _).2 ((alg_surjective i).forall.2 (isSemisimple_iff.1 i.semisimple)))).trans
      (.ofEq _ (translates H (char ρ)) (by ext; simp [mem_translates, shift_char, (alg_surjective i).exists]))
    have := e.finiteDimensional
    have := Submodule.finrank_sup_add_finrank_inf_eq (translates H (char ρ)) (s.sup (translates H))
    rw [dis, ← e.finrank_eq, ih] at this
    rw [Finset.sup_insert]
    exact ⟨inferInstance, by simpa [n, sq, finrank_matrix] using this⟩

theorem mem_pieces_iff_hom (i : IsIrreducible ρ) (s : IsSemisimple π) :
    char ρ ∈ pieces H (char π) ↔ ∃ A : Matrix (Fin r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, π σ * A = A * ρ σ := by
  choose a o e using exists_alg (isChar_char π) i
  simp only [shift_char] at e
  have t := isSemisimple_iff.1 s
  refine ⟨fun m => ?_, fun ⟨A, n, c⟩ => by_contra fun m => n ?_⟩
  · have : NeZero d := ⟨i.1.ne'⟩
    obtain ⟨j, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (alg π (a (.single 0 0 1))).trace ≠ 0 by
      have := congrFun (e (.single 0 0 1)) (1 : H)
      simp only [Pi.smul_apply, entry_coe, map_one, one_mul] at this
      simpa [this, mult_eq_zero])
    refine ⟨.of fun x y => alg π (a (.single y 0 1)) x j, fun z => n (congrFun₂ z j 0), fun σ => ?_⟩
    ext x y
    have := t (.single σ 1 * a (.single y 0 1) - ∑ z, ρ σ z y • a (.single z 0 1)) (by
      simp only [map_sub, map_mul, map_sum, map_smul, ← shift_entry, e, sub_eq_zero, smul_comm (ρ σ _ y), ← Finset.smul_sum]
      simp only [shift_entry, ← map_smul, ← map_sum]
      congr 2; ext; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and])
    simpa [Matrix.mul_apply, Matrix.sum_apply, sub_eq_zero, mul_comm (ρ σ _ y)] using congrFun₂ this x j
  · have k b : alg π b * A = A * alg ρ b := by
      induction b using induction_linear with
      | zero => simp
      | add _ _ h k => simp [Matrix.add_mul, Matrix.mul_add, h, k]
      | single => simp [c]
    simpa [o, t (a 1) (by simp [e, mult_eq_zero.2 m])] using (k (a 1)).symm

end Proof

instance characters : Characters G where
  sum_pieces := Proof.sum_pieces
  pieces_sum := Proof.pieces_sum
  independent H := linearIndepOn_iff'.2 fun s c i e u m => by
    obtain ⟨a, o, z⟩ := IsIrr.exists_shift (i m) s.1
    have := congrArg (shift a) e
    rw [map_sum, Finset.sum_eq_single_of_mem u m fun v m n => by simp [z v m (i m) n]] at this
    simpa [o, IsIrr.ne_zero (i m)] using this
  separate {H _ ρ} A s i := by
    obtain ⟨a, rfl, z⟩ := exists_alg_eq i A s
    exact ⟨spread a, support_spread, (convolve_spread (isChar_char ρ).mem_classes).trans (shift_char ..),
      fun u m k n => (convolve_spread k.isChar.mem_classes).trans (z u m k n)⟩
  span_eq_top i := Submodule.eq_top_iff'.2 <| (alg_surjective i).forall.2 fun a => by
    rw [alg, lift_apply]; exact sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  mem_pieces_iff_hom := Proof.mem_pieces_iff_hom
  mem_translates_char s := ⟨fun m => let ⟨_, e⟩ := mem_translates.1 m; ⟨_, e.symm.trans (shift_char ..)⟩, fun ⟨A, e⟩ => e ▸ tight_iff.1 (isSemisimple_iff.1 s) A⟩
  mem_pieces_iff := Proof.mem_pieces_iff
  translates_eq := Proof.translates_eq
  inf_classes {H H' f} h l := by
    refine le_antisymm (fun x ⟨m, c⟩ => ?_) (Submodule.span_le.2 fun u m =>
      have ⟨i, t⟩ := (Proof.mem_pieces_iff h l).1 (mem_parts.1 m); ⟨t, i.isChar.mem_classes⟩)
    obtain ⟨a, rfl⟩ := mem_translates.1 (unit_mul c.1 ▸ unit_mul_mem (fun _ => h.eq_zero) m)
    have := multiset_sum_mem (S := (Submodule.span ℂ ↑(parts H f)).comap (shift a)) (pieces H f) fun u m => by
      obtain ⟨z, e⟩ := Proof.exists_smul h c m
      rw [Submodule.mem_comap, e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_parts.2 m))
    rwa [Proof.sum_pieces h] at this
  finrank_translates {H H' f} h l i := by
    obtain ⟨e⟩ := translates_equiv (fun _ => h.eq_zero) l i
    have := Proof.finrank_sup (parts H f) fun _ m => isIrr_of_mem (mem_parts.1 m)
    rw [show (parts H f).sup (translates H) = translates H f by simp [Finset.sup_eq_iSup, Proof.translates_eq h]] at this
    obtain ⟨_, k⟩ := this
    exact ⟨e.finiteDimensional, by simp [← e.finrank_eq, finrank_pi_fintype, k, card_reps i]⟩

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/Packets/Clifford.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Systems Set Matrix
variable {G : Type} [Group G] {N : Subgroup G} {g : G} {f u x : G → ℂ} {d : ℕ} {ρ : N →* Matrix (Fin d) (Fin d) ℂ}

theorem exists_scalar (h : IsIrreducible ρ) {A} (comm : ∀ g, Commute (ρ g) A) : ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, rfl⟩ := mem_range_scalar_of_commute_single (M := A) fun i j _ =>
    Commute.span_left (R := ℂ) (forall_mem_range.2 comm) _ (by simp [Characters.span_eq_top h])
  exact ⟨c, (smul_one_eq_diagonal c).symm⟩

theorem span_pi {I : Type} [Fintype I] {n : I → ℕ} {ρ : ∀ i, N →* Matrix (Fin (n i)) (Fin (n i)) ℂ} (irr : ∀ i, IsIrreducible (ρ i))
    (inj : Function.Injective fun i => char (ρ i)) : Submodule.span ℂ (range fun g i => ρ i g) = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun A => Finset.univ_sum_single A ▸ sum_mem fun i _ => ?_
  obtain ⟨a, e, zero⟩ := exists_alg_eq (irr i) (A i) (.image (fun i => char (ρ i)) .univ)
  convert Submodule.sum_smul_mem _ (t := a.coeff.support) a.coeff fun g _ => Submodule.subset_span (R := ℂ) (mem_range_self (f := fun g i => ρ i g) g) using 1
  refine funext fun j => .trans (b := alg (ρ j) a) ?_ (by simp [alg, MonoidAlgebra.lift_apply, Finsupp.sum])
  obtain rfl | ne := eq_or_ne j i
  · simp [e]
  rw [Pi.single_eq_of_ne ne, isSemisimple_iff.1 (irr j).semisimple a ((shift_char ..).symm.trans (zero _ (by simp) ⟨_, _, irr j, rfl⟩ (inj.ne ne)))]

theorem entry_inj (h : IsIrreducible ρ) : Function.Injective (entry ρ) := (injective_iff_map_eq_zero _).2 <|
  (alg_surjective h).forall.2 (isSemisimple_iff.1 h.semisimple)

def Twisted (N : Subgroup G) (g : G) (x : G → ℂ) : Prop := ∀ y ∈ N, ∀ σ, x (y * σ) = x (σ * (g⁻¹ * y * g))

def conjugationStabilizer₂ (x : G → ℂ) : Subgroup G where
  carrier := {g | ∀ σ, x (g * σ) = x (σ * g)}
  one_mem' := by simp
  mul_mem' h k σ := by rw [mul_assoc, h, mul_assoc, k, mul_assoc]
  inv_mem' {g} h σ := by simpa [mul_assoc] using (h (g⁻¹ * σ * g⁻¹)).symm

variable [normal : N.Normal]

theorem mem_conj (g σ : G) : σ ∈ N ↔ g⁻¹ * σ * g ∈ N := by rw [normal.mem_comm_iff, mul_inv_cancel_left]

theorem entry_twist (A) (y : N) (σ) :
    entry ρ (A * ρ y - ρ (conjHom (mem_conj g) y) * A) σ = entry ρ A (y * σ) - entry ρ A (σ * (g⁻¹ * y * g)) := by
  by_cases m : σ ∈ N
  · lift σ to N using m
    refine .trans ?_ (let hCongr1 := entry_coe ρ A (y * σ); let hCongr2 := entry_coe ρ A (σ * conjHom (mem_conj g) y); congr(($hCongr1) - ($hCongr2))).symm
    simp [mul_assoc, mul_sub, trace_mul_comm (ρ y)]
  · simp [entry_of_notMem, m, N.mul_mem_cancel_left y.2, N.mul_mem_cancel_right ((mem_conj g _).1 y.2)]

theorem twisted_entry (h : IsIrreducible ρ) {A} : Twisted N g (entry ρ A) ↔ ∀ y, A * ρ y = ρ (conjHom (mem_conj g) y) * A :=
  Subtype.forall'.trans <| forall_congr' fun y => by
    rw [← sub_eq_zero, ← map_eq_zero_iff _ (entry_inj h)]
    simp only [funext_iff, entry_twist, Pi.zero_apply, sub_eq_zero]

theorem exists_twisted (h : IsIrr N u) (e : conjugate g u = u) : ∃ x ∈ translates N u, Twisted N g x ∧ x ≠ 0 := by
  obtain ⟨d, ρ, irr, rfl⟩ := id h
  have irr' : IsIrreducible (ρ.comp (conjHom (mem_conj g))) := ⟨irr.1, fun V s => irr.2 V fun y => by
    simpa [conjHom, mul_assoc] using s (conjHom (mem_conj g⁻¹) y)⟩
  obtain ⟨A, ne, comm⟩ := (Characters.mem_pieces_iff_hom irr irr'.semisimple).1 (by simp [char_conjHom, e, h.pieces_eq])
  exact ⟨entry ρ A, (Characters.mem_translates_char irr.semisimple).2 ⟨A, rfl⟩, (twisted_entry irr).2 fun y => (comm y).symm,
    (map_ne_zero_iff _ (entry_inj irr)).2 ne⟩

theorem Twisted.unique (t : Twisted N g x) (h : IsIrr N u) (m : x ∈ translates N u) (ne : x ≠ 0) :
    conjugate g u = u ∧ ∀ y ∈ translates N u, Twisted N g y → ∃ c : ℂ, y = c • x := by
  obtain ⟨d, ρ, irr, rfl⟩ := h
  obtain ⟨A, rfl : x = entry ρ A⟩ := (Characters.mem_translates_char irr.semisimple).1 m
  rw [twisted_entry irr] at t
  have ker := (irr.2 (toLin' A).ker fun y v (e : A *ᵥ v = 0) => show A *ᵥ _ = 0 by rw [mulVec_mulVec, t, ← mulVec_mulVec, e, mulVec_zero]).resolve_right
    fun e => ne (by simp [show A = 0 by simpa using e])
  obtain ⟨A, rfl⟩ := (mulVec_injective_iff_isUnit (A := A)).1 (LinearMap.ker_eq_bot.1 ker)
  have e (y) := (Units.eq_mul_inv_iff_mul_eq A).2 (t y).symm
  refine ⟨(char_conjHom (mem_conj g) ρ).symm.trans (char_eq (fun _ => char_of_notMem _) fun y => ?_), fun y m t => ?_⟩
  · rw [Function.comp, e, trace_units_conj, char_coe]
  obtain ⟨B, rfl : y = entry ρ B⟩ := (Characters.mem_translates_char irr.semisimple).1 m
  obtain ⟨c, e⟩ := exists_scalar irr (A := A⁻¹.1 * B) fun y => by
    simp only [commute_iff_eq, mul_assoc, (twisted_entry irr).1 t, e, Units.inv_mul_cancel_left]
  exact ⟨c, by simp [(Units.inv_mul_eq_iff_eq_mul A).1 e]⟩

theorem Twisted.mem_span (t : Twisted N g x) (h : IsChar N f) (m : x ∈ translates N f) :
    x ∈ Submodule.span ℂ {x | ∃ u ∈ pieces N f, x ∈ translates N u ∧ Twisted N g x} := by
  choose n ρ irr eq using fun u : parts N f => isIrr_of_mem (mem_parts.1 u.2)
  obtain ⟨y, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun u : parts N f => translates N u.1) x).1
    (by simpa [iSup_subtype, Characters.translates_eq h le_rfl] using m)
  choose A e using fun u => (Characters.mem_translates_char (x := (y u).1) (irr u).semisimple).1 (by rw [eq]; exact (y u).2)
  replace e (u) : y u = entry (ρ u) (A u) := e u
  refine sum_mem fun u _ => Submodule.subset_span ⟨u, mem_parts.1 u.2, (y u).2, ?_⟩
  rw [e, twisted_entry (irr u)]
  intro z
  let B (u) := A u * ρ u z - ρ u (conjHom (mem_conj g) z) * A u
  have zero : ∑ u, traceLinearMap _ ℂ ℂ ∘ₗ .mulRight ℂ (B u) ∘ₗ LinearMap.proj (φ := fun u => Matrix (Fin (n u)) (Fin (n u)) ℂ) u = 0 :=
    LinearMap.ext_on_range (span_pi irr (by simp [eq])) fun σ => by
      have := sub_eq_zero.2 (t z z.2 σ)
      simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, e, ← entry_twist, entry_coe] at this
      simpa [B] using this
  classical
  refine sub_eq_zero.1 (ext_iff_trace_mul_left.2 fun M => ?_)
  have := congr($zero (Pi.single u M))
  rw [LinearMap.sum_apply, Fintype.sum_eq_single u (by simp +contextual)] at this
  simpa using this

omit normal in
theorem unit_congr {G' : Type} [Group G'] {N' : Subgroup G'} {σ τ} (h : σ ∈ N ↔ τ ∈ N') : (unit N σ : ℂ) = unit N' τ := by
  by_cases m : τ ∈ N' <;> simp [m, h]

theorem twisted_coset (h : N ≤ conjugationStabilizer₂ x) (g) : Twisted N g (unit N * fun σ => x (σ * g⁻¹)) := fun y i σ => by
  simp only [Pi.mul_apply, unit_congr (N.mul_mem_cancel_left i), unit_congr (N.mul_mem_cancel_right ((mem_conj g y).1 i))]
  simp [mul_assoc, h i _]

theorem mem_of_cosets [N.FiniteIndex] {H} {V : Submodule ℂ (G → ℂ)} (le : N ≤ H) (c : IsChar N f) (m : x ∈ translates H f) (cls : x ∈ classes ℂ H)
    (h : ∀ g ∈ H, ∀ u ∈ pieces N f, ∀ y ∈ translates N u, Twisted N g y → (fun σ => y (σ * g)) ∈ V) : x ∈ V := by
  have coset (g) (i : g ∈ H) := (Submodule.span_le (p := V.comap (.funLeft ℂ ℂ (· * g)))).2 (by exact fun y ⟨u, a, b, t⟩ => h g i u a y b t) <|
    (twisted_coset (fun y m => cls.2 y (le m)) g).mem_span c (unit_mul_mem (fun _ => c.eq_zero) (translate_mem_of_mem m (inv_mem i)))
  convert V.sum_mem (t := reps N H) fun g i => coset g⁻¹ (inv_mem (mem_of_mem_reps i)) using 1
  ext σ
  simp only [Finset.sum_apply, LinearMap.funLeft_apply, Pi.mul_apply, inv_inv, inv_mul_cancel_right]
  by_cases i : σ ∈ H; swap
  · simp [cls.1 σ i]
  obtain ⟨g, ⟨a, b⟩, one⟩ := existsUnique_reps (relIndex_ne_zero N _) i
  rw [Finset.sum_eq_single_of_mem g a fun y j ne => by rw [unit_of_notMem fun m => ne (one y ⟨j, normal.mem_comm m⟩), zero_mul],
    unit_of_mem (normal.mem_comm b), one_mul]

end GaussianFoundations.SlidingFunctions.Packets
end
end

-- SlidingFunctions/Systems/Products.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
open scoped Classical Kronecker
variable {G K : Type} [Group G] [Field K] [CharZero K] {H H' : Subgroup G} {d r : ℕ}

def tensor (ρ : H →* Matrix (Fin d) (Fin d) K) (π : H →* Matrix (Fin r) (Fin r) K) : H →* Matrix (Fin d × Fin r) (Fin d × Fin r) K where
  toFun g := ρ g ⊗ₖ π g
  map_one' := by simp
  map_mul' := by simp [mul_kronecker_mul]

theorem Tight.tensor {ρ : H →* Matrix (Fin d) (Fin d) K} {π : H →* Matrix (Fin r) (Fin r) K} (h : Tight ρ) (k : Tight π) (ι : K →+* ℂ) :
    Tight (tensor ρ π) := by
  rw [← tight_map _ ι, ← isSemisimple_iff] at h k
  rw [← tight_map _ ι, ← tight_resize _ finProdFinEquiv, ← isSemisimple_iff]
  refine Chevalley.semisimple _ fun i j => ?_
  convert Subalgebra.mul_mem _ (Algebra.subset_adjoin ?_ : (fun g => ι (ρ g i.divNat j.divNat)) ∈ _)
    (Algebra.subset_adjoin ?_ : (fun g => ι (π g i.modNat j.modNat)) ∈ _)
  exacts [map_mul ι .., ⟨_, _, _, _, h, rfl⟩, ⟨_, _, _, _, k, rfl⟩]

theorem Tight.normal {ρ : H' →* Matrix (Fin d) (Fin d) K} (h : Tight ρ) [H.FiniteIndex] [n : H.Normal] (l : H ≤ H') :
    Tight (ρ.comp (Subgroup.inclusion l)) := fun a z => by
  set π := ρ.comp (Subgroup.inclusion l)
  have e : alg π = (alg ρ).comp (mapDomainAlgHom K K (Subgroup.inclusion l)) := (lift K _ H).symm.injective (by ext; simp [π])
  have c (g : H') b : ∃ b', alg π b * ρ g = ρ g * alg π b' := by
    induction b using induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ h k => obtain ⟨x, h⟩ := h; obtain ⟨y, k⟩ := k; exact ⟨x + y, by simp [add_mul, mul_add, h, k]⟩
    | single s c =>
      refine ⟨.single ⟨_, n.conj_mem' _ s.2 g⟩ c, ?_⟩
      simp only [alg_single, π, MonoidHom.comp_apply, smul_mul_assoc, mul_smul_comm, ← map_mul]
      congr 2; ext; simp [mul_assoc]
  have p g (j : ℕ) : ∃ b, (ρ g * alg π a) ^ j = ρ (g ^ j) * alg π b := by
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨b, ih⟩ := ih; obtain ⟨b', k⟩ := c g b
      exact ⟨b' * a, by rw [pow_succ, ih, mul_assoc, ← mul_assoc _ (ρ g), k]; simp [pow_succ, mul_assoc]⟩
  rw [e]
  refine h _ (entry_eq _ (by simp) fun g => ?_)
  obtain ⟨j, i⟩ := Nat.exists_eq_add_one_of_ne_zero H.index_ne_zero_of_finite
  obtain ⟨b, p⟩ := p g j; obtain ⟨b', k⟩ := c g b
  obtain ⟨t, z⟩ := entry_alg_eq_zero.1 z (.single ⟨_, H.pow_index_mem g⟩ 1 * b')
  suffices IsNilpotent (ρ g * alg π a) by simpa [e] using (isNilpotent_trace_of_isNilpotent this).eq_zero
  refine ⟨(j + 1) * t, Eq.trans ?_ z⟩
  rw [pow_mul, pow_succ, p, mul_assoc, ← mul_assoc _ (ρ g), k]
  simp only [map_pow, map_mul, alg_single, one_smul]
  rw [show π _ = ρ (g ^ H.index) from rfl, i]; simp [pow_succ, mul_assoc]

theorem semisimple_of_restrict {ρ : H' →* Matrix (Fin d) (Fin d) K} [H.FiniteIndex] (l : H ≤ H') (h : IsSemisimple (ρ.comp (Subgroup.inclusion l))) :
    IsSemisimple ρ := fun V s => by
  obtain ⟨W, t, c⟩ := h V fun _ => s _
  obtain ⟨P, a, b, z⟩ := exists_projection c
  have k (g : H') (m : g.1 ∈ H) : ρ g * P = P * ρ g := ext_iff_mulVec.2 fun x => by
    obtain ⟨x, y, i, j, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 x
    simp only [← mulVec_mulVec, mulVec_add, b x i, z y j, b _ (s g x i), z (ρ g *ᵥ y) (t ⟨g, m⟩ y j), mulVec_zero, add_zero]
  let I := H' ⧸ H.subgroupOf H'
  let _ := Fintype.ofFinite I
  let F : I → Matrix _ _ K := Quotient.lift (fun g => ρ g * P * ρ g⁻¹) fun g g' m => by
    obtain ⟨u, rfl⟩ := mul_left_surjective g g'
    dsimp only
    rw [map_mul ρ g u, mul_assoc (ρ g) (ρ u), k u (by simpa using! QuotientGroup.leftRel_apply.1 m)]
    simp [mul_assoc, ← map_mul]
  have e g : (∑ i, F i) * ρ g = ρ g * ∑ i, F i := by
    rw [Finset.sum_mul, Finset.mul_sum, ← (MulAction.bijective g).sum_comp]
    exact Fintype.sum_congr _ _ (Quotient.ind fun u => by change ρ (g * u) * P * ρ (g * u)⁻¹ * _ = ρ g * (ρ u * P * ρ u⁻¹); rw [mul_assoc, ← map_mul]; simp [mul_assoc])
  have m x : (∑ i, F i) *ᵥ x ∈ V := by
    rw [sum_mulVec]; exact sum_mem (Quotient.ind fun g _ => by simpa [F, mul_assoc] using s g _ (a (ρ g⁻¹ *ᵥ x)))
  have o x (i : x ∈ V) : (∑ i, F i) *ᵥ x = (Fintype.card I : K) • x := by
    rw [sum_mulVec, Nat.cast_smul_eq_nsmul]
    refine Finset.sum_eq_card_nsmul (Quotient.ind fun g _ => ?_)
    change (ρ g * P * ρ g⁻¹) *ᵥ x = x
    rw [← mulVec_mulVec, ← mulVec_mulVec, b _ (s _ x i)]; simp [← map_mul]
  refine ⟨(∑ i, F i).toLin'.ker, fun g x (i : _ *ᵥ x = 0) => ?_, Submodule.disjoint_def.2 fun x i (j : _ *ᵥ x = 0) => by simpa [o x i] using j,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x => ⟨_, _, V.smul_mem (Fintype.card I : K)⁻¹ (m x), ?_, add_sub_cancel ..⟩⟩ <;>
    rw [LinearMap.mem_ker, toLin'_apply]
  · rw [mulVec_mulVec, e, ← mulVec_mulVec, i, mulVec_zero]
  · rw [mulVec_sub, mulVec_smul, o _ (m x)]; simp

theorem semisimple_restrict {ρ : H' →* Matrix (Fin d) (Fin d) K} [H.FiniteIndex] (l : H ≤ H') (h : IsSemisimple ρ) :
    IsSemisimple (ρ.comp (Subgroup.inclusion l)) :=
  semisimple_of_restrict H.normalCore_le (isSemisimple_iff.2 ((isSemisimple_iff.1 h).normal (H.normalCore_le.trans l)))

variable {f f' u v x : G → ℂ}

theorem Proof.translates_mul (h : IsChar H f) (k : IsChar H f') : translates H (f * f') = translates H f * translates H f' := by
  refine le_antisymm (translates_le.2 fun g m => Submodule.mul_mem_mul (translate_mem f m) (translate_mem f' m)) (Submodule.mul_le.2 fun x i y j => ?_)
  obtain ⟨_, ρ, s, rfl⟩ := h.exists_tight; obtain ⟨_, π, t, rfl⟩ := k.exists_tight
  obtain ⟨a, rfl⟩ := mem_translates.1 i; obtain ⟨b, rfl⟩ := mem_translates.1 j
  have e A B : entry (tensor ρ π) (A ⊗ₖ B) = entry ρ A * entry π B :=
    entry_eq _ (by simp +contextual [entry_of_notMem]) (by simp [tensor, ← mul_kronecker_mul, trace_kronecker])
  rw [shift_char, shift_char, ← entry_one, ← entry_one, ← e, ← e, one_kronecker_one, entry_one]
  exact tight_iff.1 (s.tensor t (.id ℂ)) _

def IsMean (H : Subgroup G) (μ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f, IsChar H f → ∀ x ∈ translates H f, ∀ g ∈ H, μ (fun σ => x (σ * g)) = μ x

theorem exists_mean (H : Subgroup G) : ∃ μ, IsMean H μ ∧ μ (unit H) ≠ 0 := by
  let V (f : {f : G → ℂ // IsChar H f}) := Submodule.span ℂ {y | ∃ x ∈ translates H f.1, ∃ g ∈ H, (fun σ => x (σ * g)) - x = y}
  have : Nonempty {f : G → ℂ // IsChar H f} := ⟨0, .zero⟩
  have mono f f' (l : pieces H f.1 ≤ pieces H f'.1) : V f ≤ V f' := Submodule.span_mono fun y ⟨x, m, e⟩ => ⟨x, by
    rw [Proof.translates_eq f.2 le_rfl] at m; rw [Proof.translates_eq f'.2 le_rfl]; exact biSup_mono (f := translates H) (fun _ => Multiset.mem_of_le l) m, e⟩
  obtain ⟨μ, n, z⟩ := Submodule.exists_le_ker_of_notMem (p := ⨆ f, V f) (v := unit H) fun m => by
    obtain ⟨⟨f, h⟩, m⟩ := (Submodule.mem_iSup_of_directed V fun f f' => ⟨⟨_, f.2.add f'.2⟩, mono _ _ (by simp [f.2.pieces_add f'.2]),
      mono _ _ (by simp [f.2.pieces_add f'.2])⟩).1 m
    obtain ⟨a, o, z⟩ := (isIrr_unit (H := H)).exists_shift (pieces H f)
    refine isIrr_unit.ne_zero (o.symm.trans ((Submodule.span_le (p := (shift a).ker)).2 ?_ m))
    rintro _ ⟨x, m, g, i, rfl⟩
    rw [Proof.translates_eq h le_rfl] at m
    refine iSup₂_le (a := (shift a ∘ₗ (.funLeft ℂ ℂ (· * g) - .id)).ker) (fun u m => translates_le.2 fun g' j => ?_) m
    change shift a ((fun σ => u (σ * g * g')) - fun σ => u (σ * g')) = 0
    obtain rfl | ne := eq_or_ne u (unit H)
    · simp [unit_apply, H.mul_mem_cancel_right, i, j]
    exact (isIrr_of_mem m).isChar.shift_eq_zero (z u m (isIrr_of_mem m) ne) (sub_mem (translate_mem_of_mem (translate_mem u j) i) (translate_mem u j))
  exact ⟨μ, fun f h x m g i => sub_eq_zero.1 ((map_sub ..).symm.trans (z (le_iSup V ⟨f, h⟩ (Submodule.subset_span ⟨x, m, g, i, rfl⟩)))), n⟩

namespace IsMean
variable {μ : (G → ℂ) →ₗ[ℂ] ℂ}

theorem shift_mul_dual (M : IsMean H μ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (π : H →* Matrix (Fin r) (Fin r) ℂ) (a b c : ℂ[H]) :
    μ (shift (a * b) (char ρ) * dual (shift c (char π))) = μ (shift b (char ρ) * dual (shift (c * a) (char π))) := by
  have add (x y : G → ℂ) : dual (x + y) = dual x + dual y := rfl
  have zero : dual (0 : G → ℂ) = 0 := rfl
  induction a using induction_linear with
  | zero => simp [zero]
  | add _ _ h k => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, add, h, k]
  | single g s =>
  induction c using induction_linear with
  | zero => simp [zero]
  | add _ _ h k => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, add, h, k]
  | single g' t =>
  have k := (isChar_char π).mem_classes.2
  have := M _ ((isChar_char ρ).mul (isChar_char π).dual) _ (Submodule.smul_mem _ (s * t) ((Proof.translates_mul (isChar_char ρ) (isChar_char π).dual).ge
    (Submodule.mul_mem_mul (mem_translates.2 ⟨b, rfl⟩) (translate_mem _ (g' * g)⁻¹.2)))) g g.2
  convert this using 2 <;> ext σ
  · rw [map_mul]; simp [dual, ← k _ g'.2, mul_assoc]; left; ring
  · simp [dual, ← k _ (mul_mem g'.2 g.2)]; ring

theorem schur (M : IsMean H μ) (h : IsIrr H u) (k : IsIrr H v) : μ (u * dual v) = if v = u then μ (unit H) else 0 := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  split_ifs with e
  · choose a o using alg_surjective i
    have s j := M.shift_mul_dual ρ ρ (a (.single ⟨0, i.1⟩ j 1)) 1 (a (.single j ⟨0, i.1⟩ 1))
    simp only [shift_char] at s
    simp only [map_mul, map_one, mul_one, o, Matrix.single_mul_single_same, entry_one] at s
    have := Fintype.sum_congr _ _ s
    rw [← map_sum, ← map_sum] at this
    convert this.symm using 2 <;> ext σ
    · rw [← Finset.mul_sum, e]
      simp only [Pi.mul_apply, Finset.sum_apply, dual]
      rw [← Finset.sum_apply, ← map_sum, sum_single_one, entry_one]
    by_cases m : σ ∈ H
    · lift σ to H using m
      have := congrFun₂ (map_mul ρ σ⁻¹ σ) ⟨0, i.1⟩ ⟨0, i.1⟩
      simp only [Finset.sum_apply, Pi.mul_apply, dual, ← H.coe_inv, entry_coe]
      simpa [Matrix.mul_apply, trace_mul_single, mul_comm] using this
    · simp [m, entry_of_notMem]
  · obtain ⟨_, π, j, rfl⟩ := k
    obtain ⟨a, o, z⟩ := exists_alg_eq_one i j e
    simpa [shift_char, o, z, show dual (0 : G → ℂ) = 0 from rfl] using M.shift_mul_dual ρ π a 1 1

theorem mul_dual (M : IsMean H μ) (h : IsChar H f) (k : IsIrr H v) : μ (f * dual v) = mult H f v * μ (unit H) := by
  rw [h.map_eq (fun f => μ (f * dual v)) (by simp [add_mul]),
    Multiset.sum_map_eq_nsmul_single v fun u n m => by simp [M.schur (isIrr_of_mem m) k, n.symm]]
  simp [M.schur k k, mult]

theorem apply (M : IsMean H μ) (h : IsChar H f) : μ f = mult H f (unit H) * μ (unit H) := by
  simpa [mul_comm f, h.unit_mul] using M.mul_dual h isIrr_unit

theorem map_conjugate (M : IsMean H μ) (h : IsChar H f) (m : x ∈ translates H f) {g} (i : g ∈ H) : μ (conjugate g x) = μ x := by
  refine (translates_le (V := (μ ∘ₗ .funLeft ℂ ℂ (g⁻¹ * · * g)).eqLocus μ)).2 (fun a j => ?_) m
  refine Eq.trans (congrArg μ ?_) ((M f h f self_mem_translates _ (mul_mem (mul_mem i j) (inv_mem i))).trans (M f h f self_mem_translates a j).symm)
  ext; simp [mul_assoc, h.mem_classes.2 _ (inv_mem i)]

end IsMean

theorem sum_unit [H.FiniteIndex] (l : H ≤ H') : ∑ g ∈ reps H H', (fun σ => unit H (σ * g)) = (unit H' : G → ℂ) := by
  ext σ
  rw [Finset.sum_apply]
  by_cases m : σ ∈ H'
  · obtain ⟨g, ⟨a, b⟩, u⟩ := existsUnique_reps (relIndex_ne_zero H H') (inv_mem m)
    rw [Finset.sum_eq_single_of_mem g a fun g' i n => unit_of_notMem fun k => n (u _ ⟨i, by simpa using inv_mem k⟩), unit_of_mem m,
      unit_of_mem (by simpa using inv_mem b)]
  · rw [unit_of_notMem m]
    exact Finset.sum_eq_zero fun g i => unit_of_notMem fun k => m ((H'.mul_mem_cancel_right (mem_of_mem_reps i)).1 (l k))

theorem IsChar.exists_above [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : ∃ F, IsChar H' F ∧ f ∈ translates H' F := by
  let N := H.normalCore
  have c := (isChar_unit (K := ℂ)).induce H.normalCore_le
  rw [induce_unit] at c
  have k := (h.restrict H.normalCore_le).nsmul (N.relIndex H)
  have j g := k.conjugate (H' := N) (g := g) fun σ => by simp [N, H.normalCore_normal.mem_comm_iff (b := g)]
  refine ⟨_, k.induce (H.normalCore_le.trans l), translates_le_of_mem (x := N.relIndex H • (unit N * f)) ?_ (translates_mono l ?_)⟩
  · obtain ⟨g, ⟨a, b⟩, -⟩ := existsUnique_reps (relIndex_ne_zero N H') H'.one_mem
    refine (Proof.translates_eq k (H.normalCore_le.trans l)).trans_le (iSup₂_le fun u m => translates_le_of_mem
      ((Proof.mem_pieces_iff (.sum fun g _ => j g) (H.normalCore_le.trans l)).1 ?_).2) self_mem_translates
    rw [pieces_sum fun g _ => j g, Multiset.mem_sum]
    exact ⟨g, a, by rwa [conjugate_of_mem k.mem_classes (by simpa using b)]⟩
  · rw [← smul_mul_assoc, Proof.translates_mul c h]
    convert Submodule.mul_mem_mul (m := unit H) ?_ (self_mem_translates (H := H) (f := f)) using 1
    · exact h.unit_mul.symm
    rw [← sum_unit H.normalCore_le]
    refine sum_mem fun g m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (relIndex_ne_zero N H))).1 ?_
    rw [Nat.cast_smul_eq_nsmul]; exact translate_mem (N.relIndex H • unit N) (mem_of_mem_reps m)

instance products : Products G where
  translates_mul := Proof.translates_mul
  mult_mul_dual {H f u} h k := by
    obtain ⟨μ, M, n⟩ := exists_mean H
    simpa [M.apply (h.mul k.isChar.dual), n] using M.mul_dual h k
  mult_induce {H H' _ f v} h l k := by
    obtain ⟨μ, M, n⟩ := exists_mean H'
    have inv f (h : IsChar H f) x (m : x ∈ translates H f) : ∀ g ∈ H', μ (fun σ => x (σ * g)) = μ x :=
      let ⟨F, c, i⟩ := h.exists_above l; M F c x (translates_le_of_mem i (translates_mono l m))
    have c := h.mul (k.isChar.dual.restrict l)
    rw [← mul_assoc, mul_comm f, h.unit_mul] at c
    obtain ⟨F, a, b⟩ := c.exists_above l
    refine Nat.cast_injective (mul_right_cancel₀ n ?_)
    rw [← M.mul_dual (h.induce l) k, ← induce_mul k.isChar.dual.mem_classes, ← sum_unit l, induce, map_sum, map_sum,
      Finset.sum_eq_card_nsmul fun g m => M.map_conjugate a b (mem_of_mem_reps m),
      Finset.sum_eq_card_nsmul fun g m => inv _ isChar_unit _ self_mem_translates g (mem_of_mem_reps m),
      IsMean.apply (fun f h x m g i => inv f h x m g (l i)) c, mul_smul_comm]

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/Systems/Operations.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
end GaussianFoundations.SlidingFunctions.Systems
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Matrix MonoidAlgebra
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r p : ℕ} [Fact ℓ.Prime] {H H' : Subgroup GalQ} {f f' : GalQ → ℚ_[ℓ]} {ι : ℚ_[ℓ] →+* ℂ}

def GaussianFoundations.SlidingFunctions.Systems.smalls : Subsemiring (GalQ → ℚ_[ℓ]) :=
  { carrier := {f | ∃ C : ℕ, ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, f σ = a ∧ |a| ≤ p ^ C}
    zero_mem' := ⟨0, .of_forall fun _ _ _ => ⟨0, by simp⟩⟩
    one_mem' := ⟨0, .of_forall fun _ _ _ => ⟨1, by simp⟩⟩, add_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C' + 1, by
      filter_upwards [h, k, usual_prime] with p h k q σ s
      obtain ⟨a, e, h⟩ := h σ s; obtain ⟨b, e', k⟩ := k σ s
      refine ⟨a + b, by simp [e, e'], ?_⟩
      grw [abs_add_le, h, k]; norm_cast
      grw [pow_succ, ← Nat.mul_le_mul_left _ q.two_le]; linarith [Nat.pow_le_pow_right q.pos (C.le_add_right C'), Nat.pow_le_pow_right q.pos (C'.le_add_left C)]⟩
    mul_mem' := fun ⟨C, h⟩ ⟨C', k⟩ => ⟨C + C', by
      filter_upwards [h, k] with p h k σ s
      obtain ⟨a, e, h⟩ := h σ s; obtain ⟨b, e', k⟩ := k σ s
      exact ⟨a * b, by simp [e, e'], by rw [abs_mul, pow_add]; gcongr⟩⟩ }

structure GaussianFoundations.SlidingFunctions.Systems.IsTrace (H : Subgroup GalQ) (f : GalQ → ℚ_[ℓ]) : Prop where
  isOpen : IsOpen (H : Set GalQ)
  isChar : IsChar H f
  continuous : Continuous f
  good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ f p
  small : f ∈ smalls

theorem GaussianFoundations.SlidingFunctions.Systems.inertia_le_kernel (c : Continuous f) : inertia p ≤ kernel f ↔ ∀ σ, InInertia p σ → σ ∈ kernel f := inertia_le <| by
  change IsClosed {τ | ∀ σ, f (σ * τ) = f σ}
  rw [ofPred_forall]; exact isClosed_iInter fun σ => isClosed_eq (by fun_prop) continuous_const

theorem GaussianFoundations.SlidingFunctions.Systems.mem_kernel_of_eq_one {ρ : H →* Matrix (Fin r) (Fin r) ℚ_[ℓ]} {g} (e : ρ g = 1) : g.1 ∈ kernel (char ρ) := fun σ => by
  simpa [e] using congrFun (shift_char ρ (.single g 1)) σ

theorem GaussianFoundations.SlidingFunctions.Systems.shift_along (a : ℚ_[ℓ][H]) : along ι (shift a f) = shift (mapRingHom H ι a) (along ι f) := by
  induction a using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, LinearMap.add_apply, h, k]
  | single => ext; simp

variable (ℓ) in
def GaussianFoundations.SlidingFunctions.Systems.cycloHom : GalQ →* ℚ_[ℓ] where
  toFun σ := (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1
  map_one' := by simp [show (1 : GalQ).toRingEquiv = 1 from rfl]
  map_mul' σ τ := by simp [show (σ * τ).toRingEquiv = σ.toRingEquiv * τ.toRingEquiv from rfl]

theorem GaussianFoundations.SlidingFunctions.Systems.continuous_cycloHom : Continuous (cycloHom ℓ) :=
  continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[ℓ])).comp (cyclotomicCharacter.continuous ℓ ℚ Qbar))

theorem GaussianFoundations.SlidingFunctions.Systems.isGood_cycloHom (q : p.Prime) (n : p ≠ ℓ) : IsGood ℓ (cycloHom ℓ) p := ⟨q, n, (inertia_le_kernel continuous_cycloHom).2 fun σ ⟨𝔓, _, m, h⟩ τ => by
  rw [map_mul, show cycloHom ℓ σ = (1 : ℕ) from congrArg Subtype.val (Raises.cyclo (by simpa [Raises]) q n m)]; simp⟩

theorem GaussianFoundations.SlidingFunctions.Systems.cycloHom_frob {σ} (q : p.Prime) (n : p ≠ ℓ) : IsFrobMod p σ → cycloHom ℓ σ = p := fun ⟨_, ⟨_, _, m, h⟩, i⟩ =>
  (eq_of_mem_kernel ((isGood_cycloHom q n).3 i)).trans (congrArg Subtype.val (Raises.cyclo h q n m))

namespace GaussianFoundations.SlidingFunctions.Systems.IsTrace
end GaussianFoundations.SlidingFunctions.Systems.IsTrace
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems GaussianFoundations.SlidingFunctions.Systems.IsTrace

protected theorem GaussianFoundations.SlidingFunctions.Systems.IsTrace.unit (o : IsOpen (H : Set GalQ)) : IsTrace H (unit H : GalQ → ℚ_[ℓ]) := by
  refine ⟨o, isChar_unit, continuous_unit o, ?_, 0, .of_forall fun _ σ _ => ?_⟩
  · filter_upwards [inertia_le_of_isOpen o, eventually_ne_atTop ℓ] with p l n q
    simpa using IsGood.restrict (x := (1 : GalQ → ℚ_[ℓ])) ⟨q, n, fun _ _ _ => rfl⟩ (l q)
  · by_cases m : σ ∈ H; exacts [⟨1, by simp [m]⟩, ⟨0, by simp [m]⟩]

theorem GaussianFoundations.SlidingFunctions.Systems.IsTrace.mul (h : IsTrace H f) (k : IsTrace H' f') (l : H ≤ H') : IsTrace H (f * f') :=
  ⟨h.1, by simpa only [← mul_assoc, mul_comm f (unit H), h.2.unit_mul] using h.2.mul (k.2.restrict l), h.3.mul k.3,
    (h.4.and k.4).mono fun _ a q => (a.1 q).mul (a.2 q), mul_mem h.5 k.5⟩

theorem GaussianFoundations.SlidingFunctions.Systems.IsTrace.of_mem (h : IsTrace H f) (c : IsChar H f') (m : f' ∈ translates H f) (s : f' ∈ smalls) : IsTrace H f' :=
  ⟨h.1, c, continuous_of_mem_translates m h.3, h.4.mono fun _ g q => (g q).of_mem_translates m, s⟩

theorem GaussianFoundations.SlidingFunctions.Systems.IsTrace.small_conjugate (h : IsTrace H f) (g) : conjugate g f ∈ smalls :=
  h.5.imp fun _ h => h.mono fun _ h _ s => h _ (by simpa using s.conj g⁻¹)

end

variable [Densities]

theorem GaussianFoundations.SlidingFunctions.Systems.isTrace_char (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (u : ∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1)
    (s : ∃ β, SmallTraces ρ β) : IsTrace k.fixingSubgroup (char ρ.toMonoidHom) := by
  have c : Continuous (char ρ.toMonoidHom) := continuous_char k.fixingSubgroup_isOpen (map_continuous ρ)
  obtain ⟨β, C, s⟩ := s
  refine ⟨k.fixingSubgroup_isOpen, isChar_char _, c, ?_, ⌈β⌉₊ + 1, ?_⟩
  · filter_upwards [eventually_inertia_le k, eventually_ne_atTop ℓ, (eventually_all_finite u).2 fun 𝔭 _ => eventually_ne_atTop (primeOf 𝔭)] with p l n u q
    refine ⟨q, n, (inertia_le_kernel c).2 fun σ i => ?_⟩
    obtain ⟨𝔭, e, j⟩ := ideals.exists_inInertiaAt (σ := ⟨σ, l q i.mem⟩) q i
    exact mem_kernel_of_eq_one (not_not.1 (u 𝔭 · e.symm) _ j)
  · filter_upwards [Densities.densityOne_iff.1 s, usual_prime, usual_le_atTop (eventually_ge_atTop C).natCast_atTop] with p h q (b : C ≤ p) σ f
    by_cases m : σ ∈ k.fixingSubgroup
    · obtain ⟨𝔭, e, f⟩ := exists_degree_one q f m
      obtain ⟨a, t, l⟩ := h 𝔭 e _ f
      refine ⟨a, (char_of_mem _ m).trans t, Int.cast_le (R := ℝ).1 ?_⟩
      push_cast
      grw [l, e, b, pow_succ', ← Real.rpow_natCast, Real.rpow_le_rpow_of_exponent_le (mod_cast q.pos) (Nat.le_ceil β)]
    · exact ⟨0, by simp [char_of_notMem _ m]⟩

theorem GaussianFoundations.SlidingFunctions.GaloisData.isTrace (S : GaloisData k ℓ) : IsTrace k.fixingSubgroup S.f := isTrace_char S.ρ S.unramified S.small

def GaussianFoundations.SlidingFunctions.Systems.Tight.system {ρ : k.fixingSubgroup →* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (t : Tight ρ) (h : IsTrace k.fixingSubgroup (char ρ)) : GaloisData k ℓ where
  r := r
  ρ := ⟨ρ, continuous_matrix fun i j => ((continuous_of_mem_translates (tight_iff.1 t (.single j i 1)) h.3).comp continuous_subtype_val).congr
    fun _ => by simp [trace_mul_single]⟩
  semisimple := isSemisimple_iff.2 t
  unramified := (tendsto_primeOf.eventually h.4).mono fun 𝔭 g _ i =>
    (mem_kernel_char (isSemisimple_iff.2 t)).1 ((g (Proof.residue 𝔭).1).3 (ideals.inInertiaAt_inInertia i).mem)
  small := let ⟨C, h⟩ := h.5; ⟨C, 1, Densities.densityOne_iff.2 <| h.mono fun p h 𝔭 e σ f =>
    (h σ (e ▸ isFrobenius_normOf f)).imp fun a h => ⟨(char_coe ρ σ).symm.trans h.1, by rw [one_mul, e]; exact_mod_cast h.2⟩⟩

theorem GaussianFoundations.SlidingFunctions.Systems.isSystem_iff {F} : IsSystem ι H F ↔ ∃ f, IsTrace H f ∧ along ι f = F := by
  refine ⟨fun ⟨k, _, S, e, h⟩ => ⟨_, e ▸ S.isTrace, h⟩, fun ⟨f, h, e⟩ => ?_⟩
  obtain ⟨k, _, rfl⟩ := exists_field h.1
  obtain ⟨_, ρ, t, rfl⟩ := h.2.exists_tight
  exact ⟨k, ‹_›, t.system h, rfl, e⟩

theorem GaussianFoundations.SlidingFunctions.Systems.IsTrace.part (h : IsTrace H f) (P : Finset (GalQ → ℂ)) (C : ℕ) {F} (e : ∑ u ∈ P, mult H (along ι f) u • u = F)
    (s : ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, F σ = a ∧ |a| ≤ p ^ C) : ∃ x, IsTrace H x ∧ along ι x = F := by
  have c : IsChar H (along ι f) := h.2.map ι
  have t : F ∈ translates H (along ι f) := e ▸ sum_mem fun u _ =>
    (em _).elim (fun m => nsmul_mem (c.mem_translates m) _) fun m => by rw [mult_eq_zero.2 m, zero_smul]; exact zero_mem _
  obtain ⟨x, m, rfl⟩ : ∃ x ∈ translates H f, along ι x = F := by
    let _ := ι.toAlgebra
    obtain ⟨φ, i⟩ := (Algebra.linearMap ℚ_[ℓ] ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
    have m := (Submodule.span_eq _).le (comp_mem_span ((translates_along ι f).le t) φ)
    refine ⟨_, m, eq_of_adic (mem_adic (continuous_of_mem_translates m h.3)) (mem_adic_of_mem_translates (mem_adic h.3) t) (s.mono fun p s σ f => ?_)⟩
    obtain ⟨a, e, -⟩ := s σ f
    rw [along_apply, Function.comp_apply, e, ← map_intCast ι]; exact congrArg ι congr($i a)
  refine ⟨x, h.of_mem ?_ m ⟨C, by simpa only [along_apply, ← map_intCast ι, ι.injective.eq_iff] using s⟩, rfl⟩
  obtain ⟨a, rfl⟩ := mem_translates.1 m
  rw [shift_along] at e
  have cl u := Proof.exists_smul c (u := u) (e ▸ sum_mem fun u _ =>
    (em _).elim (fun m => nsmul_mem (isIrr_of_mem m).isChar.mem_classes _) fun m => by rw [mult_eq_zero.2 m, zero_smul]; exact zero_mem _)
  choose! z w using cl
  have i := linearIndepOn_iff'.1 (Characters.independent H) (parts H (along ι f)) (fun u => (z u - if u ∈ P then 1 else 0) * mult H (along ι f) u)
    (fun _ m => isIrr_of_mem (mem_parts.1 m)) <| by
      conv_rhs at e => rw [← c.sum_parts, map_sum, Finset.sum_congr rfl fun u m => by rw [map_nsmul, w u (mem_parts.1 m), smul_comm]]
      simp only [mul_smul, sub_smul, Nat.cast_smul_eq_nsmul, id, Finset.sum_sub_distrib, ← e, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, sub_eq_zero]
      exact .symm <| Finset.sum_subset Finset.inter_subset_right fun u m n => by rw [mult_eq_zero.2 (by simpa [m] using n), zero_smul]
  obtain ⟨_, ρ, tight, rfl⟩ := h.2.exists_tight
  have k (b : ℚ_[ℓ][H]) : alg ρ a * alg ρ b * alg ρ a = alg ρ b * alg ρ a := by
    simp only [← map_mul]
    rw [← sub_eq_zero, ← map_sub]
    refine tight _ (ι.injective.comp_left (?_ : along ι _ = along ι 0))
    rw [← shift_char, shift_along, ← c.sum_parts, map_sum, map_zero]
    refine Finset.sum_eq_zero fun u m => ?_
    specialize i u m; rw [mem_parts] at m
    rw [map_nsmul]
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, w u m, map_smul,
      (isIrr_of_mem m).isChar.shift_eq_smul (w u m) (mem_translates.2 ⟨_, rfl⟩)]
    rw [sub_eq_zero.1 ((mul_eq_zero.1 i).resolve_right (mod_cast (mult_pos.2 m).ne'))]
    split_ifs <;> simp
  obtain ⟨d, π, e, -⟩ := exists_corner ρ (P := alg ρ a) (by simpa using k 1) fun g g' => by
    simpa [mul_assoc] using congrArg (alg ρ a * ρ g * ·) (k (.single g' 1))
  exact ⟨d, π, e.trans (shift_char ..).symm⟩

instance operations : Operations ι where
  zero o := isSystem_iff.2 ⟨0, (IsTrace.unit o).of_mem .zero (zero_mem _) (zero_mem _), map_zero _⟩
  one := isSystem_iff.2 ⟨_, .unit (H := ⊤) isOpen_univ, by ext; simp⟩
  cyclo := isSystem_iff.2 ⟨cycloHom ℓ, ⟨isOpen_univ, by simpa using isChar_hom (H := ⊤) (cycloHom ℓ), continuous_cycloHom,
    (eventually_ne_atTop ℓ).mono fun _ n q => isGood_cycloHom q n, 1,
    usual_of_eventually ((eventually_ne_atTop ℓ).mono fun p n q _ f => ⟨p, by simp [cycloHom_frob q n f.mod]⟩)⟩, rfl⟩
  add := by
    simp only [isSystem_iff]; rintro H _ _ ⟨f, h, rfl⟩ ⟨f', k, rfl⟩
    exact ⟨_, ⟨h.1, h.2.add k.2, h.3.add k.3, (h.4.and k.4).mono fun _ a q => (a.1 q).add (a.2 q), add_mem h.5 k.5⟩, map_add ..⟩
  mul := by simp only [isSystem_iff]; rintro H _ _ ⟨f, h, rfl⟩ ⟨f', k, rfl⟩; exact ⟨_, h.mul k le_rfl, by ext; simp⟩
  restrict := by simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ l o; exact ⟨_, (IsTrace.unit o).mul h l, by ext σ; by_cases m : σ ∈ H <;> simp [m]⟩
  conjugate := by
    simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ g e
    exact ⟨_, ⟨(Set.ext e : (H' : Set GalQ) = (g⁻¹ * · * g) ⁻¹' H) ▸ h.1.preimage (by fun_prop), h.2.conjugate e, h.3.comp (by fun_prop),
      h.4.mono fun _ a q => (a q).conjugate g, h.small_conjugate g⟩, rfl⟩
  induce := by
    simp only [isSystem_iff]; rintro H H' _ ⟨f, h, rfl⟩ l
    have := finiteIndex_of_isOpen h.1; have := h.3
    exact ⟨_, ⟨Subgroup.isOpen_mono l h.1, h.2.induce l, .congr (by fun_prop) fun _ => induce_apply.symm, h.4.mono fun _ a q => (a q).induce,
      sum_mem fun g _ => h.small_conjugate g⟩, by ext; simp [induce_apply]⟩
  part := by simp only [isSystem_iff]; rintro H _ ⟨f, h, rfl⟩ P C s; exact h.part P C rfl (by simpa using s)
  small := by simp only [isSystem_iff]; rintro H _ ⟨f, h, rfl⟩; simpa only [along_apply, ← map_intCast ι, ι.injective.eq_iff] using! h.5
  isGood_cyclo q n := (isGood_cycloHom q n).comp ι
  cyclo_frob q n f := (congrArg ι (cycloHom_frob q n f)).trans (map_natCast ..)

end
end
end

-- SlidingFunctions/Systems/Module.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Matrix Module Submodule
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ s p : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {M : Coefs ℓ} {b : GalQ → Fin s → ℤ_[ℓ]}

namespace Proof

def combine (b : GalQ → Fin s → ℤ_[ℓ]) : (Fin s → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] GalQ → ℚ_[ℓ] := Fintype.linearCombination _ fun i σ => (b σ i : ℚ_[ℓ])

theorem combine_apply (x σ) : combine b x σ = (b σ ⬝ᵥ x : ℤ_[ℓ]) := by
  simp [combine, Fintype.linearCombination_apply, dotProduct, PadicInt.coe_sum, Algebra.smul_def, mul_comm]

theorem isBasis_iff : S.IsBasis b ↔ Function.Injective (combine b) ∧ (combine b).range = S.module := by
  rw [combine, ← linearIndependent_iff_injective_fintypeLinearCombination, Fintype.range_linearCombination]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem combine_act (h : M.IsModuleOfSystem S) (g) : combine (M.form 0) (M.act g *ᵥ M.f) = fun σ => S.f (σ * g) := by
  ext; simp [combine_apply, ← h _, Coefs.form, dotProduct_mulVec]

theorem isBasis (h : M.IsModuleOfSystem S) : S.IsBasis (M.form 0) := isBasis_iff.2
  ⟨(injective_iff_map_eq_zero _).2 fun x e => M.faithful x fun σ => by simpa [combine_apply] using! congrFun e σ, by
    simp only [LinearMap.range_eq_map, ← M.span_f, map_span, ← range_comp', combine_act h, GaloisData.module]⟩

theorem f_one : S.f 1 = S.r := by rw [S.f_eq_char, char_one, Fintype.card_fin]

theorem r_pos (h : M.IsModuleOfSystem S) : 0 < S.r := Nat.pos_of_ne_zero fun z => by
  have : IsEmpty (Fin S.r) := z ▸ inferInstance
  have e : S.f = 0 := char_eq (by simp) (by simp)
  obtain ⟨i, n⟩ := Function.ne_iff.1 (M.independent.ne_zero 0)
  refine (isBasis h).1.ne_zero i ?_
  simpa [GaloisData.module, e, ← Pi.zero_def] using (isBasis h).2.le (subset_span ⟨i, rfl⟩)

theorem span_module : span ℚ_[ℓ] S.module = translates ⊤ S.f := by simp [GaloisData.module, translates]

theorem finrank_translates (ι : ℚ_[ℓ] →+* ℂ) {H} (l : k.fixingSubgroup ≤ H) :
    finrank ℚ_[ℓ] (translates H S.f) = k.fixingSubgroup.relIndex H * ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2 :=
  (finrank_translates_along ι _).symm.trans (Characters.finrank_translates (S.isChar ι) l (relIndex_ne_zero _ _)).2

theorem good_iff : S.Good p ↔ inertia p ≤ k.fixingSubgroup ∧ IsGood ℓ S.f p :=
  ⟨fun h => ⟨h.inertia_le, h.1, h.2, (inertia_le_kernel S.continuous_f).2 fun _ i => mem_kernel_of_eq_one (ρ := S.ρ.toMonoidHom) (h.3 i).2⟩,
    fun ⟨l, h⟩ => ⟨h.1, h.2, fun i => ⟨l i.mem, (mem_kernel_char (ρ := S.ρ.toMonoidHom) S.semisimple).1 (h.3 i.mem)⟩⟩⟩

variable [Densities]

theorem exists_basis (S : GaloisData k ℓ) : ∃ s, ∃ b : GalQ → Fin s → ℤ_[ℓ], S.IsBasis b := by
  obtain ⟨_, h⟩ := S.isTrace.small
  have one : ∀ σ, ‖S.f σ‖ ≤ 1 := (Densities.chebotarev h).induction (fun σ ⟨_, _, h, f⟩ => let ⟨a, e, _⟩ := h σ f; e ▸ Padic.norm_int_le_one a)
    (isClosed_le S.continuous_f.norm continuous_const)
  let j := (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft GalQ
  have inj : Function.Injective j := Subtype.val_injective.comp_left
  have e : (S.module.comap j).map j = S.module := map_comap_eq_self (span_le.2 (range_subset_iff.2 fun g => ⟨fun σ => ⟨_, one (σ * g)⟩, rfl⟩))
  have : FiniteDimensional ℚ_[ℓ] (translates ⊤ S.f) := by
    obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
    have := (Characters.finrank_translates (f := along ι S.f) (S.isChar ι) le_top (relIndex_ne_zero _ _)).1
    rwa [FiniteDimensional, ← rank_lt_aleph0_iff, translates_along, rank_along, span_eq, rank_lt_aleph0_iff] at this
  obtain ⟨F, l⟩ := Finset.exists_inf_le fun σ => (LinearMap.proj σ ∘ₗ (translates ⊤ S.f).subtype).ker
  have : Module.Finite ℤ_[ℓ] (S.module.comap j) := .of_injective (LinearMap.funLeft ℤ_[ℓ] ℤ_[ℓ] ((↑) : F → GalQ) ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| funext fun σ => Subtype.ext <|
      @l σ ⟨j x, span_module.le (subset_span x.2)⟩ (mem_finsetInf.2 fun τ m => congrArg Subtype.val (congrFun z ⟨τ, m⟩))
  let B := finBasis ℤ_[ℓ] (S.module.comap j)
  refine ⟨_, fun σ i => (B i).1 σ, B.linearIndependent.map' (j ∘ₗ Submodule.subtype _) (LinearMap.ker_eq_bot.2 (inj.comp Subtype.val_injective)), .trans ?_ e⟩
  conv_rhs => rw [← map_subtype_top (S.module.comap j), ← B.span_eq, map_span, map_span, ← range_comp, ← range_comp]
  rfl

theorem exists_coefs (pos : 0 < S.r) (h : S.IsBasis b) : ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 ∧ M.s = s ∧ HEq (M.form 0) b := by
  obtain ⟨inj, r⟩ := isBasis_iff.1 h
  have mem i := h.2.le (subset_span ⟨i, rfl⟩)
  have t i := span_module.le (subset_span (mem i))
  have st g : S.module ≤ S.module.comap (LinearMap.funLeft _ _ (· * g)) :=
    span_le.2 (range_subset_iff.2 fun g' => subset_span ⟨g * g', by ext; simp [mul_assoc]⟩)
  obtain ⟨A, e⟩ : ∃ A : GalQ → Matrix (Fin s) (Fin s) ℤ_[ℓ], ∀ σ g, b σ ᵥ* A g = b (σ * g) := by
    choose A e using fun g i => r.ge (st g (mem i))
    exact ⟨fun g => (of (A g))ᵀ, fun σ g => funext fun i => Subtype.ext ((combine_apply ..).symm.trans (congrFun (e g i) σ))⟩
  have u : Function.Injective fun (A : Matrix (Fin s) (Fin s) ℤ_[ℓ]) σ => b σ ᵥ* A := fun A B e =>
    ext_iff_mulVec.2 fun x => inj (funext fun σ => by simp only [combine_apply, dotProduct_mulVec, congrFun e σ])
  have c : Continuous b := continuous_pi fun i => continuous_induced_rng.2 (continuous_of_mem_translates (t i) S.continuous_f)
  obtain ⟨f, z⟩ := r.ge (subset_span ⟨1, rfl⟩)
  replace z σ : (b σ ⬝ᵥ f : ℤ_[ℓ]) = S.f σ := by simpa [combine_apply] using congrFun z σ
  refine ⟨⟨s, ⟨⟨⟨A, u (by simp [e])⟩, fun _ _ => u (by simp [← vecMul_vecMul, e, mul_assoc])⟩, ?_⟩, ?_, f, ?_, 0, fun _ => b 1, ?_, fun x i => inj ?_⟩,
    fun σ => show (b 1 ᵥ* A σ ⬝ᵥ f : ℤ_[ℓ]) = S.f σ by rw [e, z, one_mul], rfl, rfl, heq_of_eq (funext fun σ => (e 1 σ).trans (by simp))⟩
  · have : CompactSpace (Matrix (Fin s) (Fin s) ℤ_[ℓ]) := Pi.compactSpace
    exact (Continuous.isClosedEmbedding (by fun_prop) u).continuous_iff.2 (by simp only [Function.comp_def, e]; fun_prop)
  · refine S.isTrace.good.mono fun p g q σ m => u (funext fun τ => (e τ σ).trans ?_)
    exact (funext fun i => Subtype.ext (((g q).of_mem_translates (t i)).3 m τ)).trans (vecMul_one _).symm
  · refine map_injective_of_injective inj ?_
    rw [Submodule.map_top, r, map_span, ← range_comp]
    exact congrArg (span _ <| range ·) (funext₂ fun g σ => show combine b (A g *ᵥ f) σ = _ by rw [combine_apply, dotProduct_mulVec, e, z])
  · exact (linearIndependent_unique_iff (ι := Fin 1)).2 fun e => by simpa [e, f_one, pos.ne'] using (z 1).symm
  · ext σ; simpa [combine_apply, e] using (show b 1 ᵥ* A σ ⬝ᵥ x = 0 from i σ)

end Proof

open Proof in
instance links [Densities] : Links S := by
  have t : Tight S.ρ.toMonoidHom := isSemisimple_iff.1 S.semisimple
  have s ι : IsSemisimple (S.hom ι) := isSemisimple_iff.2 ((tight_map _ ι).2 t)
  refine { semisimple_map := s, good_iff, isBasis, r_pos, exists_coefs_of_basis := exists_coefs, mem_pieces := ?_, eventually_good := ?_,
           exists_central := fun ⟨m, c⟩ => ?_, finrank_entries := fun ι => ?_, exists_tensor := fun S' => ?_, exists_restrict := fun {k' _} l => ?_,
           exists_coefs := fun pos => ?_, coefs_good := fun {M} h p => ?_, s_eq := fun h ι => ?_ }
  · intro ι u
    rw [← S.char_hom]
    refine ⟨fun m => ?_, fun ⟨U, e⟩ => e ▸ (Characters.mem_pieces_iff_hom U.irreducible (s ι)).2 U.piece⟩
    obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
    exact ⟨⟨d, ρ, i, (Characters.mem_pieces_iff_hom i (s ι)).1 m⟩, rfl⟩
  · filter_upwards [S.isTrace.good, eventually_inertia_le k] with p g l q using good_iff.2 ⟨l q, g q⟩
  · obtain ⟨a, rfl⟩ := mem_translates.1 (unit_mul c.1 ▸ unit_mul_mem (fun _ => S.isChar_f.eq_zero) m)
    refine ⟨spread a, support_spread, convolve_spread S.isChar_f.mem_classes, fun ι u m => ?_⟩
    rw [show (spread a).mapRange ι (map_zero ι) = spread (MonoidAlgebra.mapRingHom _ ι a) from (Finsupp.embDomain_mapRange ..).symm,
      convolve_spread (isIrr_of_mem m).isChar.mem_classes]
    exact exists_smul (f := along ι S.f) (S.isChar ι) (shift_along a ▸ ⟨fun σ m => by simp [c.1 σ m], fun g m σ => congrArg ι (c.2 g m σ)⟩) m
  · let E := Function.ExtendByZero.linearMap ℚ_[ℓ] ℚ_[ℓ] ((↑) : k.fixingSubgroup → GalQ)
    have e i j : E (S.ρ · i j) = entry S.ρ.toMonoidHom (.single j i 1) := by
      refine (entry_eq S.ρ.toMonoidHom (f := Function.extend Subtype.val (S.ρ · i j) 0) (fun σ h => ?_) (by simp [trace_mul_single])).symm
      exact Function.extend_apply' _ _ σ (by rintro ⟨g, rfl⟩; exact h g.2)
    rw [(equivMapOfInjective E (Function.extend_injective Subtype.val_injective _) _).finrank_eq, map_span, ← range_comp']
    convert (finrank_translates (S := S) ι le_rfl).trans (by rw [Subgroup.relIndex_self, one_mul]) using 1
    refine congrArg (fun V : Submodule .. => finrank _ V) (le_antisymm (span_le.2 (range_subset_iff.2 fun i => e .. ▸ tight_iff.1 t _)) fun x m => ?_)
    obtain ⟨a, rfl⟩ := mem_translates.1 m
    rw [S.f_eq_char, shift_char]
    induction alg S.ρ.toMonoidHom a using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B a b => rw [map_add]; exact add_mem a b
    | h_std_basis i j c => rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul]; exact smul_mem _ _ (subset_span ⟨(j, i), e ..⟩)
  · refine ⟨((tight_resize _ finProdFinEquiv).2 (t.tensor (π := S'.ρ.toMonoidHom) (isSemisimple_iff.1 S'.semisimple) Classical.ofNonempty)).system ?_,
      finProdFinEquiv, fun _ => rfl⟩
    rw [char_resize, char_eq (f := S.f * S'.f) (fun _ h => by simp [S.isChar_f.eq_zero h]) (by simp [GaloisData.f_eq_char, tensor, trace_kronecker])]
    exact S.isTrace.mul S'.isTrace le_rfl
  · refine ⟨(isSemisimple_iff.1 (semisimple_restrict (ρ := S.ρ.toMonoidHom) l S.semisimple)).system ?_, .refl _, fun _ => rfl⟩
    rw [char_eq (f := unit k'.fixingSubgroup * S.f) (fun _ h => by simp [unit_of_notMem h]) fun g => by
      rw [Pi.mul_apply, unit_of_mem g.2, one_mul]; exact (char_of_mem S.ρ (l g.2)).symm]
    exact (IsTrace.unit k'.fixingSubgroup_isOpen).mul S.isTrace l
  · obtain ⟨_, b, h⟩ := exists_basis S
    exact (exists_coefs pos h).imp fun _ h => ⟨h.1, h.2.1⟩
  · rw [good_iff, and_iff_right_of_imp fun g => g.3.trans (S.isChar_f.kernel_le (by simp [f_one, (r_pos h).ne']))]
    refine ⟨fun g => ⟨g.1, g.2, fun τ m σ => by simp [← h _, Coefs.form, g.3 τ m]⟩, fun g => ⟨g.1, g.2, fun τ m => ?_⟩⟩
    refine toLin'.injective (LinearMap.ext_on_range M.span_f fun σ => (isBasis_iff.1 (isBasis h)).1 ?_)
    simp only [toLin'_apply, mulVec_mulVec, ← map_mul, one_mul, combine_act h]
    exact funext fun _ => eq_of_mk_eq g.3 (by simpa)
  · rw [← Subgroup.relIndex_top_right, ← finrank_translates ι le_top, ← span_module, ← (isBasis h).2, span_span_of_tower,
      finrank_span_eq_card ((LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1 (isBasis h).1), Fintype.card_fin]

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/Systems/Countable.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems.Proof
open GaussianFoundations.Motives Filter Set Submodule NumberField Metric
open scoped Classical Nat
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem exists_least (n B : ℕ) : ∃ N₀ : Subgroup GalQ, IsOpen (N₀ : Set GalQ) ∧
    ∀ N : Subgroup GalQ, IsOpen (N : Set GalQ) → N.index ≤ n → (∀ p ≥ B, p.Prime → inertia p ≤ N) → N₀ ≤ N := by
  have F := finite_of_discr_bdd Qbar ((n ! * ∏ p ∈ .Ico 1 B, p) ^ n !)
  refine ⟨⨅ E ∈ F.toFinset, E.1.fixingSubgroup, ?_, fun N o i u => ?_⟩
  · simp only [Subgroup.coe_iInf]; exact isOpen_biInter_finset fun ⟨E, _⟩ _ => E.fixingSubgroup_isOpen
  have := finiteIndex_of_isOpen o
  obtain ⟨_, _, e⟩ := GalQ.fixedField_spec N.normalCore (N.normalCore.isOpen_of_isClosed_of_finiteIndex (N.normalCore_isClosed (N.isClosed_of_isOpen o)))
  generalize IntermediateField.fixedField N.normalCore = E at *
  have d : Module.finrank ℚ E ≤ n ! := by
    grw [IntermediateField.finrank_eq_fixingSubgroup_index, e, N.normalCore_eq_ker, Subgroup.index_ker, Subgroup.card_le_card_group, Nat.card_perm]
    exact Nat.factorial_le i
  have pos : 0 < n ! * ∏ p ∈ .Ico 1 B, p := mul_pos n.factorial_pos (Finset.prod_pos fun _ m => (Finset.mem_Ico.1 m).1)
  refine iInf₂_le_of_le ⟨E, inferInstance⟩ (F.mem_toFinset.2 ?_) (e.trans_le N.normalCore_le)
  change |discr E| ≤ _
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  refine (Nat.le_of_dvd (pow_pos (mul_pos Module.finrank_pos (Nat.pos_of_mul_pos_left pos)) _) (Arithmetic.discr_dvd E (.Ico 1 B) fun p q h =>
    Finset.mem_Ico.2 ⟨q.pos, not_le.1 fun l => (inertia_le_iff_not_dvd E q).1 (e ▸ Subgroup.normal_le_normalCore.2 (u p l q)) h⟩)).trans ?_
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ d) _).trans (Nat.pow_le_pow_right pos d)

theorem exists_coset {d : GalQ → ℚ_[ℓ]} (c : Continuous d) (nz : d ≠ 0) {Z : Finset (GalQ → ℚ_[ℓ])} (l : ∀ g, (fun σ => d (σ * g)) ∈ span ℤ_[ℓ] Z) :
    ∃ (N : Subgroup GalQ) (σ : GalQ), IsOpen (N : Set GalQ) ∧ N.index ≤ ℓ ^ Z.card ∧ kernel d ≤ N ∧ ∀ g ∈ N, d (σ * g) ≠ 0 := by
  obtain ⟨τ, -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.norm.continuousOn
  rw [isMaxOn_univ_iff] at max
  have pos : 0 < ‖d τ‖ := let ⟨σ, n⟩ := Function.ne_iff.1 nz; (norm_pos_iff.2 n).trans_le (max σ)
  obtain ⟨N, mem⟩ : ∃ N : Subgroup GalQ, ∀ g, g ∈ N ↔ ∀ σ, d (σ * g) ∈ ball (d σ) ‖d τ‖ := ⟨kernel fun σ => ball (d σ) ‖d τ‖,
    fun g => forall_congr' fun σ => ⟨fun e => e.le (mem_ball_self pos), fun m => (IsUltrametricDist.ball_eq_of_mem m).symm⟩⟩
  obtain ⟨s, le, b, -, e⟩ := Arithmetic.exists_subfamily _ (span_le.2 (range_subset_iff.2 l))
  choose a e using fun g => (mem_span_range_iff_exists_fun _).1 (e.ge (subset_span ⟨g, rfl⟩))
  replace e g σ : d (σ * g) = ∑ i, a g i • d (σ * b i) := by simpa using (congrFun (e g) σ).symm
  have inj : Function.Injective fun (x : GalQ ⧸ N) i => (a x.out i).toZMod := fun x y h => by
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq, mem]
    refine (mul_right_surjective x.out).forall.2 fun σ => ?_
    rw [mul_assoc, mul_inv_cancel_left, mem_ball_iff_norm, e, e, ← Finset.sum_sub_distrib, ← mem_ball_zero_iff]
    refine (IsUltrametricDist.ball_openAddSubgroup ℚ_[ℓ] pos).sum_mem fun i _ => mem_ball_zero_iff.2 ?_
    grw [← sub_smul, Algebra.smul_def, norm_mul, max (σ * b i)]
    exact mul_lt_of_lt_one_left pos (PadicInt.mem_nonunits.1 (PadicInt.ker_toZMod.le ((RingHom.sub_mem_ker_iff _).2 (congrFun h i).symm)))
  have := Finite.of_injective _ inj; have := N.finiteIndex_of_finite_quotient
  refine ⟨N, τ, N.isOpen_of_isClosed_of_finiteIndex ?_, (Nat.card_le_card_of_injective _ inj).trans (by simpa using Nat.pow_le_pow_right hℓ.out.pos le),
    fun g m => (mem g).2 fun σ => m σ ▸ mem_ball_self pos, fun g m z => by simpa [z] using (mem g).1 m τ⟩
  convert isClosed_iInter fun σ => (IsUltrametricDist.isClosed_ball (d σ) ‖d τ‖).preimage (c.comp (continuous_const_mul σ))
  ext; simp [mem]

theorem countable [Densities] : {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaloisData k ℓ), S.f = f}.Countable := by
  choose N o least using fun n B => exists_least (ℓ ^ (n + n)) B
  have _ n B := (N n B).quotient_finite_of_isOpen (o n B)
  let F {n B} (x : GalQ ⧸ N n B) (p : ℕ) := Classical.epsilon fun σ : GalQ => x = σ ∧ IsFrobenius p σ
  let A n B (p : GalQ ⧸ N n B → ℕ) (a : GalQ ⧸ N n B → ℤ) := {f : GalQ → ℚ_[ℓ] | Continuous f ∧ (∀ p ≥ B, p.Prime → IsGood ℓ f p) ∧
    (∀ x, x = F x (p x) ∧ f (F x (p x)) = a x) ∧ ∃ Z : Finset (GalQ → ℚ_[ℓ]), Z.card = n ∧ ∀ g, (fun σ => f (σ * g)) ∈ span ℤ_[ℓ] Z}
  refine (countable_iUnion fun n => countable_iUnion fun B => countable_iUnion fun p => countable_iUnion fun a =>
    Subsingleton.countable (s := A n B p a) ?one).mono ?_
  case one =>
    rintro f ⟨c, u, v, Z, e, l⟩ f' ⟨c', u', v', Z', e', l'⟩
    by_contra ne
    obtain ⟨H, σ, o, i, k, z⟩ := exists_coset (d := f - f') (c.sub c') (sub_ne_zero.2 ne) (Z := Z ∪ Z')
      fun g => Submodule.sub_mem _ (span_mono (by simp) (l g)) (span_mono (by simp) (l' g))
    refine z _ (least n B H o (i.trans (Nat.pow_le_pow_right hℓ.out.pos ((Z.card_union_le Z').trans (by omega))))
      (fun p l q => ((u p l q).comp₂ (u' p l q) (· - ·)).3.trans k) (QuotientGroup.eq.1 (v σ).1)) ?_
    rw [mul_inv_cancel_left, Pi.sub_apply, (v _).2, (v' _).2, sub_self]
  rintro _ ⟨k, _, S, rfl⟩
  obtain ⟨B, u⟩ := eventually_atTop.1 S.isTrace.good
  obtain ⟨_, b, h⟩ := exists_basis S
  obtain ⟨Z, e⟩ : S.module.FG := h.2 ▸ fg_span (finite_range _)
  obtain ⟨_, s⟩ := S.isTrace.small
  have (x : GalQ ⧸ N Z.card B) : ∃ p, ∃ a : ℤ, x = F x p ∧ S.f (F x p) = a := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨σ, ⟨p, -, s, f⟩, m⟩ := (Densities.chebotarev s).exists_mem_open ((o Z.card B).preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩
    have ⟨e, f⟩ := Classical.epsilon_spec (p := fun σ : GalQ => (g : GalQ ⧸ N Z.card B) = σ ∧ IsFrobenius p σ) ⟨σ, QuotientGroup.eq.2 m, f⟩
    exact ⟨p, (s _ f).imp fun _ h => ⟨e, h.1⟩⟩
  choose p a v using this
  simp only [mem_iUnion]
  exact ⟨_, B, p, a, S.continuous_f, u, v, Z, rfl, fun g => e.ge (subset_span ⟨g, rfl⟩)⟩

end GaussianFoundations.SlidingFunctions.Systems.Proof
end
end

-- SlidingFunctions/Systems/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Polynomial
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])

theorem Proof.semisimplify [Densities] (h : IsTrace k.fixingSubgroup (char ρ.toMonoidHom)) :
    ∃ S : GaloisData k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1) := by
  obtain ⟨d, π, t, e⟩ := h.2.exists_tight
  have tr σ : (π σ).trace = (ρ σ).trace := by simpa using congrFun e σ
  refine ⟨t.system (e ▸ h), show d = r by simpa using tr 1, fun σ => ⟨tr σ, ?_, fun o =>
    (mem_kernel_char (isSemisimple_iff.2 t)).1 (e ▸ mem_kernel_of_eq_one (ρ := ρ.toMonoidHom) o)⟩⟩
  change (π σ).charpoly = _
  refine map_injective _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective ?_
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((π σ).charpoly_monic.map _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((ρ σ).charpoly_monic.map _)]
  congr 2
  exact Arithmetic.eq_of_power_sums fun j => by rw [← Arithmetic.trace_pow, ← Arithmetic.trace_pow, ← map_pow, ← map_pow, tr]

theorem Proof.of_finite [Densities] (h : (range ρ).Finite) (i : ∀ σ, ∃ a : ℤ, (ρ σ).trace = a) :
    IsSemisimple ρ ∧ (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) ∧ SmallTraces ρ 0 := by
  let N := ρ.toMonoidHom.ker.map (Subgroup.subtype _)
  have one σ (m : σ.1 ∈ N) : ρ σ = 1 := (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 m
  have o : IsOpen (N : Set GalQ) := k.fixingSubgroup_isOpen.isOpenMap_subtype_val _ <| by
    convert (h.sdiff (t := {1})).isClosed.isOpen_compl.preimage (map_continuous ρ)
    ext σ; simp only [mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_range_self, true_and, not_not]; rfl
  have := finiteIndex_of_isOpen o
  choose a e using forall_mem_range (f := ρ) (p := fun A : Matrix (Fin r) (Fin r) ℚ_[ℓ] => ∃ a : ℤ, A.trace = a) |>.2 i
  have := h.to_subtype
  obtain ⟨C, b⟩ := Finite.exists_le fun A : range ρ => |(a A A.2 : ℝ)|
  refine ⟨semisimple_of_restrict (H := N) (ρ := ρ.toMonoidHom) (Subgroup.map_subtype_le _) fun V _ => V.exists_isCompl.imp fun W c => ⟨fun g x m => ?_, c⟩,
    (tendsto_primeOf.eventually (inertia_le_of_isOpen o)).mono fun 𝔭 l σ i => one _ (l (residue 𝔭).1 (ideals.inInertiaAt_inInertia i).mem),
    C, Densities.densityOne_iff.2 (.of_forall fun _ _ _ σ _ => ⟨_, e _ ⟨σ, rfl⟩, by simpa using b ⟨_, σ, rfl⟩⟩)⟩
  rwa [show ρ.toMonoidHom.comp _ g = 1 from one _ g.2, Matrix.one_mulVec]

theorem calculus {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) : Calculus :=
  have := densities T
  { semisimplify ρ u s := Proof.semisimplify ρ (isTrace_char ρ u s), of_finite ρ := Proof.of_finite ρ, countable _ _ := Proof.countable }

end GaussianFoundations.SlidingFunctions.Systems
end

-- SlidingFunctions/SatoTate/Orthogonality.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Filter Topology NumberField Systems Systems.Calculus ComplexConjugate
open Motives (inertia IsFrobenius eventually_primes_iff)
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w w' : ℤ} {𝔭 : PrimeIndex k}
  {σ τ : k.fixingSubgroup}

theorem size_eq : size w 𝔭 = (√(normOf 𝔭) : ℂ) ^ w := by
  rw [size, Real.rpow_div_two_eq_sqrt _ (by positivity)]; simp

theorem norm_size : ‖size w 𝔭‖ = size w 𝔭 := congr_arg _ (Complex.norm_of_nonneg (by positivity))

variable [Calculus]

theorem one_lt_sqrt (𝔭 : PrimeIndex k) : 1 < √(normOf 𝔭) :=
  Real.lt_sqrt_of_sq_lt (mod_cast (ideals k).normOf_eq 𝔭 ▸ Nat.one_lt_pow ((ideals k).degOf_pos 𝔭).ne' ((ideals k).prime_primeOf 𝔭).one_lt)

theorem sqrt_ne_zero (𝔭 : PrimeIndex k) : (√(normOf 𝔭) : ℂ) ≠ 0 := mod_cast (one_pos.trans (one_lt_sqrt 𝔭)).ne'

theorem size_ne_zero : size w 𝔭 ≠ 0 := by rw [size_eq]; exact zpow_ne_zero _ (sqrt_ne_zero 𝔭)

theorem size_inj : size w 𝔭 = size w' 𝔭 ↔ w = w' := by
  simp only [size_eq]; exact_mod_cast zpow_right_inj₀ (one_pos.trans (one_lt_sqrt 𝔭)) (one_lt_sqrt 𝔭).ne'

theorem frob (𝔭 : PrimeIndex k) : IsFrobAt 𝔭 (frobAt 𝔭) := (ideals k).isFrobAt_frobAt 𝔭

theorem cyclo_eq (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) : cyclo ι σ = (√(normOf 𝔭) : ℂ) ^ 2 := by
  rw [cyclo_frobAt f (S.goodAt_iff.1 g).inertia_le (S.goodAt_iff.1 g).ne, ← Complex.ofReal_pow]; simp

theorem exists_frobAt {p} (g : S.Good p) (f : IsFrobenius p σ) : ∃ 𝔭, normOf 𝔭 = p ∧ S.GoodAt 𝔭 ∧ IsFrobAt 𝔭 σ := by
  obtain ⟨𝔭, a, b, -⟩ := (ideals k).exists_selects g.prime f g.inertia_le
  have e := (a _).2 ⟨1, rfl⟩
  have d := Nat.dvd_one.1 ((b 1).pow_mem.1 (by simpa only [inv_one, one_mul, mul_one, pow_one] using σ.2))
  exact ⟨𝔭 1, by rw [(ideals k).normOf_eq, d, e, pow_one], S.goodAt_iff.2 (e ▸ g), by simpa [d] using (b 1).isFrobAt⟩

theorem exists_conj_frob (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (f' : IsFrobAt 𝔭 τ) : ∃ γ, S.hom ι τ * S.hom ι γ = S.hom ι γ * S.hom ι σ := by
  obtain ⟨γ, i⟩ := (ideals k).isFrobAt_exists_conj f f'
  obtain ⟨_, e⟩ := (S.goodAt_iff.1 g).unramified ((ideals k).inInertiaAt_inInertia i)
  have : S.hom ι ((γ * σ * γ⁻¹)⁻¹ * τ) = 1 := congr(ι.mapMatrix $e).trans (map_one _)
  exact ⟨γ, by rw [← mul_inv_cancel_left (γ * σ * γ⁻¹) τ, map_mul, this, mul_one, ← map_mul, inv_mul_cancel_right, map_mul]⟩

theorem IdealMean.of_induce {x : GalQ → ℂ} {m : ℂ} (h : PrimeMean (fun p => induce k.fixingSubgroup ⊤ x (frobOf p) / radius p w) m) (c : x ∈ classes ℂ k.fixingSubgroup)
    (g : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ x p) {F : PrimeIndex k → k.fixingSubgroup} (f : ∀ᶠ 𝔭 in cofinite, IsFrobAt 𝔭 (F 𝔭)) :
    IdealMean (fun 𝔭 => x (F 𝔭) / size w 𝔭) m := by
  refine PrimeMean.congr h ?_
  filter_upwards [eventually_primes_iff.2 g, eventually_primes_iff.2 (inertia_le_of_isOpen k.fixingSubgroup_isOpen), eventually_ofNorm f] with p g i f
  rw [← pow_one (frobOf p), (ideals k).induce_pow p.2 (isFrobenius_frobOf p.2).mod i c g.le, Finset.sum_div]
  refine Finset.sum_congr (by simp [ofNorm]) fun 𝔭 m => ?_
  rw [← under_of_norm (mem_ofNorm.1 m)] at g
  rw [g.frobAt_pow c (frob 𝔭) (f 𝔭 m)]
  simp [(Finset.mem_filter.1 m).2, size, radius, mem_ofNorm.1 m]

variable [Weights]

theorem counts (ι : ℚ_[ℓ] →+* ℂ) : Counts k := by
  have m := IsMotive.unit (ι := ι) k.fixingSubgroup_isOpen
  have := IdealMean.of_induce ((Weights.motives ι).mean m (w := 0) ⟨1, .of_forall fun _ _ _ _ => by rw [unit_apply]; split <;> simp [radius]⟩)
    m.isChar.mem_classes m.eventually_good (.of_forall frob)
  rw [ite_eq_left ⟨0, by simp⟩] at this
  exact ⟨by simpa [size] using this.map Complex.reCLM⟩

theorem mean_motive {U : Motive S ι} (h : U.HasWeight w) (n : ¬U.IsPower) : IdealMean (fun 𝔭 => (U.ρ (frobAt 𝔭)).trace / size w 𝔭) 0 := by
  have := IdealMean.of_induce ((Weights.motives ι).mean U.isMotive ((Weights.system S ι).hasWeight_iff.1 h))
    U.isMotive.isChar.mem_classes U.isMotive.eventually_good (.of_forall frob)
  rw [ite_eq_right fun t => by exact n (U.isPower_iff.2 t)] at this
  simpa using this

theorem orthogonality : Orthogonality := by
  intro k _ ℓ _ S S' ι U U' w w' h h' F f
  have := counts (k := k) ι
  have le {S : GaloisData k ℓ} {U : Motive S ι} {w} (h : U.HasWeight w) : ∀ᶠ 𝔭 in cofinite, ‖(U.ρ (F 𝔭)).trace / size w 𝔭‖ ≤ dim U.char := by
    filter_upwards [f, S.eventually_goodAt] with 𝔭 f g
    rw [norm_div, size, Complex.norm_of_nonneg (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (by simpa using U.isMotive.isChar.norm_le (F 𝔭).2 fun z m => (h 𝔭 _ g f z (eigen_char U.ρ _ ▸ m)).le)
  refine IdealMean.hasMean ?_ (((le h).and (le h')).mono fun _ l => norm_mul_le_of_le l.1 ((Complex.norm_conj _).trans_le l.2))
  have c := U.isMotive.isChar.mem_classes
  convert IdealMean.of_induce ((Weights.motives ι).mean_mul U.isMotive U'.isMotive ((Weights.system S ι).hasWeight_iff.1 h)
    ((Weights.system S' ι).hasWeight_iff.1 h')) ⟨fun σ m => by simp [c.1 σ m], fun g m σ => by simp [c.2 g m, U'.isMotive.isChar.mem_classes.2 g m]⟩
    ((U.isMotive.eventually_good.and U'.isMotive.eventually_good).mono fun _ g p => (g.1 p).mul ((g.2 p).comp conj)) f using 2 with 𝔭
  · change _ = _ / size (w + w') 𝔭
    simp [size_eq, zpow_add₀ (sqrt_ne_zero 𝔭), div_mul_div_comm]
  · exact (U.isTwist_iff U').trans (exists_congr fun j => by rw [mul_comm]; rfl)

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

