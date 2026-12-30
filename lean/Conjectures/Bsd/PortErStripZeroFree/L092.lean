import Conjectures.Bsd.PortErStripZeroFree.L053
import Conjectures.Bsd.PortErStripZeroFree.L066
import Conjectures.Bsd.PortErStripZeroFree.L081
import Conjectures.Bsd.PortErStripZeroFree.L084
import Conjectures.Bsd.PortErStripZeroFree.L087
import Conjectures.Bsd.PortErStripZeroFree.L088
import Conjectures.Bsd.PortErStripZeroFree.L090

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/Primes.lean
section
noncomputable section
namespace GaussianFoundations.Cross
end GaussianFoundations.Cross
section
open GaussianFoundations GaussianFoundations.Cross
open Filter Topology Rules MeasureTheory Set ArithmeticFunction
open scoped ContDiff
open Zeros (Spectrum Full primeMeasure Riemann)
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {ℓ : ℝ} {κ : Measure Z} {S : Spectrum Z} {β : Type} [Fintype β]

theorem GaussianFoundations.Flow.HasLength.short {H : Subgroup Z} (h : Z.HasLength H ℓ) (u) (m : u ∈ H) (l : |Z.pos u| < ℓ) : Z.pos u = 0 := by
  obtain ⟨n, e⟩ := h.dvd u m
  rw [e, abs_mul, abs_of_pos h.pos, mul_lt_iff_lt_one_left h.pos] at l
  simp [e, Int.abs_lt_one_iff.1 (mod_cast l : |n| < 1)]

theorem GaussianFoundations.Flow.HasLength.multiple {H : Subgroup Z} (h : Z.HasLength H ℓ) (j : ℕ) : ∃ u ∈ H, Z.pos u = j * ℓ :=
  let ⟨u, m, e⟩ := h.mem; ⟨u ^ j, pow_mem m j, by simp [e]⟩

theorem GaussianFoundations.Cross.sum_corank_le {T : Type*} [Lattice T] [BoundedOrder T] [RankLattice T] (X : T) (K : β → T) (s : Finset β) :
    ∑ i ∈ s, (rk (⊤ : T) - rk (X ⊔ K i)) + (rk (⊤ : T) - rk (s.inf K)) ≤ rk (⊤ : T) - rk X + ∑ i ∈ s, (rk (⊤ : T) - rk (K i)) := by
  have : exc X (s.inf K) ≤ ∑ i ∈ s, exc X (K i) := by
    induction s using Finset.cons_induction with
    | empty => simp [exc]
    | cons i s n ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]
  simp only [exc, Finset.sum_sub_distrib] at this ⊢
  linarith [rk_mono (le_sup_left (a := X) (b := s.inf K))]

theorem GaussianFoundations.Cross.weight_of_quadratic {c : ℝ} (h : ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → c * b < (1 - a) ^ 2 → C.box 1 a b = 0) (t : ℝ) :
    Weight C (Real.exp t) (1 - (|c| + 1) * Real.exp (-t)) := fun a b p q l => by
  have x : 0 < (|c| + 1) * Real.exp (-t) := by positivity
  have y : 0 ≤ Real.exp t * b := by positivity
  have e : (|c| + 1) * Real.exp (-t) * (Real.exp t * b) = (|c| + 1) * b := by rw [Real.exp_neg]; field_simp
  exact h a b p q (by linarith) ((mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c]) q).trans_lt (by rw [← e]; nlinarith))

theorem GaussianFoundations.Cross.weight_one (h : ∀ {a b}, 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0) {t : ℝ} (n : 0 ≤ t) : Weight C (Real.exp t) 1 := fun a b p q l =>
  C.box_le (by nlinarith [Real.one_le_exp n]) le_rfl le_rfl (h p q)

variable [C.Wide] [C.Subadditive] [C.Flat] [C.Cancels] [C.Composes] {Φ : β → Lin} [∀ i, Tensor (Φ i)] {x : ∀ i, PPoint C.Const C.Alg (Φ i)}
  {H : β → Subgroup Z}

theorem GaussianFoundations.Cross.Orbits.le_atom (o : Orbits x H ℓ) (k : C.energy.Crosses κ) (l : ∀ i, Z.HasLength (H i) ℓ) (p : 0 < ℓ) {j : ℕ} (q : 0 < j) {w}
    (wt : Weight C (Real.exp (j * ℓ)) w) : .ofReal (Fintype.card β * ℓ * w) ≤ κ {z | Z.pos z = j * ℓ} :=
  (o.le_measure k p.le (by positivity) (fun i => (l i).multiple j) wt).trans (measure_mono (iUnion_subset fun _ _ => pos_of_classes))

variable (C) in
structure GaussianFoundations.Cross.Solved (κ : Measure Z) (S : Spectrum Z) : Prop where
  crosses : C.energy.Crosses κ
  gives : S.Gives C.energy
  integral : S.Integral
  full : Full κ
  binomial {a b} : 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0

theorem GaussianFoundations.Cross.exists_solved [Riemann] [C.Sharp] (k : C.energy.Crosses κ) (p : Zeros.Periodic κ) : ∃ S, Solved C κ S :=
  let ⟨S, g⟩ := Zeros.EnergyFormula.out k (Zeros.LossIsFinite.out k p)
  ⟨S, k, g, S.integral_of_thetaNonneg (Zeros.thetaNonneg C S.isTrace S.hasMargins fun _ => g.of_test), Zeros.IsFull.out k g,
    Zeros.binomial g k (Zeros.IsFull.out k g)⟩

namespace GaussianFoundations.Cross.Solved
end GaussianFoundations.Cross.Solved
section
open GaussianFoundations GaussianFoundations.Cross GaussianFoundations.Cross.Solved
variable (h : Solved C κ S)
include h

theorem GaussianFoundations.Cross.Solved.prime [Nonempty β] (o : Orbits x H ℓ) (l : ∀ i, Z.HasLength (H i) ℓ) : Fintype.card β = 1 ∧ ∃ p : ℕ, p.Prime ∧ ℓ = Real.log p := by
  have p := (l Classical.ofNonempty).pos
  have one : (1 : ℝ) ≤ Fintype.card β := mod_cast Fintype.card_pos
  have le : .ofReal (Fintype.card β * ℓ) ≤ primeMeasure {ℓ} := by
    rw [← h.full, Measure.restrict_eq_self _ (by simpa), Measure.map_apply Z.measurable_pos (by simp)]
    simpa [preimage] using o.le_atom h.crosses l p one_pos (weight_one h.binomial (by positivity))
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Real.log n = ℓ := by
    by_contra! no
    simp only [Zeros.primeMeasure_singleton, no, ite_false, tsum_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at le; nlinarith
  rw [Zeros.primeMeasure_log (by rintro rfl; simp at p), ENNReal.ofReal_le_ofReal_iff vonMangoldt_nonneg] at le
  have up := vonMangoldt_le_log (n := n)
  refine ⟨Nat.cast_injective (R := ℝ) (by push_cast; nlinarith), n.minFac, Nat.minFac_prime (by rintro rfl; simp at p), ?_⟩
  rw [vonMangoldt_apply] at le up; split_ifs at le up <;> nlinarith

theorem GaussianFoundations.Cross.Solved.frobenius {Φ : Unit → Lin} [∀ i, Tensor (Φ i)] {x : ∀ i, PPoint C.Const C.Alg (Φ i)} {θ : Z} (p : 0 < Z.pos θ)
    (o : Orbits x (fun _ => .zpowers θ) (Z.pos θ)) {j : ℕ} (q : 0 < j) : .ofReal (Z.pos θ) ≤ κ (conjugatesOf (θ ^ j)) := by
  refine le_trans (by simp) ((o.le_measure h.crosses p.le (by positivity) (fun _ => (Z.hasLength_zpowers p).multiple j)
    (weight_one h.binomial (by positivity))).trans (measure_mono (iUnion_subset fun _ => ?_)))
  rintro _ ⟨g, _, ⟨n, rfl⟩, e, rfl⟩
  obtain rfl : n = j := by have := mul_right_cancel₀ p.ne' ((Z.pos_zpow θ n).symm.trans e); exact_mod_cast this
  exact isConj_iff.2 ⟨g, by simp⟩

theorem GaussianFoundations.Cross.Solved.tame {ψ : ℝ → ℝ} (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (n : 0 ≤ ψ) : C.energy.Tame (ψ ∘ Z.pos) :=
  ⟨(h.gives.of_test (Zeros.flowTestFunctions.comp_pos d k) fun _ => n _).1, d.continuous.comp Z.continuous_pos⟩

theorem GaussianFoundations.Cross.Solved.cross {ψ ψ' : ℝ → ℝ} (t : C.energy.Tame (ψ ∘ Z.pos)) (t' : C.energy.Tame (ψ' ∘ Z.pos)) (lt : ∀ x ∈ tsupport ψ, ∀ y ∈ tsupport ψ', x < y) :
    Crossing C 0 (ψ ∘ Z.pos) (ψ' ∘ Z.pos) ∧ C.cross 0 (ψ ∘ Z.pos) (ψ' ∘ Z.pos) = ∫ ξ, (∫ σ, Real.exp σ * ψ σ * ψ' (σ + ξ)) ∂primeMeasure := by
  have d : Disjoint (tsupport (ψ ∘ Z.pos)) (tsupport (ψ' ∘ Z.pos)) := disjoint_left.2 fun z m m' =>
    (lt _ (tsupport_comp_subset_preimage ψ Z.continuous_pos m) _ (tsupport_comp_subset_preimage ψ' Z.continuous_pos m')).false
  refine ⟨⟨.zero, t.1, t'.1, inf_eq_zero t.nonneg t'.nonneg d⟩, (h.crosses.len .zero t t' d).trans ?_⟩
  have c : Continuous ψ := by simpa [Function.comp_def] using t.2.comp Z.continuous_real
  have c' : Continuous ψ' := by simpa [Function.comp_def] using t'.2.comp Z.continuous_real
  rw [← h.full, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_map (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))
    (StronglyMeasurable.integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable]
  · congr 1; ext z
    rw [← Z.measurePreserving_pos.map_eq, integral_map (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))]; simp [Flow.exp]
  · intro ξ m; by_contra ne
    obtain ⟨σ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne; simp only [mul_ne_zero_iff] at ne
    exact m (by simpa using lt _ (subset_tsupport ψ ne.1.2) _ (subset_tsupport ψ' ne.2))

end

end
end
end

-- Zeros/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules MeasureTheory Set Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [PurePlaces c] [Fibres c]
  [Graphs c] [GraphHeights c] [GraphBoxes c] {β : Type} [Fintype β] {ℓ : ℝ}

theorem pack_sup {F : Lin} [Tensor F] {ι : Type} [Finite ι] {Φ : F.Sub (ι ⊕ Unit)} (p : IsPacking Φ) {X Y : F.Sub ι} (i : Indep X Φ) (j : Indep Y Φ) :
    pack Φ (X ⊔ Y) = pack Φ X ⊔ pack Φ Y :=
  p.packs.pack_sup (Indep.of_apart (Class.packBase _ i.symm.apart)).symm (Indep.of_apart (Class.packBase _ j.symm.apart)).symm

theorem orbits_of {Φ : β → Lin} [∀ i, Tensor (Φ i)] (x : ∀ i, c.Valued (Φ i)) (l : ∀ i, Z.HasLength (c.periods (x i)) ℓ)
    (h : ∀ (n : β → ℕ) (A : ∀ i, Fin (n i) → Z → ℝ), (∀ i j, IsProfile (A i j) ∧ Continuous (A i j) ∧ tsupport (A i j) ⊆ Z.pos ⁻¹' Ioo 0 ℓ) →
      (∀ i, Pairwise fun j k => ∀ s ∈ tsupport (A i j), ∀ s' ∈ tsupport (A i k), s⁻¹ * s' ∉ c.periods (x i)) → ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ∀ E : L.Sub (Fin k), c.C E → ∑ i, ∑ j, (k - rk (x i E ⊔ x i (c.K k (A i j)))) ≤ k - rk E + ε) :
    Cross.Orbits (C := c.square) x (fun i => c.periods (x i)) ℓ := by
  refine ⟨fun i => c.isClosed_periods _, fun i => (l i).short, fun i u m X a => m X a, fun n A p far ε hε => frequently_wide fun S cS w => ?_⟩
  obtain ⟨k, h, pos, le⟩ := ((h n A p far ε hε).and ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop w))).exists
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c pos countable_empty
  obtain ⟨g, d⟩ := Site.exists_disjoint f.factor.countable cS
  refine ⟨f.factor.copy g, le, d, fun X Y => ?_⟩
  have ex X : ∃ E, c.C E ∧ On f.Sᶜ E ∧ f.Γ X = pack f.Φ E :=
    let ⟨_, b, e⟩ := f.exists_Γ X; ⟨_, Class.reindex _ (c.σ.const_Γ ..), Class.reindex _ (f.off_Γ (f.dom_sheaf b.1)), e⟩
  obtain ⟨E, k, o, e⟩ : ∃ E, c.C E ∧ On f.Sᶜ E ∧ (f.factor.copy g).Γ X ⊔ (f.factor.copy g).Γ Y = perm g (pack f.Φ E) := by
    obtain ⟨E, k, o, e⟩ := ex (perm g⁻¹ X); obtain ⟨E', k', o', e'⟩ := ex (perm g⁻¹ Y)
    exact ⟨_, Class.sup _ k k', Class.sup _ o o', by rw [pack_sup f.packing (f.indep o) (f.indep o'), Hom.map_sup, ← e, ← e']; rfl⟩
  have := f.pos
  rw [e]
  change ∑ i, ∑ j, (f.k : ℝ) * (1 - rk (x i _ ⊔ x i (perm g (pack f.Φ (c.K f.k (A i j)))))) ≤ f.k * _ + ε
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) ((h E k).trans_eq ?_)
  · have a := c.alg_of_const f.const; have aE := c.alg_of_const k; have aK := c.alg_K f.k (A i j)
    have iK := f.indep (f.off (c.on_K f.k (A i j)))
    have i₁ := (x i).indep aE a (f.indep o); have i₂ := (x i).indep aK a iK; have q := (x i).isPacking f.const f.packing
    rw [(x i).map_perm g (Class.pack _ a aE), (x i).map_perm g (Class.pack _ a aK), ← Hom.map_sup, Emb.rk_eq,
      (x i).map_pack f.const f.packing aE (f.indep o), (x i).map_pack f.const f.packing aK iK, ← pack_sup q i₁ i₂, q.rk_pack (i₁.sup_left i₂), Nat.card_fin]
    field_simp
  · rw [Emb.rk_eq, f.packing.rk_pack (f.indep o), Nat.card_fin]; field_simp

theorem orbits_points {F : Lin} [Tensor F] (x : β → c.Valued F) (l : ∀ i, Z.HasLength (c.periods (x i)) ℓ)
    (same : ∀ i j, ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x i X = x j X) (diff : ∀ i j s s', c.Meet (x i) s (x j) s' → i = j) :
    Cross.Orbits (C := c.square) x (fun i => c.periods (x i)) ℓ := orbits_of x l fun n A p far ε hε => by
  have t := c.tendsto_corank (β := Σ i, Fin (n i)) (x := fun a => x a.1) (D := fun a => c.graph (A a.1 a.2)) (fun _ _ => same _ _)
    (fun a => (p a.1 a.2).1.compact) (fun a => c.pureOn_graph (p a.1 a.2).1 (subset_tsupport _)) fun ⟨i, j⟩ ⟨i', j'⟩ ne s m s' m' e => by
      obtain rfl := diff i i' s s' e
      exact far i (by simpa using ne) s m s' m' (c.meet_self.1 e)
  simp only [c.mass_graph (p _ _).1] at t
  filter_upwards [t.eventually (le_mem_nhds (sub_lt_self _ hε))] with k h E cE
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty β
  · have := rk_le_card E; simp at this ⊢; linarith
  have le := sum_corank_le (x i E) (fun a : Σ i, Fin (n i) => x a.1 (c.K k (A a.1 a.2))) .univ
  have le' := Finset.sum_le_sum (s := .univ) fun (a : Σ i, Fin (n i)) _ => show k - rk (x a.1 (c.K k (A a.1 a.2))) ≤ ∫ σ, A a.1 a.2 σ by
    rw [(x _).rk_eq (c.alg_K _ _), c.rk_K (p _ _).1, sub_le_comm]; exact le_max_left ..
  rw [Fibres.corank, show (inter fun a : Σ i, Fin (n i) => x a.1 ((c.graph (A a.1 a.2)).K k)) = Finset.univ.inf fun a : Σ i, Fin (n i) =>
    x a.1 (c.K k (A a.1 a.2)) by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Curve.K], Nat.card_fin] at h
  rw [rk_top, Nat.card_fin, (x i).rk_const cE, Fintype.sum_sigma] at le
  simp only [same _ i E cE]; linarith

theorem orbits_point {F : Lin} [Tensor F] (x : c.Valued F) (l : Z.HasLength (c.periods x) ℓ) :
    Cross.Orbits (C := c.square) (fun _ : Unit => x) (fun _ => c.periods x) ℓ := orbits_points _ (fun _ => l) (by simp) (by simp)

theorem orbits_places (v : β → c.Periodic) (l : ∀ i, Z.pos (v i).period = ℓ) (diff : ∀ i j, v i ≈ v j → i = j) :
    Cross.Orbits (C := c.square) (fun i => c.place (v i).place) (fun i => c.stab (v i).place) ℓ := by
  refine orbits_of (fun i => c.place (v i).place) (fun i => show Z.HasLength (c.stab _) ℓ from (v i).stab_eq ▸ l i ▸ Z.hasLength_zpowers (v i).pos)
    fun n A p far ε hε => ?_
  classical
  obtain ⟨τ, pos, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    let ⟨y, h⟩ := (p i j).2.1.exists_forall_ge_of_hasCompactSupport (p i j).1.compact
    show ∀ᶠ τ in atTop, ∀ z, A i j z ≤ τ from (eventually_ge_atTop _).mono fun _ l z => (h z).trans l)).exists
  let P i : GaussianFoundations.Orbits.Packing (GaussianFoundations.Orbits.domain (v i).period) :=
    { ι := {j // (tsupport (A i j)).Nonempty}, set := fun j => tsupport (A i j.1), pt := fun j => j.2.some, compact := fun j => (p i j.1).1.compact,
      pt_mem := fun j => j.2.some_mem, subset := fun j => (p i j.1).2.2.trans (preimage_mono (l i ▸ Ioo_subset_Ico_self)),
      disjoint := fun j k ne => disjoint_left.2 fun s m m' => far i (Subtype.coe_ne_coe.2 ne) s m s m' (by simp) }
  filter_upwards [Curve.Periodic.sum_conditions_le .univ v (fun i _ j _ => diff i j) pos P hε] with k h E cE
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((h Unit (E.left Unit) (Class.left _ (c.C.neutral cE))).trans_eq (by simp [exc]))
  rw [← Finset.sum_filter_of_ne (p := fun j => (tsupport (A i j)).Nonempty) fun j _ => by
    contrapose!; rw [tsupport_eq_empty_iff]; intro e; simp [e], Finset.sum_subtype (F := inferInstance) (p := fun j => (tsupport (A i j)).Nonempty) _ (by simp)]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Curve.conditions, Curve.place_apply, Lax.map_left, ← left_sup, exc, top_sup_eq, rk_top, rk_left, Nat.card_prod, Nat.card_fin,
    Nat.card_unique, Nat.cast_one, mul_one, one_mul]
  gcongr; apply rk_mono; apply sup_le_sup le_rfl; apply Lax.mono
  exact c.K_anti (p i j.1).1 (GaussianFoundations.Orbits.isProfile_bar pos.le (p i j.1).1.compact)
    (le_indicator (fun z _ => le i j.1 z) fun z m => (image_eq_zero_of_notMem_tsupport m).le) k

instance [Zeros.Riemann] : HasZeros c := by
  refine ⟨fun ⟨⟨C, box⟩, primes⟩ => ?_⟩
  obtain ⟨κ, k⟩ := exists_crosses c.square
  obtain ⟨S, h⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨h.binomial, fun x _ l => (h.prime (orbits_point x l) fun _ => l).2, fun v v' e => ?_, fun x x' ℓ same l l' => ?_, fun {N θ} e => ?_, ?_⟩
  · by_contra ne
    have l : ∀ i, Z.pos (![v, v'] i).period = Z.pos v'.period := by simp [e]
    simpa using (h.prime (orbits_places ![v, v'] l (by simp [ne, mt Setoid.symm ne])) fun i =>
      (![v, v'] i).stab_eq ▸ l i ▸ Z.hasLength_zpowers (![v, v'] i).pos).1
  · by_contra! ne
    have l : ∀ i, Z.HasLength (c.periods (![x, x'] i)) ℓ := by simp [l, l']
    have ne' s s' : ¬c.Meet x' s x s' := fun m => ne s' s fun _ _ B a => (m B a).symm
    simpa using (h.prime (orbits_points ![x, x'] l (fun i j _ _ X k => by fin_cases i <;> fin_cases j <;> simp [same X k]) (by simp [ne, ne'])) l).1
  · refine Zeros.GivesEulerProducts.out k h.gives h.integral fun p prime le => ?_
    obtain ⟨e, v, s⟩ := e p prime le
    have pos : 0 < Z.pos (θ p) := e ▸ Real.log_pos (mod_cast prime.one_lt)
    have s : c.periods (c.place v) = _ := s
    exact ⟨e, fun j q => e ▸ h.frobenius pos (s ▸ orbits_point (c.place v) (s ▸ Z.hasLength_zpowers pos)) q⟩
  · intro ψ ψ' n d d' s s' p p' lt m
    obtain ⟨cr, e⟩ := h.cross (h.tame d s p) (h.tame d' s' p') lt
    have m : mass (0 + ψ ∘ Z.pos + ψ' ∘ Z.pos) < n := by
      rwa [zero_add, mass_add cr.2.profile cr.3.profile, show mass (ψ ∘ Z.pos) = _ from Zeros.Binom.mass_plain ψ,
        show mass (ψ' ∘ Z.pos) = _ from Zeros.Binom.mass_plain ψ']
    obtain ⟨f, rfl, -⟩ := Rules.exists_frame c (Nat.cast_pos.1 ((mass_nonneg cr.fin.profile).trans_lt m)) countable_empty
    have i φ := f.indep (f.off (c.on_K f.k φ)); have n := c.C.neutral f.const
    have b {φ} (h : c.square.Fin φ) := f.packing.bundle_of_bundle_pack n (i φ) (f.factor.bundle_kernel_of_finite h)
    refine ⟨b cr.2, b cr.3, ?_⟩
    rw [← e, ← (cr.plain f.factor m).2.1, Sheaf.top_len, Sheaf.height_sheaf_sup (b cr.2) (b cr.3), Sheaf.height_sheaf_sup (f.factor.bundle_kernel_of_finite cr.2) (f.factor.bundle_kernel_of_finite cr.3)]
    change _ = (f.k : ℝ) * (ht (pack f.Φ (c.K _ _)) + ht (pack f.Φ (c.K _ _)) - ht (pack f.Φ (c.K _ _) ⊓ pack f.Φ (c.K _ _)))
    rw [← f.packing.packs.pack_inf, f.packing.ht_pack n (b cr.2) (i _), f.packing.ht_pack n (b cr.3) (i _),
      f.packing.ht_pack n (Class.inf _ (b cr.2) (b cr.3)) ((i _).inf_left (i _)), Nat.card_fin]
    have := f.pos; field_simp

end Cross

theorem Curve.hasZeros {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c]
    [Fibres c] [Graphs c] [GraphHeights c] [GraphBoxes c] (rh : RiemannHypothesis) : HasZeros c :=
  have := GaussianFoundations.Zeros.riemann rh; inferInstance

end GaussianFoundations
end
end

-- Motives/Crossings/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Graphs Rules Filter Topology MeasureTheory Set
open Motives (ReductionLE Onto)
open Integers (placesOver)
open scoped Pointwise ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

structure Crossings.Steady (J : L.Place → ℝ) (P ε : ℝ) (X Y : ℝ → L.Sub Unit) : Prop where
  bdl (t) : Bdl (X t) ∧ Bdl (Y t)
  sup_eq : X 0 ⊔ Y 0 = ⊤
  ht_lt : ht (X 0) + ht (Y 0) - ht (X 0 ⊓ Y 0) < (1 - rk (Y 0)) * (P + ε)
  crosses (t) : excMod ((Real.exp t * P) • J) (X t) (Y t) = 0
  apart {t} : (∀ n : ℤ, ε ≤ |t - n * P|) → excMod J (Y t) (Y 0) = 1 - rk (Y 0)

variable (c : Curve L Z) [MovingDivisors c] [Graphs c]

namespace Curve

def crossTail (B C : Z → ℝ) (v : L.Place) (a : ℝ) : ℝ :=
  tailOf (.fst + .snd) ((c.K ⌈mass (B ⊔ C)⌉₊ C).prod (c.K ⌈mass (B ⊔ C)⌉₊ B)) v a

def crossLen (B C : Z → ℝ) (v : L.Place) : ℝ := ∫ a in Ioi 0, c.crossTail B C v a

def Vanishes (C B : Z → ℝ) (v : L.Place) (a : ℝ) : Prop := ∀ b ∈ Ico 0 a, c.crossTail B C v b = mass B

variable [GraphBoxes c]

def Below (m a b : ℝ) : Prop := ∃ ε > 0, GraphBoxes.ℓ c (m - ε) (a + ε) (b + ε) = 0

structure IsLimit (v : L.Place) (κ : Measure Z) : Prop where
  radon : Zeros.RadonOn {1}ᶜ κ
  bounded {B C} : Zeros.Within univ B → Zeros.Within (tsupport B)ᶜ C → ∃ a, c.crossTail B C v a = 0
  tendsto {P} : Zeros.Within {1}ᶜ P → Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 (∫ z, P z ∂κ))

structure IsLocal (v : L.Place) (κ : Measure Z) : Prop extends c.IsLimit v κ where
  len {B C} : Zeros.Within univ B → Zeros.Within (tsupport B)ᶜ C → c.crossLen B C v = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ
  support {z} : z ≠ 1 → (z ∈ κ.support ↔ z ∈ c.stab v)
  inv : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹
  vanishes {B P C} : Zeros.Within univ B → Zeros.Within {1}ᶜ P → IsOpenProfile C →
    (∀ x ∈ tsupport B, ∀ y ∈ tsupport P, c.Below (C (x * y)) (B x) (P y / Z.exp x)) → c.Vanishes C B v (∫ z, P z ∂κ)

def κ : L.Place → Measure Z := Classical.epsilon fun κ => Measurable κ ∧ (∀ v, Zeros.RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v)

def κTotal : Measure Z := volume.bind c.κ

def ord (p : Nat.Primes) (v : L.Place) : ℝ := (c.κ v).real (Z.pos ⁻¹' {Real.log p}) / Real.log p

def factor (w : ℕ) : GaussianFoundations.Rules.Factor c.square := (Rules.exists_frame c (lt_max_of_lt_right (b := w) Nat.one_pos) countable_empty).choose.factor

theorem exists_frame_eq {w : ℕ} (p : 0 < w) : ∃ f : Frame c, f.k = w ∧ c.factor w = f.factor :=
  ⟨_, (Rules.exists_frame c (lt_max_of_lt_right (b := w) Nat.one_pos) countable_empty).choose_spec.1.trans (max_eq_left p), rfl⟩

theorem width_factor {w : ℕ} (p : 0 < w) : (c.factor w).width = w := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq p; rw [e]; rfl

abbrev kernel (w : ℕ) (ψ : Z → ℝ) : L.Sub Unit := (c.factor w).K ψ

open Classical in
def energy (ψ : Z → ℝ) : ℝ≥0∞ := if c.square.Fin ψ then .ofReal (c.square.E ψ) else ∞

end Curve

variable [GraphBoxes c]

class LocalCrossings : Prop where
  measurable_κ : Measurable c.κ
  radon_κ (v) : Zeros.RadonOn {1}ᶜ (c.κ v)
  isLocal : ∀ᵐ v, c.IsLocal v (c.κ v)
  crosses_total : c.square.energy.Crosses c.κTotal
  excAt_K {A B C} {k : ℕ} : IsProfile A → IsProfile B → IsProfile C → mass A + mass (B ⊔ C) ≤ k →
    ∀ v a, excessAtDepth (c.K k (A + C)) (c.K k (A + B)) v a = mass B - c.crossTail B C v a
  hiddenLength_K {A B C} {k : ℕ} : c.square.Fin A → c.square.Fin B → c.square.Fin C → Disjoint (tsupport B) (tsupport C) → mass (A + B + C) < k →
    hid (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) = ht (c.K k A)
  regular_κ {P : Z → ℝ} : 0 ≤ P → Integrable P c.κTotal → c.Regular fun v => ∫ z, P z ∂c.κ v
  κ_mul : (∀ a b, 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0) → ∀ᵐ v, ∀ (S T : Set Z) (N : ℝ), IsCompact S → IsCompact T →
    1 ∉ S → 1 ∉ T → 1 ∉ S * T → (∀ z ∈ S, N ≤ Z.exp z) → (c.κ v (S * T))⁻¹ ≤ (c.κ v S)⁻¹ + (.ofReal N * c.κ v T)⁻¹

class PrimeCrossings : Prop where
  measurable_ord (p) : Measurable (c.ord p)
  ord_nonneg (p v) : 0 ≤ c.ord p v
  integral_ord (p) : ∫ v, c.ord p v = 1
  regular_ord (p) {t : ℝ} : 0 ≤ t → c.Regular (t • c.ord p)
  ord_disjoint {p q} : p ≠ q → ∀ᵐ v, c.ord p v = 0 ∨ c.ord q v = 0
  ord_pos_iff (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v ↔ Z.HasLength (c.stab v) (Real.log p)
  kernel_le (p : Nat.Primes) : ∀ᵐ v, 0 < c.ord p v → ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
    (∀ θ ∈ c.stab v, Z.pos θ = Real.log p → ∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * θ⁻¹)) →
      ReductionLE v (h * Real.log p / p * c.ord p v) (c.kernel w ψ) (c.kernel w α)
  exists_steady (p : Nat.Primes) {ε : ℝ} : 0 < ε → ∃ (w : ℕ) (ψ α : ℝ → ℝ), IsOpenProfile (ψ ∘ Z.pos) ∧ IsOpenProfile (α ∘ Z.pos) ∧
    mass (ψ ∘ Z.pos) < w ∧ mass (α ∘ Z.pos) < w ∧
    Crossings.Steady (c.ord p) (Real.log p) ε (fun t => c.kernel w fun z => ψ (Z.pos z - t)) fun t => c.kernel w fun z => α (Z.pos z - t)
  ord_eq {p : Nat.Primes} {J : L.Place → ℝ} : 0 ≤ J → ∫ v, J v = 1 → (∀ ε > 0, ∃ X Y, c.Alg (X 0) ∧ c.Alg (Y 0) ∧
    (∀ u, c.tr u (X 0) = X (Z.pos u) ∧ c.tr u (Y 0) = Y (Z.pos u)) ∧ Crossings.Steady J (Real.log p) ε X Y) → J =ᵐ[volume] c.ord p
  exists_curve {D : PrimeDivisors L Nat.Primes} {Z' : Flow} (q : Onto Z Z') : (∀ p, D.ord p =ᵐ[volume] c.ord p) → Z'.Lie →
    ∃ M : Motives.FullCurve D Z', (∀ w ψ, M.K w ψ = c.kernel w (ψ ∘ q)) ∧ (∀ ψ, M.energy ψ = c.energy (ψ ∘ q)) ∧
      (∀ p, p ∈ M.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1) ∧
      ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, q '' c.stab v = Subgroup.zpowers (M.frob (p, v))

namespace Curve
export LocalCrossings (measurable_κ radon_κ isLocal crosses_total excAt_K hiddenLength_K regular_κ κ_mul)
export PrimeCrossings (measurable_ord ord_nonneg integral_ord regular_ord ord_disjoint ord_pos_iff kernel_le exists_steady ord_eq exists_curve)
end Curve

end GaussianFoundations
end
end

-- Motives/Conductors/Defs.lean
section
namespace GaussianFoundations.Motives.Conductors
open Filter Set MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (γ : Z →ₜ* GalQ)

def TrueMod (U : Subgroup GalQ) (p : ℕ) (H : Subgroup Z) : Prop := ∃ σ, IsFrobenius p σ ∧ ∀ u ∈ H, Z.pos u = Real.log p → σ⁻¹ * γ u ∈ U

variable {γ} in
theorem TrueMod.inertia {U p H u} (h : TrueMod γ U p H) (l : Z.HasLength H (Real.log p)) (m : u ∈ H) (z : Z.pos u = 0) : γ u ∈ U := by
  obtain ⟨σ, -, h⟩ := h
  obtain ⟨θ, t, e⟩ := l.mem
  simpa [mul_assoc] using mul_mem (inv_mem (h θ t e)) (h _ (mul_mem t m) (by simp [e, z]))

variable (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

structure Matches : Prop where
  arithmetic : c.Arithmetic
  large (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] : ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ (F : Lin) (_ : Tensor F) (x : c.Valued F), Z.HasLength (c.periods x) (Real.log p) ∧ TrueMod γ E.fixingSubgroup p (c.periods x)

class AllPrimes : Prop where
  out {γ : Z →ₜ* GalQ} : Matches γ c → ∀ᵐ v : L.Place, ∀ p : ℕ, p.Prime → Z.HasLength (c.stab v) (Real.log p) → TrueMod γ (inertia p) p (c.stab v)

class Strips : Prop where
  out {γ : Z →ₜ* GalQ} : Matches γ c → ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0,
    ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup}
      c.square.Fin ψ ∧ c.square.E ψ ≤ C * h * Rules.comass ψ * (genus E + Real.log ι⁻¹)

end GaussianFoundations.Motives.Conductors
end

-- Motives/Crossings/Twist.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {w η : ℝ} {A A' B₁ B₂ ψ : Z → ℝ}

section
variable {C : Square L Z} {F F' : GaussianFoundations.Rules.Factor C} (J : C.Div)

omit [Sheaves L] in
theorem tendsto_van : Tendsto (fun G => G.width * (1 - rk (G.van J))) (wide C) (𝓝 (C.degree J)) :=
  tendsto_const_nhds.congr' ((wide_gt (C.degree J)).mono fun G l => by simp [mul_sub, G.rk_van, l.le])

variable [C.Wide] [C.Subadditive] [C.Flat]

theorem le_len_T (a : C.Fin A) (m : mass A < w) (l : w ≤ F.width) : (F.width - w) * C.degree J ≤ F.width * C.len J (F.K A) (F.T w) := by
  have t := tendsto_van J
  have t := ((t.sub (tendsto_jets (fun G => G.const_van J) t a.adj.profile)).const_mul (F.width - w)).sub (tendsto_h1_adj a m)
  simp only [sub_zero] at t
  refine le_of_tendsto t ?_
  filter_upwards [wide_disjoint F.countable] with G d
  have h₁ := F.lead (G.reg_K _) (G.bundle_kernel_of_finite a.adj) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (G.const_van J) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) ((mass_nonneg a.profile).trans m.le) l le_rfl
  have h₂ := G.excess_le_length (F.reg_K _) (F.bundle_kernel_of_finite a) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (F.const_T w) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) 0 J
  rw [F.T_width, inf_top_eq, ← Factor.symm d a.1, sup_comm, exc] at h₁
  rw [G.van_zero, inf_top_eq, zero_add] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ G.width_pos.le, mul_le_mul_of_nonneg_left h₂ F.width_pos.le]

theorem embed (d : Disjoint F.sites F'.sites) (f : C.Fin ψ) (hη : 0 < η) : ∀ᶠ α in C.thin, ∀ w, mass ψ + mass α < w → w ≤ F.width →
    mass α * (C.degree J - η) ≤ F.width * C.len J (F.K ψ ⊓ F.T w) (F'.Γ (F.K α)) := by
  obtain ⟨χ, wi, -, m⟩ := f.1.exists_within hη
  obtain ⟨δ, q, lead⟩ := Factor.leading (C := C) wi f.1
  filter_upwards [C.eventually_diagonal q] with α a w lt l
  have t := tendsto_van J
  have t' := (((t.sub (tendsto_jets (fun G => by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) t wi.1.adj)).sub_const η).const_mul (mass α)).sub (tendsto_h1_adj (w := w - mass α) f (by linarith))
  simp only [sub_zero] at t'
  refine le_of_tendsto t' ?_
  filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
  have := F.width_pos
  grw [← G.excess_le_length (B := F.K ψ ⊓ F.T w) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (F.bundle_kernel_inf_truncation f l).1 (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (F'.const_Γ (F.K α)) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) 0 J, G.van_zero, inf_top_eq, zero_add]
  have cN := G.const_van J
  have oN : On F.sitesᶜ (G.van J) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have oN' : On F'.sitesᶜ (G.van J) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have eE : G.Γ (F.K ψ ⊓ F.T w) = F.Γ (G.K (Z.adj ψ)) ⊓ F.T w := by rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm e₁ f.1]
  have le : G.Γ (F.K ψ ⊓ F.T w) ≤ F.K α ⊔ G.K (Z.adj χ) := (G.Γ_mono inf_le_left).trans (by simpa using lead e₁ a.thin .zero .zero)
  have cE := G.const_Γ (F.K ψ ⊓ F.T w)
  have oE : On F'.sitesᶜ (G.Γ (F.K ψ ⊓ F.T w)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  generalize G.van J = N, G.Γ (F.K ψ ⊓ F.T w) = E at *
  have r₁ : rk (E ⊓ (N ⊔ F'.Γ (F.K α))) ≤ rk (E ⊓ (N ⊔ F.K α)) := by
    have := h0_bot_le (Class.inf _ (C.subbundle_of_const cE) (Class.sup _ (C.subbundle_of_const cN) (F.bundle_kernel_of_finite a.fin))) F'.width_pos.le
    rw [← F'.rk_Γ (E ⊓ (N ⊔ F.K α)), F'.Γ_inf, F'.Γ_eq E, F'.Γ_sup_const (F.indep' (A := N) (B := F.K α))] at this
    exact le_of_mul_le_mul_left this F'.width_pos
  have r₂ : exc E (F.K α) + (1 - rk (F.K α)) * (rk (G.K (Z.adj χ) ⊔ N) - rk N - rk (G.K (Z.adj χ))) ≤ exc E (F'.Γ (F.K α) ⊔ N) := by
    have := excess_sup_right_le (F.K α ⊔ G.K (Z.adj χ)) (E ⊔ F.K α) N
    rw [excess_of_ge₂ (sup_le le le_sup_left), excess_of_ge₂ (sup_le_sup_right (sup_le le le_sup_left) _), sup_assoc, sup_assoc,
      (F.indep (A := F.K α) (B := G.K (Z.adj χ) ⊔ N)).rk_sup, (F.indep (A := F.K α) (B := G.K (Z.adj χ))).rk_sup] at this
    rw [sup_comm N, sup_comm N] at r₁
    rw [excess_eq_rank_sub_rank_inf₂ E (_ ⊔ _), exc]; linarith [rk_sup_add_inf E (F.K α ⊔ N), (F.indep (A := F.K α) (B := N)).rk_sup]
  have r₃ : mass α * rk (G.K (Z.adj ψ)) - h1 ⊥ (G.K (Z.adj ψ)) (w - mass α) ≤ F.width * exc E (F.K α) := by
    rw [excess_eq_rank_sub_rank_inf₂, eE, inf_right_comm, mul_sub, F.rk_Γ_T (G.K (Z.adj ψ)) l, F.rk_Γ_K (G.K (Z.adj ψ)) a.fin.profile l, h0_eq, h0_eq]
    linarith [h1_nonneg (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) w]
  have r₄ : F.width * (1 - rk (F.K α)) = mass α := by
    rw [mul_sub, F.rk_K a.fin.profile, max_eq_left (by linarith [mass_nonneg f.profile])]; ring
  have r₅ : G.width * rk (G.K (Z.adj χ)) ≤ G.width * rk (G.K (Z.adj ψ)) + η := by
    rw [G.rk_K wi.1.adj, G.rk_K f.adj.profile, mass_adj, mass_adj]; grind
  have r₂ := mul_le_mul_of_nonneg_left r₂ F.width_pos.le
  grw [mul_add, ← r₃, ← mul_assoc, r₄] at r₂
  linarith [mul_le_mul_of_nonneg_left r₂ G.width_pos.le, mul_le_mul_of_nonneg_left r₅ a.mass_pos.le]

end

variable [Places L] {J : L.Place → ℝ}

theorem compare {D X₁ X₂ Y₁ Y₂ U V : L.Sub Unit} (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (d : Bdl D) (x₁ : Bdl X₁) (x₂ : Bdl X₂)
    (y₁ : Bdl Y₁) (y₂ : Bdl Y₂) (u : Bdl U) (v : Bdl V) (u₁ : X₁ ≤ U) (u₂ : X₂ ≤ U) (v₁ : Y₁ ≤ V) (v₂ : Y₂ ≤ V) :
    lenMod J (sheaf X₁ ⊔ sheaf X₂) ≤ lenMod J (sheaf Y₁ ⊔ sheaf Y₂) + (rk U * (∫ v, J v) - excMod J U D) +
      2 * (rk V * (∫ v, J v) - excMod J V D) + (∫ v, J v) * ((exc (X₁ ⊔ Y₁) D - rk Y₁) + (exc (X₂ ⊔ Y₂) D - rk Y₂)) := by
  have near {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (l : Y ≤ V) (H) (l' : sheaf Y ⊔ sheaf D ≤ H) :
      lenMod J (sheaf X ⊔ H) - lenMod J H ≤ rk V * (∫ v, J v) - excMod J V D + (∫ v, J v) * (exc (X ⊔ Y) D - rk Y) := by
    have h₁ := lenMod_sup_sub_le i (le_sup_right (a := sheaf X) (b := sheaf Y ⊔ sheaf D)) H
    have h₂ := lenMod_le_rk i p (sheaf X ⊔ (sheaf Y ⊔ sheaf D))
    rw [sup_assoc, sup_eq_right.2 l'] at h₁
    rw [Hom.map_sup, Hom.map_sup, sat_sheaf x, sat_sheaf y, sat_sheaf d] at h₂
    rw [exc, sup_assoc, excMod_eq i p v d]
    linarith [lenMod_sup_sub_le i (sheaf_mono v l) (sheaf D), lenMod_sheaf p v, lenMod_sheaf p y]
  linarith [near x₁ y₁ v₁ (sheaf X₂ ⊔ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D)) (by order), near x₂ y₂ v₂ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D) (by order),
    lenMod_sup_le i (sheaf Y₁ ⊔ sheaf Y₂) (sheaf D), lenMod_sup_sub_le i (sup_le (sheaf_mono u u₁) (sheaf_mono u u₂)) (sheaf D),
    lenMod_sheaf p u, lenMod_sheaf p d, excMod_eq i p u d,
    lenMod_mono i (show sheaf X₁ ⊔ sheaf X₂ ⊔ sheaf D ≤ sheaf X₁ ⊔ (sheaf X₂ ⊔ (sheaf Y₁ ⊔ sheaf Y₂ ⊔ sheaf D)) by order)]

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {F F' : GaussianFoundations.Rules.Factor c.square}

theorem twist (d : Disjoint F.sites F'.sites) (j : c.Regular J) (a : c.square.Fin A) (a' : c.square.Fin A') (b₁ : c.square.Fin B₁)
    (b₂ : c.square.Fin B₂) (m₁ : mass B₁ < w) (m₂ : mass B₂ < w) (l : mass A + w ≤ F.width) (l' : mass A' + w ≤ F'.width) :
    F.width * lenMod J (cr F A B₁ B₂ (mass A + w)) ≤ F'.width * lenMod J (cr F' A' B₁ B₂ (mass A' + w)) := by
  have em {ψ η} := embed (ψ := ψ) (η := η) (C := c.square) ⟨J, j⟩ d; have em' {ψ η} := embed (ψ := ψ) (η := η) (C := c.square) ⟨J, j⟩ d.symm
  have n₁ := mass_nonneg b₁.profile; have pw := F.width_pos; have pw' := F'.width_pos
  rw [← sub_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => η * ((F.width + 2 * F'.width) * ((∫ v, J v) + 1) + 8 * ∫ v, J v))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < w by linarith)] with η ⟨hη, lt⟩
  obtain ⟨V, v, mV⟩ : ∃ V, c.square.Fin V ∧ mass V = w - η := by
    obtain ⟨α, a⟩ := (c.square.eventually_diagonal one_pos).exists
    exact ⟨_, (a.fin.smul (div_pos (sub_pos.2 lt) a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩
  have mv := mass_add a.profile v.profile; have mv' := mass_add a'.profile v.profile
  have cl {B} (b : c.square.Fin B) (m : mass B ≤ w) := close d (fin_add a b) (fin_add a' v) (fin_add a v) (fin_add a' b) (by abel)
    (by linarith [mass_add a.profile b.profile]) l (by linarith [mass_nonneg a'.profile]) l' hη
  obtain ⟨α, ⟨⟨g, sm⟩, em, em'⟩, c₁, c₂⟩ := ((((c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le (ε := η / (1 + η)) (by positivity))).and
    ((em (fin_add a v) hη).and (em' (fin_add a' v) hη))).and ((cl b₁ m₁.le).and (cl b₂ m₂.le))).exists
  rw [le_div_iff₀ (by positivity)] at sm; rw [Factor.symm d g.fin.1, g.adj] at em
  have pα := g.mass_pos; have pp := mul_pos pα hη
  have cut (F : GaussianFoundations.Rules.Factor c.square) {A} (a : c.square.Fin A) (l : mass A + w ≤ F.width) {D}
      (em : ∀ w, mass (A + V) + mass α < w → w ≤ F.width → mass α * ((∫ v, J v) - η) ≤ F.width * excMod J (F.K (A + V) ⊓ F.T w) D) :
      ∃ U, Bdl U ∧ On F.sites U ∧ U ≤ F.K (A + V) ⊓ F.T (mass A + w) ∧ F.width * rk U = mass α * (1 + η) ∧
        F.width * (rk U * (∫ v, J v) - excMod J U D) ≤ mass α * η * ((∫ v, J v) + 1) := by
    have le : mass (A + V) + mass α * (1 + η) ≤ mass A + w := by linarith [mass_add a.profile v.profile]
    have r := F.rk_K_T (fin_add a v).profile (le.trans l); rw [add_sub_cancel_left, max_eq_left (by positivity)] at r
    refine ⟨_, (F.bundle_kernel_inf_truncation (fin_add a v) (le.trans l)).1, by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), inf_le_inf_left _ (F.T_mono le), r, ?_⟩
    rw [mul_sub, ← mul_assoc, r]; linarith [em _ (by linarith) (le.trans l)]
  obtain ⟨U, u, o, le, r, e⟩ := cut F a l em
  obtain ⟨U', u', o', le', r', e'⟩ := cut F' a' l' em'
  have bd {B} (b : c.square.Fin B) := (F.bundle_kernel_inf_truncation (fin_add a b) l).1; have bd' {B} (b : c.square.Fin B) := (F'.bundle_kernel_inf_truncation (fin_add a' b) l').1
  have cmp := compare j.integrable j.nonneg (F.neutral_Γ (F'.K α)).1 (Bdl.inf (bd b₁) u') (Bdl.inf (bd b₂) u') (Bdl.inf (bd' b₁) u)
    (Bdl.inf (bd' b₂) u) u' u inf_le_right inf_le_right inf_le_right inf_le_right
  have prod (F F' : GaussianFoundations.Rules.Factor c.square) (d : Disjoint F.sites F'.sites) {U φ ψ w} (u : Bdl U) (o : On F'.sites U)
      (b : Bdl (F.K φ ⊓ F.T w)) (b' : Bdl (F.K ψ ⊓ F.T w)) : lenMod J (sheaf (F.K φ ⊓ F.T w ⊓ U) ⊔ sheaf (F.K ψ ⊓ F.T w ⊓ U)) =
        rk U * lenMod J (sheaf (F.K φ ⊓ F.T w) ⊔ sheaf (F.K ψ ⊓ F.T w)) := by
    have k φ := lies_sheaf (Class.inf _ (F.on_K φ) (F.on_T w))
    have ap := Lies.apart (Class.sup _ (k φ) (k ψ)) (lies_sheaf o) d
    rw [sheaf_inf b u, sheaf_inf b' u, ← sup_inf_sheaf F.sites _ _ U (k φ) (k ψ) (On.compl o d), ← mul_sheaf ap, mul_comm]
    exact lenMod_sheaf_smul u ap.symm J
  rw [prod F F' d u' o' (bd b₁) (bd b₂), prod F' F d.symm u o (bd' b₁) (bd' b₂)] at cmp
  have near {B X D} (b : c.square.Fin B) (m : mass B ≤ w) (c : F'.width * (F.width * exc (X ⊓ (F'.K (A' + V) ⊓ F'.T (mass A' + w)) ⊔
      F.K (A + V) ⊓ F.T (mass A + w) ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w))) D) ≤
        mass α * (mass A + w + (mass A' + w) - (mass (A + B) + mass (A' + V)) + 3 * η)) :
      F'.width * (F.width * (exc (X ⊓ U' ⊔ F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) D - rk (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U))) ≤ mass α * η * 4 := by
    have sub : X ⊓ U' ⊔ U ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w)) ≤
        X ⊓ (F'.K (A' + V) ⊓ F'.T (mass A' + w)) ⊔ F.K (A + V) ⊓ F.T (mass A + w) ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w)) :=
      sup_le_sup (inf_le_inf le_rfl le') (inf_le_inf le le_rfl)
    replace c := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (excess_mono₃ sub (le_refl D))
      F.width_pos.le) F'.width_pos.le).trans c
    rw [inf_comm U, mv', mV, mass_add a.profile b.profile] at c
    have k := F'.rk_K_T (fin_add a' b).profile l'
    rw [mass_add a'.profile b.profile, max_eq_left (by linarith)] at k
    rw [(On.indep (Class.inf _ (F'.on_K _) (F'.on_T _)) o d.symm).rk_inf]
    linarith [congrArg₂ (· * ·) k r, mul_le_mul_of_nonneg_left m pp.le]
  have : 0 ≤ ∫ v, J v := integral_nonneg_of_ae j.nonneg
  refine le_of_mul_le_mul_left ?_ (show 0 < mass α * (1 + η) by positivity)
  linear_combination F.width * F'.width * cmp + F.width * e' + 2 * F'.width * e + (∫ v, J v) * near b₁ m₁.le c₁ +
    (∫ v, J v) * near b₂ m₂.le c₂ - F.width * lenMod J (cr F A B₁ B₂ (mass A + w)) * r' +
    F'.width * lenMod J (cr F' A' B₁ B₂ (mass A' + w)) * r + mass α * η * ((F.width + 2 * F'.width) * ((∫ v, J v) + 1) + 8 * ∫ v, J v) * hη.le

variable (F)

theorem K_sup_T (a : IsProfile A) (m : mass A ≤ w) (l : w ≤ F.width) : F.K A ⊔ F.T w = ⊤ := F.eq_of_le le_top <| by
  have := congrArg (F.width * ·) (rk_sup_add_inf (F.K A) (F.T w))
  simp [mul_add, F.rk_K a, F.rk_T l, F.rk_K_T a l, m, m.trans l, (mass_nonneg a).trans m] at this ⊢; linarith

theorem clean_T (a : c.square.Fin A) (m : mass A < w) (l : w ≤ F.width) (v) : Clean (F.K A) (F.T w) v := by
  have t : (c.Reg ⊓ Bdl) (F.T w) := ⟨c.square.const_reg (F.const_T w), (F.neutral_T w).1⟩
  have e : exc (F.K A) (F.T w) = exc ⊤ (F.T w) := by rw [exc, exc, K_sup_T F a.profile m.le l, top_sup_eq]
  have k v : Clean ⊤ (F.T w) v := .symm (.of_le le_top)
  have := excAt_of_excMod c (X := F.K A) ⟨F.reg_K A, F.bundle_kernel_of_finite a⟩ t (Class.top _) t one_pos one_pos (by rw [e]) (fun J j => by
    rw [one_mul, one_mul, excMod_of_clean j.nonneg (.of_forall fun v _ => k v)]
    refine (e ▸ excMod_le_exc_mul_integral j.integrable j.nonneg _ _).antisymm (le_of_mul_le_mul_left (.trans (le_of_eq ?_) (le_len_T (C := c.square) ⟨J, j⟩ a m l)) F.width_pos)
    rw [← mul_assoc]; congr 1
    simp [exc, mul_sub, F.rk_T l, (mass_nonneg a.profile).trans m.le]) v 0
  exact e.trans_le ((k v).trans (by linarith))

theorem rk_K_eq (a : IsProfile A) (m : mass A ≤ F.width) : F.width * rk (F.K A) = F.width - mass A := by rw [F.rk_K a, max_eq_left (sub_nonneg.2 m)]

theorem excAt_twist (F' : GaussianFoundations.Rules.Factor c.square) (a : c.square.Fin A) (a' : c.square.Fin A') (b₁ : c.square.Fin B₁) (b₂ : c.square.Fin B₂)
    (m : mass A + mass (B₁ ⊔ B₂) < F.width) (m' : mass A' + mass (B₁ ⊔ B₂) < F'.width) (v x) :
    F.width * excessAtDepth (F.K (A + B₁)) (F.K (A + B₂)) v x = F'.width * excessAtDepth (F'.K (A' + B₁)) (F'.K (A' + B₂)) v x := by
  suffices ∀ (F : GaussianFoundations.Rules.Factor c.square) {A}, c.square.Fin A → mass A + mass (B₁ ⊔ B₂) < F.width → ∀ᶠ G in wide c.square,
      F.width * excessAtDepth (F.K (A + B₁)) (F.K (A + B₂)) v x = G.width * excessAtDepth (G.K B₁) (G.K B₂) v x from
    ((this F a m).and (this F' a' m')).exists.elim fun _ h => h.1.trans h.2.symm
  intro F A a m
  obtain ⟨w, e⟩ : ∃ w, mass A + w = F.width := ⟨_, add_sub_cancel ..⟩
  filter_upwards [wide_disjoint F.countable, wide_gt w] with G d l
  have b := (b₁.lattice b₂).1
  have m : mass (B₁ ⊔ B₂) < w := by linarith
  have m₁ := (mass_mono b₁.profile b.profile le_sup_left).trans_lt m; have m₂ := (mass_mono b₂.profile b.profile le_sup_right).trans_lt m
  have l' : mass (0 : Z → ℝ) + w ≤ G.width := by simpa using l.le
  have bd {F : GaussianFoundations.Rules.Factor c.square} {A B} (a : c.square.Fin A) (b : c.square.Fin B) (l : mass A + w ≤ F.width) : (c.Reg ⊓ Bdl) (F.K (A + B) ⊓ F.T (mass A + w)) :=
    ⟨show c.square.Reg _ by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), (F.bundle_kernel_inf_truncation (fin_add a b) l).1⟩
  have r {F : GaussianFoundations.Rules.Factor c.square} {A B} (a : c.square.Fin A) (b : c.square.Fin B) (l : mass A + w ≤ F.width) (m : mass B < w) :
      F.width * rk (F.K (A + B) ⊓ F.T (mass A + w)) = w - mass B := by simp [F.rk_K_T (fin_add a b).profile l, mass_add a.profile b.profile, m.le]
  have ex {F : GaussianFoundations.Rules.Factor c.square} {A} (a : c.square.Fin A) (l : mass A + w ≤ F.width) :
      F.width * exc (F.K (A + B₁) ⊓ F.T (mass A + w)) (F.K (A + B₂) ⊓ F.T (mass A + w)) = mass (B₁ ⊔ B₂) - mass B₁ := by
    rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← F.K_sup (fin_add a b₁).profile (fin_add a b₂).profile, ← add_sup, mul_sub, r a b₁ l m₁, r a b l m]; ring
  have := excAt_of_excMod c (bd a b₁ e.le) (bd a b₂ e.le) (bd .zero b₁ l') (bd .zero b₂ l') F.width_pos G.width_pos
    ((ex a e.le).trans (ex .zero l').symm) (fun J j => by
      rw [excMod_eq j.integrable j.nonneg (bd a b₁ e.le).2 (bd a b₂ e.le).2, excMod_eq j.integrable j.nonneg (bd .zero b₁ l').2 (bd .zero b₂ l').2,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, r a b₂ e.le m₂, r .zero b₂ l' m₂,
        (twist d j a .zero b₁ b₂ m₁ m₂ e.le l').antisymm (twist d.symm j .zero a b₁ b₂ m₁ m₂ l' e.le)]) v x
  simp only [e, F.T_width, inf_top_eq, zero_add, mass_zero] at this
  have k := G.K_sup b₁.profile b₂.profile
  exact this.trans (excAt_of_excTo (fun x => by
    rw [Clean.excTo_cut_eq (k ▸ clean_T G b m l.le v) (k ▸ K_sup_T G b.profile m.le l.le)]) x)

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/ProfileOrders.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set
variable {L : Lin} [World L] {Z : Flow} {A A' B B' C C' : Z → ℝ} {f g : ℕ → Z → ℝ} {a b : ℝ}

structure Approx (f : ℕ → Z → ℝ) (B : Z → ℝ) : Prop where
  term (n) : IsProfile (f n)
  limit : IsProfile B
  dist : Tendsto (fun n => Z.dist₁ (f n) B) atTop (𝓝 0)

namespace Approx

theorem op (h : Approx f B) (k : Approx g C) (o : ℝ → ℝ → ℝ) (p : ∀ {B C : Z → ℝ}, IsProfile B → IsProfile C → IsProfile fun z => o (B z) (C z))
    (l : ∀ a b c d, |o a b - o c d| ≤ |a - c| + |b - d|) : Approx (fun n z => o (f n z) (g n z)) fun z => o (B z) (C z) := by
  refine ⟨fun n => p (h.1 n) (k.1 n), p h.2 k.2, squeeze_zero (fun _ => Flow.dist₁_nonneg) (fun n => ?_) (by simpa using h.3.add k.3)⟩
  have i := ((h.1 n).2.sub h.2.2).abs; have j := ((k.1 n).2.sub k.2.2).abs
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add j) (.of_forall fun _ => l ..)).trans (integral_add i j).le

theorem add (h : Approx f B) (k : Approx g C) : Approx (fun n => f n + g n) (B + C) := h.op k (· + ·) .add (by grind)
theorem sup (h : Approx f B) (k : Approx g C) : Approx (fun n => f n ⊔ g n) (B ⊔ C) := h.op k max .sup (by grind)

theorem mass (h : Approx f B) : Tendsto (fun n => mass (f n)) atTop (𝓝 (mass B)) := tendsto_mass h.2 (.of_forall h.1) h.3

theorem K {S : Square L Z} (h : Approx f B) (F : GaussianFoundations.Rules.Factor S) : Tendsto (fun n => F.K (f n)) atTop (𝓝 (F.K B)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (le_div_iff₀' F.width_pos).2 (F.dist_K_le (h.1 n) h.2))
    (by simpa using h.3.div_const F.width))

theorem of_le (p : ∀ n, IsProfile (f n)) (b : IsProfile B) (h : ∀ n, Z.dist₁ (f n) B ≤ a * (1 / (n + 1))) : Approx f B :=
  ⟨p, b, squeeze_zero (fun _ => Flow.dist₁_nonneg) h (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a)⟩

theorem smul (p : IsProfile B) {t : ℕ → ℝ} (n : ∀ n, 0 ≤ t n) (h : Tendsto t atTop (𝓝 1)) : Approx (t · • B) B := by
  refine ⟨fun _ => p.smul (n _), p, ?_⟩
  simp only [Flow.dist₁, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, abs_mul, integral_const_mul]
  simpa using (h.sub_const 1).abs.mul_const _

end Approx

theorem exists_inner (S : Square L Z) [S.Wide] (o : IsOpenProfile B) : ∃ f, Approx f B ∧ ∀ n, S.Fin (f n) ∧ Within (f n) B := by
  choose g w m _ using fun n : ℕ => o.exists_within (n.one_div_pos_of_nat)
  choose f e l w' using fun n => S.exists_elementary (w n) o
  refine ⟨f, .of_le (a := 1) (w' · |>.1) o.profile fun n => ?_, fun n => ⟨(e n).fin, w' n⟩⟩
  rw [Flow.dist₁_eq (w' n).1.2 o.profile.2, sup_eq_right.2 ((w' n).le o), inf_eq_left.2 ((w' n).le o)]
  change mass _ - mass _ ≤ _
  linarith [m n, mass_mono (w n).1 (w' n).1 ((l n).le (w' n).isOpen)]

theorem exists_approx (S : Square L Z) [S.Wide] (p : IsProfile B) : ∃ f, Approx f B ∧ ∀ n, S.Fin (f n) := by
  have (n : ℕ) : ∃ f, S.Fin f ∧ Z.dist₁ f B ≤ 2 * (1 / (n + 1)) := by
    obtain ⟨g, q, k, -, d⟩ := p.exists_continuous isOpen_univ (subset_univ _) n.one_div_pos_of_nat
    obtain ⟨f, a, h⟩ := exists_inner S (.of_continuous q k)
    obtain ⟨m, l⟩ := (a.3.eventually (gt_mem_nhds n.one_div_pos_of_nat)).exists
    exact ⟨_, (h m).1, by linarith [Flow.dist₁_triangle (a.1 m).2 q.2 p.2, Flow.dist₁_comm g B]⟩
  choose f h d using this
  exact ⟨f, .of_le (h · |>.profile) p d, h⟩

theorem disjoint_of_within (w : Within B' B) (w' : Within C' C) (z : B ⊓ C = 0) : Disjoint (tsupport B') (tsupport C') :=
  disjoint_left.2 fun x m m' => (lt_min ((w.1.1 x).trans_lt (w.3 x m)) ((w'.1.1 x).trans_lt (w'.3 x m'))).ne' (congrFun z x)

variable [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place} {k : ℕ} (F : GaussianFoundations.Rules.Factor c.square)

theorem tendsto_excAt {ι : Type} [Finite ι] {x y : ℕ → L.Sub ι} {X Y} (h : Tendsto x atTop (𝓝 X)) (k : Tendsto y atTop (𝓝 Y)) (v a) :
    Tendsto (fun n => excessAtDepth (x n) (y n) v a) atTop (𝓝 (excessAtDepth X Y v a)) := by
  simpa only [Function.comp_def] using ((lipschitz_excessAtDepth v a).continuous.tendsto (X, Y)).comp (h.prodMk_nhds k)

theorem Approx.tendsto_excessAtDepth (h : Approx f B) (k : Approx g C) (v a) :
    Tendsto (fun n => excessAtDepth (F.K (f n)) (F.K (g n)) v a) atTop (𝓝 (excessAtDepth (F.K B) (F.K C) v a)) :=
  tendsto_excAt (h.K F) (k.K F) v a

theorem excAt_frame (f : Frame c) (b : IsProfile B) (p : IsProfile C) (v a) :
    f.k * excessAtDepth (f.factor.K B) (f.factor.K C) v a = excessAtDepth (c.K f.k B) (c.K f.k C) v a := by
  obtain ⟨B', h, b⟩ := exists_approx c.square b; obtain ⟨C', h', p⟩ := exists_approx c.square p
  have t {g B} (h : Approx g B) : Tendsto (fun n => c.K f.k (g n)) atTop (𝓝 (c.K f.k B)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => c.dist_K_le (h.1 n) h.2 _) h.3)
  have i φ := f.indep (f.off (c.on_K f.k φ)); have n := c.C.neutral f.const
  have bd {φ} (h : c.square.Fin φ) := f.packing.bundle_of_bundle_pack n (i φ) (f.factor.bundle_kernel_of_finite h)
  refine tendsto_nhds_unique (((h.tendsto_excessAtDepth _ h' v a).const_mul _).congr fun m => ?_)
    (tendsto_excAt (t h) (t h') v a)
  refine (congrArg _ (excAt_pack f.packing n (bd (b m)) (bd (p m)) (i _) (i _) v a)).trans ?_
  rw [Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']

theorem excAt_factors (F' : GaussianFoundations.Rules.Factor c.square) (p : IsProfile A) (p' : IsProfile A') (b : IsProfile B) (q : IsProfile C)
    (m : mass A + mass (B ⊔ C) ≤ F.width) (m' : mass A' + mass (B ⊔ C) ≤ F'.width) (v a) :
    F.width * excessAtDepth (F.K (A + B)) (F.K (A + C)) v a = F'.width * excessAtDepth (F'.K (A' + B)) (F'.K (A' + C)) v a := by
  have lim {f f' g g' A A' B C} (p : Approx f A) (p' : Approx f' A') (b : Approx g B) (q : Approx g' C) := tendsto_nhds_unique_of_eventuallyEq
    (((p.add b).tendsto_excessAtDepth F (p.add q) v a).const_mul F.width) (((p'.add b).tendsto_excessAtDepth F' (p'.add q) v a).const_mul F'.width)
  obtain ⟨t, -, n, h⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have s {B : Z → ℝ} (p : IsProfile B) := Approx.smul p (n · |>.1.le) h
  refine lim (s p) (s p') (s b) (s q) (.of_forall fun i => ?_)
  have lt {A : Z → ℝ} {F : GaussianFoundations.Rules.Factor c.square} (m : mass A + mass (B ⊔ C) ≤ F.width) : mass (t i • A) + mass (t i • B ⊔ t i • C) < F.width := by
    rw [show t i • B ⊔ t i • C = t i • (B ⊔ C) from funext fun z => (mul_max_of_nonneg _ _ (n i).1.le).symm, mass_smul, mass_smul, ← mul_add]
    exact (mul_le_mul_of_nonneg_left m (n i).1.le).trans_lt (mul_lt_of_lt_one_left F.width_pos (n i).2)
  choose f x fin using fun (B) (p : IsProfile B) => exists_approx c.square ((s p).1 i)
  have ev {A F} (p : IsProfile A) m := ((x _ p).mass.add ((x _ b).sup (x _ q)).mass).eventually (gt_mem_nhds (lt (F := F) m))
  exact lim (x _ p) (x _ p') (x _ b) (x _ q) (((ev p m).and (ev p' m')).mono fun j h => excAt_twist F F' (fin ..) (fin ..) (fin ..) (fin ..) h.1 h.2 v a)

theorem excAt_factor_curve (p : IsProfile A) (p' : IsProfile A') (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ F.width)
    (m' : mass A' + mass (B ⊔ C) ≤ k) (v a) : F.width * excessAtDepth (F.K (A + B)) (F.K (A + C)) v a = excessAtDepth (c.K k (A' + B)) (c.K k (A' + C)) v a := by
  obtain rfl | pos := k.eq_zero_or_pos
  · have h := F.width_mul_excess_kernel_le (p.add b) (p.add q)
    have := F.width_pos
    grw [← excessAt_le_excess _ _ v a, ← add_sup, mass_add p (b.sup q), mass_add p b] at h
    refine (le_antisymm ?_ (mul_nonneg this.le (excAt_nonneg ..))).trans ((excAt_nonneg ..).antisymm ?_)
    · push_cast at m'; linarith [mass_nonneg p', mass_nonneg b]
    · grw [excessAt_le_excess, excess_le_rk₂, rk_le_card]; simp
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c pos countable_empty
  exact (excAt_factors F f.factor p p' b q m m' v a).trans (excAt_frame f (p'.add b) (p'.add q) v a)

theorem excAt_add (p : IsProfile A) (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ F.width) (v a) :
    F.width * excessAtDepth (F.K (A + C)) (F.K (A + B)) v a = mass B - c.crossTail B C v a := by
  rw [excAt_factor_curve (k := ⌈mass (B ⊔ C)⌉₊) F p .zero q b (by rwa [sup_comm]) (by simp [sup_comm C, Nat.le_ceil]), zero_add, zero_add, excessAtDepth,
    c.rk_K b, max_eq_left (sub_nonneg.2 (by exact (mass_mono b (b.sup q) le_sup_left).trans (Nat.le_ceil _))), Nat.card_fin]
  change _ - c.crossTail B C v a - (_ - mass B) = _; ring

theorem excAt_kernel (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (v a) :
    F.width * excessAtDepth (F.K C) (F.K B) v a = mass B - c.crossTail B C v a := by simpa using excAt_add F .zero b q (by simpa) v a

theorem excAt_curve (p : IsProfile A) (b : IsProfile B) (q : IsProfile C) (m : mass A + mass (B ⊔ C) ≤ k) (v a) :
    excessAtDepth (c.K k (A + C)) (c.K k (A + B)) v a = mass B - c.crossTail B C v a := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass A + mass (B ⊔ C))
  rw [← excAt_add F p b q l, excAt_factor_curve F p p q b] <;> rwa [sup_comm]

theorem crossTail_eq (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (v) :
    c.crossTail B C v = fun a => mass B - F.width * excessAtDepth (F.K C) (F.K B) v a := funext fun a => by rw [excAt_kernel F b q m]; ring

variable (c) in
theorem wide_crossTail (b : IsProfile B) (q : IsProfile C) :
    ∀ᶠ F in wide c.square, ∀ v, c.crossTail B C v = fun a => mass B - F.width * excessAtDepth (F.K C) (F.K B) v a :=
  (wide_gt _).mono fun F l => crossTail_eq F b q l.le

theorem width_mul_tail_sub_cork_eq_crossTail (h : Crossing c.square A B C) (m : mass (A + B + C) < F.width) (v a) :
    F.width * (tail (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C))) v a - sheafCorank (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C)))) = c.crossTail B C v a := by
  obtain ⟨-, _, _, _⟩ := h.masses
  have := excAt_add F h.1.profile h.2.profile h.3.profile
    (by rw [← mass_add h.1.profile (h.2.profile.sup h.3.profile), add_sup, h.sup_eq]; exact m.le) v a
  rw [excAt_eq_sub (F.bundle_kernel_of_finite h.fin₂) (F.bundle_kernel_of_finite h.fin₁), sup_comm, exc, sup_comm (F.K _), h.sup_K' F m] at this
  linarith [rk_K_eq F h.1.profile (by linarith), rk_K_eq F h.fin₁.profile (by linarith), mass_add h.1.profile h.2.profile]

theorem width_mul_locLen_eq_crossLen (h : Crossing c.square A B C) (m : mass (A + B + C) < F.width) (v) :
    F.width * locLen (sheaf (F.K (A + B)) ⊔ sheaf (F.K (A + C))) v = c.crossLen B C v := by
  simp only [locLen, ← integral_const_mul, width_mul_tail_sub_cork_eq_crossTail F h m, Curve.crossLen]

theorem Approx.crossTail (h : Approx f B) (k : Approx g C) (v a) :
    Tendsto (fun n => c.crossTail (f n) (g n) v a) atTop (𝓝 (c.crossTail B C v a)) := by
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (Rules.mass (B ⊔ C))).exists
  rw [crossTail_eq F h.2 k.2 l.le]
  exact (h.mass.sub ((k.tendsto_excessAtDepth F h v a).const_mul _)).congr'
    (((h.sup k).mass.eventually (ge_mem_nhds l)).mono fun n l => (congrFun (crossTail_eq F (h.1 n) (k.1 n) l v) a).symm)

variable (c) in
def crossTo (B C : Z → ℝ) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, c.crossTail B C v b

theorem crossTo_eq (b : IsProfile B) (q : IsProfile C) (m : mass (B ⊔ C) ≤ F.width) (p : 0 ≤ a) (v) :
    crossTo c B C v a = a * mass B - F.width * excessUpToDepth (F.K C) (F.K B) v a := by
  rw [crossTo, crossTail_eq F b q m, integral_sub (by simp) ((integrableOn_excessAtDepth ..).const_mul _), integral_const_mul]; simp [p, excessUpToDepth]

theorem Approx.crossTo (h : Approx f B) (k : Approx g C) (p : 0 ≤ a) (v) :
    Tendsto (fun n => crossTo c (f n) (g n) v a) atTop (𝓝 (crossTo c B C v a)) := by
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (Rules.mass (B ⊔ C))).exists
  rw [crossTo_eq F h.2 k.2 l.le p]
  exact ((h.mass.const_mul a).sub ((((continuous_excessUpToDepth continuous_fst continuous_snd continuous_const v).tendsto (_, _)).comp
    ((k.K F).prodMk_nhds (h.K F))).const_mul _)).congr'
    (((h.sup k).mass.eventually (ge_mem_nhds l)).mono fun n l => (crossTo_eq F (h.1 n) (k.1 n) l p v).symm)

section
variable (p : IsProfile B) (q : IsProfile C)
include p q

theorem continuous_crossTo (n : 0 ≤ a) : Continuous (crossTo c B C · a) := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp only [crossTo_eq F p q l n]; exact continuous_const.sub ((continuous_excTo_place ..).const_mul _)

theorem crossTail_le_mass : c.crossTail B C v a ≤ mass B := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  simp [e, F.width_pos]

theorem crossTail_comm : c.crossTail B C = c.crossTail C B := by
  obtain ⟨F, e, e', l, l'⟩ := ((wide_crossTail c p q).and <| (wide_crossTail c q p).and <| (wide_gt (mass B)).and (wide_gt (mass C))).exists
  ext v a; simp only [e, e', excessAtDepth_swap (F.K C)]; linarith [rk_K_eq F p l.le, rk_K_eq F q l'.le]

theorem crossTail_mono (p' : IsProfile B') (q' : IsProfile C') (l : B ≤ B') (l' : C ≤ C') : c.crossTail B C v a ≤ c.crossTail B' C' v a := by
  have key {B C C' : Z → ℝ} (p : IsProfile B) (q : IsProfile C) (q' : IsProfile C') (l : C ≤ C') : c.crossTail B C v a ≤ c.crossTail B C' v a := by
    obtain ⟨F, e, e'⟩ := ((wide_crossTail c p q).and (wide_crossTail c p q')).exists
    have := F.width_pos
    simp only [e, e']; exact sub_le_sub_left (mul_le_mul_of_nonneg_left (excAt_mono (F.K_anti q q' l) le_rfl) this.le) _
  grw [key p q q' l', crossTail_comm p q', key q' p p' l, crossTail_comm p' q']

theorem crossTail_nonneg : 0 ≤ c.crossTail B C v a := by
  obtain ⟨F, e⟩ := (wide_crossTail c .zero .zero).exists
  simpa [e, (Clean.of_le le_rfl).excessAtDepth_eq_of_clean] using crossTail_mono (c := c) (v := v) (a := a) .zero .zero p q p.1 q.1

theorem antitone_crossTail : Antitone (c.crossTail B C v) := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  exact e v ▸ fun a b l => sub_le_sub_left ((monotone_excAt ..).const_mul F.width_pos.le l) _

theorem exists_gt_crossTail (h : 0 < c.crossTail B C v a) : ∃ b > a, 0 < c.crossTail B C v b := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  have : ContinuousWithinAt (c.crossTail B C v) (Ici a) a := e v ▸ continuousWithinAt_const.sub ((continuousWithinAt_excessAtDepth ..).const_mul _)
  exact (eventually_mem_nhdsWithin.and ((this.mono Ioi_subset_Ici_self).eventually (lt_mem_nhds h))).exists

theorem measurable_crossLen : Measurable (c.crossLen B C) := by
  obtain ⟨F, e⟩ := (wide_crossTail c p q).exists
  exact (StronglyMeasurable.integral_prod_right (f := c.crossTail B C) (Measurable.stronglyMeasurable (by simp only [Function.uncurry_def, e]; have me := @measurable_excessAtDepth.{0}; fun_prop))).measurable

theorem crossLen_nonneg : 0 ≤ c.crossLen B C v := integral_nonneg fun _ => crossTail_nonneg p q

theorem crossLen_comm : c.crossLen B C v = c.crossLen C B v := by rw [Curve.crossLen, crossTail_comm p q]; rfl

theorem crossTail_of_le (h : c.crossTail B C v a = 0) (l : a ≤ b) : c.crossTail B C v b = 0 :=
  ((antitone_crossTail p q l).trans h.le).antisymm (crossTail_nonneg p q)

theorem crossLen_eq (h : c.crossTail B C v a = 0) : c.crossLen B C v = crossTo c B C v a :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun _ m =>
    crossTail_of_le p q h (le_of_not_ge fun l => m.2 ⟨m.1, l⟩)

theorem crossLen_le (n : 0 ≤ a) (h : c.crossTail B C v a = 0) : c.crossLen B C v ≤ a * mass B := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp [crossLen_eq p q h, crossTo_eq F p q l n, F.width_pos]

theorem vanishes_iff (m : mass (B ⊔ C) ≤ F.width) : c.Vanishes C B v a ↔ excessUpToDepth (F.K C) (F.K B) v a = 0 := by
  simp [Curve.Vanishes, excTo_eq_zero, crossTail_eq F p q m, F.width_pos.ne']

theorem vanishes_iff_crossTo (n : 0 ≤ a) : c.Vanishes C B v a ↔ crossTo c B C v a = a * mass B := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp [vanishes_iff F p q l, crossTo_eq F p q l n, F.width_pos.ne']

theorem isClosed_vanishes (a) : IsClosed {v | c.Vanishes C B v a} := by
  obtain ⟨F, l⟩ := c.square.exists_wide (mass (B ⊔ C))
  simp only [vanishes_iff F p q l]; exact isClosed_eq (continuous_excTo_place ..) continuous_const

end
end Crossings

namespace Curve.Vanishes
open Crossings GaussianFoundations.Cross Rules Filter Set MeasureTheory Graphs
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {v : L.Place}
  {A B B' C C' : Z → ℝ} {a b : ℝ}

theorem of_le (h : c.Vanishes C B v a) (l : b ≤ a) : c.Vanishes C B v b := fun x m => h x ⟨m.1, m.2.trans_le l⟩

theorem of_lt (h : ∀ b ∈ Ioo 0 a, c.Vanishes C B v b) : c.Vanishes C B v a := fun x m =>
  let ⟨b, l, l'⟩ := exists_between m.2; h b ⟨m.1.trans_lt l, l'⟩ x ⟨m.1, l⟩

variable [GraphBoxes c]

theorem trans (h : c.Vanishes C B v a) (k : c.Vanishes B A v a) (p : IsProfile A) (q : IsProfile B) (r : IsProfile C) : c.Vanishes C A v a := by
  obtain ⟨F, l₁, l₂, l₃⟩ := ((wide_gt (C := c.square) (mass (B ⊔ C))).and <| (wide_gt (mass (A ⊔ B))).and (wide_gt (mass (A ⊔ C)))).exists
  rw [vanishes_iff F q r l₁.le] at h; rw [vanishes_iff F p q l₂.le] at k; rw [vanishes_iff F p r l₃.le]
  exact le_antisymm (by linarith [excTo_triangle (F.K C) (F.K B) (F.K A) v a]) (excessUpToDepth_nonneg ..)

theorem refl (p : IsProfile B) (q : IsProfile C) (l : B ≤ C) : c.Vanishes C B v a :=
  let ⟨F, m⟩ := c.square.exists_wide (mass (B ⊔ C)); (vanishes_iff F p q m).2 (excTo_of_le (F.K_anti p q l))

theorem mono (h : c.Vanishes C B v a) (p : IsProfile B) (q : IsProfile C) (p' : IsProfile B') (q' : IsProfile C') (l : B' ≤ B) (l' : C ≤ C') :
    c.Vanishes C' B' v a := (refl q q' l').trans (h.trans (refl p' p l) p' p q) p' q q'

theorem of_approx {f g} (p : Approx f B) (q : Approx g C) (h : ∀ n, c.Vanishes (g n) (f n) v a) : c.Vanishes C B v a :=
  fun b m => tendsto_nhds_unique ((p.crossTail q v b).congr (h · b m)) p.mass

theorem le_crossLen (h : c.Vanishes C B v a) (p : IsProfile B) (q : IsProfile C) (z : c.crossTail B C v b = 0) : a * mass B ≤ c.crossLen B C v := by
  obtain l | n := le_total a 0
  · exact (mul_nonpos_of_nonpos_of_nonneg l (mass_nonneg p)).trans (crossLen_nonneg p q)
  rw [← (vanishes_iff_crossTo p q n).1 h, crossLen_eq p q (crossTail_of_le p q z (le_max_right a b))]
  exact setIntegral_mono_set (antitone_crossTail p q).intervalIntegrable.1 (.of_forall fun _ => crossTail_nonneg p q)
    (.of_forall (Ioc_subset_Ioc_right (le_max_left ..)))

end GaussianFoundations.Curve.Vanishes
end
end

-- Motives/Crossings/Translation.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}
  {A B B' C C' P P' : Z → ℝ} {a b m : ℝ} {K K' U V : Set Z}

theorem GaussianFoundations.Crossings.of_ae {p : L.Place → Prop} {s} (n : s ∈ 𝓝 v) (c : IsClosed {v | p v}) (h : ∀ᵐ v, v ∈ s → p v) : p v :=
  c.closure_subset (mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 (Measure.dense_of_ae h v)).mp (mem_of_superset n fun _ m h => h m)))

theorem GaussianFoundations.Crossings.move_len (h : Crossing c.square 0 B C) (b' : c.square.Fin B') (p' : c.square.Fin P') (p : c.square.Fin P)
    (f₁ : Fits c.square.box P' B' B) (f₂ : Fits c.square.box P P' (Z.adj C)) (H : GaussianFoundations.Rules.Factor c.square) :
    exc (H.K P) (H.K B') * (c.square.cross 0 B C - ∫ v, c.crossLen B C v) ≤ 0 ∧
      ∀ᵐ v, ∀ᵐ a ∂volume.restrict (Ioi 0), c.crossTail B C v a * excessAtDepth (H.K P) (H.K B') v a = 0 := by
  let g v a := c.crossTail B C v a * excessAtDepth (H.K P) (H.K B') v a
  let x := c.square.cross 0 B C - ∫ v, c.crossLen B C v
  have n v : 0 ≤ g v := fun a => mul_nonneg (crossTail_nonneg h.2.profile h.3.profile) (excAt_nonneg ..)
  suffices ∀ ε > 0, (∀ᵐ v, IntegrableOn (g v) (Ioi 0)) ∧ (Integrable fun v => ∫ a in Ioi 0, g v a) ∧ 0 ≤ x ∧
      exc (H.K P) (H.K B') * x + ∫ v, ∫ a in Ioi 0, g v a ≤ ε by
    obtain ⟨i, j, k, -⟩ := this 1 one_pos
    have le := le_of_forall_gt_imp_ge_of_dense fun ε q => (this ε q).2.2.2
    have n' : 0 ≤ fun v => ∫ a in Ioi 0, g v a := fun v => integral_nonneg (n v)
    refine ⟨le_of_add_le_of_nonneg_left le (integral_nonneg n'), ?_⟩
    filter_upwards [i, (integral_eq_zero_iff_of_nonneg n' j).1 ((le_of_add_le_of_nonneg_right le (mul_nonneg (exc_nonneg ..) k)).antisymm
      (integral_nonneg n'))] with v i z using (integral_eq_zero_iff_of_nonneg (n v) i).1 z
  intro ε hε
  obtain ⟨w, m⟩ := exists_gt (mass (0 + B + C))
  obtain ⟨F, e, d, l⟩ := ((h.move b' p' p f₁ f₂ H m hε).and <| (wide_disjoint H.countable).and (wide_gt w)).exists
  obtain ⟨top, cross, -⟩ := h.plain F (m.trans l)
  have onto := h.onto F m l.le; have tl := width_mul_tail_sub_cork_eq_crossTail F h (m.trans l); have loc := width_mul_locLen_eq_crossLen F h (m.trans l)
  simp only [zero_add, F.K_zero, top_inf_eq, sheaf_top, top_le_iff] at e onto tl loc
  have lies : Lies H.sitesᶜ (sheaf (F.K B) ⊔ sheaf (F.K C)) := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))
  generalize sheaf (F.K B) ⊔ sheaf (F.K C) = G at *
  have z : sheafCorank G = 0 := by simp [sheafCorank, top]
  have ap {I : L.Sheaf Unit} (h : Lies H.sites I) := (Lies.apart_compl h lies).symm
  have a₁ := ap (lies_sheaf (H.on_K B')); have a₂ := a₁.sup_right (ap (lies_sheaf (H.on_K P)))
  have eq : sheaf (H.K P ⊓ F.T w) ⊔ (G ⊔ sheaf (H.K B')) = G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
    have := sup_inf_sheaf H.sitesᶜ (sheaf (F.T w)) G (H.K P) (o := by rw [compl_compl]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))
    rw [onto, top_inf_eq] at this
    rw [sheaf_inf (H.bundle_kernel_of_finite p) (F.neutral_T w).1]; order
  have eg v : g v = fun a => F.width * ((tail (G ⊔ sheaf (H.K B')) v a - sheafCorank (G ⊔ sheaf (H.K B'))) -
      (tail (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) v a - sheafCorank (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))))) := funext fun a => by
    have k I : sheafCorank (G ⊔ I) = 0 := by simp [sheafCorank, top]
    simp only [g, ← tl, z, k, tail_sup a₁, tail_sup a₂, excAt_eq (H.bundle_kernel_of_finite p) (H.bundle_kernel_of_finite b'), tail_sheaf, sheafCorank_sheaf (H.bundle_kernel_of_finite b'), sup_comm (sheaf (H.K P))]; ring
  have i := (ae_integrableOn_tail (G ⊔ sheaf (H.K B'))).and (ae_integrableOn_tail (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))))
  have el : (fun v => F.width * (locLen (G ⊔ sheaf (H.K B')) v - locLen (G ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) v)) =ᵐ[volume]
      fun v => ∫ a in Ioi 0, g v a := i.mono fun v i => by simp only [eg]; rw [integral_const_mul, integral_sub i.1 i.2]; rfl
  have ex : x = F.width * hid G := by simp only [x, hid, ← loc, integral_const_mul, mul_sub, cross]
  refine ⟨i.mono fun v i => eg v ▸ (i.1.sub i.2).const_mul _, (((integrable_locLen _).sub (integrable_locLen _)).const_mul _).congr el,
    ex ▸ mul_nonneg F.width_pos.le (hiddenDegree_nonneg _), le_of_eq_of_le ?_ e⟩
  rw [← integral_congr_ae el, integral_const_mul, integral_sub (integrable_locLen _) (integrable_locLen _), integral_locLen, integral_locLen,
    hiddenPart_sup a₁, hiddenPart_sup a₂, z, Sheaf.len, eq, ex]
  simp only [sheafCorank, Hom.map_sup, sat_sheaf (H.bundle_kernel_of_finite p), sat_sheaf (H.bundle_kernel_of_finite b'), exc, sup_comm (H.K P)]; ring

theorem GaussianFoundations.Rules.Fits.anti (h : Fits c.square.box P B C) (l : B' ≤ B) (l' : C' ≤ C) : Fits c.square.box P B' C' := fun x y =>
  c.square.box_le le_rfl (l _) (mul_le_mul_of_nonneg_left (l' y) (inv_pos.2 (Z.exp_pos x)).le) (h x y)

theorem GaussianFoundations.Crossings.move (b : IsOpenProfile B) (q : IsOpenProfile C) (z : B ⊓ C = 0) (b' : c.square.Fin B') (p' : c.square.Fin P') (p : c.square.Fin P)
    (f₁ : Fits c.square.box P' B' B) (f₂ : Fits c.square.box P P' (Z.adj C)) (pos : 0 < c.crossTail B C v a) : c.Vanishes P B' v a := by
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨g, y, hg⟩ := exists_inner c.square q
  obtain ⟨n, pos⟩ := ((x.crossTail y v a).eventually (lt_mem_nhds pos)).exists
  have h : Crossing c.square 0 (f n) (g n) := ⟨.zero, (hf n).1, (hg n).1, inf_eq_zero (x.1 n).1 (y.1 n).1 (disjoint_of_within (hf n).2 (hg n).2 z)⟩
  obtain ⟨H, l, l'⟩ := ((wide_gt (C := c.square) (mass (B' ⊔ P))).and (wide_gt (mass (0 + f n + g n)))).exists
  have o : IsOpen {v | 0 < c.crossTail (f n) (g n) v a} := by
    simp only [← width_mul_tail_sub_cork_eq_crossTail H h l', mul_pos_iff_of_pos_left H.width_pos, sub_pos]; exact (lowerSemicontinuous_tail _ a).isOpen_preimage _
  refine of_ae (o.mem_nhds pos) (isClosed_vanishes b'.profile p.profile a) ?_
  filter_upwards [(move_len h b' p' p (f₁.anti le_rfl ((hf n).2.le b)) (f₂.anti le_rfl (adj_mono ((hg n).2.le q))) H).2] with v k pos
  refine (vanishes_iff H b'.profile p.profile l.le).2 (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self k, ae_restrict_mem measurableSet_Ioc] with b k m
  exact (mul_eq_zero.1 k).resolve_left (pos.trans_le (antitone_crossTail (x.1 n) (y.1 n) m.2)).ne'

end

namespace GaussianFoundations.Curve.Below
end GaussianFoundations.Curve.Below
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.Below
open Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {m a b m' a' b' : ℝ}

theorem GaussianFoundations.Curve.Below.mono (h : c.Below m a b) (l : m ≤ m') (l₁ : a' ≤ a) (l₂ : b' ≤ b) : c.Below m' a' b' :=
  h.imp fun ε h => ⟨h.1, c.square.box_le (by linarith) (by linarith) (by linarith) h.2⟩

theorem GaussianFoundations.Curve.Below.box : c.Below m a b → c.square.box m a b = 0 := fun ⟨ε, p, h⟩ => c.square.box_le (by linarith) (by linarith) (by linarith) h

theorem GaussianFoundations.Curve.Below.symm (h : c.Below m a b) : c.Below m b a := h.imp fun _ h => ⟨h.1, (GraphBoxes.symm ..).trans h.2⟩

theorem GaussianFoundations.Curve.Below.pos (p : 0 ≤ a) (q : 0 ≤ b) : c.Below m a b → 0 < m := fun ⟨ε, _, h⟩ => lt_of_not_ge fun l =>
  absurd ((GraphBoxes.zero (c := c) (by positivity) (by positivity)).symm.trans (c.square.box_le (by linarith) le_rfl le_rfl h)) (by positivity)

theorem GaussianFoundations.Curve.Below.of_lt (p : 0 ≤ a) (l : a < m) : c.Below m a 0 := by
  obtain ⟨a', l₁, l⟩ := exists_between l; obtain ⟨m', l₂, l₃⟩ := exists_between l
  have p' := p.trans_lt l₁; have q := p'.trans l₂
  obtain ⟨b, r, h⟩ := c.square.box_eq_zero ((div_lt_one q).2 l₂)
  have := c.square.isEven.smul q zero_le_one (div_pos p' q).le r.le
  rw [h, mul_zero, mul_one, mul_div_cancel₀ _ q.ne'] at this
  exact ⟨min (m' * b) (min (a' - a) (m - m')), by simp [*], c.square.box_le (by grind) (by grind) (by grind) this⟩

theorem GaussianFoundations.Curve.Below.eventually {X : Type*} {l : Filter X} {m' a' b' : X → ℝ} (h : c.Below m a b) (t : ∀ r < m, ∀ᶠ x in l, r < m' x)
    (t₁ : Tendsto a' l (𝓝 a)) (t₂ : Tendsto b' l (𝓝 b)) : ∀ᶠ x in l, c.Below (m' x) (a' x) (b' x) := by
  obtain ⟨ε, p, h⟩ := h; have p := half_pos p
  filter_upwards [t _ (sub_lt_self m p), t₁.eventually (gt_mem_nhds (lt_add_of_pos_right a p)), t₂.eventually (gt_mem_nhds (lt_add_of_pos_right b p))]
    with x _ _ _ using ⟨_, p, c.square.box_le (by linarith) (by linarith) (by linarith) h⟩

end

namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}
  {A B B' C C' P P' : Z → ℝ} {a b m : ℝ} {K K' U V : Set Z} (𝓔 : Zeros.Energy Z) {Q : Z → ℝ → Prop}

theorem GaussianFoundations.Crossings.exists_tame {X : Type} [TopologicalSpace X] {K : Set X} (k : IsCompact K) {π : X → Z} (co : Continuous π) {R : X → ℝ → Prop}
    (r : ∀ x, Monotone (R x)) (q : ∀ z, Antitone (Q z)) (h : ∀ x ∈ K, ∃ s t, 0 ≤ s ∧ s < t ∧ (∀ᶠ x in 𝓝 x, R x s) ∧ ∀ᶠ z in 𝓝 (π x), Q z t) :
    ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, R x (A (π x))) ∧ ∀ z ∈ tsupport A, Q z (A z) := by
  refine k.induction_on (p := fun K => ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, R x (A (π x))) ∧ ∀ z ∈ tsupport A, Q z (A z)) ⟨0, .zero, by simp⟩
    (fun _ _ s ⟨A, a, h, k⟩ => ⟨A, a, fun x m => h x (s m), k⟩) (fun _ _ ⟨A, a, h, k⟩ ⟨B, b, h', k'⟩ => ⟨_, a.sup b, ?_, fun z m => ?_⟩) fun x m => ?_
  · rintro x (m | m); exacts [r x (le_max_left ..) (h x m), r x (le_max_right ..) (h' x m)]
  · obtain l | l | l := lt_trichotomy (A z) (B z)
    · simpa [l.le] using k' z (subset_tsupport _ ((a.nonneg z).trans_lt l).ne')
    · obtain m | m := tsupport_binop_subset max (max_self 0) A B m
      exacts [by simpa [l] using k z m, by simpa [l] using k' z m]
    · simpa [l.le] using k z (subset_tsupport _ ((b.nonneg z).trans_lt l).ne')
  obtain ⟨s, t, n, l, h, h'⟩ := h x m
  obtain ⟨δ, p, h'⟩ := nhds_basis_closedBall.eventually_iff.1 h'
  obtain ⟨A, a, one, le, near⟩ := 𝓔.exists_peak (π x) p
  refine ⟨_, nhdsWithin_le_nhds (h.and (((a.2.comp co).const_mul t).continuousAt.eventually (lt_mem_nhds (a := s) (by simpa [one])))),
    _, a.smul (n.trans l.le), fun y h => r y h.2.le h.1, fun z m => q z (mul_le_of_le_one_right (n.trans l.le) (le z)) (h' ?_)⟩
  exact closure_minimal (fun z m => (near z (right_ne_zero_of_mul m)).le) isClosed_closedBall m

theorem GaussianFoundations.Crossings.exists_above (k : IsCompact K) (co : Continuous B) (n : 0 ≤ B) (q : ∀ z, Antitone (Q z)) (h : ∀ x ∈ K, ∀ᶠ p in 𝓝 (B x, x), Q p.2 p.1) :
    ∃ A, 𝓔.Tame A ∧ (∀ x ∈ K, B x < A x) ∧ ∀ z ∈ tsupport A, Q z (A z) :=
  exists_tame 𝓔 k continuous_id (R := fun x s => B x < s) (fun _ _ _ l h => h.trans_le l) q fun x m =>
    let ⟨t, l, h⟩ := (h x m).curry_nhds.exists_gt; let ⟨s, l, l'⟩ := exists_between l
    ⟨s, t, (n x).trans l.le, l', co.continuousAt.eventually (gt_mem_nhds l), h⟩

variable (c) in
structure GaussianFoundations.Crossings.Inside (P : Z → ℝ) (K : Set Z) (B : Z → ℝ) (K' : Set Z) (C : Z → ℝ) : Prop where
  profile : IsOpenProfile P
  left : IsCompact K ∧ Continuous B ∧ 0 ≤ B
  right : IsCompact K' ∧ Continuous C ∧ 0 ≤ C
  below : ∀ x ∈ K, ∀ y ∈ K', c.Below (P (x * y)) (B x) (C y / Z.exp x)

theorem Continuous.div_exp {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Z} (h : Continuous f) (k : Continuous g) :
    Continuous fun x => f x / Z.exp (g x) := h.div (Z.continuous_exp.comp k) fun _ => (Z.exp_pos _).ne'

theorem GaussianFoundations.Crossings.Inside.exists_fits (h : Inside c P K B K' C) (o : IsOpen V) (s : K' ⊆ V) : ∃ B₁ C₁ P₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    c.square.energy.Tame P₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ P₁ ≤ P ∧ tsupport C₁ ⊆ V ∧ Fits c.square.box P₁ B₁ (Z.adj C₁) := by
  obtain ⟨p, ⟨k, cb, nb⟩, ⟨k', cc, nc⟩, h⟩ := h
  have ev {X : Type} [TopologicalSpace X] (f : X → Z) (a b : X → ℝ) {x} (h : c.Below (P (f x)) (a x) (b x)) (cf : Continuous f)
      (ca : Continuous a) (cb : Continuous b) : ∀ᶠ x in 𝓝 x, c.Below (P (f x)) (a x) (b x) :=
    h.eventually (p.2.comp cf x) ca.continuousAt cb.continuousAt
  obtain ⟨B₁, b, l₁, h⟩ := exists_above c.square.energy k cb nb (Q := fun x t => ∀ y ∈ K', c.Below (P (x * y)) t (C y / Z.exp x))
    (fun x s t l h y m => (h y m).mono le_rfl l le_rfl) fun x m => k'.eventually_forall_of_forall_eventually fun y m' =>
      ev _ _ _ (h x m y m') (by fun_prop) (by fun_prop) (.div_exp (by fun_prop) (by fun_prop))
  have := b.2
  obtain ⟨C₁, q, l₂, h⟩ := exists_above c.square.energy k' cc nc (Q := fun y t => y ∈ V ∧ ∀ x ∈ tsupport B₁, c.Below (P (x * y)) (B₁ x) (t / Z.exp x))
    (fun y s t l h => ⟨h.1, fun x m => (h.2 x m).mono le_rfl le_rfl (div_le_div_of_nonneg_right l (Z.exp_pos x).le)⟩) fun y m =>
    (continuousAt_snd.eventually_mem (o.mem_nhds (s m))).and <| IsCompact.eventually_forall_of_forall_eventually b.compact fun x m' =>
      ev _ _ _ (h x m' y m) (by fun_prop) (by fun_prop) (.div_exp (by fun_prop) (by fun_prop))
  have := q.2
  obtain ⟨P₁, r, f, l₃⟩ := exists_tame c.square.energy (IsCompact.prod b.compact q.compact) continuous_mul (Q := fun z t => t < P z)
    (R := fun x s => c.Below s (B₁ x.1) (C₁ x.2 / Z.exp x.1)) (fun x s t l h => h.mono l le_rfl le_rfl) (fun z s t l h => l.trans_lt h) fun x m => by
      obtain ⟨s, l, h⟩ := (((h _ m.2).2 _ m.1).eventually (l := 𝓝 (P (x.1 * x.2))) (m' := id) (fun _ => lt_mem_nhds) tendsto_const_nhds tendsto_const_nhds).exists_lt
      obtain ⟨t, l, l'⟩ := exists_between l
      exact ⟨s, t, (h.pos (b.nonneg _) (div_nonneg (q.nonneg _) (Z.exp_pos _).le)).le, l, h.eventually (fun _ l => .of_forall fun _ => l)
        (Continuous.tendsto (by fun_prop) x) (Continuous.tendsto (.div_exp (by fun_prop) (by fun_prop)) x), p.2 _ _ l'⟩
  refine ⟨B₁, C₁, P₁, b, q, r, l₁, l₂, Within.le ⟨Square.Fin.profile r.1, r.2, l₃⟩ p, fun y m => (h y m).1, fun x y => ?_⟩
  by_cases z : B₁ (x * y) = 0; simp [z]
  by_cases z' : C₁ y⁻¹ = 0; simp [Flow.adj, z']
  convert (f (x * y, y⁻¹) ⟨subset_tsupport _ z, subset_tsupport _ z'⟩).box using 2 <;> simp [Flow.adj]; ring

theorem GaussianFoundations.Crossings.thin_le (co : Continuous B) (n : 0 ≤ B) (p : 0 < B 1) : ∀ᶠ α in c.square.thin, α ≤ B := by
  obtain ⟨δ, q, h⟩ := nhds_basis_closedBall.eventually_iff.1 (co.continuousAt.eventually (le_mem_nhds (half_lt_self p)))
  filter_upwards [c.square.eventually_diagonal q, c.square.eventually_diagonal (half_pos p)] with α a b z
  by_cases e : α z = 0
  exacts [e ▸ n z, (b.1.2 z).trans (h (a.1.3 e))]

theorem GaussianFoundations.Crossings.thin_within (u : U ∈ 𝓝 1) : ∀ᶠ α in c.square.thin, Zeros.Within U α ∧ c.square.Fin α ∧ 0 < mass α := by
  obtain ⟨δ, q, h⟩ := nhds_basis_closedBall.mem_iff.1 u
  filter_upwards [c.square.eventually_diagonal q] with α a
  exact ⟨⟨a.3, a.1.1.3, a.1.1.1, (closure_minimal (fun _ => a.1.3) isClosed_closedBall).trans h⟩, a.2, a.mass_pos⟩

theorem GaussianFoundations.Crossings.Inside.lower (h : Inside c P K B K' C) (one : 1 ∉ K') : ∃ B₁ C₁, c.square.energy.Tame B₁ ∧ Zeros.Within {1}ᶜ C₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧
    (∀ y ∈ K', C y < C₁ y) ∧ ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail α C₁ v a → c.Vanishes P B₁ v a := by
  obtain ⟨M, C₁, P₁, m, q, p, l₁, l₂, l₃, s, f₂⟩ := h.exists_fits isOpen_compl_singleton (subset_compl_singleton_iff.2 one)
  obtain ⟨B₁, D, M₁, b, d, m₁, l₄, l₅, l₆, -, f₁⟩ := Inside.exists_fits (c := c) (P := M) (K' := {1}) (C := 0) ⟨m.1.1, h.left,
    ⟨isCompact_singleton, continuous_const, le_rfl⟩, fun x k => by simpa using .of_lt (h.left.2.2 x) (l₁ x k)⟩ isOpen_univ (subset_univ _)
  refine ⟨B₁, C₁, b, q.within s, l₄, l₂, ?_⟩
  filter_upwards [thin_le (continuous_adj d.2) (Square.Fin.adj d.1).1.1 (by simpa [Flow.adj] using l₅),
    thin_within ((isClosed_tsupport C₁).compl_mem_nhds (s · rfl))] with α l ⟨w, f, _⟩ v a pos
  exact (move f.1 q.1.1 (inf_eq_zero w.3 q.nonneg (disjoint_left.2 w.4)) b.1 m₁.1 p.1 (f₁.anti le_rfl l) (f₂.anti l₆ le_rfl) pos).mono
    b.1.1.profile p.1.1.profile b.1.1.profile h.1.profile le_rfl l₃

theorem GaussianFoundations.Crossings.Inside.upper (h : Inside c P K B K' C) (one : 1 ∉ tsupport P) : ∃ B₁ C₁ P₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    Zeros.Within {1}ᶜ P₁ ∧ (∀ x ∈ K, B x < Z.adj B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ P₁ ≤ P ∧ B₁ ⊓ C₁ = 0 ∧
    (∀ B C, Crossing c.square 0 B C → B ≤ B₁ → C ≤ C₁ → c.square.cross 0 B C ≤ ∫ v, c.crossLen B C v) ∧
    ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail B₁ C₁ v a → c.Vanishes P₁ α v a := by
  obtain ⟨M, C₁, P₁, m, q, p, l₁, l₂, l₃, -, f₂⟩ := h.exists_fits isOpen_univ (subset_univ _)
  obtain ⟨D, B₁, M₁, d, b, m₁, l₅, l₄, l₆, -, f₁⟩ := Inside.exists_fits (c := c) (P := M) (K := {1}) (B := 0) ⟨m.1.1,
    ⟨isCompact_singleton, continuous_const, le_rfl⟩, h.left, by simpa using fun x k => .symm (.of_lt (h.left.2.2 x) (l₁ x k))⟩ isOpen_univ (subset_univ _)
  replace f₂ := f₂.anti l₆ le_rfl
  have s : tsupport P₁ ⊆ {1}ᶜ := (Zeros.tsupport_subset_of_le p.nonneg l₃).trans (by simpa)
  have pos {P B C} (f : Fits c.square.box P B (Z.adj C)) {x y} (p : 0 < B x) (q : 0 < C y) : 0 < P (x * y) := lt_of_not_ge fun l => by
    have h := c.square.box_le l le_rfl le_rfl (f (x * y) y⁻¹)
    simp only [Flow.adj, inv_inv, mul_inv_cancel_right] at h
    have := Z.exp_pos (x * y); have := Z.exp_pos y⁻¹
    exact absurd ((c.square.isEven.zero p.le (by positivity)).symm.trans h) (by positivity)
  have z : Z.adj B₁ ⊓ C₁ = 0 := funext fun y => le_antisymm (le_of_not_gt fun l => by
    have := pos f₂ (pos f₁ (l₅ 1 rfl) (pos_of_mul_pos_right (lt_min_iff.1 l).1 (inv_pos.2 (Z.exp_pos y)).le)) (lt_min_iff.1 l).2
    exact s (subset_tsupport _ this.ne') (by simp)) (le_min (b.transpose.nonneg y) (q.nonneg y))
  have ev := (thin_le (c := c) d.2 d.nonneg (l₅ 1 rfl)).and (thin_within ((isClosed_tsupport P₁).compl_mem_nhds (s · rfl)))
  refine ⟨Z.adj B₁, C₁, P₁, b.transpose, q, p.within s, by simpa, l₂, l₃, z, fun B C k l l' => ?_,
    ev.mono fun α ⟨l, _, f, _⟩ v a => move b.transpose.1.1 q.1.1 z f m₁.1 p.1 (f₁.anti l le_rfl) f₂⟩
  obtain ⟨α, le, w, f, n⟩ := ev.exists
  have k' : Crossing c.square 0 α P₁ := ⟨.zero, f, p.1, inf_eq_zero w.3 p.nonneg (disjoint_left.2 w.4)⟩
  obtain ⟨H, lt⟩ := (wide_gt (C := c.square) (mass (0 + α + P₁))).exists
  refine sub_nonpos.1 (nonpos_of_mul_nonpos_right (move_len k f m₁.1 p.1 (f₁.anti le l) (f₂.anti le_rfl (adj_mono l')) H).1
    (pos_of_mul_pos_right ?_ H.width_pos.le))
  have := k'.sup_K' H lt; simp only [zero_add] at this
  simpa [exc, sup_comm (H.K P₁), this, (k'.plain H lt).2.2]

end
end
end

-- Motives/Crossings/Width.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {B C : Z → ℝ} {a : ℝ} {j k : ℕ} {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ]

theorem GaussianFoundations.Crossings.excAt_map {f : Mat ι κ} (i : (ker f : L.Sub ι) = ⊥) (X Y : L.Sub ι) (v a) : excessAtDepth (X.map f) (Y.map f) v a = excessAtDepth X Y v a := by
  refine isClosed_induction_of_bdl (p := fun X => excessAtDepth (X.map f) (Y.map f) v a = excessAtDepth X Y v a) X
    (isClosed_eq (continuous_excAt (Lin.Sub.continuous_map f) continuous_const v a) (continuous_excAt continuous_id continuous_const v a)) fun X x => ?_
  refine isClosed_induction_of_bdl (p := fun Y => excessAtDepth (X.map f) (Y.map f) v a = excessAtDepth X Y v a) Y
    (isClosed_eq (continuous_excAt continuous_const (Lin.Sub.continuous_map f) v a) (continuous_excAt continuous_const continuous_id v a)) fun Y y => ?_
  have r (X : L.Sub ι) : rk (X.map f) = rk X := by simpa [i, rk_bot] using rk_exact f X
  have t (F : L.Sheaf ι) := tail_map_of_neutral f (F := F) (Class.top _) (by simp) (by simp [← sheaf_ker, i]) v a
  have s {X : L.Sub ι} (x : Bdl X) : sheaf (X.map f) = (sheaf X).map f := by
    have le := (sheaf_mono (Bdl.map Bdl.top) (Lin.Sub.map_mono (f := f) (le_top (a := X)))).trans (sheaf_map f (Class.top _)).le
    rw [← inf_eq_right.2 le, ← Lin.Sub.map_inf_comap, sheaf_top, top_inf_eq, ← sheaf_comap _ (Bdl.map x), Lin.Sub.comap_map, i, sup_bot_eq]
  rw [excAt_eq_sub (Bdl.map x) (Bdl.map y), excAt_eq_sub x y, s x, s y, ← Lin.Sub.map_sup, t, exc, ← Lin.Sub.map_sup, r, r, exc]

theorem GaussianFoundations.Crossings.Clean.of_sheaf {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) (e : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y) : Clean X Y v := by
  simp [Clean, excAt_eq_sub x y, ← e, tail_sheaf]

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem GaussianFoundations.Crossings.Approx.curve {f} (h : Approx f B) (k) : Tendsto (fun n => c.K k (f n)) atTop (𝓝 (c.K k B)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => c.dist_K_le (h.1 n) h.2 _) h.3)

theorem GaussianFoundations.Crossings.excAt_const (f : Frame c) {X} (x : c.C X) (o : On c.σ.sites X) (b : c.square.Fin B) (v a) :
    excessAtDepth (pack f.Φ X) (f.factor.K B) v a = excessAtDepth X (c.K f.k B) v a / f.k := by
  have i := f.indep (f.off (c.on_K f.k B)); have n := c.C.neutral f.const
  exact (excAt_pack f.packing n (c.C.bundle_of_constant x) (f.packing.bundle_of_bundle_pack n i (f.factor.bundle_kernel_of_finite b)) (f.indep (f.off o)) i v a).trans (by simp)

theorem GaussianFoundations.Crossings.excTo_widen (l : j ≤ k) (b : IsProfile B) (m : mass B < j) (X : L.Sub (Fin k)) :
    excessUpToDepth (X.comap (.widen l)) (c.K j B) v a ≤ excessUpToDepth X (c.K k B) v a := by
  have clean : Clean (c.σ.T k j) (c.K k B) v := by
    obtain ⟨g, x, fin⟩ := exists_approx c.square b
    obtain ⟨f, rfl, -⟩ := Rules.exists_frame c (l.trans_lt' (mod_cast (mass_nonneg b).trans_lt m)) countable_empty
    refine IsClosed.mem_of_tendsto (s := {Y | Clean _ Y v}) (isClosed_le (continuous_excess₃ continuous_const continuous_id) (continuous_excAt continuous_const continuous_id _ _)) (x.curve _)
      ((x.mass.eventually (gt_mem_nhds m)).mono fun n m => ?_)
    have : exc (pack f.Φ _) (pack f.Φ _) ≤ excessAtDepth (pack f.Φ _) _ v 0 := (clean_T f.factor (fin n) m (Nat.cast_le.2 l) v).symm
    have i := f.indep (f.off (c.σ.on_T f.k j)); have i' := f.indep (f.off (c.on_K f.k (g n)))
    rwa [excAt_const f (c.σ.const_T ..) (c.σ.on_T ..) (fin n), exc, ← f.packing.packs.pack_sup i.base i'.base, f.packing.rk_pack (i.sup_left i'),
      f.packing.rk_pack i', ← sub_div, Nat.card_fin, div_le_div_iff_of_pos_right f.pos] at this
  have e (X : L.Sub (Fin k)) : (X.comap (.widen l)).map (.widen l) = X ⊓ c.σ.T k j := by
    rw [← c.σ.map_T l le_rfl, inf_comm, ← Lin.Sub.map_inf_comap]; simp
  refine le_trans (le_of_eq (congrArg (integral _) (funext fun a => ?_))) (clean.symm.excTo_cut X a)
  rw [← e, ← e, excAt_map (le_bot_iff.1 fun x m => funext fun i => by simpa using congrFun (show (Mat.widen l).app x = 0 from m) (i.castLE l)), c.comap_widen_K]

theorem GaussianFoundations.Curve.Vanishes.excessUpToDepth_kernel_eq_zero (h : c.Vanishes C B v a) (b : IsProfile B) (q : IsProfile C) (m : mass B < j) :
    excessUpToDepth (c.kernel j C) (c.kernel j B) v a = 0 := by
  obtain ⟨f, rfl, e⟩ := c.exists_frame_eq (w := j) (mod_cast (mass_nonneg b).trans_lt m)
  obtain ⟨k, l, l'⟩ := ((eventually_ge_atTop f.k).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (B ⊔ C)))).exists
  have := excTo_widen (c := c) (v := v) (a := a) l b m (c.K k C)
  rw [c.comap_widen_K, (excTo_eq_zero (X := c.K k C)).2 fun x m => by simpa [h x m] using excAt_curve (c := c) (k := k) .zero b q (by simpa) v x] at this
  refine excTo_eq_zero.2 fun x m => (mul_eq_zero.1 ?_).resolve_left f.pos.ne'
  rw [Curve.kernel, Curve.kernel, e, excAt_frame f q b, excTo_eq_zero.1 (this.antisymm (excessUpToDepth_nonneg ..)) x m]

end
end
end

-- Motives/Boxes/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Filter Real Motives.Boxes
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : GaloisData ℓ r}

structure Box (M : Lead R) (S : GaloisData ℓ r) where
  N : ℕ
  κ : ℕ

namespace Box
variable (B : Box M S) (j n : ℕ)

def U : ℝ := ℓ ^ B.κ

def Fits : Prop := B.N ≤ log j ^ 2

def arg (σ : GalQ) (δ : UnitAddCircle) (x : Boxes.Digit → Fin ℓ) : UnitAddCircle :=
  value σ ((coefs S B.N false j).read x).1 + (control ℓ B.κ).u x • δ

def mark (σ : GalQ) (δ : UnitAddCircle) : L.SubspaceFlag := if j = 0 then 0 else M.mark (control ℓ B.κ) (B.arg j σ δ)

def gal : GalQ →* Aut L := R.gate.comp ((coefs S B.N false j).act GalQ)

def push : AddChar (S.V B.N j) (Aut L) := R.gate.compAddChar ((coefs S B.N false j).push (off_control (κ := B.κ)))

def low : L.SubspaceFlag := R.q (ones (block (S.rank B.N) false j n))

def negLow : L.SubspaceFlag := R.q (-ones (block (S.rank B.N) false j n))

end Box

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
structure Style where
  strength : PrimePlace L → ℝ
  shift : PrimePlace L → UnitAddCircle
  strength_mem (ω) : strength ω ∈ Icc 0 1
  marks_strength : IsMarks D strength
  marks_shift : IsMarks D shift

def Style.ofShift (δ : PrimePlace L → UnitAddCircle) (h : IsMarks D δ) : Style D := ⟨fun _ => 1, δ, by simp, .const _, h⟩

def Style.ofPrime (δ : Nat.Primes → ℝ) : Style D := .ofShift (fun ω => δ ω.1) (.of_prime fun p => (δ p : UnitAddCircle))

def Style.plain : Style D := .ofShift (fun _ => 0) (.const _)

namespace Box
variable (B : Box M S) (F : Frobenii D) (ι t : ℝ)

def thin (j : ℕ) (ξ : ℝ) (A : Style D) : L.SubspaceFlag :=
  average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω) (A.shift ω)

abbrev box (j : ℕ) (ξ : ℝ) : L.SubspaceFlag := B.thin F ι t j ξ .plain

abbrev upper (j : ℕ) (ξ : ℝ) (ω : PrimePlace L) (k : ℕ) : L.SubspaceFlag := B.gal j (F ω ^ k) • B.box F ι t j (ξ + k * log ω.1)

def Compares (j n : ℕ) (ξ ξ' : ℝ) (v : L.Place) (a η : ℝ) : Prop := ∀ b ≥ a, ∀ (A A' : Style D) (g g' : GalQ),
  let δ (l : ℕ) := rampDist v b (B.gal l g • B.thin F ι t l ξ A) (B.gal l g' • B.thin F ι t l ξ' A')
  δ j ≤ δ n + η ∧ (ξ = ξ' → g = g' → δ n ≤ δ j + η)

end Box

structure Boxes.Facts (M : Lead R) (S : GaloisData ℓ r) (F : Frobenii D) (ι : ℝ) : Prop where
  lower : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤ ε j
  project : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ∈ Icc j (2 * j), ∀ t ξ A g, Far j ξ →
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n + B.negLow j n) (B.gal j g • B.thin F ι t j ξ A) ≤ ε j
  energy : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≥ j, ∀ t ξ A, Far n ξ →
    |‖B.thin F ι t n ξ A‖ ^ 2 - ‖B.thin F ι t j ξ A‖ ^ 2| ≤ ε j
  le_energy : ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ n ≥ J, ∀ t ξ, Far n ξ → 2 * ((J : ℝ) ^ 2)⁻¹ ≤ ‖B.box F ι t n ξ‖ ^ 2
  crossing (B : Box M S) : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, flagDist v (D.thick h (ξ - t) (p, v)) (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η
  ramps (B : Box M S) : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ (t ξ) (p : Nat.Primes), S.Good p → Far n ξ → WithError D p ε fun v η =>
    ∀ k, ∀ a > 0, a ≤ D.thick h (ξ - t) (p, v) → rampDist v a (B.box F ι t n ξ) (B.upper F ι t n ξ (p, v) k) ≤ η
  ramp_bound_small : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ (t ξ) (p : Nat.Primes), S.Good p → Far j ξ → WithError D p (ε j) fun v η =>
    ∀ k, ∀ a > 0, a ≤ exp (ξ / 2 - t) * D.ord p v → rampDist v a (B.box F ι t j ξ) (B.upper F ι t j ξ (p, v) k) ≤ η
  levels : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ p : Nat.Primes, S.Good p → ∀ n ≥ j, ∀ t ξ ξ' μ,
    Far n (ξ - 2 * log p) → Far n (ξ' - 2 * log p) → Far n (μ - 2 * log p) →
      WithError D p (ε j) fun v => B.Compares F ι t j n ξ ξ' v (exp (μ - t) * D.ord p v)
  levels_mostly : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ B : Box M S, B.Fits j → ∀ c > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ n ≥ j, ∀ t ξ ξ' μ,
    Far n (ξ - 2 * log p) → Far n (ξ' - 2 * log p) → Far n (μ - 2 * log p) →
      placesOver D p {v | ¬B.Compares F ι t j n ξ ξ' v (exp (μ - t) * D.ord p v) (ε j)} ≤ .ofReal c
  responds : ∃ C : ℕ, ∀ᶠ J in atTop, ∀ B : Box M S, B.Fits J → B.κ ≤ J → ∀ j ≥ J, ∀ t, let c := ((J : ℝ) ^ 2)⁻¹
    ∃ ζ ∈ Icc (ι * c / 100) (ι - ι * c / 100), ∃ A : Nat.Primes → Set L.Place, (∀ p, MeasurableSet (A p)) ∧
      ∑' p, placesOver D p (A p) ≤ .ofReal ((j : ℝ) ^ C) ∧
      ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ (ξ : ℝ) (k : ℕ), Far j ξ → |k * log p - ξ - ζ| ≤ ι * c / 100 →
        c ≤ response v (D.thick ((j : ℝ) ^ C)⁻¹ (-t) (p, v)) (B.mark j (F (p, v) ^ k) 0) (B.box F ι t j ξ)

class Boxes (F : Frobenii D) (S : GaloisData ℓ r) : Prop where
  out {R : Readings L ℓ Boxes.Digit} (M : Lead R) {ι : ℝ} : ι ∈ Ioc 0 (1 / 2) → Boxes.Facts M S F ι

theorem Boxes.facts {F : Frobenii D} (M : Lead R) (S : GaloisData ℓ r) [Boxes F S] {ι : ℝ} (h : ι ∈ Ioc 0 (1 / 2)) : Boxes.Facts M S F ι := Boxes.out M h

end GaussianFoundations.Motives
end
end

-- Motives/Limits/FrobeniusLaw.lean
section
noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set Places TopologicalSpace
open Integers (placesOver)
variable {𝒰 : Ultrafilter ℕ} {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

structure Keeps (Λ : SubspaceLimitRule 𝒰 L L) (F : Frobenii D) : Prop where
  prime (p) : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p)
  frob (p) : (prime p).joint.Law (fun _ v => F (p, v)) fun v => F (p, v)

variable (𝒰) in
theorem eventually_keeps (F : Frobenii D) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Keeps F := by
  have : Countable (Clopens GalQ) := Clopens.countable_iff_secondCountable.2 inferInstance
  choose V pos eq using fun p (U : Clopens GalQ) => F.exists_part p U.2
  filter_upwards [eventually_countable_forall.2 fun p => eventually_div 𝒰 (D.div p),
    eventually_countable_forall.2 fun p => eventually_countable_forall.2 fun U => eventually_div 𝒰 (V p U)] with Λ d m
  have h p : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p) := ⟨D.div_nonneg p, D.div_nonneg p, d p, rfl, rfl⟩
  refine ⟨h, fun p => .of_separates ⟨univ, isCompact_univ, by simp⟩ fun a b n => ?_⟩
  obtain ⟨U, c, x, y⟩ := exists_isClopen_of_totally_separated n
  have e : ∀ᵐ v ∂placesOver D p, min (order (V p ⟨U, c⟩) v / D.ord p v) 1 = U.indicator 1 (F (p, v)) :=
    (h p).ae_left.2 <| (eq p ⟨U, c⟩).mono fun v e q => by by_cases k : F (p, v) ∈ U <;> simp [e, k, q.ne']
  refine ⟨U.indicator 1, c.continuous_indicator continuous_const, ?_, by simp_all⟩
  convert (((h p).law_order (pos p _) (pos p _) (m p _) one_pos).congr (.of_forall fun _ => e) e).mem continuous_id with ⟨_, _ | _⟩ <;> rfl

end GaussianFoundations.Motives.SubspaceLimitRule
end
end

