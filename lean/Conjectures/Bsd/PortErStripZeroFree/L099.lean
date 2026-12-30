import Conjectures.Bsd.PortErStripZeroFree.L077
import Conjectures.Bsd.PortErStripZeroFree.L092
import Conjectures.Bsd.PortErStripZeroFree.L093
import Conjectures.Bsd.PortErStripZeroFree.L097

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Integers/Rigidity/Liouville.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Filter Topology Places Sheaf Orbits MeasureTheory Finset
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X Y N : L.Sub Unit}

theorem exists_perm_off (n : S.Countable) (o : On Sᶜ X) (Y : L.Sub ι) : ∃ g, perm g X = X ∧ On Sᶜ (perm g Y) := by
  obtain ⟨T, l, t, e⟩ := o
  obtain ⟨T', t', d, o⟩ := exists_on_union T Y
  obtain ⟨g, fix, off⟩ := exists_copy t t' n d
  refine ⟨g, e g fix, On.mono (On.image o g) ?_⟩
  rintro _ ⟨s, m | m, rfl⟩
  exacts [(fix s m).symm ▸ l m, off.notMem_of_mem_right ⟨s, m, rfl⟩]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

theorem le_excess_val (v : L.Place) {K : L.Sub κ} {G G' : L.Sub (κ × Unit)} (k : On S K) (x : On Sᶜ X) (y : On Sᶜ Y) (o : On Sᶜ N)
    (g : Neutral G) (g' : Neutral G') (n : Neutral N) : exc ⊤ K * (1 - rk (val v X ⊔ val v Y) - rk N) ≤
      exc ⊤ (val v (G ⊔ G' ⊔ N.right κ) ⊔ (val v K).left Unit) + exc G (K.left Unit ⊔ X.right κ) + exc G' (K.left Unit ⊔ Y.right κ) := by
  have e := Galois.excess_tensor₂ (On S).top (on_val v k) (On Sᶜ).top ((On Sᶜ).sup ((On Sᶜ).sup (on_val v x) (on_val v y)) (on_val v o))
  have l (G) {X : L.Sub Unit} (x : On Sᶜ X) := val_left_sup_right v (On.indep_compl k x) ▸ (val v).excess_spec_le G (K.left Unit ⊔ X.right κ)
  calc
    _ ≤ exc ⊤ (val v K) * exc ⊤ (val v X ⊔ val v Y ⊔ val v N) := by
      rw [show exc ⊤ (val v K) = exc ⊤ K by simp [exc]]
      refine mul_le_mul_of_nonneg_left ?_ (exc_nonneg ..)
      have := rk_sup_le (val v X ⊔ val v Y) (val v N)
      simp [exc] at this ⊢; linarith
    _ ≤ _ := by
      rw [← e, val_sup v (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), val_sup v g g', Lax.map_right, add_assoc, right_sup, right_sup]
      refine (excess_triangle₄ _ _ _).trans (add_le_add (excess_mono₃ le_top le_rfl) ?_)
      grw [← l G x, ← l G' y, ← excess_sup_sup, ← excess_sup_right_le (val v G ⊔ val v G') _ ((val v N).right κ ⊔ (val v K).left Unit)]
      apply excess_mono₃ <;> order

theorem le_rk_sup_Γ {k : ℕ} {E} (x : c.σ.Dom (sheaf X)) (y : c.σ.Dom (sheaf Y)) (b : Bdl X) (b' : Bdl Y) (l : E ≤ c.σ.Γ k (sheaf X)) :
    k * rk (X ⊔ Y) - rk (E ⊔ c.σ.Γ k (sheaf Y)) ≤ k * rk X - rk E + ht Y := by
  have h := c.σ.rk_Γ_le (k := k) (c.σ.Dom.inf x y)
  have r := c.σ.le_rk_Γ (k := k) y
  rw [c.σ.Γ_inf k x y] at h
  replace h := (rk_mono (inf_le_inf l (le_refl (c.σ.Γ k (sheaf Y))))).trans h
  simp [b, b'] at h r
  linarith [rk_sup_add_inf E (c.σ.Γ k (sheaf Y)), (let hCongr1 := rk_sup_add_inf X Y; congr(k * ($hCongr1)))]

theorem corank_sections (k : ℕ) (x : c.Expr X) (y : c.Expr Y) (n : c.C N) (ox : On c.σ.sitesᶜ X) (oy : On c.σ.sitesᶜ Y) (o : On c.σ.sitesᶜ N) :
    exc ⊤ (c.σ.Γ k (sheaf X) ⊔ c.σ.Γ k (sheaf Y) ⊔ N.right (Fin k)) ≤ k * exc ⊤ (X ⊔ Y ⊔ N) + ht X + ht Y := by
  have d {X : L.Sub Unit} (x : c.Expr X) := c.σ.dom_sheaf (c.reg_of_alg (c.alg_of_expr x))
  have b {X : L.Sub Unit} := c.isBundle_of_expr (X := X)
  have s := c.Expr.sup x y
  have ds := d s (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have h := le_rk_sup_Γ (k := k) ds (c.σ.dom_const n o) (b s) (c.finiteHeight_of_const n)
    (sup_le (c.σ.Γ_mono (d x ox) ds (sheaf_mono (b s) le_sup_left)) (c.σ.Γ_mono (d y oy) ds (sheaf_mono (b s) le_sup_right)))
  have r := c.σ.le_rk_Γ (k := k) (d x ox)
  rw [c.σ.Γ_const k n o, (c.C.neutral n).2] at h
  simp [exc, b x] at r ⊢
  linarith [le_rk_sup_Γ (k := k) (d x ox) (d y oy) (b x) (b y) le_rfl]

def Complemented (c : Curve L Z) (X : L.Sub Unit) : Prop := ∀ ε > 0, ∃ N, c.C N ∧ rk (X ⊓ N) ≤ ε ∧ exc ⊤ (X ⊔ N) ≤ ε

variable [RegularDivisors L] [MovingDivisors c] [Graphs c]

theorem high_piece (x : c.Expr X) (o : On c.σ.sitesᶜ X) {η : ℝ} (p : 0 < η) : ∃ r, ∃ δ > 0, ∀ u, r ≤ Z.pos u → ∀ I z, IsCompact I → I ⊆ Metric.ball z δ →
    ∀ k, exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (I.indicator fun _ => 1)).left Unit ⊔ (c.tr z (c.tr u X)).right (Fin k)) ≤ η * volume.real I := by
  obtain ⟨r, δ, d, h⟩ := c.high_translates x o one_pos p
  refine ⟨r, δ, d, fun u l I z i s k => ?_⟩
  have j : IsCompact ((· * z) ⁻¹' I) := (Homeomorph.mulRight z).isCompact_preimage.2 i
  have a := c.alg_tr u (c.alg_of_expr x)
  have g := c.σ.const_Γ k (sheaf (c.tr u X))
  have := h u l _ j.measurableSet (fun y m => by simpa [← dist_mul_right y 1 z] using s m) k
  rw [← (c.tr z).exc_apply_apply (c.alg_of_const g) (c.Alg.sup (c.Alg.left (c.alg_K _ _)) (c.Alg.right a)), c.tr_const g,
    PHom.map_sup _ (c.Alg.left (c.alg_K _ _)) (c.Alg.right a), PHom.map_left _ (c.alg_K _ _), PHom.map_right _ a,
    ← c.K_shift (.const j.measurableSet j.isBounded zero_le_one), Measure.real, measure_preimage_mul_right] at this
  rwa [show Z.shift z _ = I.indicator fun _ => 1 by ext y; by_cases m : y ∈ I <;> simp [Flow.shift, m]] at this

theorem liouville [Fibres c] (x : c.Expr X) (y : c.Expr Y) (ox : On c.σ.sitesᶜ X) (oy : On c.σ.sitesᶜ Y) {δ : ℝ} (d : 0 < δ) :
    ∃ r, ∀ u u', r ≤ Z.pos u → r ≤ Z.pos u' → Complemented c (c.tr u X ⊔ c.tr u' Y) →
      ∀ {α : Type} [Fintype α] (v : α → c.Periodic), (Pairwise fun i j => ¬v i ≈ v j) →
        δ / 8 * ∑ i, volume.real (drops (v i) (c.tr u X) (c.tr u' Y) δ) ≤ ht (c.tr u X) + ht (c.tr u' Y) + 2 := by
  have p : 0 < δ / 8 := by positivity
  obtain ⟨r, ρ, pos, high⟩ := high_piece x ox p
  obtain ⟨r', ρ', pos', high'⟩ := high_piece y oy p
  refine ⟨max r r', fun u u' l l' compl α _ v ne => ?_⟩
  replace high := high u (le_of_max_le_left l); replace high' := high' u' (le_of_max_le_right l')
  replace x := c.expr_tr u x; replace y := c.expr_tr u' y; replace ox := c.on_tr u ox; replace oy := c.on_tr u' oy
  generalize c.tr u X = X at *; generalize c.tr u' Y = Y at *
  have b i : Bornology.IsBounded (drops (v i) X Y δ) := isBounded_domain.subset Set.inter_subset_left
  have _ i : (fine (drops (v i) X Y δ)).NeBot :=
    fine_neBot (measurableSet_domain.inter (isClosed_le ((Places.continuous_dist_val₂ (v := fun _ => (v i).place) continuous_const (c.continuous_tr X) (c.continuous_tr Y)).add continuous_const) continuous_const).measurableSet) (b i)
  have t := tendsto_eval_pi fun i => fine (drops (v i) X Y δ)
  refine le_of_tendsto ((tendsto_finsetSum _ fun i _ => (tendsto_sum_vol (b i)).comp (t i)).const_mul _) ?_
  filter_upwards [eventually_all.2 fun i => (t i).eventually ((eventually_fine pos).and (eventually_fine pos'))] with P fine
  obtain ⟨k, add, k₀, wide⟩ := ((Curve.Periodic.sum_conditions_le univ v (fun _ _ _ _ e => ne.eq (not_not.2 e)) one_pos
    (fun i => { P i with subset j := ((P i).subset j).trans Set.inter_subset_left }) one_pos).and
    (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and
      (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ((P i).vol j))))).exists
  obtain ⟨N, n, o, small, full⟩ : ∃ N, c.C N ∧ On c.σ.sitesᶜ N ∧ rk ((X ⊔ Y) ⊓ N) ≤ δ / 8 ∧ exc ⊤ (X ⊔ Y ⊔ N) ≤ 1 / k := by
    obtain ⟨N, n, s, f⟩ := compl _ (lt_min p (one_div_pos.2 k₀))
    obtain ⟨g, e, o⟩ := exists_perm_off c.σ.countable ((On _).sup ox oy) N
    rw [← (perm g).rk_eq, Hom.map_inf, e] at s
    rw [← (perm g).excess_hom_eq, Hom.map_sup, e, Lax.map_top] at f
    exact ⟨_, c.const_perm.2 n, o, s.trans (min_le_left ..), f.trans (min_le_right ..)⟩
  have g := c.σ.const_Γ (ι := Unit) k
  replace add := add _ (c.σ.Γ k (sheaf X) ⊔ c.σ.Γ k (sheaf Y) ⊔ N.right (Fin k)) (c.C.neutral (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))))
  simp only [Curve.conditions, c.place_apply, bar, Nat.card_unique, Nat.cast_one] at add
  refine le_trans ?_ (add.trans (by linarith [corank_sections k x y n ox oy o, (le_div_iff₀' k₀).1 full]))
  simp only [Function.comp, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  set z := (P i).pt j
  have h := le_excess_val (v i).place (c.on_K k (((P i).set j).indicator fun _ => 1)) (c.on_tr z ox) (c.on_tr z oy) o
    (c.C.neutral (g (sheaf X))) (c.C.neutral (g (sheaf Y))) (c.C.neutral n)
  have s := (P i).compact j
  rw [show exc ⊤ (c.K k _) = (P i).vol j by
    simp [exc, c.rk_K (.const s.measurableSet s.isBounded zero_le_one), s.measurableSet, wide i j]] at h
  have near : dist _ _ + δ ≤ dist X Y := ((P i).subset j ((P i).pt_mem j)).2
  simp only [dist_eq_two_mul_excess, exc, Spec.rk_eq, c.rk_tr] at near
  grw [← show 3 * (δ / 8) ≤ 1 - rk (val (v i).place (c.tr z X) ⊔ val (v i).place (c.tr z Y)) - rk N by
    linarith [rk_sup_add_inf (X ⊔ Y) N, rk_le_one (X ⊔ Y ⊔ N)]] at h
  linarith [high _ z s ((fine i).1.2 j) k, high' _ z s ((fine i).2.2 j) k]

end GaussianFoundations.Integers.Rigid
end
end

-- Integers/Rigidity/AngleCount.lean
section
namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow Filter MeasureTheory Places
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')
  {X Y : L.Sub Unit}

theorem complemented (X : L.Sub Unit) : Complemented R.curve (R.ext X) := fun _ p => by
  obtain ⟨C, n, s, f⟩ := SubField.complement (X := X) le_top (hasPackings le_rfl) (.of_hasSwaps HasCopies.swaps) trivial p
  exact ⟨_, R.const n, by rwa [← Hom.map_inf, Emb.rk_eq], by rwa [← Hom.map_sup, ← R.ext.map_top, Emb.excess_hom_eq]⟩

theorem exists_expr (m : N.field X) (o : On R.curve.σ.sitesᶜ X) {ε : ℝ} (p : 0 < ε) :
    ∃ B, N.field B ∧ R.curve.Expr (R.ext B) ∧ On R.curve.σ.sitesᶜ (R.ext B) ∧ dist X B < ε := by
  let P : Class L := N.field.toClass ⊓ ⨅ g, R.curve.Expr.preimage (R.ext.toHom.comp (perm g).toHom)
  obtain ⟨A, a, e⟩ := R.code
  have le : R.curve.Expr ≤ R.ext.above P := R.curve.expr_le
    (fun _ _ _ h => R.ext.neutral_le_above (F := P) (fun _ _ _ n => ⟨N.act.constants_le n, Class.iInf_apply.2 fun g =>
      Class.le_adjoin _ _ (R.const ((neutral_perm g).2 n))⟩) (R.curve.C.neutral h))
    fun g z => by
      rw [e, ← R.ext.map_perm]
      exact R.ext.above_self ⟨by simp [a], Class.iInf_apply.2 fun k => by simpa [R.ext.map_perm, e, perm_mul] using R.curve.expr_copy (k * g) z⟩
  obtain ⟨Y, y, l⟩ := Metric.mem_closure_iff.1 (R.alg m) ε p
  obtain ⟨B, b, -, -, d⟩ := R.ext.exists_near R.keeps R.swaps (le y) X
  obtain ⟨g, fix, off⟩ := exists_perm_off R.curve.σ.countable o B
  exact ⟨_, N.field.perm_mem g b.1, Class.iInf_apply.1 b.2 g, R.ext.toFieldEmbedding.on off, by rwa [← fix, Emb.dist_eq, d]⟩

variable [RegularDivisors L'] [MovingDivisors R.curve] [Graphs R.curve]

theorem rarelyDrops [Fibres R.curve] (x : N.field X) (y : N.field Y) (ox : On R.curve.σ.sitesᶜ X) (oy : On R.curve.σ.sitesᶜ Y) :
    RarelyDrops R.curve (R.ext X) (R.ext Y) := fun δ d => by
  obtain ⟨X', x', ex, ox, dx⟩ := exists_expr R x ox (ε := δ / 8) (by positivity)
  obtain ⟨Y', y', ey, oy, dy⟩ := exists_expr R y oy (ε := δ / 8) (by positivity)
  obtain ⟨r, h⟩ := liouville ex ey ox oy (half_pos d)
  obtain ⟨a, ha⟩ := exists_ht_le ex
  obtain ⟨b, hb⟩ := exists_ht_le ey
  have p : 0 < δ / 2 / 8 := by positivity
  have big := (tendsto_id.const_mul_atTop p).eventually_ge_atTop
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop 0, big (a + 1), big (b + 1)] with C hr C₀ la lb s l s' l' α v ne
  refine ENNReal.summable.tsum_le_of_sum_le fun I => ?_
  replace h := h (Z.real s) (Z.real s') (by simpa using hr.trans l) (by simpa using hr.trans l')
    (by rw [R.tr_ext x', R.tr_ext y', ← Hom.map_sup]; exact complemented R _) (fun i : I => v i) (ne.comp_of_injective Subtype.val_injective)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (h.trans ?_) p))
  · rw [ENNReal.ofReal_sum_of_nonneg (by simp), ← I.sum_coe_sort]
    refine Finset.sum_le_sum fun i _ => (measure_mono fun z m => ?_).trans_eq
      (ofReal_measureReal (Orbits.isBounded_domain.subset Set.inter_subset_left).measure_lt_top.ne).symm
    have near {X X' : L.Sub Unit} (x : N.field X) (x' : N.field X') u : dist (R.curve.tr u (R.ext X)) (R.curve.tr u (R.ext X')) = dist X X' := by
      simp [R.alg x, R.alg x']
    have four := dist_triangle4 (R.curve.tr (Z.real s) (R.ext X)) (R.curve.tr (Z.real s) (R.ext X'))
      (R.curve.tr (Z.real s') (R.ext Y')) (R.curve.tr (Z.real s') (R.ext Y))
    rw [near x x', near y' y, dist_comm Y'] at four
    refine ⟨m.1, show dist _ _ + _ ≤ _ from ?_⟩
    replace m := m.2.out
    simp only [Curve.tr_tr] at m ⊢
    grw [dist_triangle4 _ (val _ (R.curve.tr (Z.real s * z) (R.ext X))) (val _ (R.curve.tr (Z.real s' * z) (R.ext Y)))]
    linarith [((val (v i).place).dist_le ..).trans_eq (near x' x (Z.real s * z)), dist_comm X X',
      ((val (v i).place).dist_le ..).trans_eq (near y y' (Z.real s' * z))]
  grw [ha, hb, Z.exp_real, Z.exp_real]
  simp only [id] at la lb
  nlinarith [Real.one_le_exp (C₀.trans l), Real.one_le_exp (C₀.trans l')]

end GaussianFoundations.Integers.Rigid
end

-- Integers/Minimality/Main.lean
section
namespace GaussianFoundations.Integers
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve Metric

namespace Minimal
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} [Finite Z.ker] {c : Curve L Z} [MovingDivisors c] [PurePlaces c]
  {P : Class L} [sub : c.IsSubfield P] {ι : Type} [Finite ι] {B : L.Sub ι}

theorem eventually_real : ∀ᶠ z in 𝓝 (1 : Z), Z.real (Z.pos z) = z := by
  have : Continuous fun z => (⟨Z.phase z, Z.pos_phase z⟩ : Z.ker) := by (have mathRule0 := @GaussianFoundations.Flow.continuous_phase; fun_prop)
  filter_upwards [tendsto_pure.1 (nhds_discrete Z.ker ▸ this.tendsto 1)] with z e
  simpa [show Z.phase z = 1 by simpa using congrArg Subtype.val e] using Z.real_mul_phase z

variable (flow : ∀ {ι : Type} [Finite ι] (t) {X : L.Sub ι}, P X → P (c.tr (Z.real t) X)) (b : P B) (n : ¬Neutral B)
include flow b n

theorem exists_bound : ∃ d : ℕ, ∀ {D X S : L.Sub Unit} {δ ε m M : ℝ}, P D → c.Expr X → c.Alg S → On c.σ.sitesᶜ X → On c.σ.sitesᶜ S → 0 < δ →
    0 ≤ ε → 0 ≤ M → (∀ᶠ y : c.Point in c.generic, ∀ v, dist (val v D) (val v (y D)) ≤ δ → exc (val v X) (val v (y S)) ≤ ε) →
    (∀ U, P U → m ≤ exc U S + M * exc X U) → m ≤ d * ε := by
  have a := sub.alg b
  obtain ⟨ρ, p, C, cut⟩ := exists_cut (P := P) a n one_pos
  choose T t cut using fun i : ℕ => cut (Z.real (-i)) 1 (by simpa using flow _ b)
  obtain ⟨I, i, mi, real⟩ := ((eventually_real (Z := Z)).and (ball_mem_nhds 1 p)).exists_measurable_mem
  have pos i : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < T i y v :=
    (cut i).mono fun y h => h.2.mono fun v h m => h.1 (y.Ω_mono (fun s m => (real s m).2) m)
  have lim : ∀ᶠ y in c.generic, Tendsto (fun i => ∫ v, T i y v) atTop (𝓝 0) :=
    (eventually_countable_forall.2 fun i => (t i).regular.and (cut i)).mono fun y h =>
      squeeze_zero (fun i => integral_nonneg_of_ae (h i).1.nonneg) (fun i => (h i).2.1)
        (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  obtain ⟨d, share⟩ := exists_share i (t 0) (pos 0)
  refine ⟨d, fun {D X S δ ε m M} hD x s ox os hδ hε hM control h => le_of_forall_pos_le_add fun e he => ?_⟩
  have ax := c.alg_of_expr x
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt he M
  obtain ⟨η, hη, cont⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr X) κ hκ
  obtain ⟨δ', hδ', back⟩ := no_return a n hη
  obtain ⟨ρ', p', _, cut⟩ := exists_cut (P := P) (sub.alg (P.prod b hD))
    (fun k => n (by convert Neutral.comap (f := .inl) k; apply GaussianFoundations.Lin.Sub.ext; intro; simp)) (lt_min hδ hδ')
  let σ := TopologicalSpace.denseSeq ℝ
  choose T' t' cut using fun i => cut 1 (Z.real (σ i)) (by rw [one_mul]; exact flow _ (P.prod b hD))
  have one i : Layers P I (m - M * κ) (fun _ _ => ε) (T' i) := fun J' J j' j => by
    replace cut := cut i
    set u := Z.real (σ i)
    have h' U (k : P U) : m ≤ exc U (c.tr u S) + M * exc (c.tr u X) U := by
      have k' : P (c.tr u⁻¹ U) := Z.real_neg _ ▸ flow _ k
      have := h _ k'
      rwa [← (c.tr u).exc_apply_apply (sub.alg k') s, ← (c.tr u).exc_apply_apply ax (sub.alg k'), c.tr_tr, inv_mul_cancel, c.tr_one] at this
    filter_upwards [Layers.thin t pos lim mi x (c.alg_tr u ax) (c.alg_tr u s) ox (c.on_tr u ox) (c.on_tr u os) (c.rk_tr ..) hM h' (T' i) j' j, cut,
      (c.tendsto_smul u).eventually control, j.regular, j'.regular, c.eventually_dom a, c.eventually_dom (sub.alg hD), c.eventually_dom ax]
      with y key cut control j j' db dd dx l
    have int : Integrable fun v => J y v - J' y v := j.integrable.sub j'.integrable
    have int' := (int.indicator (y.measurableSet_Ω mi)).const_mul (M * κ)
    rw [sub_mul, sub_le_iff_le_add]
    refine (key l).trans ?_
    rw [← integral_indicator (y.measurableSet_Ω mi), ← integral_const_mul, ← integral_add (int.mul_const ε) int']
    refine integral_mono_of_nonneg (l.mono fun v l => mul_nonneg l.1 (add_nonneg (by simp) (mul_nonneg hM (indicator_nonneg (by simp) _))))
      ((int.mul_const ε).add int') ?_
    filter_upwards [l, cut.2, ae_excAt_zero X (y (c.tr u S)), ae_excAt_zero X (y (c.tr u X))] with v l cut e e'
    obtain z | q := l.1.eq_or_lt
    · simp [indicator, ← z]
    have near := cut.2 (q.trans_le l.2)
    rw [c.tr_one, one_mul, PHom.map_prod _ a (sub.alg hD), PHom.map_prod _ (y.dom_tr u db) (y.dom_tr u dd), Lax.map_prod, Lax.map_prod, dist_prod,
      le_min_iff] at near
    have k : exc (val v X) (val v (y (c.tr u S))) ≤ ε := control v ((le_add_of_nonneg_left dist_nonneg).trans near.1)
    by_cases mem : v ∈ y.Ω I
    swap; · simpa [mem, e] using mul_le_mul_of_nonneg_left k l.1
    simp only [indicator_of_mem mem, e, e']
    obtain ⟨s, mem, pure⟩ := mem
    replace near := (le_add_of_nonneg_right dist_nonneg).trans near.2
    rw [pure.dist_eq db (y.dom_tr u db)] at near
    have close : dist s u < η := by
      rw [← (real s mem).1, Z.dist_real, ← Z.pos_real (σ i), abs_sub_lt_iff]; exact ⟨back _ _ (by rwa [dist_comm]), back _ _ near⟩
    have k' := (excess_le_dist₂ ..).trans ((pure.dist_eq dx (y.dom_tr u dx)).trans_le (cont close).le)
    linarith [mul_le_mul_of_nonneg_left k l.1, mul_le_mul_of_nonneg_left k' (mul_nonneg hM l.1)]
  have all := Layers.fill one t' ((eventually_countable_forall.2 cut).mono fun y h => (ae_all_iff.2 fun i => (h i).2).mono fun v h ⟨s, mem, pure⟩ =>
      ((TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt (Z.pos s) p').imp fun i l =>
        (h i).1 ⟨s, by rwa [mem_ball, ← (real s mem).1, Z.dist_real], pure⟩) mi
    (.of_forall fun _ => ⟨aemeasurable_const, ε, fun _ => ⟨hε, le_rfl⟩⟩) (T 0) (.const c.C.regularLaws.zero) (t 0)
  obtain ⟨y, ⟨p, l⟩, all, r⟩ := (share.and_eventually (all.and (t 0).regular)).exists
  replace all := all (r.nonneg.mono (by simp))
  simp only [Pi.zero_apply, sub_zero, integral_mul_const] at all
  have : m - M * κ ≤ d * ε := le_of_mul_le_mul_right (by nlinarith) p
  linarith

theorem exists_between : ∃ d : ℕ, ∀ {D Y X S : L.Sub Unit} {δ ε η : ℝ}, P D → c.Alg Y → c.Alg X → c.Alg S → 0 < δ → 0 ≤ ε → 0 < η →
    Controls D Y X S δ ε → ∃ U, P U ∧ exc U S ≤ d * ε + η ∧ exc X U ≤ η := by
  obtain ⟨d, h⟩ := exists_bound flow b n
  refine ⟨d, fun {D Y X S δ ε η} hD hY x s hδ hε hη control => ?_⟩
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt hη (2 * d + 2)
  have : 0 ≤ d * r := by positivity
  obtain ⟨X', x', near⟩ := Class.closure_iff.1 x r p
  obtain ⟨R, cnt, ox, os⟩ := Site.exists_large ((eventually_on X').and (eventually_on S))
  obtain ⟨g, dis⟩ := Site.exists_disjoint cnt c.σ.countable
  obtain ⟨M, big⟩ := exists_lt_nsmul p (d * ε + η)
  rw [nsmul_eq_mul] at big
  by_contra! bad
  refine (h (ε := ε + r + r) (m := d * ε + η) hD (c.C.expr_perm g x') (c.alg_perm.2 s) (On.compl (On.image ox g) dis) (On.compl (On.image os g) dis)
    hδ (by positivity) M.cast_nonneg ?_ fun U u => ?_).not_gt (by linarith)
  · filter_upwards [control.generic (sub.alg hD) hY x s (lt_add_of_pos_right ε p)] with y k v l
    rw [y.map_perm, val_perm, val_perm, Emb.excess_hom_eq]
    linarith [k v l, excess_triangle₄ (val v X') (val v X) (val v (y S)), (val v).excess_spec_le X' X, excess_le_dist₂ X' X, dist_comm X X']
  · replace bad := bad _ (sub.copious.perm g⁻¹ u)
    rw [← perm_perm_inv g U, Emb.excess_hom_eq, Emb.excess_hom_eq]
    generalize perm g⁻¹ U = V at bad
    have m := M.cast_nonneg (α := ℝ)
    obtain l | l := le_total (exc V S) (d * ε + η)
    · have : r ≤ exc X' V := by linarith [bad l, excess_triangle₄ X X' V, excess_le_dist₂ X X']
      nlinarith [exc_nonneg V S]
    · nlinarith [exc_nonneg X' V]

end Minimal

class CurveDivisors : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) : RegularDivisors L ∧ ∃ _ : MovingDivisors c, PurePlaces c

instance rationalDivisors [CoversAreCurves] [CurveDivisors] : RationalDivisors where
  out {L _ _ Θ Z _} N F lt le flow := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, _, _⟩ := CurveDivisors.out R.curve
    obtain ⟨ι, _, B, b, n⟩ : ∃ (ι : Type) (_ : Finite ι) (B : L.Sub ι), F B ∧ ¬Neutral B := by
      by_contra! h; exact lt.not_ge h
    let P := R.ext.above F.toClass ⊓ R.curve.Alg
    have mem {ι : Type} [Finite ι] {X : L.Sub ι} (h : F X) : P (R.ext X) := ⟨R.ext.above_self h, R.alg (le h)⟩
    have : R.curve.IsSubfield P := ⟨⟨(R.ext.closed_above F.closed).inf R.curve.closed_alg, fun g X h =>
      ⟨(Eventually.and h.1 (R.ext.eventually_dom X)).mono fun k m => k.map_perm g m.2 ▸ F.perm_mem g m.1, R.curve.alg_perm.2 h.2⟩⟩,
      fun _ _ _ h => ⟨R.ext.neutral_le_above lt.le (R.curve.C.neutral h), R.curve.alg_of_const h⟩, inf_le_right⟩
    obtain ⟨d, h⟩ := Minimal.exists_between (c := R.curve) (P := P) (fun t X h =>
      ⟨(Eventually.and h.1 (R.eventually_tr h.2 (Z.real t))).mono fun k m => m.2 ▸ flow _ t _ m.1, R.curve.alg_tr _ h.2⟩) (mem b) (mt R.ext.neutral_iff.1 n)
    have key {D Y X S δ ε η} (hD : F D) (y : N.field Y) (x : N.field X) (s : N.field S) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
        (k : Controls D Y X S δ ε) : ∃ U, F U ∧ rk U ≤ rk S + (d * ε + η) ∧ exc X U ≤ η := by
      obtain ⟨V, v, l, l'⟩ := h (mem hD) (R.alg y) (R.alg x) (R.alg s) hδ hε hη (k.map R.ext.toFieldEmbedding)
      obtain ⟨U, u, r, e, -⟩ := R.ext.exists_near R.keeps R.swaps v.1 X
      exact ⟨U, u, by linarith [rk_le_rk_add_excess V (R.ext S), R.ext.rk_eq S], e ▸ l'⟩
    refine ⟨⟨d, fun X x η p => ?_⟩, fun ε' p => ?_⟩
    · simpa using key F.top x x N.field.bot one_pos (rk_nonneg X) p (by simp [Controls])
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (d + 1)
    have : 0 ≤ d * ε := by positivity
    exact ⟨ε, e, fun D Y X S hD y x s δ hδ k => (key hD y x s hδ e.le e k).imp fun U ⟨u, l, l'⟩ => ⟨u, by linarith, by linarith⟩⟩

end GaussianFoundations.Integers
end

-- Motives/Conductors/CrossingMeasures.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory Zeros Zeta LFun Statement MulAction
open ArithmeticFunction (vonMangoldt)
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ} {p j m : ℕ} {f : GalQ → ℂ} {U : Subgroup GalQ} {σ : GalQ}

def slice (κ : Measure Z) (p j : ℕ) : Measure Z := κ.restrict (Z.pos ⁻¹' {j * Real.log p})

theorem vonMangoldt_pow (hp : p.Prime) (pos : 0 < j) : vonMangoldt (p ^ j) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow pos.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem atom_eq (hp : p.Prime) (pos : 0 < j) : primeMeasure {j * Real.log p} = .ofReal (Real.log p) := by
  simpa [vonMangoldt_pow hp pos] using primeMeasure_log (pow_ne_zero j hp.ne_zero)

theorem slice_univ (full : Full κ) (hp : p.Prime) (pos : 0 < j) : slice κ p j univ = .ofReal (Real.log p) := by
  rw [← atom_eq hp pos, ← full, Measure.restrict_eq_self _ (by simpa [hp.log_pos]), Measure.map_apply Z.measurable_pos (.singleton _)]; simp [slice]

theorem exists_terms [Riemann] (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (σ : URep Z) {ι : Type} [Fintype ι] {χ : ι → Z → ℂ}
    (irr : ∀ i, χ i ∈ Irr Z) (sum : σ.char = ∑ i, χ i) : ∃ a n, Obeys a σ.dim (∫ g, σ.char g ∂haar Z) n ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      ∀ p : ℕ, p.Prime → ∀ j > 0, ∫ z, σ.char z ∂slice κ p j = vonMangoldt (p ^ j) * a (Real.log (p ^ j : ℕ)) := by
  obtain ⟨a, ma, le, e⟩ := (IsFull.out h G).exists_local σ.continuous_char.measurable σ.norm_char_le
  choose n hn using int
  refine ⟨a, fun t => ∑ i, n (χ i) (-t), ⟨ma, le, ?_, fun {φ} d c p => ?_⟩, by simp [hn], fun p hp j pos => ?_⟩
  · simpa [← hn, Finset.sum_div] using summable_sum (s := .univ) fun i _ => (S.summable (χ i)).comp_injective neg_injective
  · have k (i) := Irr.continuous (irr i)
    rw [← e φ d.continuous.measurable (integrable_right primeMeasure_lt_top d.continuous c p) ((subset_tsupport _).trans p)]
    convert hasSum_sum (s := .univ) fun i _ => explicit_irr h G (irr i) d c p using 1
    · simp [hn, Finset.sum_mul]
    simp only [sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [integral_finsetSum _ fun i _ => integrable_haar (by fun_prop), Finset.sum_mul, integral_finsetSum _ fun i _ => ?_]
    exact integrable_crosses h (by have := d.continuous; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) ((hasCompactSupport_comp_pos c).comp_left Complex.ofReal_zero).mul_right
      fun z m => p (tsupport_pos φ (tsupport_comp_subset Complex.ofReal_zero _ (tsupport_mul_subset_left m)))
  rw [slice, ← integral_indicator (Z.measurable_pos (.singleton _))]
  refine Eq.trans ?_ ((e (({j * Real.log p} : Set ℝ).indicator fun _ => 1) (measurable_const.indicator (.singleton _))
    ((integrableOn_const (by simp [atom_eq hp pos])).integrable_indicator (.singleton _)) (support_indicator_subset.trans (by simpa [hp.log_pos]))).trans
    (Eq.trans ?_ ((integral_indicator_const (μ := primeMeasure) (a (j * Real.log p)) (.singleton (j * Real.log p))).trans ?_)))
  · congr 1; ext z; by_cases e : Z.pos z = j * Real.log p <;> simp [e]
  · congr 1; ext ξ; by_cases e : ξ = j * Real.log p <;> simp [e]
  · simp [Measure.real, atom_eq hp pos, vonMangoldt_pow hp pos, hp.log_pos.le]

@[simp] theorem map_real (γ : Z →ₜ* GalQ) (t) : γ (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => γ (Z.real t)) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_real; fun_prop)) t 0

theorem IsChar.exists_unitaryRep_char_eq₂ (h : IsChar f) (γ : Z →ₜ* GalQ) : ∃ σ : URep Z, σ.char = fun z => f (γ z) := by
  obtain ⟨ι, _, _, π, o, e⟩ := h
  have c : Continuous π := continuous_of_continuousAt_one π (tendsto_const_nhds.congr' ((o.eventually_mem (one_mem π.ker)).mono (by simp +contextual)))
  obtain ⟨σ, -, k, -⟩ := exists_unitaryRep_trace_det_eq (Z := Z) ⟨(π.comp γ).comp Z.ker.subtype, (c.comp γ.continuous).comp continuous_subtype_val⟩
  refine ⟨σ, funext fun z => ?_⟩
  conv_rhs => rw [← Z.real_mul_phase z, map_mul, map_real, one_mul, e]
  exact k z

def TrueAt (κ : Measure Z) (γ : Z →ₜ* GalQ) (U : Subgroup GalQ) (p : ℕ) : Prop :=
  ∀ j > 0, ∀ᵐ z ∂slice κ p j, ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ U

variable (𝓔 κ S γ) in
structure Setting : Prop where
  crosses : 𝓔.Crosses κ
  gives : S.Gives 𝓔
  integral : S.Integral
  large (U : Subgroup GalQ) : IsOpen (U : Set GalQ) → ∀ᶠ p : ℕ in atTop, p.Prime → TrueAt κ γ U p

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {Λ : ℂ → ℂ}

def Reciprocal (f : GalQ → ℂ) (ψ : Hecke K) : Prop :=
  IsChar f ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∀ σ, IsFrobenius p σ → ψ.mangoldt (p ^ j) = Real.log p * f (σ ^ j)

theorem reciprocal_field (F : IntermediateField ℚ Qbar) [NumberField F] : Reciprocal (fun g => (fixedBy (GalQ ⧸ F.fixingSubgroup) g).ncard) (1 : Hecke F) :=
  ⟨isChar_fixed F.fixingSubgroup_isOpen, (eventually_inertia_le F).mono fun _ u hp _ pos _ => mangoldt_field F hp pos (u hp)⟩

namespace Setting
variable [Riemann] (h : Setting 𝓔 κ S γ)
include h

theorem finite (hp : p.Prime) (pos : 0 < j) : IsFiniteMeasure (slice κ p j) := ⟨by simp [slice_univ (IsFull.out h.crosses h.gives) hp pos]⟩

theorem real_univ (hp : p.Prime) (pos : 0 < j) : (slice κ p j).real univ = Real.log p := by
  simp [Measure.real, slice_univ (IsFull.out h.crosses h.gives) hp pos, hp.log_pos.le]

theorem compare (r : Reciprocal f ψ) (xi : ψ.IsXi m 0 Λ) : (∀ p : ℕ, p.Prime → ∀ j > 0, ∫ z, f (γ z) ∂slice κ p j = ψ.mangoldt (p ^ j)) ∧
    ∃ (ι : Type) (_ : Fintype ι) (χ : ι → Z → ℂ) (n : ℝ → ℕ), (∀ i, χ i ∈ Irr Z) ∧ (∀ z, f (γ z) = ∑ i, χ i z) ∧ (∀ t, n t = ∑ i, S.m (χ i) (-t)) ∧
      (LFun.Sparse fun t => n t) ∧ ∃ c > 0, ∀ x > (0 : ℝ), ‖product (fun t => n t) (up x)‖ = c * ‖Λ x‖ := by
  obtain ⟨σ, char⟩ := r.1.exists_unitaryRep_char_eq₂ γ
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨a, n, obeys, zeros, terms⟩ := exists_terms h.crosses h.gives h.integral σ (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨b, c, terms'⟩ := exists_completes xi
  obtain ⟨⟨_, _, _, π, o, tr⟩, r⟩ := r
  rw [σ.integral_char] at obeys
  rw [char] at terms sum
  obtain ⟨e, z⟩ := (completes_product obeys.formula).rigid c (by
    filter_upwards [r, h.large _ o] with p r t hp j pos
    refine mul_left_cancel₀ (a := (Real.log p * Real.log p : ℂ)) (mod_cast (mul_pos hp.log_pos hp.log_pos).ne') ?_
    have := integral_congr_ae (f := fun z => Real.log p * f (γ z)) (g := fun _ => ψ.mangoldt (p ^ j))
      ((t hp j pos).mono fun z ⟨σ, k, e⟩ => by simp only [r hp j pos σ k, tr, π.eq_iff.2 e])
    rw [integral_const_mul, integral_const, h.real_univ hp pos, terms p hp j pos, ← terms', vonMangoldt_pow hp pos] at this
    simpa only [mul_assoc, Complex.real_smul] using this)
  exact ⟨fun p hp j pos => by rw [terms p hp j pos, e _ (hp.isPrimePow.pow pos.ne'), terms'], ι, _, _, n, fun i => ⟨_, irr i, rfl⟩,
    by simpa using congrFun sum, zeros, obeys.sparse, z⟩

theorem terms (r : Reciprocal f ψ) (prim : ψ.Primitive) (t : ψ.t = 0) (hp : p.Prime) (pos : 0 < j) : ∫ z, f (γ z) ∂slice κ p j = ψ.mangoldt (p ^ j) :=
  let ⟨_, _, xi⟩ := ψ.exists_xi_zero prim (congrFun t _)
  (h.compare r xi).1 p hp j pos

theorem cyclotomic [NeZero m] (hp : p.Prime) (pos : 0 < j) (cop : p.Coprime m) : ∀ᵐ z ∂slice κ p j, ((exists_cyclotomic m).choose (γ z)).1 = p ^ j := by
  obtain ⟨o, k⟩ := (exists_cyclotomic m).choose_spec
  generalize (exists_cyclotomic m).choose = c at *
  have := h.finite hp pos
  suffices ∀ χ : DirichletCharacter ℂ m, ∀ᵐ z ∂slice κ p j, χ (c (γ z)) = χ (p ^ j) from (ae_all_iff.2 this).mono fun z e => by
    refine Units.inv_mul_eq_one.1 (by_contra fun n => ?_)
    obtain ⟨χ, n⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ n
    exact n (by rw [map_mul, ← e, ← map_mul]; simp)
  intro χ
  obtain ⟨ψ, prim, t, e⟩ := exists_dirichlet χ
  have int := h.terms (f := fun g => χ (c g)) ⟨isChar_hom ((χ.toMonoidHom.comp (Units.coeHom _)).comp c) (Subgroup.isOpen_mono (fun g => by simp +contextual) o),
    (eventually_gt_atTop m).mono fun p l hp j pos σ s => by
      have cop := Nat.coprime_of_lt_prime (NeZero.ne m) l hp
      simp [e p hp cop j pos, (k p hp cop).2 σ s]⟩ prim t hp pos
  have mean : ⨍ z, χ (c (γ z)) ∂slice κ p j = χ (p ^ j) := by
    rw [average_eq, int, e p hp cop j pos, h.real_univ hp pos, ← Complex.real_smul, inv_smul_smul₀ hp.log_pos.ne']
  exact mean ▸ (ae_eq_const_or_norm_average_lt_of_norm_le_const (μ := slice κ p j) (.of_forall fun z => χ.norm_le_one (c (γ z)))).resolve_right
    (by simp [mean, show ‖χ p‖ = 1 from χ.unit_norm_eq_one (ZMod.unitOfCoprime _ cop)])

theorem ae_conj (hp : p.Prime) (pos : 0 < j) [U.Normal] (o : IsOpen (U : Set GalQ)) (le : inertia p ≤ U) (s : IsFrobenius p σ) :
    ∀ᵐ z ∂slice κ p j, ∃ x, (x * σ ^ j * x⁻¹)⁻¹ * γ z ∈ U := by
  obtain ⟨m, _, V, cop, o, le, mem, test⟩ := exists_test hp o le s
  have := h.finite hp pos
  have := V.quotient_finite_of_isOpen o
  replace test := (h.cyclotomic hp pos cop).mono fun z => test (γ z) j
  have one : 0 < (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard := (ncard_pos).2 ⟨(1 : GalQ), QuotientGroup.eq.2 (by simpa using pow_mem mem j)⟩
  have int : ∫ z, ((fixedBy (GalQ ⧸ V) (γ z)).ncard : ℝ) ∂slice κ p j = Real.log p * (fixedBy (GalQ ⧸ V) (σ ^ j)).ncard := by
    obtain ⟨F, _, rfl⟩ := exists_fixed o
    rw [← Complex.ofReal_inj, ← integral_complex_ofReal, Complex.ofReal_mul]
    exact (h.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t hp pos).trans (mangoldt_field F hp pos le s)
  filter_upwards [test, (integral_eq_iff_of_ae_le (.of_integral_ne_zero (int ▸ (mul_pos hp.log_pos (mod_cast one)).ne'))
    (integrable_const ((fixedBy (GalQ ⧸ V) (σ ^ j)).ncard : ℝ))
    (test.mono fun z t => Nat.cast_le.2 ((eq_empty_or_nonempty _).elim (fun e : fixedBy (GalQ ⧸ V) (γ z) = ∅ => by simp [e]) (t · |>.1)))).1
    (by simp [int, h.real_univ hp pos])] with z t e
  exact (t ((ncard_pos).1 (one.trans_eq (Nat.cast_injective e.symm)))).2

theorem of_support (hp : p.Prime) (pos : 0 < j) {z} (m : z ∈ (slice κ p j).support) : ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ inertia p := by
  obtain ⟨σ, s⟩ := exists_isFrobenius hp
  obtain ⟨_, ⟨x, rfl⟩, k⟩ := exists_mod_inertia (p := p) (x := γ z) (isCompact_range (f := fun x => x * σ ^ j * x⁻¹) (by fun_prop)) fun U _ o le => by
    obtain ⟨y, k, x, l⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall z).1 m _
      ((o.preimage (f := fun y => (γ y)⁻¹ * γ z) (by fun_prop)).mem_nhds (by simp))).ne').and_eventually (h.ae_conj hp pos o le s)).exists
    exact ⟨_, ⟨x, rfl⟩, by simpa [mul_assoc] using U.mul_mem l k⟩
  exact ⟨_, s.conj x, by rwa [conj_pow]⟩

theorem trueAt (hp : p.Prime) : TrueAt κ γ (inertia p) p := fun _ pos => mem_of_superset Measure.support_mem_ae fun _ => h.of_support hp pos

end Setting
end GaussianFoundations.Motives.Conductors
end
end

-- Motives/Conductors/StripZeroSums.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Set MeasureTheory Zeros Statement MulAction NumberField ComplexConjugate Module
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius Classical
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {γ : Z →ₜ* GalQ} {U : Subgroup GalQ}

variable (γ U) in
def colour (g : GalQ) (z : Z) : ℝ := if g⁻¹ * γ z ∈ U then 1 else 0

theorem colour_nonneg (g z) : 0 ≤ colour γ U g z := by unfold colour; positivity

theorem continuous_colour (o : IsOpen (U : Set GalQ)) (g) : Continuous (colour γ U g) :=
  have : IsClopen {z | g⁻¹ * γ z ∈ U} := .preimage ⟨U.isClosed_of_isOpen o, o⟩ (by fun_prop)
  .if (by simp [this.frontier_eq]) continuous_const continuous_const

theorem norm_mean_colour (o : IsOpen (U : Set GalQ)) (g) (σ : URep Z) :
    (‖σ.mean (colour γ U g ·)‖ ^ 2 : ℝ) = (∫ x, colour γ U g x ∂haar Z : ℝ) * ∫ x, colour γ U 1 x * σ.char x ∂haar Z := by
  have := continuous_colour (γ := γ) o g; have := σ.continuous
  have e : σ.mean (colour γ U g ·) = matrixIntegral₂ (haar Z) fun x => (colour γ U g x : ℂ) • σ.hom x := rfl
  have e' : (σ.mean (colour γ U g ·))ᴴ = matrixIntegral₂ (haar Z) fun x => (colour γ U g x : ℂ) • σ.hom x.1⁻¹ := by
    ext; simp [URep.mean_apply, matrixIntegral_apply, ← integral_conj, URep.inv_apply]
  rw [← trace_star_mul, e', matrixIntegral_mul (integrable_entries (by fun_prop)), trace_matrixIntegral (integrable_entries (by fun_prop)), ← integral_complex_ofReal,
    ← integral_mul_const]
  congr 1; ext x
  rw [e, mul_matrixIntegral (integrable_entries (by fun_prop)), trace_matrixIntegral (integrable_entries (by fun_prop)), ← integral_mul_left_eq_self _ x, ← integral_const_mul]
  congr 1; ext y
  by_cases m : g⁻¹ * γ x ∈ U
  · simp only [colour, m, Subgroup.coe_mul, map_mul, ← mul_assoc, U.mul_mem_cancel_left m, inv_one, one_mul]
    split_ifs <;> simp [← mul_assoc, URep.char]
  · simp [colour, m]

theorem ncard_fixed [n : U.Normal] (z) : ((fixedBy (GalQ ⧸ U) (γ z)).ncard : ℂ) = U.index * colour γ U 1 z := by
  have : fixedBy (GalQ ⧸ U) (γ z) = {_x | γ z ∈ U} := Set.ext (QuotientGroup.mk_surjective.forall.2 fun x => by simp)
  by_cases m : γ z ∈ U <;> simp [this, colour, m, Subgroup.index]

theorem Setting.energy_le [Riemann] (h : Setting 𝓔 κ S γ) : ∃ C ≥ (0 : ℝ), ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g φ ψ), ∀ B ≥ 0, ∀ y ≥ 4,
    (∀ t, ‖tilde φ t‖ ^ 2 ≤ B * (y / (y ^ 2 + t ^ 2))) → IsOpenProfile ψ → (ψ = fun z => φ (Z.pos z) * colour γ E.fixingSubgroup g z) →
      𝓔.Fin ψ ∧ 2 * 𝓔.E ψ ≤ (∫ x, colour γ E.fixingSubgroup g x ∂haar Z) * B * (C + Real.log (rootDiscr E) + Real.log y) := by
  obtain ⟨C, p, zeros⟩ := exists_zeros_le
  refine ⟨C, p, fun E _ gal g φ ψ B B₀ y l b open' e => ?_⟩
  have := (InfiniteGalois.normal_iff_isGalois E).2 gal
  obtain ⟨m, Λ, xi⟩ := (1 : Hecke E).exists_xi_zero (Hecke.primitive_of_top _ rfl) (by simp)
  obtain ⟨ι, _, χ, n, irr, sum, order, sparse, same⟩ := (h.compare (reciprocal_field E) xi).2
  simp only [ncard_fixed, ← E.finrank_eq_fixingSubgroup_index] at sum
  have d : (0 : ℝ) < finrank ℚ E := mod_cast finrank_pos
  obtain ⟨w, w₀, hw⟩ : ∃ w ≥ (0 : ℝ), ∫ x, colour γ E.fixingSubgroup g x ∂haar Z = w * finrank ℚ E :=
    ⟨_, div_nonneg (integral_nonneg fun _ => colour_nonneg _ _) d.le, (div_mul_cancel₀ _ d.ne').symm⟩
  have m₀ χ t : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim Eq.ge fun n => zero_le_one.trans (S.one_le n)
  have mult (σ : URep Z) (i : σ.Irreducible) : ‖σ.mean (colour γ E.fixingSubgroup g ·)‖ ^ 2 = w * ∑ i, if σ.char = χ i then 1 else 0 := by
    rw [← Complex.ofReal_inj, norm_mean_colour E.fixingSubgroup_isOpen, hw]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ← Irr.orthonormal ⟨σ, i, rfl⟩ (irr _)]
    rw [mul_assoc, ← integral_const_mul, ← integral_finsetSum _ fun i _ => integrable_haar (by have := Irr.continuous (irr i); (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop))]
    congr 2; ext x; rw [← Finset.mul_sum, ← map_sum, ← sum]; simp; ring
  have term χ' t : S.m χ' t * normSq χ' t ψ ≤ w * B * ((∑ i, if χ' = χ i then S.m χ' t else 0) * (y / (y ^ 2 + t ^ 2))) := by
    by_cases z : S.m χ' t = 0
    · simp [z]
    obtain ⟨σ, i, rfl⟩ := S.irr z
    have := m₀ σ.char t
    rw [σ.normSq_eq _ open'.isBdd, e, σ.hat_pos_mul _ _ (by simp [colour]), norm_smul, mul_pow, mult σ i, ← tilde]
    grw [b t]; simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)
  have le (P : Finset ((Z → ℂ) × ℝ)) : ∑ π ∈ P, S.m π.1 π.2 * normSq π.1 π.2 ψ ≤ w * B * (finrank ℚ E * (C + Real.log (rootDiscr E) + Real.log y)) := by
    grw [← zeros xi sparse same y l ((P.image (·.2)).map (Equiv.neg ℝ).toEmbedding), Finset.sum_le_sum fun (π : _ × _) _ => term π.1 π.2, ← Finset.mul_sum]
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg P.subset_product fun π _ _ => by have := m₀ π.1 π.2; positivity).trans ?_
    rw [Finset.sum_product_right, Finset.sum_map]
    gcongr with t
    simp only [← Finset.sum_mul, order, Equiv.coe_toEmbedding, Equiv.neg_apply, neg_neg, neg_sq]
    rw [Finset.sum_comm]; gcongr
    rw [Finset.sum_ite_eq']; split_ifs <;> simp [m₀]
  have fin := h.gives.fin open' (summable_of_sum_le (fun π => (eq_or_ne (S.m π.1 π.2) 0).elim (by simp +contextual)
    fun n => mul_nonneg (m₀ ..) (Irr.normSq_nonneg (S.irr n) _ open'.isBdd)) le)
  exact ⟨fin, (hasSum_le_of_sum_le (h.gives.hasSum fin) le).trans_eq (by rw [hw]; ring)⟩

theorem norm_tilde_le {h ι : ℝ} (p : 0 < h) (q : 0 < ι) (ξ t : ℝ) :
    ‖tilde ((Ioo ξ (ξ + ι)).indicator fun _ => h) t‖ ^ 2 ≤ 4 * h ^ 2 * ι * Real.exp (ξ + ι) * (2 / ι / ((2 / ι) ^ 2 + t ^ 2)) := by
  have l : ξ ≤ ξ + ι := by linarith
  have e : tilde ((Ioo ξ (ξ + ι)).indicator fun _ => h) t = h * ∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x) := by
    rw [intervalIntegral.integral_of_le l, integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_indicator measurableSet_Ioo, tilde]
    congr 1; ext x; by_cases m : x ∈ Ioo ξ (ξ + ι) <;> simp [m]
  have b (x) (l : x ≤ ξ + ι) : ‖Complex.exp ((1 / 2 + t * I) * x)‖ ≤ √(Real.exp (ξ + ι)) := by simp [← Real.exp_half, Complex.norm_exp]; linarith
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξ) (b := ξ + ι) fun x m => b x (uIoc_of_le l ▸ m).2
  have h₂ : ‖∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x)‖ * |t| ≤ 2 * √(Real.exp (ξ + ι)) := by
    grw [show |t| ≤ ‖1 / 2 + t * I‖ by simpa using Complex.abs_im_le_norm (1 / 2 + t * I)]
    have n := norm_pos_iff.1 (Zeta.norm_rho_pos t)
    rw [integral_exp_mul_complex n, ← norm_mul, div_mul_cancel₀ _ n, two_mul]
    exact norm_sub_le_of_le (b _ le_rfl) (b _ l)
  replace h₁ := pow_le_pow_left₀ (by positivity) h₁ 2; replace h₂ := pow_le_pow_left₀ (by positivity) h₂ 2
  simp only [mul_pow, sq_abs, Real.sq_sqrt (Real.exp_pos _).le, add_sub_cancel_left] at h₁ h₂
  rw [e, norm_mul, Complex.norm_of_nonneg p.le]
  generalize ‖∫ x in ξ..ξ + ι, Complex.exp ((1 / 2 + t * I) * x)‖ = N at *
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ι)]

theorem Setting.strips [Riemann] (H : Setting 𝓔 κ S γ) : ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0,
    ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), let ψ := {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup}.indicator fun _ => h
      𝓔.Fin ψ ∧ 𝓔.E ψ ≤ C * h * comass ψ * (1 + Real.log (rootDiscr E) + Real.log ι⁻¹) := by
  obtain ⟨C, C₀, le⟩ := H.energy_le
  refine ⟨2 * Real.exp (1 / 2) * (C + 1), fun E _ _ g ξ h p ι ⟨q, l⟩ => ?_⟩
  intro ψ
  have e : ψ = fun z => (Ioo ξ (ξ + ι)).indicator (fun _ => h) (Z.pos z) * colour γ E.fixingSubgroup g z := by
    ext; simp only [ψ, colour, indicator_apply, ite_zero_mul_ite_zero, mul_one]; congr
  have o : IsOpen {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ z ∈ E.fixingSubgroup} :=
    (isOpen_Ioo.preimage Z.continuous_pos).inter (E.fixingSubgroup_isOpen.preimage (f := fun z => g⁻¹ * γ z) (by fun_prop))
  obtain ⟨fin, le⟩ := le E g _ ψ _ (by positivity) (2 / ι) ((le_div_iff₀ q).2 (by linarith)) (norm_tilde_le p q ξ)
    ⟨indicator_nonneg fun _ _ => p.le, o.lowerSemicontinuous_indicator p.le, ⟨h, forall_mem_range.2 (indicator_le_self' fun _ _ => p.le)⟩,
      .intro (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ι)) fun z n => indicator_of_notMem (s := {x | Z.pos x ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * γ x ∈ E.fixingSubgroup}) (a := z) (fun m => n (Ioo_subset_Icc_self m.1)) _⟩ e
  have w₀ : 0 ≤ ∫ x, colour γ E.fixingSubgroup g x ∂haar Z := integral_nonneg fun _ => colour_nonneg _ _
  have ν : Real.exp ξ * h * ι * ∫ x, colour γ E.fixingSubgroup g x ∂haar Z ≤ comass ψ := by
    refine le_of_le_of_eq ?_ ((integral_pos_mul ((Ioo ξ (ξ + ι)).indicator (Real.exp · * h)) (c := colour γ E.fixingSubgroup g) (by simp [colour])).symm.trans
      (by simp only [e, comass, indicator_mul_right, Flow.exp, mul_assoc]))
    gcongr
    rw [integral_indicator measurableSet_Ioo]
    simpa [q.le] using setIntegral_ge_of_const_le_real (μ := volume) (s := Ioo ξ (ξ + ι)) (c := Real.exp ξ * h) (f := (Real.exp · * h)) measurableSet_Ioo (by simp)
      (fun x m => by grw [m.1]) ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
  have d : 0 ≤ Real.log (rootDiscr E) := Real.log_nonneg (by
    rw [rootDiscr_def]; exact Real.one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity))
  have i : 0 ≤ Real.log ι⁻¹ := Real.log_nonneg ((one_le_inv₀ q).2 (by linarith))
  have : C + Real.log (rootDiscr E) + Real.log (2 / ι) ≤ (C + 1) * (1 + Real.log (rootDiscr E) + Real.log ι⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul (by simp) (by positivity)]; nlinarith [Real.log_le_sub_one_of_pos two_pos]
  grw [this, Real.exp_add, Real.exp_le_exp.2 l] at le
  exact ⟨fin, by grw [← ν]; linarith⟩

end GaussianFoundations.Motives.Conductors
end
end

-- Motives/Conductors/FrobeniusEnergy.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory Zeros Zeta LFun ComplexConjugate
open Complex (I exp)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z Z' : Flow} (q : Onto Z Z') {χ : Z → ℂ} {χ' : Z' → ℂ} {ψ : Z' → ℝ} {τ : ℝ}

theorem exists_twist {ι : Type} [Fintype ι] [DecidableEq ι] (π : Z →* Matrix ι ι ℂ) (c : Continuous π) (u : ∀ z, π z⁻¹ = star (π z)) (i : ι)
    (irr : ∀ M, (∀ z, Commute M (π z)) → ∃ c : ℂ, M = c • 1) : ∃ χ ∈ Irr Z, ∃ τ : ℝ, ∀ z, (π z).trace = χ z * exp (τ * Z.pos z * I) := by
  have e t : π (Z.real t) = π (Z.real t) i i • 1 := by
    obtain ⟨c, e⟩ := irr _ fun z => Commute.map (Z.real_comm t z) π; rw [e]; simp
  have mul t z : π (Z.real t * z) = π (Z.real t) i i • π z := by rw [map_mul]; nth_rw 1 [e]; simp
  have one t : ‖π (Z.real t) i i‖ = 1 := by
    have := (let hCongr1 := mul t (Z.real t)⁻¹; congr(($hCongr1) i i))
    simp only [mul_inv_cancel, map_one, u, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.star_apply, smul_eq_mul, Complex.star_def, Complex.mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast this.symm)
  obtain ⟨l, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := ℝ) ⟨fun t => ⟨_, mem_sphere_zero_iff_norm.2 (one t)⟩, Subtype.ext (by simp),
    fun s t => Subtype.ext (by simpa [Z.real_add] using! (let hCongr1 := mul s (Z.real t); congr(($hCongr1) i i)))⟩ (((c.comp Z.continuous_real).matrix_elem i i).subtype_mk _)
  have split z : π z = exp (l 1 * Z.pos z * I) • π (Z.phase z) := by
    conv_lhs => rw [← Z.real_mul_phase z, mul]
    refine congrArg (· • _) ((congrArg Subtype.val (h _)).trans (congrArg (fun x => exp (x * I)) ?_))
    rw [mul_comm]; norm_cast; simpa using l.map_smul (Z.pos z) 1
  refine ⟨_, ⟨⟨ι, π.comp Z.phase, c.comp (by (have mathRule0 := @GaussianFoundations.Flow.continuous_phase; fun_prop)), by simp [u], by simp [Z.phase_apply, -map_mul, ← Z.real_add]⟩, ⟨⟨i⟩, fun M k => irr M fun z => ?_⟩, rfl⟩, l 1, fun z => ?_⟩
  · rw [split]; exact (k z).smul_right _
  · rw [split, Matrix.trace_smul, mul_comm (URep.char ..)]; rfl

theorem exists_pull (h : χ' ∈ Irr Z') : ∃ χ ∈ Irr Z, ∃ τ : ℝ, ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I) := by
  obtain ⟨σ, ⟨⟨i⟩, h⟩, rfl⟩ := h
  exact exists_twist (σ.hom.comp q.hom.1) (σ.continuous.comp q.hom.2) (by simp [σ.unitary]) i fun M k => h M (q.surjective.forall.2 k)

theorem exists_push (h : χ ∈ Irr Z) (o : IsOpenProfile ψ) {t} (n : normSq χ t (ψ ∘ q) ≠ 0) :
    ∃ χ' ∈ Irr Z', ∃ τ : ℝ, ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I) := by
  obtain ⟨σ, (h : σ.Irreducible), rfl⟩ := h
  have b := (show IsOpenProfile (ψ ∘ q) from let ⟨a, b, c, d⟩ := q.isOpenProfile ⟨o.1, o.2, o.3, o.4⟩; ⟨a, b, c, d⟩).isBdd
  rw [σ.normSq_eq t b] at n
  have fix u (e : q u = 1) : σ.hom u * σ.hat (1 / 2 + t * I) (ψ ∘ q) = σ.hat (1 / 2 + t * I) (ψ ∘ q) := by
    simpa [← q.pos_hom u, e, show leftShift₂ u (ψ ∘ q) = ψ ∘ q by ext; simp [leftShift₂, e]] using (σ.hat_leftShift₂ (1 / 2 + t * I) b u).symm
  generalize σ.hat _ _ = H at n fix
  obtain ⟨π, e⟩ := q.exists_factor ⟨σ.hom.codRestrict _ σ.mem_unitary, σ.continuous.subtype_mk _⟩ fun u e => Subtype.ext <| by
    have : σ.hom u * σ.average σ (H * Hᴴ) = σ.average σ (H * Hᴴ) := by
      have := σ.continuous
      rw [URep.average, mul_matrixIntegral (integrable_entries (by fun_prop))]; congr 1; ext1 g
      conv_rhs => rw [← mul_assoc]; enter [1, 1, 2]; rw [← fix (g⁻¹ * u * g) (by simp [e])]
      simp [← mul_assoc]
    rw [h.average, Matrix.mul_smul, mul_one, Matrix.trace_mul_comm, trace_star_mul] at this
    exact smul_right_injective _ (div_ne_zero (mod_cast n) (mod_cast h.dim_pos.ne')) this
  replace e z : (π (q z)).1 = σ.hom z := congrArg Subtype.val (e z)
  obtain ⟨χ', m, τ, k⟩ := exists_twist ((Submonoid.subtype _).comp π.1) (continuous_subtype_val.comp π.2) (fun z => congrArg Subtype.val (map_inv π z))
    h.1.some fun M k => h.2 M fun z => e z ▸ k (q z)
  refine ⟨χ', m, -τ, fun z => ?_⟩
  rw [show σ.char z = _ from (congrArg Matrix.trace (e z).symm).trans (k (q z)), mul_assoc, ← Complex.exp_add]; simp

set_option maxHeartbeats 700000 in
theorem normSq_pull (h : χ' ∈ Irr Z') (o : IsOpenProfile ψ) (e : ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I)) (t) :
    normSq χ (t + τ) (ψ ∘ q) = normSq χ' t ψ := by
  have m := o.isBdd.measurable; have := Irr.continuous h; have := (o.isBdd.transpose.conv o.isBdd).measurable
  have c z : conv (transpose (ψ ∘ q)) (ψ ∘ q) z = conv (transpose ψ) ψ (q z) := by
    simpa [conv, transpose, Rules.mass] using q.mass_comp ((o.isBdd.transpose.measurable.comp (measurable_inv.const_mul (q z))).mul m)
  rw [normSq, normSq, trace, trace, ← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; have mathRule1 := @GaussianFoundations.Zeros.continuous_conv; fun_prop))]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only
  rw [c, e, q.pos_hom, mul_comm (χ z), ← mul_assoc, mul_assoc _ (exp _) (exp _), ← Complex.exp_add]; push_cast; ring_nf

theorem shift_eq_extend {P Q A B : ℂ → ℂ} (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hA : DifferentiableOn ℂ A {s | 0 < s.re}) (hB : DifferentiableOn ℂ B {s | 0 < s.re})
    (h : ∀ s : ℂ, 1 < s.re → P s * A s = Q s * B s) :
    EqOn (fun s => P s * A s) (fun s => Q s * B s) {s | 0 < s.re} := by
  have pa := (hP.differentiableOn.mul hA).analyticOnNhd (isOpen_re 0)
  have qb := (hQ.differentiableOn.mul hB).analyticOnNhd (isOpen_re 0)
  refine pa.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2) qb (convex_halfSpace_re_gt 0).isPreconnected (by simp) ?_
  filter_upwards [(isOpen_re 1).eventually_mem (x := 2) (by simp)] with s l using h s l

set_option maxHeartbeats 480000 in
theorem zeros_shift_log {a a' : ℝ → ℂ} {d d'} {r r' : ℕ} {n n'} (h : Obeys a d r n) (k : Obeys a' d' r' n')
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a' (Real.log (p ^ j : ℕ)) = a (Real.log (p ^ j : ℕ)) * exp (τ * Real.log (p ^ j : ℕ) * I))
    (B A B' A' : ℂ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → logLocalFactorProduct a' s + B' * s + A' =
        G s + (logLocalFactorProduct a (s - τ * I) + B * (s - τ * I) + A) := by
  let b (ξ : ℝ) := a ξ * exp (τ * ξ * I)
  have hb ξ : ‖b ξ‖ ≤ d := by simpa [b, Complex.norm_exp] using h.bound ξ
  have mb : Measurable b := by have := h.measurable; fun_prop
  have move s : LSeries (logCoeff b) s = LSeries (logCoeff a) (s - τ * I) := tsum_congr fun m => by
    unfold LSeries.term; split_ifs with z; · rfl
    simp only [logCoeff, b, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 z), ← Complex.natCast_log, mul_sub, Complex.exp_sub]; field_simp
  let G s := LSeries (logCoeff (a' - b)) s + arch k0 (a' - b) s + arch k0 b s - arch k0 a (s - τ * I) + B' * s + A' - B * (s - τ * I) - A
  have bd ξ : ‖(a' - b) ξ‖ ≤ d' + d := norm_sub_le_of_le (k.bound ξ) (hb ξ)
  have z : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, (a' - b) (Real.log (p ^ j : ℕ)) = 0 :=
    e.mono fun p h hp j hj => sub_eq_zero.mpr (h hp j hj)
  have D : DifferentiableOn ℂ G {s | 0 < s.re} := fun s (p : 0 < s.re) => DifferentiableAt.differentiableWithinAt <| by
    have d₁ := (LSeries_hasDerivAt (abscissa_small (s := s) bd z p)).differentiableAt
    have d₂ := (hasDerivAt_archimedean_k0 (s := s) (k.measurable.sub mb) bd p).differentiableAt
    have d₃ := (hasDerivAt_archimedean_k0 (s := s) mb hb p).differentiableAt
    have d₄ := ((hasDerivAt_archimedean_k0 (s := s - τ * I) h.measurable h.bound (by simpa using p)).comp_sub_const s (τ * I)).differentiableAt
    have l : DifferentiableAt ℂ (fun x => B' * x) s := by fun_prop
    have j : DifferentiableAt ℂ (fun x => B * (x - τ * I)) s := by fun_prop
    exact ((((((d₁.fun_add d₂).fun_add d₃).fun_sub d₄).fun_add l).add_const A').fun_sub j).sub_const A
  refine ⟨G, D, fun s l => ?_⟩
  have sub := logLocalFactorProduct_sub k.measurable mb k.bound hb l
  have aux (w u v t d c b' a' b a : ℂ) (e : d + c = w - (u + t)) :
      w + b' + a' = (d + c + t - v + b' + a' - b - a) + (u + v + b + a) := by
    linear_combination -e
  change logLocalFactorProduct a' s + _ + _ = _
  have sub' : LSeries (logCoeff (a' - b)) s + arch k0 (a' - b) s =
      logLocalFactorProduct a' s - (LSeries (logCoeff a) (s - τ * I) + arch k0 b s) := by
    rw [← move]
    exact sub
  exact aux (logLocalFactorProduct a' s) _ _ _ _ _ _ _ _ _ sub'

set_option maxHeartbeats 950000 in
theorem zeros_shift_aux {a a' : ℝ → ℂ} {d d'} {r r' : ℕ} {n n'} (h : Obeys a d r n) (k : Obeys a' d' r' n')
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a' (Real.log (p ^ j : ℕ)) = a (Real.log (p ^ j : ℕ)) * exp (τ * Real.log (p ^ j : ℕ) * I)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
      EqOn (fun s => product (n' ·) (LFun.up s) * ((s - τ * I) * (s - τ * I - 1)) ^ r)
        (fun s => product (n ·) (LFun.up (s - τ * I)) * ((s * (s - 1)) ^ r' * exp (G s))) {s | 0 < s.re} := by
  have x := completes_product h.formula; have y := completes_product k.formula
  obtain ⟨B, A, E⟩ := x.eq; obtain ⟨B', A', E'⟩ := y.eq
  obtain ⟨G,D,hG⟩ := zeros_shift_log h k e B A B' A'
  have x₁ := x.entire.fun_comp (differentiable_id.sub_const (τ * I)); have y₁ := y.entire
  have eq : EqOn (fun s => product (n' ·) (LFun.up s) * ((s - τ * I) * (s - τ * I - 1)) ^ r)
      (fun s => product (n ·) (LFun.up (s - τ * I)) * ((s * (s - 1)) ^ r' * exp (G s))) {s | 0 < s.re} :=
    by
      refine shift_eq_extend (P := fun s => product (n' ·) (LFun.up s))
        (Q := fun s => product (n ·) (LFun.up (s - τ * I)))
        (A := fun s => ((s - τ * I) * (s - τ * I - 1)) ^ r)
        (B := fun s => (s * (s - 1)) ^ r' * exp (G s)) y₁ x₁ (by fun_prop) ?_ ?_
      · exact DifferentiableOn.fun_mul (by fun_prop) D.cexp
      intro s l
      have hs : 1 < (s - τ * I).re := by simpa using l
      rw [E' s l, E (s - τ * I) hs, hG s l, Complex.exp_add]
      ring
  exact ⟨G, D, eq⟩

set_option maxHeartbeats 850000 in
theorem zeros_shift {a a' : ℝ → ℂ} {d d'} {r r' : ℕ} {n n'} (h : Obeys a d r n) (k : Obeys a' d' r' n')
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a' (Real.log (p ^ j : ℕ)) = a (Real.log (p ^ j : ℕ)) * exp (τ * Real.log (p ^ j : ℕ) * I)) (t) :
    n' t = n (t - τ) := by
  obtain ⟨G,D,eq⟩ := zeros_shift_aux h k e
  have ne (t : ℝ) : (1 / 2 + t * I) * (1 / 2 + t * I - 1) ≠ 0 := by apply mul_ne_zero <;> norm_num [Complex.ext_iff]
  obtain ⟨g, an, nz, near⟩ := (h.sparse.analyticAt_product (n := (n ·)) (.inr (by simp))).analyticOrderAt_eq_natCast.1 (h.sparse.order_product (t - τ))
  push_cast at an nz near
  have := (D.analyticOnNhd (isOpen_re 0) (1 / 2 + t * I) (by simp)).fun_comp (f := fun u : ℂ => 1 / 2 + u * I) (x := t) (by fun_prop)
  have := an.fun_comp (f := fun u : ℂ => u - τ) (x := t) (by fun_prop)
  have ne' : ((1 / 2 + t * I - τ * I) * (1 / 2 + t * I - τ * I - 1)) ^ r ≠ 0 := pow_ne_zero _ (by convert ne (t - τ) using 1; push_cast; ring)
  refine Nat.cast_injective ((k.sparse.order_product t).symm.trans ((k.sparse.analyticAt_product (n := (n' ·)) (.inr (by simp))).analyticOrderAt_eq_natCast.2
    ⟨fun u => let s := 1 / 2 + u * I; g (u - τ) * ((s * (s - 1)) ^ r' * exp (G s)) / ((s - τ * I) * (s - τ * I - 1)) ^ r,
      .fun_div (this.fun_mul (.fun_mul (by fun_prop) (.cexp ‹_›))) (by fun_prop) ne', div_ne_zero (mul_ne_zero nz (mul_ne_zero (pow_ne_zero _ (ne t)) (by simp))) ne', ?_⟩))
  filter_upwards [((continuous_sub_right (τ : ℂ)).tendsto t).eventually near,
    ContinuousAt.eventually_ne (g := fun u : ℂ => ((1 / 2 + u * I - τ * I) * (1 / 2 + u * I - τ * I - 1)) ^ r) (x := t) (by fun_prop) ne',
    ContinuousAt.eventually_lt (f := fun _ => 0) (g := fun u : ℂ => (1 / 2 + u * I).re) (x₀ := t) (by fun_prop) (by fun_prop) (by simp)] with u a b c
  rw [smul_eq_mul, ← mul_div_assoc, eq_div_iff b, ← mul_assoc, ← sub_sub_sub_cancel_right u t τ, ← smul_eq_mul _ (g _), ← a]
  have eq' := eq (show 1 / 2 + u * I ∈ {s : ℂ | 0 < s.re} from c)
  have h₁ : LFun.up (1 / 2 + u * I) = u := by unfold LFun.up; ring_nf; simp
  have h₂ : LFun.up (1 / 2 + u * I - τ * I) = u - τ := by
    rw [show 1 / 2 + u * I - τ * I = 1 / 2 + (u - τ) * I by ring]
    unfold LFun.up; ring_nf; simp [sub_eq_add_neg]
  dsimp only at eq'
  rw [h₁, h₂] at eq'
  exact eq'

variable [Riemann] {𝓔 : Energy Z} {𝓔' : Energy Z'} {κ κ'} {S : Spectrum Z} {S' : Spectrum Z'} (c : 𝓔.Crosses κ) (c' : 𝓔'.Crosses κ') (g : S.Gives 𝓔)
  (g' : S'.Gives 𝓔') (i : S.Integral) (i' : S'.Integral)
  (same : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∃ g, (∀ᵐ z ∂slice κ p j, IsConj g (q z)) ∧ ∀ᵐ z ∂slice κ' p j, IsConj g z)
include c c' g g' i i' same

theorem multiplicity_pull (h : χ ∈ Irr Z) (h' : χ' ∈ Irr Z') (e : ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I)) (t) : S.m χ (t + τ) = S'.m χ' t := by
  obtain ⟨σ, -, rfl⟩ := id h; obtain ⟨σ', -, rfl⟩ := id h'
  obtain ⟨a, n, o, z, terms⟩ := exists_terms c g i σ (ι := Unit) (fun _ => h) (by simp)
  obtain ⟨a', n', o', z', terms'⟩ := exists_terms c' g' i' σ' (ι := Unit) (fun _ => h') (by simp)
  rw [URep.integral_char] at o o'
  suffices _ by simpa [z, z', add_comm] using congrArg (Nat.cast (R := ℝ)) (zeros_shift (τ := τ) o o' this (-t)).symm
  filter_upwards [same] with p same hp j pos
  obtain ⟨u, x, y⟩ := same hp j pos
  have cls {z} (k : IsConj u z) : σ'.char z = σ'.char u := by obtain ⟨v, rfl⟩ := isConj_iff.1 k; rw [σ'.char_comm, inv_mul_cancel_left]
  have l := integral_congr_ae (f := fun z => σ.char z * exp (τ * Real.log (p ^ j : ℕ) * I)) (g := fun _ => σ'.char u) <|
    (x.and (ae_restrict_mem (Z.measurable_pos (.singleton _)))).mono fun z k => by
      dsimp only; rw [← cls k.1, e, show Z.pos z = _ from k.2, Nat.cast_pow, Real.log_pow]
  have r := integral_congr_ae (y.mono fun _ => cls)
  rw [integral_mul_const, terms p hp j pos, integral_const, Measure.real, slice_univ (IsFull.out c g) hp pos, mul_assoc] at l
  rw [terms' p hp j pos, integral_const, Measure.real, slice_univ (IsFull.out c' g') hp pos, ← l, vonMangoldt_pow hp pos] at r
  exact mul_left_cancel₀ (mod_cast hp.log_pos.ne') r

theorem energy_pull (o : IsOpenProfile ψ) : (𝓔.Fin (ψ ∘ q) ↔ 𝓔'.Fin ψ) ∧ (𝓔'.Fin ψ → 𝓔.E (ψ ∘ q) = 𝓔'.E ψ) := by
  choose! f m τ e using fun χ' => exists_pull (χ' := χ') q
  have key {x} : HasSum (fun π : _ × ℝ => S.m π.1 π.2 * normSq π.1 π.2 (ψ ∘ q)) x ↔ HasSum (fun π : _ × ℝ => S'.m π.1 π.2 * normSq π.1 π.2 ψ) x := by
    have eq {χ'} (h : χ' ∈ Irr Z') t := (let hCongr1 := multiplicity_pull q c c' g g' i i' same (m _ h) h (e _ h) t; let hCongr2 := normSq_pull q h o (e _ h) t; congr(($hCongr1) * ($hCongr2)))
    refine hasSum_iff_hasSum_of_ne_zero_bij (fun π => (f π.1.1, π.1.2 + τ π.1.1)) ?_ ?_ fun π => eq (S'.irr (left_ne_zero_of_mul π.2)) _
    · rintro ⟨⟨χ₁, t₁⟩, h₁⟩ ⟨⟨χ₂, t₂⟩, h₂⟩ k
      replace h₁ := S'.irr (left_ne_zero_of_mul h₁); replace h₂ := S'.irr (left_ne_zero_of_mul h₂)
      obtain ⟨k, l⟩ := Prod.mk_inj.1 k
      dsimp only at h₁ h₂ k l
      obtain rfl : χ₁ = χ₂ := funext fun z => by
        obtain ⟨u, x⟩ := q.surjective (Z'.phase z)
        rw [← Z'.real_mul_phase z, Irr.real_mul h₁, Irr.real_mul h₂, ← x, e _ h₁, e _ h₂, ← q.pos_hom, x]; simpa using congrFun k u
      simpa using l
    rintro ⟨χ, t⟩ n
    have h : χ ∈ Irr Z := S.irr (left_ne_zero_of_mul n)
    obtain ⟨χ', h', s, k⟩ := exists_push q h o (right_ne_zero_of_mul n)
    replace k z := (k z).symm.trans (e _ h' z)
    obtain rfl : χ = f χ' := funext fun z => by
      rw [← Z.real_mul_phase z, Irr.real_mul h, Irr.real_mul (m _ h')]; simpa using k (Z.phase z)
    obtain rfl : s = τ χ' := by
      obtain ⟨σ, (irr : σ.Irreducible), x⟩ := m _ h'
      have d (s : ℝ) := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (s : ℂ)).mul_const I).cexp
      simpa using (d s).unique ((d (τ χ')).congr_of_eventuallyEq (.of_forall fun t => by simpa [← x, irr.dim_pos.ne'] using k (Z.real t)))
    exact ⟨⟨(χ', t - τ χ'), (eq h' _).symm.trans_ne (by rwa [sub_add_cancel])⟩, by simp⟩
  have fin (h : 𝓔'.Fin ψ) := g.fin (let ⟨a, b, c, d⟩ := q.isOpenProfile ⟨o.1, o.2, o.3, o.4⟩; ⟨a, b, c, d⟩) (key.2 (g'.hasSum h)).summable
  exact ⟨⟨fun h => g'.fin o (key.1 (g.hasSum h)).summable, fin⟩, fun h => by simpa using (key.1 (g.hasSum (fin h))).unique (g'.hasSum h)⟩

end GaussianFoundations.Motives.Conductors
end
end

-- Motives/Conductors/Main.lean
section
namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory GaussianFoundations.Cross
variable {Z : Flow} {κ : Measure Z} {γ : Z →ₜ* GalQ} {p : ℕ} {H : Subgroup Z} {U : Subgroup GalQ}

theorem TrueMod.pow [U.Normal] (h : TrueMod γ U p H) (l : Z.HasLength H (Real.log p)) {j : ℕ} {z} (m : z ∈ classes H (j * Real.log p)) :
    ∃ σ, IsFrobenius p σ ∧ (σ ^ j)⁻¹ * γ z ∈ U := by
  obtain ⟨g, u, m, e, rfl⟩ := m
  obtain ⟨θ, t, pos⟩ := l.mem
  have i := h.inertia l (mul_mem (inv_mem (pow_mem t j)) m) (by simp [pos, e])
  obtain ⟨σ, s, h⟩ := h
  rw [map_mul, map_inv, ← QuotientGroup.eq] at i
  exact ⟨_, s.conj (γ g), QuotientGroup.eq.1 (by simp [← i, QuotientGroup.eq.2 (h θ t pos)])⟩

theorem Setting.trueMod [Zeros.Riemann] {𝓔 S} (h : Setting 𝓔 κ S γ) (hp : p.Prime) (l : Z.HasLength H (Real.log p))
    (sub : ∀ u ∈ H, ∀ j > (0 : ℕ), Z.pos u = j * Real.log p → u ∈ (slice κ p j).support) : TrueMod γ (inertia p) p H := by
  obtain ⟨θ, t, pos⟩ := l.mem
  obtain ⟨σ, s, k⟩ := h.of_support hp one_pos (sub θ t 1 one_pos (by simpa))
  refine ⟨σ, s, fun u m e => ?_⟩
  obtain ⟨_, rfl, i⟩ := exists_mod_inertia (p := p) (x := γ u) (isCompact_singleton (x := γ θ)) fun U _ o le => by
    have := U.quotient_finite_of_isOpen o
    have n := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
    obtain ⟨τ, -, i⟩ := h.of_support hp n (sub _ (mul_mem (pow_mem t U.index) (mul_mem (inv_mem t) m)) _ n (by simp [pos, e]))
    exact ⟨_, rfl, by simpa [U.mul_mem_cancel_left, U.pow_index_mem] using le i⟩
  simpa [mul_assoc] using mul_mem k i

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem Matches.setting (h : Matches γ c) (k : c.square.energy.Crosses κ) : ∃ S, Setting c.square.energy κ S γ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨⟨C, box⟩, primes⟩ := h.arithmetic
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨S, k, s.gives, s.integral, fun U o => ?_⟩
  obtain ⟨E, _, gal, sub⟩ := GalQ.exists_field (o.mem_nhds U.one_mem)
  have := (InfiniteGalois.normal_iff_isGalois E).2 gal
  filter_upwards [h.large E] with p e hp j pos
  obtain ⟨F, _, x, l, t⟩ := e hp
  have := l.pos
  have big := (orbits_point x l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full hp pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (c.isClosed_periods x) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_of_forall_mem m fun z m => (t.pow l m).imp fun _ => And.imp_right (sub ·)

instance : Strips c := ⟨fun h =>
  have := Zeros.riemann Main.riemann
  let ⟨_, k⟩ := exists_crosses c.square
  let ⟨_, s⟩ := h.setting k
  s.strips⟩

set_option maxHeartbeats 2200000 in
instance [LocalCrossings c] : AllPrimes c := ⟨fun h => by
  have := Zeros.riemann Main.riemann
  obtain ⟨_, s⟩ := h.setting c.crosses_total
  have ae (p j : ℕ) : ∀ᵐ v, ∀ᵐ z ∂c.κ v, Z.pos z = j * Real.log p → z ∈ (slice c.κTotal p j).support :=
    Measure.ae_ae_of_ae_bind c.measurable_κ.aemeasurable (ae_imp_of_ae_restrict (s := Z.pos ⁻¹' {j * Real.log p}) Measure.support_mem_ae)
  filter_upwards [c.isLocal, ae_all_iff.2 fun p => ae_all_iff.2 (ae p)] with v loc ae p hp l
  refine s.trueMod hp l fun u m j pos e => Measure.isClosed_support.closure_subset (mem_closure_iff_nhds.2 fun N n => ?_)
  have ne : u ≠ 1 := by rintro rfl; simp [pos.ne', l.pos.ne'] at e
  have near : ∀ᶠ z in 𝓝 u, |Z.pos (u⁻¹ * z)| < Real.log p := ContinuousAt.eventually_lt (by have cp := @Flow.continuous_pos; fun_prop) continuousAt_const (by simpa using l.pos)
  obtain ⟨z, ⟨⟨near, ne⟩, n⟩, k, supp⟩ := ((frequently_ae_mem_iff.2 ((Measure.mem_support_iff_forall u).1 ((loc.support ne).2 m) _
    ((near.and (eventually_ne_nhds ne)).and n)).ne').and_eventually ((ae p j).and Measure.support_mem_ae)).exists
  have := l.short _ (mul_mem (inv_mem m) ((loc.support ne).1 supp)) near
  exact ⟨z, n, k (by simp at this; linarith)⟩⟩

end GaussianFoundations.Motives.Conductors
end

-- Motives/Boxes/ThinMarks.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag hiding round
open MeasureTheory ProbabilityTheory Set Filter Real Motives.Boxes
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : GaloisData ℓ r}

namespace Boxes

def gauss4 : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem gauss4_nonneg : 0 ≤ gauss4 := integral_nonneg fun _ => by positivity

theorem lintegral_gauss4 (v : NNReal) : ∫⁻ x, .ofReal (x ^ 4) ∂gaussianReal 0 v = .ofReal (v ^ 2 * gauss4) := by
  have i : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    simpa [Even.pow_abs (show Even 4 by decide)] using (memLp_id_gaussianReal' (μ := 0) (v := v) (4 : ℕ) (by simp)).integrable_norm_pow'
  have e : (gaussianReal 0 1).map (√v * ·) = gaussianReal 0 v := by rw [gaussianReal_map_const_mul]; congr 1 <;> simp
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity), ← e, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, gauss4]
  rw [show √v ^ 4 = (√v ^ 2) ^ 2 by ring, sq_sqrt v.coe_nonneg]

theorem isYoung_four : IsYoung fun x : ℝ => x ^ 4 := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩

theorem momentLE_mono {y : L.SubspaceFlag} {a b : ℝ} (h : y.MomentLE a) (l : a ≤ b) : y.MomentLE b := le_trans h (ENNReal.ofReal_le_ofReal l)

theorem act_low (N b j n) (g : GalQ) :
    R.gate ((coefs S N b n).act GalQ g) • R.q (ones (block (S.rank N) b j n)) = R.q (ones (block (S.rank N) b j n)) :=
  R.gate_smul_q_ones fun x y => by simp [← read_sub_mem, ← smul_sub]

theorem act_eq_one {N b j g} (h : g ∈ (S.field N j).fixingSubgroup) : (coefs S N b j).act GalQ g = 1 :=
  Register.act_eq_one _ fun v => Subtype.ext ((S.mem_fixingSubgroup_field N j).1 h _ v.2)

variable (L S) in
theorem eventually_bounded : ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, N ≤ log j ^ 2 → 16 * S.rank N ≤ j ∧ (S.kernel N 1).index ≤ j ∧
    ∀ n ≤ 2 * j, ∀ m : Marking L, m.field = S.field N n → m.flag.MomentLE (j ^ 9 * gauss4) → m.Bounded (j ^ 10) := by
  obtain ⟨C, h⟩ := S.exists_exponent
  obtain ⟨p₀, good⟩ := eventually_atTop.1 S.pure
  filter_upwards [eventually_log_pow_le C (c := 16⁻¹) (by simp), eventually_ge_atTop p₀, eventually_cast_ge 3, eventually_cast_ge gauss4]
    with j k hp hj h4 N hN
  have j1 : (1 : ℝ) ≤ j := by linarith
  have small : 16 * ((N : ℝ) + 2) ^ C ≤ j := by grw [hN, k]; linarith [sqrt_le_left (x := j) j.cast_nonneg |>.2 (by nlinarith)]
  have : 16 * (N + 2) ^ C ≤ j := mod_cast small
  obtain ⟨a, b, c⟩ := h N
  rw [S.finrank_field] at b
  refine ⟨by omega, by omega, fun n hn m e mo => ?_⟩
  cases m; subst e
  refine ⟨(c n).trans ?_, momentLE_mono mo (by rw [pow_succ _ 9]; gcongr), fun p l => GaloisData.Good.inertia_le (good p ?_ p.2) N n⟩
  · have : (n : ℝ) ≤ 2 * j := mod_cast hn
    calc _ ≤ (j : ℝ) ^ 2 * j := by gcongr ?_ * ?_ <;> nlinarith
      _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ j1 (by norm_num)
  · exact hp.trans (Nat.cast_le.1 ((le_self_pow₀ j1 (by norm_num)).trans l.le))

end Boxes

namespace Box
variable (B : Box M S) (j n : ℕ) (σ g : GalQ) (δ δ' : UnitAddCircle)

def digits : Finset Boxes.Digit := (control ℓ B.κ).digits ∪ block (S.rank B.N) false 0 j

@[simp] theorem control_U : (control ℓ B.κ).U = B.U := by simp [Control.U, U]
theorem one_le_U : 1 ≤ B.U := B.control_U ▸ Control.one_le_U _

theorem disjoint_low : Disjoint (B.digits j : Set Boxes.Digit) (block (S.rank B.N) false j n) :=
  disjoint_left.2 fun i => by cases i <;> simp [digits]; omega

theorem dependsOn_u : DependsOn (control ℓ B.κ).u (B.digits j) := (Control.dependsOn_u _).mono (by simp [digits])

theorem dependsOn_arg : DependsOn (B.arg j σ δ) (B.digits j) := fun x y h => by
  rw [arg, B.dependsOn_u j h, (coefs S B.N false j).dependsOn fun i m => h i (Finset.mem_union_right _ m), arg]

theorem arg_add (e h x) : B.arg j σ δ (((coefs S B.N false j).add e h).1 x) = B.arg j σ δ x + value σ (e x).1 := by
  simp [arg, off_control.add, add_right_comm]

theorem shift_arg (c : ℝ) : (control ℓ B.κ).shift (B.arg j σ δ) c = B.arg j σ (δ + c) := funext fun x => by
  simp only [Control.shift, arg, smul_add, add_assoc, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm]

variable {j n} in
theorem variesOn_low (h : j ≠ 0) (l : j ≤ n) :
    VariesOn (fun x => ((control ℓ B.κ).u x, (block (S.rank B.N) false j n).restrict x)) (B.arg n σ δ) := by
  have m {k} (h : k ≠ 0) : (level S B.N 1 1).1 ∈ S.V B.N k := S.V_mono (show 1 ≤ k by omega) (level ..).2
  refine ⟨⟨_, B.dependsOn_arg n σ δ⟩, (coefs S B.N false n).add (fun _ => ⟨_, m (by omega)⟩) (.const _), fun x => ⟨Prod.ext ?_ ?_, ?_⟩⟩
  · exact off_control.add ..
  · dsimp only; rw [restrict_eq_iff_eqOn, ← read_sub_mem]; simpa using m h
  · simp [arg_add]

variable {j} in
theorem variesOn (h : j ≠ 0) : VariesOn (control ℓ B.κ).u (B.arg j σ δ) :=
  (B.variesOn_low σ δ h le_rfl).of_factors fun _ _ => congrArg Prod.fst

variable {j} in
theorem mark_eq (h : j ≠ 0) : B.mark j σ δ = M.mark (control ℓ B.κ) (B.arg j σ δ) := by simp [mark, h]

theorem mark_cases (P : L.SubspaceFlag → Prop) (z : P 0) (h : VariesOn (control ℓ B.κ).u (B.arg j σ δ) → P (M.mark (control ℓ B.κ) (B.arg j σ δ))) :
    P (B.mark j σ δ) := by unfold mark; split_ifs with e; exacts [z, h (B.variesOn σ δ e)]

theorem neutral_mark : (B.mark j σ δ).In (Neutral ·) := B.mark_cases j σ δ (·.In _) (isLat_class _).zero M.neutral_mark
@[simp] theorem mean_mark : (B.mark j σ δ).mean = 0 := B.mark_cases j σ δ (·.mean = 0) (by simp) M.mean_mark
theorem norm_mark_le : ‖B.mark j σ δ‖ ≤ 1 := B.mark_cases j σ δ (‖·‖ ≤ 1) (by simp) M.norm_mark_le

theorem from_mark : R.From (B.digits j) (B.mark j σ δ) :=
  B.mark_cases j σ δ (R.From _) (R.isLat_isMadeWithAuxDigits _).zero fun h => M.from_mark h (B.dependsOn_arg j σ δ) (by simp [digits])

theorem moment_mark {φ} (Y : IsYoung φ) : ∫⁻ t, .ofReal (φ t) ∂(B.mark j σ δ).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1 :=
  B.mark_cases j σ δ (fun y => ∫⁻ t, .ofReal (φ t) ∂y.law ≤ _)
    (by simp [← cost_differenceMean_zero _ (continuousOn_univ.1 (Y.convex.continuousOn isOpen_univ)).measurable, Y.cost_diffMean_self]) fun h => M.moment_mark h Y

theorem momentLE_mark : (B.mark j σ δ).MomentLE gauss4 := (B.moment_mark j σ δ isYoung_four).trans (by simp [lintegral_gauss4])

theorem d2_mark_le : d2 (B.mark j σ δ) (B.mark j σ δ') ≤ 2 * B.U ^ 2 * dist δ δ' := by
  obtain rfl | h := eq_or_ne j 0
  · simp only [mark, ↓reduceIte, d2_self]; positivity
  obtain ⟨c, e⟩ := QuotientAddGroup.mk_surjective (δ - δ')
  have := M.d2_mark_shift (B.variesOn σ δ' h) (c - round c)
  rwa [shift_arg, AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff 1 (x := (round c : ℝ))).2 ⟨round c, by simp⟩, ← UnitAddCircle.norm_eq, e, sub_zero, add_sub_cancel, ← B.mark_eq _ _ h, ← B.mark_eq _ _ h, control_U, ← dist_eq_norm] at this

theorem d2_mark_le_abs (a b : ℝ) : d2 (B.mark j σ a) (B.mark j σ b) ≤ 2 * B.U ^ 2 * |a - b| :=
  (B.d2_mark_le ..).trans (by gcongr; rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm)

theorem gal_mark : B.gal j g • B.mark j σ δ = B.mark j (σ * g⁻¹) δ := by
  unfold mark; split_ifs with h
  · simp
  refine (M.digit_lemma1 (B.variesOn σ δ h) (off_control.act g)).trans (congrArg _ (funext fun x => ?_))
  rw [← map_inv]; simp only [Function.comp, arg, off_control.act, Register.read_act, GaloisData.coe_smul_V, value_smul]

theorem push_mark (e : S.V B.N j) : B.push j e • B.mark j σ δ = B.mark j σ (δ + value σ e.1) := by
  unfold mark; split_ifs with h
  · simp
  refine (M.digit_lemma1 (γ := (coefs S B.N false j).push off_control e) (B.variesOn σ δ h) (off_control.push _ e)).trans (congrArg _ (funext fun x => ?_))
  rw [Register.push_inv, Function.comp, arg_add]; simp [arg, add_assoc]

theorem gal_mul_push (e : S.V B.N j) : B.gal j g * B.push j e = B.push j (g • e) * B.gal j g :=
  (R.gate.map_mul ..).symm.trans ((congrArg _ (Register.act_mul_push _ off_control g e)).trans (R.gate.map_mul ..))

variable {j g} in
theorem gal_eq_one (h : g ∈ (S.field B.N j).fixingSubgroup) : B.gal j g = 1 := by simp [gal, act_eq_one h]

def marking : Marking L := ⟨S.field B.N j, B.gal j, fun _ => B.gal_eq_one, B.mark j 1 0, B.neutral_mark j 1 0, by simp⟩

variable (M S) in
theorem eventually_bounded : ∀ᶠ j : ℕ in atTop, ∀ B : Box M S, B.Fits j → ∀ n ≤ 2 * j, (B.marking n).Bounded (j ^ 10) := by
  filter_upwards [Boxes.eventually_bounded L S, eventually_cast_ge 1] with j h l B f n hn
  exact (h _ f).2.2 n hn _ rfl (momentLE_mono (B.momentLE_mark ..) (le_mul_of_one_le_left gauss4_nonneg (one_le_pow₀ l)))

variable {B j n} in
theorem Fits.mono (h : B.Fits j) (l : j ≤ n) : B.Fits n := le_trans h (log_sq_mono l)

theorem eventually_fits : ∀ᶠ j in atTop, B.Fits j := by
  filter_upwards [eventually_log_ge 1, eventually_log_ge B.N] with j a b; unfold Fits; nlinarith

theorem neutral_low : (B.low j n).In (Neutral ·) := R.neutral_q _
theorem neutral_negLow : (B.negLow j n).In (Neutral ·) := R.neutral_q _
@[simp] theorem mean_low : (B.low j n).mean = 0 := R.mean_q _
theorem from_low : R.From (block (S.rank B.N) false j n) (B.low j n) := R.from_ones _
@[simp] theorem gal_low : B.gal n g • B.low j n = B.low j n := act_low ..

@[simp] theorem gal_low' : B.gal j g • B.low j n = B.low j n := R.gate_smul_q_ones fun x y => by
  simp only [eqOn_block]; refine forall₃_congr fun a k l => ?_
  rw [Register.act_apply, Register.act_apply] <;> simp [l]

variable {j n} in
theorem pair_mark_low (h : j ≠ 0) (l : j ≤ n) : 0 ≤ pair (B.mark n σ δ) (B.low j n) := by
  rw [B.mark_eq σ δ (by omega), low, ← R.flag_digits]
  exact M.pair_mark_nonneg (.digits _) (B.variesOn_low σ δ h l)

end Box
end GaussianFoundations.Motives
end
end

-- Motives/Boxes/WideBoxMarking.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag hiding round
open MeasureTheory Set Function
open GaussianFoundations.Motives.Digit (lead lead_coe lead_add lead_eq)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

section
variable {Q : ℕ} [NeZero Q] {y : (Digit → Fin ℓ) → UnitAddCircle} {γ : Gate Digit (Fin ℓ)}

theorem dist_le_of_lead {s t : UnitAddCircle} (h : lead Q s = lead Q t) : dist s t ≤ (Q : ℝ)⁻¹ := by
  induction s using QuotientAddGroup.induction_on with | H s => ?_
  induction t using QuotientAddGroup.induction_on with | H t => ?_
  obtain ⟨k, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊Q * t⌋ ⌊Q * s⌋ Q).1 h.symm
  have e : (⌊Q * s⌋ - ⌊Q * t⌋ : ℝ) = Q * k := mod_cast e
  have p : (0 : ℝ) < Q := mod_cast NeZero.pos Q
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  refine (round_le _ k).trans ?_
  rw [← one_div, le_div_iff₀' p, ← abs_of_pos p, ← abs_mul, abs_le]
  constructor <;> linarith [Int.floor_le (Q * s), Int.floor_le (Q * t), Int.lt_floor_add_one (Q * s), Int.lt_floor_add_one (Q * t)]

theorem unif_lead_and {p : _ → Prop} (f : Finitary y) (e : ∀ x, y (γ.1 x) = y x + ↑(Q : ℝ)⁻¹) (g : Finitary p) (i : ∀ x, p (γ.1 x) ↔ p x) (a) :
    unif.real {x | lead Q (y x) = a ∧ p x} = (Q : ℝ)⁻¹ * unif.real {x | p x} := by
  have next (t : UnitAddCircle) : lead Q (t + ↑(Q : ℝ)⁻¹) = lead Q t + 1 :=
    QuotientAddGroup.induction_on t fun t => by rw [← AddCircle.coe_add, lead_coe, lead_coe]; simp [mul_add, NeZero.ne]
  have same (a) : unif.real {x | lead Q (y x) = a ∧ p x} = unif.real {x | lead Q (y x) = 0 ∧ p x} := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← unif_real_comp_gate ((f.pair g).map fun z => lead Q z.1 = ↑(k + 1) ∧ z.2) γ]; simp [e, next, i]
  rw [show {x | p x} = ⋃ a, {x | lead Q (y x) = a ∧ p x} by ext; simp, measureReal_iUnion_fintype (fun _ _ _ => disjoint_left.2 (by grind))
    fun a => ((f.pair g).map fun z => lead Q z.1 = a ∧ z.2).measurableSet, Finset.sum_congr rfl fun a _ => same a, same]
  simp [NeZero.ne]

theorem unif_lead (f : Finitary y) (e : ∀ x, y (γ.1 x) = y x + ↑(Q : ℝ)⁻¹) (a) : unif.real {x | lead Q (y x) = a} = (Q : ℝ)⁻¹ := by
  simpa using unif_lead_and f e (.const True) (by simp) a

end

variable (R : Readings L ℓ Digit) (S : GaloisData ℓ r) (N n : ℕ) (σ g : GalQ)

def wideValue (x : Digit → Fin ℓ) : UnitAddCircle := value σ ((coefs S N true n).read x).1

def wideRead (x : Digit → Fin ℓ) : ZMod (ℓ ^ (n / 4)) := lead _ (wideValue S N n σ x)

theorem finitary_wideValue : Finitary (wideValue S N n σ) := ⟨_, dependsOn_map (coefs S N true n).dependsOn (value σ ·.1)⟩

theorem dependsOn_wideRead : DependsOn (wideRead S N n σ) (block (S.rank N) true 0 n) :=
  dependsOn_map (coefs S N true n).dependsOn fun v => lead _ (value σ v.1)

variable {n} in
theorem exists_add_wideValue {d} (l : d ≤ n) : ∃ γ : Gate Digit (Fin ℓ), (∀ j ≥ d, ∀ x, EqOn (γ.1 x) x (block (S.rank N) true j n)) ∧
    ∀ x, wideValue S N n σ (γ.1 x) = wideValue S N n σ x + ↑((ℓ ^ d : ℕ) : ℝ)⁻¹ :=
  ⟨(coefs S N true n).add (fun _ => ⟨_, S.V_mono l (level S N d 1).2⟩) (.const _),
    fun _ k _ => read_sub_mem.1 (by simpa using S.V_mono k (level S N d 1).2), by simp [wideValue]⟩

theorem reads_wide : Reads (wideRead S N n σ) (n / 4) :=
  let ⟨_, _, e⟩ := exists_add_wideValue S N σ (n.div_le_self 4)
  ⟨⟨_, dependsOn_wideRead S N n σ⟩, fun _ => (unif_lead (finitary_wideValue S N n σ) e _).trans (by simp)⟩

variable {n} in
theorem pair_wide_low {j} (l : n / 4 ≤ j) : pair (R.flag (wideRead S N n σ)) (R.q (ones (block (S.rank N) true j n))) = 0 := by
  obtain ⟨γ, i, e⟩ := exists_add_wideValue S N σ (n.div_le_self 4)
  have r := reads_wide S N n σ
  have s := Reads.digits (A := Fin ℓ) (block (S.rank N) true j n)
  rw [← R.flag_digits]
  refine (R.flag_indep r s ⟨r.finitary.pair s.finitary, fun x => ?_⟩).2
  simp only [Prod.mk.injEq]
  refine (unif_lead_and (finitary_wideValue S N n σ) e (s.finitary.map (· = _)) (fun y => by rw [restrict_eq_iff_eqOn.2 (i j l y)]) _).trans ?_
  rw [s.fibre, pow_add, Fintype.card_fin, Nat.cast_pow, inv_pow _ (n / 4)]

def wide : Marking L where
  field := S.field N n
  act := R.gate.comp ((coefs S N true n).act GalQ)
  act_eq_one _ h := by simp [act_eq_one h]
  flag := R.flag (wideRead S N n 1)
  neutral := R.neutral_flag (reads_wide ..)
  mean_eq := R.mean_flag (reads_wide ..)

theorem wide_act : (wide R S N n).act g = R.gate ((coefs S N true n).act GalQ g) := rfl

theorem act_wide : (wide R S N n).act g • (wide R S N n).flag = R.flag (wideRead S N n g⁻¹) :=
  (R.gate_smul_flag_of_reads (reads_wide S N n 1) _).trans <| congrArg _ <| funext fun x => by
    rw [← map_inv]; simp only [wideRead, wideValue, Register.read_act, GaloisData.coe_smul_V, value_smul, one_mul]

theorem act_act_wide : (wide R S N n).act g • ((wide R S N n).act σ)⁻¹ • (wide R S N n).flag = R.flag (wideRead S N n (σ * g⁻¹)) := by
  rw [smul_smul, ← map_inv, ← map_mul, act_wide, mul_inv_rev, inv_inv]

theorem momentLE_wide : (wide R S N n).flag.MomentLE ((n / 4 : ℕ) ^ 2 * gauss4) := by
  simp only [MomentLE, wide, R.law_flag (reads_wide S N n 1), lintegral_gauss4]; rfl

variable {S N n σ}

theorem d2_test_wide {m k : ℕ} {e : S.V N n} (l : n / 4 + k ≤ n) (h : ℓ ^ (m + n / 4 + k + 1) * ‖value σ e.1‖ < 1) :
    d2 (R.gate (test m S N n e) • R.flag (wideRead S N n σ)) (R.flag (wideRead S N n σ)) ≤ 2 * √(n + 6) * ((ℓ ^ k : ℕ) : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  have r := reads_wide S N n σ
  have l2 : (2 : ℝ) ≤ ℓ := mod_cast hℓ.out.two_le
  obtain ⟨γ, -, a⟩ := exists_add_wideValue S N σ l
  rw [R.gate_smul_flag_of_reads r, d2_comm]
  refine R.d2_le_of_rare r (r.gate _) (by simpa using Nat.pow_le_pow_right hℓ.out.pos (n.div_le_self 4)) ?_
  rw [← unif_lead (γ := γ) ((finitary_wideValue S N n σ).map fun y => ℓ ^ (n / 4) • y + ↑(2 * ℓ ^ k : ℝ)⁻¹) (fun x => ?_) 0]
  swap
  · rw [a, smul_add, add_right_comm, ← AddCircle.coe_nsmul]; congr 2; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  refine measureReal_mono fun x ne => ?_
  have near := not_lt.1 (mt (lead_eq _) ne)
  have : dist (wideValue S N n σ ((test m S N n e)⁻¹.1 x)) (wideValue S N n σ x) ≤ ℓ ^ m * ‖value σ e.1‖ := by
    rw [test, Register.push_inv]
    simpa [wideValue, spare] using norm_nsmul_le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (numeral_lt _ m).le) (norm_nonneg (value σ e.1)))
  grw [this] at near
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (ℓ ^ (n / 4) • wideValue S N n σ x)
  rw [← hs, UnitAddCircle.norm_eq] at near
  have : |2 * ℓ ^ k * (s - round s)| < 1 := by
    refine lt_of_le_of_lt ?_ h
    rw [abs_mul, abs_of_pos (by positivity)]; grw [near]; push_cast
    exact le_trans (by gcongr) (by ring : (ℓ * ℓ ^ k * (ℓ ^ (n / 4) * (ℓ ^ m * ‖value σ e.1‖)) : ℝ) = _).le
  have half : (ℓ : ℝ) ^ k * (2 * ℓ ^ k : ℝ)⁻¹ = 2⁻¹ := by field_simp
  rw [abs_lt] at this
  rw [mem_ofPred, ← hs, ← AddCircle.coe_add, lead_coe, (Int.floor_eq_iff (z := (ℓ ^ k : ℕ) * round s)).2 (by push_cast; constructor <;> linarith),
    Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end GaussianFoundations.Motives.Boxes
end
end

-- Motives/Boxes/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set Filter Real Motives.Boxes
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : GaloisData ℓ r}

theorem Boxes.isLocallyConstant_act (m : Marking L) : IsLocallyConstant m.act := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, m.field.fixingSubgroup_isOpen.preimage (continuous_const_mul g⁻¹), by simp, fun σ h => by
    symm; simpa [inv_mul_eq_one] using m.act_eq_one _ h⟩

theorem Box.isLocallyConstant_gal (B : Box M S) (j) : IsLocallyConstant (B.gal j) := isLocallyConstant_act (B.marking j)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (B : Box M S) (F : Frobenii D) (ι t : ℝ) (j n : ℕ) (ξ : ℝ) (A A' : Style D) (g : GalQ)

theorem Boxes.isMarks_act (m : Marking L) : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => isLocallyConstant_act m

theorem Boxes.isMarks_value {N j} {e : S.Coef N} (h : e ∈ S.V N j) : IsMarks D fun ω => value (F ω) e :=
  .of_frobenius F fun _ => S.isLocallyConstant_value h

def Style.push {N j} (A : Style D) (F : Frobenii D) (e : S.V N j) : Style D :=
  { A with shift ω := A.shift ω + value (F ω) e.1, marks_shift := A.marks_shift.map₂ (isMarks_value F e.2) (· + ·) }

theorem Style.norm_le (ω σ δ) : ‖A.strength ω • B.mark j σ δ‖ ≤ 1 := by
  rw [Flag.norm_smul _ (A.strength_mem ω).1]; exact (mul_le_of_le_one_left (by simp) (A.strength_mem ω).2).trans (B.norm_mark_le ..)

namespace Box

@[simp] theorem marking_act : (B.marking j).act = B.gal j := rfl
@[simp] theorem marking_flag : (B.marking j).flag = B.mark j 1 0 := rfl

theorem isMarks_mark {δ : PrimePlace L → UnitAddCircle} (h : IsMarks D δ) : IsMarks D fun ω => B.mark j (F ω) (δ ω) := by
  simpa [← map_inv, gal_mark] using (isMarks_act F (B.marking j)).map₂ h fun τ δ => τ⁻¹ • B.mark j 1 δ

theorem avg_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω) (A.shift ω) :=
  avg_windowLoads (A.marks_strength.map₂ (B.isMarks_mark F j A.marks_shift) (· • ·)) ..

@[simp] theorem avg_marking : (B.marking j).avg F ι t ξ = B.box F ι t j ξ := by simp [Marking.avg, thin, ← map_inv, gal_mark, Style.plain, Style.ofShift]
@[simp] theorem upper_marking (ω k) : (B.marking j).upper F ι t ξ ω k = B.upper F ι t j ξ ω k := by simp [Marking.upper, upper]

variable [Averages L]

@[simp] theorem mean_thin : (B.thin F ι t j ξ A).mean = 0 := by
  simp [thin, mean_average (B.avg_thin F ι t j ξ A), mean_smul _ (A.strength_mem _).1]

theorem norm_thin_le : ‖B.thin F ι t j ξ A‖ ≤ 1 :=
  have h := B.avg_thin F ι t j ξ A
  h.norm_le.trans <| (h.integral_le (by simp) (.of_forall fun _ => A.norm_le B j ..)).trans (by simpa using degree_windowLoads_le ι ξ)

theorem height_thin_le : (B.thin F ι t j ξ A).height ≤ .ofReal (exp (ξ - t)) :=
  (B.avg_thin F ι t j ξ A).height_le_scale (degree_windowLoads_le ι ξ) (.of_forall fun _ => A.norm_le B j ..)

theorem from_thin : R.From (B.digits j) (B.thin F ι t j ξ A) :=
  R.from_average (B.avg_thin F ι t j ξ A) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

theorem moment_thin {φ} (Y : IsYoung φ) : ∫⁻ x, .ofReal (φ x) ∂(B.thin F ι t j ξ A).law ≤ ∫⁻ x, .ofReal (φ x) ∂gaussianReal 0 1 := by
  refine (B.avg_thin F ι t j ξ A).lintegral_le Y (degree_windowLoads_le ι ξ) (.of_forall fun ω => le_trans ?_ (B.moment_mark j (F ω) (A.shift ω) Y))
  obtain ⟨a, b⟩ := A.strength_mem ω
  have := continuousOn_univ.1 (Y.convex.continuousOn isOpen_univ)
  rw [smul_eq _ a, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  gcongr with x
  have := Y.convex.2 (mem_univ x) (mem_univ 0) a (sub_nonneg.2 b) (by simp)
  simp only [smul_eq_mul, mul_zero, add_zero, Y.zero] at this
  exact this.trans (mul_le_of_le_one_left (Y.nonneg x) b)

theorem momentLE_thin : (B.thin F ι t j ξ A).MomentLE gauss4 := (B.moment_thin F ι t j ξ A isYoung_four).trans (by simp [lintegral_gauss4])

theorem d2_thin_le : d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤
    ∫ ω, |A.strength ω - A'.strength ω| + 2 * B.U ^ 2 * dist (A.shift ω) (A'.shift ω) ∂loads D (windowLoads ι ξ) := by
  refine ((B.avg_thin F ι t j ξ A).d2_le (B.avg_thin F ι t j ξ A').marks).trans (integral_mono_of_nonneg (.of_forall (by simp))
    (((A.marks_strength.prod A'.marks_strength).prod (A.marks_shift.prod A'.marks_shift)).integrable
      fun x => |x.1.1 - x.1.2| + 2 * B.U ^ 2 * dist x.2.1 x.2.2) (.of_forall fun ω => ?_))
  obtain ⟨a, b⟩ := A'.strength_mem ω
  refine (d2_triangle _ (A'.strength ω • B.mark j (F ω) (A.shift ω)) _).trans (add_le_add ?_ ?_)
  · rw [d2_smul_smul _ (A.strength_mem ω).1 a]; exact mul_le_of_le_one_right (abs_nonneg _) (B.norm_mark_le ..)
  · rw [d2_smul _ _ a]; exact (mul_le_of_le_one_left (by simp) b).trans (B.d2_mark_le ..)

variable {A A'} in
theorem d2_thin_le_sum {c : Nat.Primes → ℝ} (e : A.strength = A'.strength)
    (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, dist (A.shift (p, v)) (A'.shift (p, v)) ≤ c p) :
    d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤ 2 * B.U ^ 2 * ∑ p ∈ Integers.primesIn ι ξ, windowLoads ι ξ p * c p := by
  refine (B.d2_thin_le F ι t j ξ A A').trans ?_
  simp only [e, sub_self, abs_zero, zero_add, integral_const_mul]
  rw [integral_loads (windowLoads_nonneg ι ξ) support_windowLoads.subset ((A.marks_shift.prod A'.marks_shift).integrable fun x => dist x.1 x.2)]
  gcongr with p m
  · exact windowLoads_nonneg ..
  · simpa using integral_mono_of_nonneg (.of_forall (by simp)) (integrable_const _) (h p m)

variable {A A'} in
theorem d2_thin_le_of_le {c : ℝ} (e : A.strength = A'.strength) (l : 0 ≤ c)
    (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, dist (A.shift (p, v)) (A'.shift (p, v)) ≤ c) :
    d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤ 2 * B.U ^ 2 * c := (B.d2_thin_le_sum F ι t j ξ e h).trans <| by
  rw [← Finset.sum_mul, ← Marks.degree_eq support_windowLoads.subset]; gcongr; exact mul_le_of_le_one_left l (degree_windowLoads_le ι ξ)

variable {A A'} in
theorem thin_congr (e : A.strength = A'.strength) (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, A.shift (p, v) = A'.shift (p, v)) :
    B.thin F ι t j ξ A = B.thin F ι t j ξ A' :=
  d2_eq_zero.1 (le_antisymm (by simpa using B.d2_thin_le_of_le F ι t j ξ e le_rfl (by simpa using h)) (by simp))

variable (M S) {ι} in
theorem lipschitz_thin [PrimeWeights] (i : ι ∈ Ioc 0 (1 / 2)) : ∃ C, ∀ (B : Box M S) (t j ξ ξ' A), ξ ≤ ξ' →
    d2 (B.thin F ι t j ξ' A) (B.thin F ι t j ξ A) ≤ 3 / ι * (ξ' - ξ) + C * exp (-ξ / 4) :=
  (lipschitz_windowLoads (D := D) i).imp fun _ h B t j ξ ξ' A l =>
    (h _ 1 t ξ ξ' (B.avg_thin F ι t j ξ A).marks zero_le_one (fun _ => A.norm_le B j ..) l).trans_eq (mul_one _)

theorem avg_gal_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simpa only [aut_smul, gal_mark] using (B.avg_thin F ι t j ξ A).map (B.gal j g • ·)

theorem gal_thin : B.gal j g • B.thin F ι t j ξ A =
    average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simp only [thin, ← average_aut (B.avg_thin F ι t j ξ A), aut_smul, gal_mark]

theorem from_gal_thin : R.From (B.digits j) (B.gal j g • B.thin F ι t j ξ A) :=
  B.gal_thin F ι t j ξ A g ▸ R.from_average (B.avg_gal_thin F ι t j ξ A g) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

theorem push_thin (e : S.V B.N j) : B.push j e • B.thin F ι t j ξ A = B.thin F ι t j ξ (A.push F e) := by
  simp only [thin, ← average_aut (B.avg_thin F ι t j ξ A), aut_smul, push_mark, Style.push]

theorem push_gal_thin (e : S.V B.N j) : B.push j e • B.gal j g • B.thin F ι t j ξ A = B.gal j g • B.thin F ι t j ξ (A.push F (g⁻¹ • e)) := by
  rw [← push_thin, smul_smul, smul_smul, gal_mul_push, smul_inv_smul]

variable {j n} in
theorem pair_thin_low (h : j ≠ 0) (l : j ≤ n) : 0 ≤ pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) := by
  rw [gal_thin]
  simpa using (B.avg_gal_thin F ι t n ξ A g).le_pair (C := 0) (B.neutral_low j n) (.of_forall fun ω => by
    rw [pair_smul_left _ _ (A.strength_mem ω).1]; exact mul_nonneg (A.strength_mem ω).1 (B.pair_mark_low _ _ h l))

end Box
end GaussianFoundations.Motives
end
end

-- Motives/Boxes/Comparison.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Boxes
open GaussianFoundations.Flag MeasureTheory Set Function Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Digit} {M : Lead R} {S : GaloisData ℓ r} (B : Box M S) {j n : ℕ} {s ε : ℝ}

theorem add_smul_add_smul (y z : L.SubspaceFlag) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : y + a • z + b • z = y + (a + b) • z := by
  have near (c : ℝ) (h : 0 ≤ c) := d2_add_add_le y y (c • z) (a • z) |>.trans_eq (by rw [d2_self, zero_add, d2_smul_smul _ h p])
  have h1 : d2 y (y + a • z) ≤ a * ‖z‖ := by simpa [abs_of_nonneg p] using near 0 le_rfl
  have h2 : d2 (y + (a + b) • z) (y + a • z) ≤ b * ‖z‖ := by simpa [abs_of_nonneg q] using near (a + b) (by positivity)
  have h3 := neg_le_of_abs_le ((abs_pair_sub_le y (y + a • z) z).trans (mul_le_mul_of_nonneg_right h1 z.norm_nonneg))
  have h4 := le_pair_add_add y ((a + b) • z) z 0
  have := d2_add_sq_le (y + (a + b) • z) (y + a • z) (b • z)
  simp only [pair_zero_right, add_zero, pair_smul_left _ _ (add_nonneg p q), pair_self, pair_smul_right _ _ q, Flag.norm_smul _ q] at h4 this
  replace h2 := pow_le_pow_left₀ (d2_nonneg ..) h2 2
  exact (d2_eq_zero.1 ((sq_nonpos_iff _).1 (by nlinarith))).symm

theorem d2_smul_add_le (y y' z : L.SubspaceFlag) (h : s ∈ Icc 0 1) : d2 (s • y + z) (s • y' + z) ≤ d2 (y + z) (y' + z) := by
  have (y : L.SubspaceFlag) : s • y + z = s • (y + z) + (1 - s) • z := by
    rw [Flag.smul_add _ _ h.1, add_smul_add_smul _ _ h.1 (sub_nonneg.2 h.2)]; simp
  grw [this y, this y', d2_add_add_le, d2_self, add_zero, d2_smul _ _ h.1]
  exact mul_le_of_le_one_left (by simp) h.2

theorem d2_carry {α : Type} {k : _ → α} {c σ δ y} {T : Finset Digit} (h : j ≠ 0) (hs : s ∈ Icc 0 1) (r : Reads k c) (d : DependsOn k T)
    (off : Disjoint (B.digits j : Set Digit) T) (v : VariesOn (control ℓ B.κ).u y)
    (e : ∀ x x', k x = k x' → dist (y x - B.arg j σ δ x) (y x' - B.arg j σ δ x') ≤ ε) :
    d2 (s • M.mark (control ℓ B.κ) y + R.flag k) (s • B.mark j σ δ + R.flag k) ≤ M.C * (ε + (ℓ ^ j : ℝ)⁻¹) ^ (3⁻¹ : ℝ) := by
  choose f near using fun a => Motives.Digit.exists_round (ℓ ^ j) (y (invFun k a) - B.arg j σ δ (invFun k a))
  have o : (coefs S B.N false j).Off k := ⟨T, fun i m n => disjoint_left.1 off (Finset.mem_union_right _ n) m, d⟩
  have w := B.variesOn σ δ h
  have d' := d.mono off.subset_compl_left
  rw [B.mark_eq σ δ h]
  refine (d2_smul_add_le _ _ _ hs).trans ?_
  rw [← M.mark_add_flag w (γ := (coefs S B.N false j).add _ (o.comp fun a => level S B.N j (f a).val)) (fun a => ZMod.toAddCircle (f a)) r
    (B.dependsOn_arg j σ δ) (by simp [Box.digits]) d' (off_control.add _ _) fun x =>
      ⟨o.add .., by rw [B.arg_add, value_level, ZMod.toAddCircle_apply, Int.cast_natCast, Nat.cast_pow]⟩]
  grw [d2_add_add_le, d2_self, add_zero]
  refine M.d2_mark_le v (((w.apart ⟨_, B.dependsOn_u j⟩ (B.dependsOn_u j) (B.dependsOn_arg j σ δ) d').add
    (r.finitary.map fun a => ZMod.toAddCircle (f a)) fun _ _ e => by simp_all).of_factors fun _ _ => congrArg Prod.snd) fun x => ?_
  rw [dist_eq_norm, ← sub_sub, ← dist_eq_norm, ← Nat.cast_pow]
  exact (dist_triangle_right ..).trans (add_le_add (e _ _ (invFun_eq ⟨x, rfl⟩).symm) (near _))

theorem d2_mark_low (h : j ≠ 0) (l : j ≤ n) (hs : s ∈ Icc 0 1) (σ δ) :
    d2 (s • B.mark n σ δ + B.low j n) (s • B.mark j σ δ + B.low j n) ≤ M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  rw [B.mark_eq σ δ (show n ≠ 0 by omega), Box.low, ← R.flag_digits, ← zero_add (ℓ ^ j : ℝ)⁻¹]
  refine d2_carry B h hs (.digits _) (dependsOn_digits _) (B.disjoint_low j n) (B.variesOn σ δ (by omega)) fun x y e => ?_
  have e := eqOn_block.1 (restrict_eq_iff_eqOn.1 e)
  simp only [Box.arg, coefs_read, S.ofDigits_split l, map_add, add_sub_add_right_eq_sub, add_sub_cancel_left, dist_le_zero]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k m => by rw [e a k (Finset.mem_Ico.1 m).1 (Finset.mem_Ico.1 m).2])

theorem off_other (N b) : (coefs S N b n).Off (coefs S N (!b) n).read := ⟨_, fun i => by cases i <;> simp +contextual, Register.dependsOn _⟩

variable (n) in
def mix : Aut L := R.gate ((coefs S B.N false n).add _ (off_other B.N false))⁻¹

abbrev lowWide (R : Readings L ℓ Digit) (S : GaloisData ℓ r) (N j n : ℕ) : L.SubspaceFlag := R.q (ones (block (S.rank N) true j n))

theorem disjoint_wide (n) : Disjoint (B.digits n : Set Digit) (block (S.rank B.N) true 0 n) :=
  disjoint_left.2 fun i => by cases i <;> simp +contextual [Box.digits]

theorem low_add_mix : B.low j n + mix B n • R.q (-ones (block (S.rank B.N) true 0 n)) = mix B n • R.q (-ones (block (S.rank B.N) true 0 (min j n))) := by
  let γ := (coefs S B.N false n).add _ (off_other B.N false)
  let η := (coefs S B.N true n).add _ ((off_other B.N true).comp (-·))
  have o b := off_other (S := S) (n := n) B.N b
  have o' := o true; replace o := o false
  simp only [Bool.not_true, Bool.not_false] at o o'
  have fix {k} (l : k ≤ n) : R.gate η⁻¹ • R.q (-ones (block (S.rank B.N) true 0 k)) = R.q (-ones (block (S.rank B.N) true 0 k)) := by
    rw [map_inv, inv_smul_eq_iff, gate_smul_neg_ones fun x y => ?_]
    have out : EqOn (η.1 x) (η.1 y) (↑(block (S.rank B.N) true 0 n))ᶜ ↔ EqOn x y (↑(block (S.rank B.N) true 0 n))ᶜ :=
      forall₂_congr fun i m => by rw [(coefs S B.N true n).add_apply _ _ x m, (coefs S B.N true n).add_apply _ _ y m]
    rw [show (↑(block (S.rank B.N) true 0 k))ᶜ = (↑(block (S.rank B.N) true 0 n))ᶜ ∪ (block (S.rank B.N) true k n : Set Digit) by
      ext i; cases i <;> simp; grind, eqOn_union, eqOn_union, out, ← read_sub_mem, ← read_sub_mem]
    refine and_congr_right fun e => ?_
    simp [η, (coefs S B.N false n).dependsOn fun i m => e (disjoint_left.1 (disjoint_wide B n) (Finset.mem_union_right _ m))]
  have swap : R.gate (η * γ) • B.low j n = lowWide R S B.N j n := R.gate_smul_q_ones fun x y => by
    rw [← read_sub_mem, ← read_sub_mem, sub_mem_comm_iff]; simp [η, γ, o.add, neg_add_eq_sub]
  have split : R.q (-ones (block (S.rank B.N) true 0 (min j n))) = lowWide R S B.N j n + R.q (-ones (block (S.rank B.N) true 0 n)) := by
    rw [← R.q_add]; congr 1; ext i; cases i <;> simp [ones_apply]; grind
  rw [← fix (min_le_right j n), split, aut_add, fix le_rfl, aut_add, ← swap]
  simp [mix, γ, mul_smul]

variable (ℓ) in
def slack (n : ℕ) : ℝ := (2 * (ℓ ^ (n / 4) : ℝ)⁻¹) ^ (3⁻¹ : ℝ)

theorem d2_mix_mark (h : n ≠ 0) (hs : s ∈ Icc 0 1) (σ δ) :
    let y := s • B.mark n σ δ + R.flag (wideRead S B.N n σ); d2 (mix B n • y) y ≤ M.C * slack ℓ n := by
  have o : (coefs S B.N false n).Off (wideRead S B.N n σ) := (off_other B.N false).comp fun v => Motives.Digit.lead _ (value σ v.1)
  have w := B.variesOn σ δ h
  have := M.C_pos
  dsimp only
  rw [aut_add, aut_smul, mix, ← R.flag_comp_eq_gate_inv_smul (reads_wide ..), funext (o.add _ _)]
  nth_rw 1 [B.mark_eq σ δ h]
  rw [← M.mark_comp w (off_control.add _ _)]
  refine (d2_carry B (ε := ((ℓ ^ (n / 4) : ℕ) : ℝ)⁻¹) h hs (reads_wide ..) (dependsOn_wideRead S B.N n σ) (disjoint_wide B n)
    ((w.comp _).of_factors fun _ _ => by simp [off_control.add]) fun x y e => ?_).trans ?_
  · simpa only [Function.comp, B.arg_add, add_sub_cancel_left] using! dist_le_of_lead e
  · rw [slack, two_mul, Nat.cast_pow]; have := hℓ.out.pos; gcongr; exacts [mod_cast this, n.div_le_self 4]

theorem le_lowWide {P : L.SubspaceFlag → ℝ} (l : j ≤ n) (p : 0 ≤ ε)
    (add : ∀ {z z' : L.SubspaceFlag}, z.In (Neutral ·) → z'.In (Neutral ·) → P z + P z' ≤ P (z + z')) (near : ∀ z, |P z - P (mix B n • z)| ≤ ε * ‖z‖)
    (pos : 0 ≤ P (lowWide R S B.N 0 n) + P (R.q (-ones (block (S.rank B.N) true 0 n)))) :
    P (B.low j n) ≤ P (lowWide R S B.N j n) + 2 * ε * √(S.rank B.N * n) := by
  have a := add (B.neutral_low j n) ((in_neutral_aut (mix B n)).2 (R.neutral_q (-ones (block (S.rank B.N) true 0 n))))
  rw [low_add_mix, min_eq_left l] at a
  have b := add (R.neutral_q (ones (block (S.rank B.N) true 0 n))) (R.neutral_q (-ones (block (S.rank B.N) true 0 j)))
  rw [← R.q_add, show _ + -_ = ones (block (S.rank B.N) true j n) by ext i; cases i <;> simp [ones_apply]; grind] at b
  have c {k} (l : k ≤ n) := abs_le.1 <| (near (R.q (-ones (block (S.rank B.N) true 0 k)))).trans (c := ε * √(S.rank B.N * n)) <| by
    rw [norm_opposite (R.q_add_neg _), R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul]; gcongr
  linarith [(c l).1, (c le_rfl).2]

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (ι t ξ ξ' : ℝ) (A A' : Style D) (g g' : GalQ)

omit [Averages L] in
theorem avg_marking (m : Marking L) : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag :=
  avg_windowLoads ((isMarks_act F m).map (·⁻¹ • m.flag)) ..

section
variable (R S) (N n : ℕ)

abbrev wideBox : L.SubspaceFlag := (wide R S N n).act g • (wide R S N n).avg F ι t ξ

omit [Averages L] in
theorem avg_wide : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => R.flag (wideRead S N n (F ω * g⁻¹)) := by
  simpa only [act_act_wide] using (avg_marking F ι t ξ (wide R S N n)).map ((wide R S N n).act g • ·)

theorem wideBox_eq : wideBox R S F ι t ξ g N n = average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => R.flag (wideRead S N n (F ω * g⁻¹)) := by
  simp only [wideBox, Marking.avg, ← average_aut (avg_marking F ι t ξ _), act_act_wide]

theorem mean_wideBox : (wideBox R S F ι t ξ g N n).mean = 0 := by
  rw [wideBox_eq, mean_average (avg_wide ..)]; simp [R.mean_flag (reads_wide ..)]

theorem from_wideBox : R.From (block (S.rank N) true 0 n) (wideBox R S F ι t ξ g N n) := by
  rw [wideBox_eq]; exact R.from_average (avg_wide ..) fun _ => R.from_flag (reads_wide ..) (dependsOn_wideRead _ _ _ _)

theorem norm_wideBox_le : ‖wideBox R S F ι t ξ g N n‖ ≤ √n ∧ (wideBox R S F ι t ξ g N n).height ≤ .ofReal (exp (ξ - t) * √n ^ 2 / 4) := by
  have h := avg_wide R S F ι t ξ g N n
  have := (h.integral_le (f := fun ω => ‖R.flag (wideRead S N n (F ω * g⁻¹))‖) (C := √n) (by simp) (.of_forall fun _ => by
    rw [R.norm_flag (reads_wide ..)]; gcongr; omega)).trans (mul_le_of_le_one_left (sqrt_nonneg _) (degree_windowLoads_le ι ξ))
  rw [wideBox_eq]
  exact ⟨h.norm_le.trans this, h.height_le.trans (by gcongr; exact integral_nonneg (by intro; simp))⟩

variable {n} in
theorem pair_wideBox_low (l : n / 4 ≤ j) : 0 ≤ pair (wideBox R S F ι t ξ g N n) (lowWide R S N j n) := by
  rw [wideBox_eq]
  simpa using (avg_wide R S F ι t ξ g N n).le_pair (R.neutral_q _) (.of_forall fun _ => (pair_wide_low R S N _ l).ge)

theorem pair_wideBox_add : 0 ≤ pair (wideBox R S F ι t ξ g N n) (lowWide R S N 0 n) +
    pair (wideBox R S F ι t ξ g N n) (R.q (-ones (block (S.rank N) true 0 n))) := by
  have h (c a e) := (avg_wide R S F ι t ξ g N n).le_pair (R.neutral_q c)
    (.of_forall fun _ => (R.pair_flag_q (c := c) (t := a) (reads_wide ..) (dependsOn_wideRead _ _ _ _) e).ge)
  rw [wideBox_eq]
  linarith [h (ones (block (S.rank N) true 0 n)) 1 (by simp +contextual), h (-ones (block (S.rank N) true 0 n)) (-1) (by simp +contextual)]

end

theorem d2_mix (h : n ≠ 0) : let y := B.gal n g • B.thin F ι t n ξ A + wideBox R S F ι t ξ g B.N n; d2 (mix B n • y) y ≤ M.C * slack ℓ n := by
  have a := B.avg_gal_thin F ι t n ξ A g
  have b := (avg_wide R S F ι t ξ g B.N n).marks
  have c := a.of_marks (a.marks.map₂ b (· + ·))
  dsimp only
  rw [B.gal_thin, wideBox_eq, ← R.average_add (disjoint_wide B n) a b (fun _ => In.smul (B.from_mark n _ _) (R.isLat_isMadeWithAuxDigits _) _)
    fun _ => R.from_flag (reads_wide ..) (dependsOn_wideRead _ _ _ _), ← average_aut c]
  exact ((c.map (mix B n • ·)).d2_le_of_le c.marks (.of_forall fun ω => d2_mix_mark B h (A.strength_mem ω) _ _)).trans
    (mul_le_of_le_one_left (mul_nonneg M.C_pos.le (by unfold slack; positivity)) (degree_windowLoads_le ι ξ))

theorem pair_sum_add : let y := B.gal n g • B.thin F ι t n ξ A + wideBox R S F ι t ξ g B.N n
    0 ≤ pair y (lowWide R S B.N 0 n) + pair y (R.q (-ones (block (S.rank B.N) true 0 n))) := by
  have {z} := (R.factors (disjoint_wide B n).symm).pair_add_left (z := z) (from_wideBox R S F ι t ξ g B.N n) (B.from_gal_thin F ι t n ξ A g)
  dsimp only
  rw [add_comm _ (wideBox ..), this (R.from_ones _), this (R.from_neg_ones _)]
  simpa using pair_wideBox_add R S F ι t ξ g B.N n

omit [Sheaves L] [Places L] [Averages L] in
theorem from_block (s b j n) : R.From (block s b 0 n) (R.q (ones (block s b j n))) := (R.from_ones _).mono fun i => by cases i <;> simp +contextual

variable (M S) in
def mixError (N n : ℕ) : ℝ := 2 * (M.C * slack ℓ n) * √(S.rank N * n)

theorem pair_le_wide (h : n ≠ 0) (l : j ≤ n) :
    pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) ≤ pair (wideBox R S F ι t ξ g B.N n) (lowWide R S B.N j n) + mixError M S B.N n := by
  have f := R.factors (disjoint_wide B n)
  have a := B.from_gal_thin F ι t n ξ A g
  have b := from_wideBox R S F ι t ξ g B.N n
  have d := d2_mix B F ι t ξ A g h
  have := le_lowWide B l ((d2_nonneg ..).trans d) (P := pair _) (fun _ _ => le_pair_add_right ..) (fun z => ?_) (pair_sum_add B F ι t ξ A g)
  · rw [f.pair_add_left a b (z := B.low j n) ((from_block _ _ _ _).mono (by simp [Box.digits])), add_comm _ (wideBox ..), f.symm.pair_add_left b a (from_block _ _ _ _)] at this
    simpa [mixError] using this
  · rw [← pair_aut (mix B n) _ z, ← norm_aut (mix B n) z]; exact (abs_pair_sub_le ..).trans (mul_le_mul_of_nonneg_right d (by simp))

theorem midRampPairing_le_wide (h : n ≠ 0) (l : j ≤ n) (p) : ∀ᵐ v ∂placesOver D p, ∀ a ξ ξ' A A' g g',
    midRampPairing v a (B.gal n g • B.thin F ι t n ξ A) (B.gal n g' • B.thin F ι t n ξ' A') (B.low j n) ≤
      midRampPairing v a (wideBox R S F ι t ξ g B.N n) (wideBox R S F ι t ξ' g' B.N n) (lowWide R S B.N j n) + mixError M S B.N n := by
  filter_upwards [R.midRampPairing_add_left D p] with v apart o ξ ξ' A A' g g'
  have f := disjoint_wide B n
  have a := B.from_gal_thin F ι t n ξ A g
  have a' := B.from_gal_thin F ι t n ξ' A' g'
  have b := from_wideBox R S F ι t ξ g B.N n
  have b' := from_wideBox R S F ι t ξ' g' B.N n
  have c := pair_sum_add B F ι t ξ A g (n := n)
  have c' := pair_sum_add B F ι t ξ' A' g' (n := n)
  have d := d2_mix B F ι t ξ A g h
  have d' := d2_mix B F ι t ξ' A' g' h
  generalize B.gal n g • B.thin F ι t n ξ A = y, B.gal n g' • B.thin F ι t n ξ' A' = y', wideBox R S F ι t ξ g B.N n = w,
    wideBox R S F ι t ξ' g' B.N n = w' at *
  dsimp only at c c' d d'
  have := le_lowWide B l ((d2_nonneg ..).trans d) (le_midRampPairing_add v o (y + w) (y' + w')) (fun z => ?_) ?_
  · rw [apart (z := B.low j n) o f a a' ((from_block _ _ _ _).mono (by simp [Box.digits])) b b', add_comm y, add_comm y',
      apart o f.symm b b' (from_block _ _ _ _) a a'] at this
    simpa [mixError] using this
  · rw [← midRampPairing_aut v o (mix B n) _ _ z, ← norm_aut (mix B n) z]
    refine (abs_midRampPairing_sub_left ..).trans (mul_le_mul_of_nonneg_right ?_ (by simp))
    linarith [(rampDist_le_l2Dist v o ..).trans d, (rampDist_le_l2Dist v o ..).trans d']
  · have k (z) := (add_le_add (pair_le_rampPairing v o (y + w) z) (pair_le_rampPairing v o (y' + w') z)).trans (le_midRampPairing ..)
    linarith [k (lowWide R S B.N 0 n), k (R.q (-ones (block (S.rank B.N) true 0 n)))]

theorem d2_thin_low (h : j ≠ 0) (l : j ≤ n) (e : (windowLoads ι ξ).degree = 1) :
    d2 (B.gal n g • B.thin F ι t n ξ A + B.low j n) (B.gal j g • B.thin F ι t j ξ A + B.low j n) ≤
      √(2 * pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n)) + M.C * (ℓ ^ j : ℝ)⁻¹ ^ (3⁻¹ : ℝ) := by
  have a := B.avg_gal_thin F ι t n ξ A g
  have b := B.avg_gal_thin F ι t j ξ A g
  have c := a.d2_add_le e (B.neutral_low j n) (.of_forall fun ω => by
    rw [pair_smul_left _ _ (A.strength_mem ω).1]; exact mul_nonneg (A.strength_mem ω).1 (B.pair_mark_low _ _ h l))
  have d := (a.map (· + B.low j n)).d2_le_of_le (b.marks.map (· + B.low j n)) (.of_forall fun ω => d2_mark_low B h l (A.strength_mem ω) _ _)
  rw [R.average_add (B.disjoint_low j n) b (.const _) (fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _) fun _ => B.from_low j n,
    b.const_neutral (B.neutral_low j n), e, Flag.one_smul, one_mul] at d
  rw [B.gal_thin, B.gal_thin]
  exact (d2_triangle ..).trans (add_le_add ((d2_comm ..).trans_le c) d)

end GaussianFoundations.Motives.Boxes
end
end

-- SlidingFunctions/Digits/Marks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory Filter Topology
export GaussianFoundations.Motives.Boxes (gauss4 gauss4_nonneg)
variable {L : Lin} [World L] {ℓ r s j n N a : ℕ} [Fact ℓ.Prime] {α : Type} {b b' : Fin s → ℤ_[ℓ]} {δ δ' : Controls ℓ → UnitAddCircle} {ε : ℝ}

theorem exists_solve {ι : Type} [Fintype ι] {b : ι → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) :
    ∃ a : ℕ, ∀ w : ι → ℤ_[ℓ], ∃ v, ∀ i, b i ⬝ᵥ v = ℓ ^ a * w i := by
  classical
  have li : LinearIndependent ℚ_[ℓ] (Matrix.of fun i j => (b i j : ℚ_[ℓ])).row := (LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1
    (h.map_injOn ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _) Subtype.val_injective.comp_left.injOn)
  obtain ⟨B, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq (li.rank_matrix.trans (by simp))
  obtain ⟨⟨d, p⟩, q⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) fun i : _ × _ => B i.1 i.2
  choose V q using q
  have E : Matrix.of b * Matrix.of V.curry = d • 1 := by
    apply Matrix.ext; intro i k; apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]
    have q i : (V i : ℚ_[ℓ]) = d * B i.1 i.2 := q i
    by_cases n : i = k <;> simpa [-mul_eq_zero, Matrix.mul_apply, Matrix.one_apply, q, Finset.mul_sum, n, mul_left_comm] using congr((d : ℚ_[ℓ]) * $e i k)
  obtain ⟨u, k⟩ : d ∣ ℓ ^ d.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero p)]; exact Units.mul_left_dvd.2 dvd_rfl
  refine ⟨d.valuation, fun w => ⟨Matrix.of V.curry *ᵥ u • w, fun i => show (Matrix.of b *ᵥ _) i = _ from ?_⟩⟩
  rw [mulVec_mulVec, E, smul_mulVec, k]; simp [mul_assoc]

structure Ample (N n : ℕ) (b : Fin s → ℤ_[ℓ]) : Prop where
  pos : 0 < N
  solve : ∃ v, fracPow n (b ⬝ᵥ v) = ↑((ℓ : ℝ) ^ N)⁻¹

namespace Ample

theorem of_eq {v} (e : b ⬝ᵥ v = ℓ ^ a) (p : 0 < N) (l : N + a ≤ n) : Ample N n b := by
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  refine ⟨p, (ℓ : ℤ_[ℓ]) ^ m • v, ?_⟩
  simpa [e, add_assoc, pow_add, mul_comm] using (fracPow_pow_mul (m := a + m) _).trans (fracPow_natCast (ℓ := ℓ) (n := N) 1)

theorem mono (h : Ample N j b) (l : j ≤ n) : Ample N n b := by
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  obtain ⟨v, e⟩ := h.2
  exact ⟨h.1, (ℓ : ℤ_[ℓ]) ^ m • v, by simpa [fracPow_pow_mul]⟩

theorem vecMul (h : Ample N n b) (g : GL (Fin s) ℤ_[ℓ]) : Ample N n (b ᵥ* g.1) :=
  let ⟨v, e⟩ := h.2; ⟨h.1, g⁻¹.1 *ᵥ v, by rwa [← dotProduct_mulVec, mulVec_mulVec, g.mul_inv, one_mulVec]⟩

theorem variesOn_add (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} {f} (d : DependsOn k (↑(block r s 0 j))ᶜ) (F : Finitary f)
    (d' : DependsOn f (↑(block r s 0 j))ᶜ) : VariesOn N k fun x => coefficient r n b x + f x := by
  obtain ⟨v, e⟩ := h.2
  refine ⟨h.1, ((finitary_coefficient r n b).pair F).map fun v => v.1 + v.2, (push r j fun _ => v)⁻¹, fun x => ?_⟩
  have q i := push_apply (r := r) (n := j) (e := fun _ => v) x (i := i)
  have := dependsOn_coefficient_sub (r := r) (b := b) l fun i m => q i (Finset.disjoint_left.1 (disjoint_block (by simp)) m)
  simp only [coefficient_push (.const v), e] at this
  exact ⟨d q, by rw [← pull, d' q]; grind⟩

theorem variesOn (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} (d : DependsOn k (↑(block r s 0 j))ᶜ) : VariesOn N k (coefficient r n b) := by
  simpa using h.variesOn_add l d (.const 0) fun _ _ _ => rfl

theorem variesOn_shift (h : Ample N j b) (l : j ≤ n) {k : State ℓ → α} (d : DependsOn k (↑(block r s 0 j))ᶜ) (F : Finitary δ) :
    VariesOn N k fun x => coefficient r n b x + δ (x ∘ .inr) :=
  h.variesOn_add l d F.controls ((dependsOn_inr δ).mono (by simp [subset_def]))

theorem isVariable (h : Ample N n b) (F : Finitary δ) : IsVariable N fun x => coefficient r n b x + δ (x ∘ .inr) :=
  h.variesOn_shift le_rfl (fun _ _ _ => rfl) F

end Ample

namespace Lead
variable {R : Digits L ℓ} (c : Lead R)

theorem neutral_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).In (Neutral ·) := c.neutral _ _
@[simp] theorem mean_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).mean = 0 := c.mean_eq ..
theorem norm_mark_le (N n) (b : Fin s → ℤ_[ℓ]) (δ) : ‖c.mark N n b δ‖ ≤ 1 := c.norm_le ..

omit [Fact ℓ.Prime] in
theorem momentLE_smul (N x) {t : ℝ} (p : 0 ≤ t) : (t • c.flag N x).MomentLE (t ^ 4 * gauss4) := by
  rw [MomentLE, smul_eq _ p, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  refine (c.moment N x (Boxes.isYoung_four.mul t)).trans ?_
  simp only [mul_pow, ENNReal.ofReal_mul (pow_nonneg p 4), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Boxes.lintegral_gauss4]; simp

theorem momentLE_mark (N n) (b : Fin s → ℤ_[ℓ]) (δ) : (c.mark N n b δ).MomentLE gauss4 := by
  simpa [mark] using c.momentLE_smul N _ zero_le_one

theorem on_mark (N n) (b : Fin s → ℤ_[ℓ]) {S} (d : DependsOn δ S) : (c.mark N n b δ).In (On (R.site '' (block 0 s 0 n ∪ .inr '' S)) ·) :=
  c.on N (dependsOn_map (dependsOn_union (dependsOn_coefficient 0 n b) (dependsOn_controls d)) fun v => v.1 + v.2)

theorem mark_congr (h : residue n b = residue n b') : c.mark N n b δ = c.mark N n b' δ := by simp [mark, coefficient_congr h]

theorem pair_mark_nonneg (h : Ample N j b) (l : j ≤ n) (F : Finitary δ) {k : State ℓ → α} {m} (r : Reads k m)
    (d : DependsOn k (↑(block 0 s 0 j))ᶜ) : 0 ≤ pair (c.mark N n b δ) (R.flag k) := c.pair_nonneg r (h.variesOn_shift l d F)

theorem digit_lemma1 {γ} (h : ∀ x, coefficient 0 n b (pull γ x) + δ (pull γ x ∘ .inr) = coefficient 0 j b' x + δ' (x ∘ .inr)) :
    R.gate γ • c.mark N n b δ = c.mark N j b' δ' := by simp only [mark, digits_lemma1, h]

theorem push_mark {e : Controls ℓ → Fin s → ℤ_[ℓ]} (h : Finitary e) :
    R.gate (push 0 n e) • c.mark N n b δ = c.mark N n b fun u => δ u + fracPow n (b ⬝ᵥ e u) :=
  c.digit_lemma1 fun x => by rw [coefficient_push h, push_inr]; abel

theorem push_mark_ne (e : Controls ℓ → Fin s → ℤ_[ℓ]) (h : r ≠ 0) : R.gate (push r j e) • c.mark N n b δ = c.mark N n b δ :=
  c.digit_lemma1 (by simp [coefficient_push_ne h.symm])

theorem linear_mark (g : GL (Fin s) ℤ_[ℓ]) : R.gate (linear 0 n g) • c.mark N n b δ = c.mark N n (b ᵥ* g⁻¹.1) δ :=
  c.digit_lemma1 fun x => by rw [coefficient_linear, linear_inr]

theorem control_mark (γ) : R.gate (control γ) • c.mark N n b δ = c.mark N n b fun u => δ (pull γ u) := c.digit_lemma1 (by simp)

theorem d2_mark_le (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ') (e : ∀ u, dist (δ u) (δ' u) ≤ ε) :
    d2 (c.mark N n b δ) (c.mark N n b δ') ≤ c.C * (ℓ ^ N * ε) ^ (3⁻¹ : ℝ) :=
  c.d2_le (h.isVariable F) (h.isVariable F') fun x => by simpa [NeZero.ne] using e _

theorem exists_d2_mark_le (N) (p : 0 < ε) : ∃ η > 0, ∀ {s n} {b : Fin s → ℤ_[ℓ]} {δ δ'}, Ample N n b → Finitary δ → Finitary δ' →
    (∀ u, dist (δ u) (δ' u) ≤ η) → d2 (c.mark N n b δ) (c.mark N n b δ') ≤ ε := by
  have := c.C_pos; have := NeZero.pos ℓ
  refine ⟨(ε / c.C) ^ (3 : ℝ) / ℓ ^ N, by positivity, fun h F F' e => (c.d2_mark_le h F F' e).trans_eq ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.rpow_rpow_inv (by positivity) three_ne_zero, mul_div_cancel₀ _ c.C_pos.ne']

theorem d2_mark_le_of_rare (h : Ample N n b) (F : Finitary δ) (F' : Finitary δ') {E : Set (Controls ℓ)} (rare : unif.real E ≤ ε)
    (e : ∀ u ∉ E, dist (δ u) (δ' u) ≤ ((ℓ : ℝ) ^ N)⁻¹) : d2 (c.mark N n b δ) (c.mark N n b δ') ≤ 2 * √ε + (2 * c.C + 4) / √N :=
  c.d2_le_of_rare (h.isVariable F) (h.isVariable F') ((unif_controls ((F.pair F').map fun v => ¬dist v.1 v.2 ≤ ((ℓ : ℝ) ^ N)⁻¹)).trans_le
    (le_trans (measureReal_mono fun u => not_imp_comm.1 (e u)) rare)) (by simp)

variable {Ω : Type*} {K : Finset ℕ}

theorem converges_mark {l : Filter Ω} {B : Ω → Fin s → ℤ_[ℓ]} {Δ : Ω → Controls ℓ → UnitAddCircle} (h : Ample N n b)
    (e : ∀ᶠ i in l, residue n (B i) = residue n b) (d : DependsOn δ K) (d' : ∀ i, DependsOn (Δ i) K) (t : ∀ u, Tendsto (Δ · u) l (𝓝 (δ u))) :
    Converges (fun i => c.mark N n (B i) (Δ i)) l (c.mark N n b δ) := converges_iff_eventually.2 fun ε p => by
  obtain ⟨η, q, H⟩ := c.exists_d2_mark_le N (half_pos p)
  filter_upwards [e, eventually_all.2 fun z => Metric.tendsto_nhds.1 (t (updateFinset 0 K z)) η q] with i e k
  rw [c.mark_congr e]
  refine (H h ⟨K, d' i⟩ ⟨K, d⟩ fun u => ?_).trans_lt (half_lt_self p)
  have := restrict_eq_iff_eqOn.1 (restrict_update 0 (K.restrict u))
  exact d this ▸ d' i this ▸ (k _).le

theorem measurable_mark [MeasurableSpace Ω] {b : Ω → Fin s → ℤ_[ℓ]} {δ : Ω → Controls ℓ → UnitAddCircle} (h : ∀ ω, Ample N n (b ω))
    (m : Measurable fun ω => residue n (b ω)) (d : ∀ ω, DependsOn (δ ω) K) (m' : ∀ u, Measurable (δ · u)) :
    StronglyMeasurable fun ω => Sq.mk (c.mark N n (b ω) (δ ω)) := by
  let f ω := (residue n (b ω), fun z => δ ω (updateFinset 0 K z))
  have e (v : range f) := apply_rangeSplitting f v
  have q ω u : δ ω u = (f ω).2 (K.restrict u) := (d ω (restrict_eq_iff_eqOn.1 (restrict_update 0 _))).symm
  have C : Continuous fun v => Sq.mk (c.mark N n (b (rangeSplitting f v)) (δ (rangeSplitting f v))) := continuous_iff_continuousAt.2 fun v => by
    refine (c.converges_mark (h _) ?_ (d _) (fun _ => d _) fun u => ?_).sq
    · change ∀ᶠ w in _, (f _).1 = (f _).1
      simpa only [e, nhds_discrete, tendsto_pure] using continuous_subtype_val.fst.tendsto v
    · simp only [q, e]; exact Continuous.tendsto (by fun_prop) v
  have M : Measurable f := m.prodMk (measurable_pi_iff.2 fun _ => m' _)
  convert C.comp_stronglyMeasurable (f := rangeFactorization f) M.subtype_mk.stronglyMeasurable using 3 with ω
  refine (c.mark_congr (congrArg Prod.fst (e (rangeFactorization f ω))).symm).trans ?_
  congr 1; ext u; rw [q, q, e]; rfl

end GaussianFoundations.SlidingFunctions.Lead
end
end

-- Integers/Curves.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Probe
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow}

theorem Cover.exists_generator [LowTwists] [Theory] [HasCopies L] (N : Cover Θ Z) :
    ∃ A : L.Sub Unit, N.field A ∧ FiniteHeight (N.act · A) ∧ Function.Injective (N.act · A) ∧ fieldOf (N.act · A) = N.field := by
  obtain ⟨A, a, ⟨C, h⟩, inj⟩ := N.exists_primitive
  obtain ⟨C', k⟩ := Θ.ht_le
  obtain ⟨π, i⟩ := exists_indep A (Θ.A 0)
  have t := N.le (Θ.mem 0)
  have m := N.field.inf a (N.field.perm_mem π t)
  have ne : A ≠ ⊥ := by rintro rfl; simpa using congrArg Z.pos (@inj (Z.real 1) 1 (by simp))
  have ne' : Θ.A 0 ≠ ⊥ := fun e => one_ne_zero (N.injective_theta (by simpa [e] using (N.act_theta (Z.real 1) 0).symm))
  have both {F : SubField L} (h : F (A ⊓ perm π (Θ.A 0))) : F A ∧ F (Θ.A 0) :=
    have c : F.toClass.IsCopyClosedClass := ⟨F.closed, F.perm_mem⟩
    ⟨c.of_inf_pow i (by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]) (by simpa), (F.perm_iff π).1 (c.of_inf_pow i.symm ne (by simpa [inf_comm]))⟩
  have inj : Function.Injective (N.act · (A ⊓ perm π (Θ.A 0))) := fun u u' e => inj (both (F := agree (N.act u) (N.act u')) ⟨⟨m, m⟩, e⟩).1.2
  refine ⟨_, m, ⟨C + C', fun u => ?_⟩, inj, N.fieldOf_eq m inj (fieldOf_le.2 ⟨constants_le_fieldOf _, fun s => ?_⟩)⟩
  · have b := Invariant.bdl_perm π (k (Z.pos u)).1
    simp only [PHom.map_inf _ a (N.field.perm_mem π t), PartialFieldEmb.map_perm _ _ t, N.act_theta, zero_add, add_mul]
    exact ⟨Bdl.inf (h u).1 b, (ht_inf_le (h u).1 b).trans (add_le_add (h u).2 ((Invariant.ht_perm π (k _).1).trans_le (k _).2))⟩
  · simpa [N.act_theta] using (both (F := into (N.act (Z.real s)) _) ⟨m, fieldOf_self (N.act · _) (Z.real s)⟩).2.2

variable [PrimeNumbers]

theorem Theta.exists_rich_extension₂ (Θ : Theta L) (s : (Neutral : Class L).HasSwaps) : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (b : Bounds .line),
    φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧ b.Lipschitz ∧ Rich b Neutral fun t => φ (Θ.A (Flow.line.pos t)) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  obtain ⟨b, f, l, ⟨W⟩⟩ := Θ.code.exists_windows
  exact ⟨L', _, Λ.emb, b, Λ.keeps, Λ.hasSwaps_neutral fun _ => s, l Θ.lipschitz, W.rich f ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _⟩

variable [RichFamilyGivesCurve]

instance : ThetaIsCurve where
  out Θ s := by
    obtain ⟨L₁, _, φ, b, keeps, s, -, rich⟩ := Θ.exists_rich_extension₂ s
    obtain ⟨L₂, _, ψ, keeps', k, h⟩ := RichFamilyGivesCurve.out rich (Θ.map φ.weak).faithful.injective fun u _ g z _ n => (Θ.map φ.weak).code.rk_translate g z n u
    obtain ⟨c, e, const, -⟩ := h
    exact ⟨L₂, _, _, _, ψ.comp φ, c, keeps'.comp keeps, k s, congrFun e, fun _ _ _ n => const (φ.neutral_iff.2 n)⟩

instance [LowTwists] [Theory] [ThetaPeriods] [CodeSymmetries] [CodesHaveTestExtension] : CoversAreCurves where
  fixed {L} _ _ Θ := by
    obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
    obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
    obtain ⟨⟨L₃, χ, k₃, s⟩, curves⟩ := exists_fixed s
    let j := χ.comp (ψ.comp φ)
    refine ⟨L₃, _, inferInstance, inferInstance, j, fun N => ?_⟩
    obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
    obtain ⟨θ, -, code⟩ := N.exists_classes a inj
    obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
      (eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
    obtain ⟨c, e, const⟩ := curves (rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2) (fun u u' e => inj (by simpa using e)) (sym.map rich ψ)
    have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (by simpa)
    replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
    obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
    obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
    obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
    refine ⟨⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
      ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, rfl⟩
    · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
        ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
    · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
      exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

end GaussianFoundations.Integers
end
end

