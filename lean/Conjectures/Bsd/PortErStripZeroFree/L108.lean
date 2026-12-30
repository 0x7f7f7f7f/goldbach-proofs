import Conjectures.Bsd.PortErStripZeroFree.L091
import Conjectures.Bsd.PortErStripZeroFree.L094
import Conjectures.Bsd.PortErStripZeroFree.L099
import Conjectures.Bsd.PortErStripZeroFree.L101

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Values/ReducedFlags/Flags.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Value
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Marks

section
universe u
variable {α : Type u} {β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {b : ℝ} {n : ℕ} {τ : ℕ → ℝ}

def Scaled (α : Type u) := α

instance : Lattice (Scaled α) := ‹Lattice α›
instance : BoundedOrder (Scaled α) := ‹BoundedOrder α›
instance : RankLattice (Scaled α) where
  rk X := rk (α := α) X / rk (⊤ : α)
  rk_bot := div_eq_zero_iff.2 (.inl (rk_bot (α := α)))
  rk_sup_add_inf X Y := by rw [← add_div, ← add_div]; exact congrArg (· / _) (rk_sup_add_inf (α := α) X Y)
  rk_strictMono X Y h := have l := rk_strictMono (α := α) h
    div_lt_div_of_pos_right l (((rk_nonneg (α := α) X).trans_lt l).trans_le (rk_le_top (α := α) Y))

theorem exists_quotient {N : α} (p : rk N < rk (⊤ : α)) : ∃ (β : Type u) (_ : Lattice β) (_ : BoundedOrder β) (_ : RankLattice β) (_ : CompleteSpace β)
    (f : Flag.Map α β), (∀ X, rk (f X) = exc X N / (rk (⊤ : α) - rk N)) ∧ ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y := by
  let s : Flag.Map (Between N ⊤) (Scaled (Between N ⊤)) := .ofScale id monotone_id rfl _ fun _ => div_eq_inv_mul ..
  refine ⟨_, _, _, _, inferInstance, Compl.emb.comp (s.comp (induce N ⊤)), fun X => (Compl.isEmb.rk_eq _).trans ?_, fun X Y => ?_⟩
  · change rk (induce N ⊤ X) / _ = _; simp [Between.rk_def, exc]
  · simp only [Map.comp_apply, (isQuot_induce le_top).sup X Y le_top le_top]; exact Compl.isEmb.sup (s _) (s _)

theorem exists_flag (X : ℕ → α) (τ : ℕ → ℝ) (n : ℕ) (p : 0 ≤ b) (l : ∀ k < n, τ k ≤ b) : ∃ V : Flag α, V.LawSupportedIn (Icc (-b) b) ∧
    ∀ t, V t = if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X := by
  let Y (t : ℝ) := if t ≤ -b then ⊤ else ((Finset.range n).filter (t ≤ τ ·)).sup X
  have bot (t) (k : b < t) : Y t = ⊥ := (ite_eq_right (by linarith)).trans (by simp; intro i u v; linarith [l i u])
  have anti : Antitone Y := fun s t k => by
    simp only [Y]; split_ifs; exacts [le_rfl, by linarith, le_top, Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ => k.trans)]
  refine ⟨ofSteps Y (.of_bounded anti (ite_eq_left le_rfl) (bot _ (lt_add_one b))) fun t => tendsto_const_nhds.congr' ?_, lawSupportedIn_Icc_iff.2 ⟨ite_eq_left le_rfl, bot⟩, fun _ => rfl⟩
  have e (c : ℝ) : ∀ᶠ s in 𝓝[<] t, s ≤ c ↔ t ≤ c := (le_or_gt t c).elim
    (fun k => eventually_nhdsWithin_of_forall fun s m => iff_of_true (m.le.trans k) k) fun k => mem_of_superset (Ioo_mem_nhdsLT k) fun s m => iff_of_false m.1.not_ge k.not_ge
  filter_upwards [e (-b), (Finset.range n).eventually_all.2 fun k _ => e (τ k)] with s u v
  simp only [Y, u, Finset.filter_congr v]

def centre (y : Flag α) : Flag α := y.shift (-y.mean)

theorem centre_eq {y : Flag α} (h : y.mean = 0) : centre y = y := by simp [centre, h]

structure Grid (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < b
  one_le : (1 : ℝ) ≤ n
  mem (k : ℕ) : τ k ∈ Icc (-b - 2 * b / n + k * (2 * b / n)) (-b + k * (2 * b / n))

theorem Grid.le (g : Grid b n τ) (k) (l : k < n) : τ k ≤ b := by
  have := g.pos; have := g.one_le; grw [(g.mem k).2, l]; field_simp; norm_num

theorem Grid.covariance (g : Grid b n τ) (h : rk (⊤ : α) = 1) {y z : Flag α} (s : y.LawSupportedIn (Icc (-b) b)) (t : z.LawSupportedIn (Icc (-b) b)) :
    |pair (centre y) (centre z) - (2 * b / n) ^ 2 * ∑ k ∈ .range n ×ˢ .range n, (rk (y (τ k.1) ⊓ z (τ k.2)) - rk (y (τ k.1)) * rk (z (τ k.2)))| ≤
      32 * (b ^ 2 / n) := by
  have := g.pos; have := g.one_le; have m := g.mem
  have p : 0 ≤ 2 * b / n := by positivity
  have e : n * (2 * b / n) = 2 * b := by field_simp
  have l : 2 * b / n ≤ 2 * b := div_le_self (by positivity) this
  rw [show 32 * (b ^ 2 / n) = 16 * b * (2 * b / n) by ring]
  generalize 2 * b / n = δ at *
  have r (y : Flag α) : Rounds δ (-b - y.mean) δ (centre y) fun k => y (τ k) := fun k => by
    simp only [centre, shift_apply]; constructor <;> apply y.antitone <;> linarith [(m k).1, (m k).2]
  have c {y : Flag α} (s : y.LawSupportedIn (Icc (-b) b)) : (centre y).LawSupportedIn (Icc (-b - y.mean) (-b - y.mean + n * δ)) :=
    s.comp (.add _) measurableSet_Icc fun _ k => ⟨by linarith [k.1], by linarith [k.2]⟩
  have o (y : Flag α) : (centre y).mean = 0 := by simp [centre, h]
  have u := (r y).mean h p p (c s); have v := (r z).mean h p p (c t); have w := (r y).pair h (r z) p p p (c s) (c t) (o y) (o z)
  have i := s.mean_mem; have j := t.mean_mem
  simp only [o, h, one_mul, mem_Icc] at u v w i j
  rw [Finset.sum_sub_distrib, Finset.sum_product' (f := fun k l => rk (y (τ k)) * rk (z (τ l))), ← Finset.sum_mul_sum, abs_le]
  have x₁ := mul_le_mul u.1 v.1 (by linarith) (by linarith); have x₂ := mul_le_mul u.2 v.2 (by linarith) (by linarith)
  constructor <;> linarith [mul_le_mul_of_nonneg_left (add_le_add i.2 j.2) p, mul_le_mul_of_nonneg_left l p]

structure Like (b : ℝ) (n : ℕ) (τ : ℕ → ℝ) (F : Flag α) (U : Flag β) : Prop where
  left : F.LawSupportedIn (Icc (-b) b)
  right : U.LawSupportedIn (Icc (-b) b)
  mean : U.mean = 0
  near : ∀ k < n, |rk (F (τ k)) - rk (U (τ k))| ≤ (n : ℝ)⁻¹

variable (g : Grid b n τ) (hα : rk (⊤ : α) = 1) (hβ : rk (⊤ : β) = 1) {F G : Flag α} {U V : Flag β}
include g hα hβ

private theorem Grid.cov_le (s : F.LawSupportedIn (Icc (-b) b)) (t : G.LawSupportedIn (Icc (-b) b)) (s' : U.LawSupportedIn (Icc (-b) b)) (t' : V.LawSupportedIn (Icc (-b) b))
    (u : ∀ k < n, |rk (F (τ k)) - rk (U (τ k))| ≤ (n : ℝ)⁻¹) (v : ∀ k < n, |rk (G (τ k)) - rk (V (τ k))| ≤ (n : ℝ)⁻¹)
    (w : ∀ k < n, ∀ l < n, rk (F (τ k) ⊔ G (τ l)) ≤ rk (U (τ k) ⊔ V (τ l)) + (n : ℝ)⁻¹) :
    pair (centre U) (centre V) ≤ pair (centre F) (centre G) + 76 * (b ^ 2 / n) := by
  have := g.one_le
  have x := (abs_le.1 (g.covariance hα s t)).1; have y := sub_le_iff_le_add.1 (le_of_abs_le (g.covariance hβ s' t'))
  have : (2 * b / n) ^ 2 * ∑ _ ∈ Finset.range n ×ˢ Finset.range n, 3 * (n : ℝ)⁻¹ = 12 * (b ^ 2 / n) := by simp; field_simp; ring
  suffices z : ∀ k ∈ Finset.range n ×ˢ Finset.range n, rk (U (τ k.1) ⊓ V (τ k.2)) - rk (U (τ k.1)) * rk (V (τ k.2)) ≤
      rk (F (τ k.1) ⊓ G (τ k.2)) - rk (F (τ k.1)) * rk (G (τ k.2)) + 3 * (n : ℝ)⁻¹ by
    grw [Finset.sum_le_sum z, Finset.sum_add_distrib] at y; linarith
  · intro ⟨k, l⟩ m
    simp only [Finset.mem_product, Finset.mem_range] at m ⊢
    have e : 0 ≤ (n : ℝ)⁻¹ := by positivity
    linarith [rk_sup_add_inf (F (τ k)) (G (τ l)), rk_sup_add_inf (U (τ k)) (V (τ l)), w k m.1 l m.2, mul_nonneg e (rk_nonneg (G (τ l))),
      mul_le_mul_of_nonneg_left (abs_le.1 (u k m.1)).1 (sub_nonneg.2 ((rk_le_top (G (τ l))).trans hα.le)), mul_nonneg e (rk_nonneg (U (τ k))),
      mul_le_mul_of_nonneg_left (abs_le.1 (v l m.2)).1 (sub_nonneg.2 ((rk_le_top (U (τ k))).trans hβ.le))]

theorem Grid.norm_le (u : Like b n τ F U) : ‖centre F‖ ^ 2 ≤ ‖U‖ ^ 2 + 76 * (b ^ 2 / n) := by
  have e (k) (l : k < n) := (abs_sub_comm ..).trans_le (u.near k l)
  simpa [centre_eq u.mean] using g.cov_le hβ hα u.right u.right u.left u.left e e fun k i l j => by
    obtain h | h := le_total (τ k) (τ l) <;> simp [F.step_le h, U.step_le h] <;> linarith [le_of_abs_le (e k i), le_of_abs_le (e l j)]

theorem Grid.closer (u : Like b n τ F U) (v : Like b n τ G V) (w : ∀ k < n, ∀ l < n, rk (F (τ k) ⊔ G (τ l)) ≤ rk (U (τ k) ⊔ V (τ l)) + (n : ℝ)⁻¹) :
    pair U V ≤ pair (centre F) (centre G) + 76 * (b ^ 2 / n) ∧ d2 (centre F) (centre G) ^ 2 ≤ d2 U V ^ 2 + 304 * (b ^ 2 / n) := by
  have := g.cov_le hα hβ u.left v.left u.right v.right u.near v.near w
  rw [centre_eq u.mean, centre_eq v.mean] at this
  exact ⟨this, by simp only [d2_sq]; linarith [g.norm_le hα hβ u, g.norm_le hα hβ v]⟩

end

variable {L : Lin} [World L]

theorem exists_pairing {S T : Set Site} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) {C : ℝ} (Λ : L.SubspaceFlag → ℝ) (zero : Λ 0 = 0)
    (h : ∀ y z : L.SubspaceFlag, y.In (Neutral ·) → z.In (Neutral ·) → y.In (On Tᶜ ·) → z.In (On Tᶜ ·) → Λ y - Λ z ≤ C * d2 y z ∧ Λ y + Λ z ≤ Λ (y + z)) :
    ∃ Λ', IsPairing C Λ' ∧ ∀ y : L.SubspaceFlag, y.In (On S ·) → Λ' y = Λ y := by
  choose U c o using exists_sites (L := L)
  choose g fix off using fun F : Finset L.SubspaceFlag => exists_copy s ((F.countable_toSet.biUnion fun y _ => c y).mono sdiff_subset) t disjoint_sdiff_right
  let f (F) (y : L.SubspaceFlag) := y.map (.ofEmb (perm (g F)))
  let l := Ultrafilter.of (atTop : Filter (Finset L.SubspaceFlag))
  have ev (y) : ∀ᶠ F in l, (f F y).In (On Tᶜ ·) := ((eventually_mem_finset y).filter_mono (Ultrafilter.of_le _)).mono fun F m τ =>
    On.mono (On.image (o y τ) (g F)) <| image_subset_iff.2 fun x i j => by
      by_cases k : x ∈ S
      exacts [disjoint_left.1 d k (fix F x k ▸ j), disjoint_left.1 (off F) j ⟨x, ⟨mem_biUnion m i, k⟩, rfl⟩]
  have key {y z : L.SubspaceFlag} (a : y.In (Neutral ·)) (b : z.In (Neutral ·)) :
      ∀ᶠ F in l, Λ (f F y) - Λ (f F z) ≤ C * d2 y z ∧ Λ (f F y) + Λ (f F z) ≤ Λ (f F (y + z)) := by
    filter_upwards [ev y, ev z] with F i j
    simpa only [f, (Map.isEmb_ofEmb _).d2, (Map.isEmb_ofEmb _).map_add] using h (f F y) (f F z) (fun τ => (neutral_perm _).2 (a τ)) (fun τ => (neutral_perm _).2 (b τ)) i j
  obtain ⟨Λ', lim⟩ : ∃ Λ' : L.SubspaceFlag → ℝ, ∀ y c, Tendsto (fun F => Λ (f F y)) l (𝓝 c) → Λ' y = c :=
    ⟨fun y => limUnder l fun F => Λ (f F y), fun _ _ k => k.limUnder_eq⟩
  have same (y : L.SubspaceFlag) (o : y.In (On S ·)) : Λ' y = Λ y := lim _ _ <| by
    simp [fun F => show f F y = y from Flag.ext fun τ => On.fixed (o τ) (fix F)]
  replace lim {y : L.SubspaceFlag} (a : y.In (Neutral ·)) : Tendsto (fun F => Λ (f F y)) l (𝓝 (Λ' y)) := by
    have z : (0 : L.SubspaceFlag).In (Neutral ·) := (isLat_class _).zero
    obtain ⟨c, -, k⟩ := (isCompact_Icc (a := -(C * d2 0 y)) (b := C * d2 y 0)).ultrafilter_le_nhds' (l.map fun F => Λ (f F y))
      (((key a z).and (key z a)).mono fun F k => by simp only [f, Flag.map_zero, zero] at k ⊢; constructor <;> linarith [k.1.1, k.2.1])
    rw [lim y c k]; exact k
  exact ⟨Λ', ⟨(same 0 (isLat_class _).zero).trans zero, fun a b => le_of_tendsto ((lim a).sub (lim b)) ((key a b).mono fun _ => And.left),
    fun {y z} a b => le_of_tendsto_of_tendsto ((lim a).add (lim b)) (lim (y := y + z) (a.add b (isLat_class _) (closed_neutral Unit)))
      ((key a b).mono fun _ => And.right)⟩, same⟩

open RampLaws
variable [Sheaves L] [Places L] {a N : ℝ}

theorem ramps_le (v : L.Place) (p : 0 < N) (q : 0 < a) (y z : L.SubspaceFlag) :
    response v a y z ≤ pair (hat v N y) (hat v N z) + N / a * ‖z‖ ∧ d2 (hat v N y) (hat v N z) ≤ rampDist v a y z + N / a := by
  have key : ∀ᶠ n : ℕ in atTop, pair (rampFlag v (n * N) a y) (hat v (n * N) z) ≤ pair (rampFlag v N a y) (hat v N z) ∧
      d2 (rampFlag v N a y) (rampFlag v N a z) ≤ d2 (rampFlag v (n * N) a y) (rampFlag v (n * N) a z) := (eventually_gt_atTop 0).mono fun n k => by
    have h (i : Fin n) : IsLayer (n * N) (i * N) N := ⟨by positivity, p, by rw [← add_one_mul]; gcongr; exact_mod_cast i.2⟩
    have r : 0 < n * N := by positivity
    have g : Grades .univ (fun _ => N / (n * N)) fun i => layerMap v (h i) := ⟨fun _ => by positivity, fun X => by
      simp only [(isQuot_layerMap v _).rk_eq]
      simpa [add_one_mul, twistAt_eq_top r, twistAt_eq_bot r, Finset.sum_range] using
        Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ twistAt v (n * N) (i * N))) n⟩
    have e (c : ℝ) : ∑ _ : Fin n, N / (n * N) * c = c := by simp; field_simp
    have x := g.pair_le (rampFlag v _ a y) (hat v _ z); have m := g.mean (rampFlag v _ a y); have d := g.d2_sq_le (rampFlag v _ a y) (rampFlag v _ a z)
    simp only [map_layerMap_ramp_eq_shift q, map_layerMap, pair_shift_left, mean_shift, d2_shift, mul_add, Finset.sum_add_distrib, e, mean_ramp_eq_mean p q, mean_ramp_eq_mean r q] at x m d
    simp only [← mul_assoc, ← Finset.sum_mul] at x
    exact ⟨by simp at m; simpa [m] using x, le_of_sq_le_sq d (by simp)⟩
  have t : Tendsto (fun n : ℕ => n * N) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const p
  have t₁ := (tendsto_rampPairing v a y z).comp t; have t₂ := (tendsto_rampDist v a y z).comp t
  rw [unit_eq q] at t₁ t₂
  have x := le_of_tendsto t₁ (key.mono fun _ => And.left); have d := ge_of_tendsto t₂ (key.mono fun _ => And.right)
  have near (y : L.SubspaceFlag) : d2 (rampFlag v N a y) (hat v N y) ≤ N / a / 2 := by
    rw [rampFlag, add_comm, d2_add_self, div_div, mul_comm]
    exact sqrt_le_iff.2 ⟨by positivity, (integral_mono_ae (Flag.integrable_sq _) (integrable_const ((N / (2 * a)) ^ 2))
      (Eventually.mono (lawSupportedIn_base p q) fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩
  constructor
  · have := z.norm_nonneg; have k := le_of_abs_le (abs_pair_sub_le (rampFlag v N a y) (hat v N y) (hat v N z))
    grw [norm_hat, near, half_le_self (div_pos p q).le] at k; linarith
  · linarith [near y, near z, d2_triangle (hat v N y) (rampFlag v N a y) (hat v N z), d2_triangle (rampFlag v N a y) (rampFlag v N a z) (hat v N z),
      d2_comm (hat v N y) (rampFlag v N a y)]

theorem eventually_le_rampPairing_of_small_defect (v : L.Place) (p : 0 < N) {b ε : ℝ} (q : 0 < b) (e : 0 < ε) {y z : L.SubspaceFlag} (s : y.LawSupportedIn (Icc (-b) b))
    (t : z.LawSupportedIn (Icc (-b) b)) : ∀ᶠ a in 𝓝[>] 0, pair (hat v N y) (hat v N z) ≤ response v a y z + ε := by
  have u : ∀ᶠ a in 𝓝 (0 : ℝ), 6 * a * b < N := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have w : ∀ᶠ a in 𝓝 (0 : ℝ), 576 * a * b ^ 3 / N < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [nhdsWithin_le_nhds (u.and w), self_mem_nhdsWithin] with a k l
  have := le_of_abs_le (abs_sub_midRampPairing (v := v) l q s s t k.1.le)
  simp only [mid_self, midRampPairing_self] at this
  linarith [k.2, pair_base (v := v) p l z, show _ ≤ pair (rampFlag v N a y) _ from le_pair_add_left (base v N a) (hat v N y) (hat v N z)]

end GaussianFoundations.SlidingFunctions.Cells.Value
end
end

-- SlidingFunctions/Averages/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}

theorem dist_le {w s m m'} (h : Loaded w s m) (k : BddFlags m') : dist (average D w s m) (average D w s m') ≤ ∫ ω, dist (m ω) (m' ω) ∂loads D w := by
  simp only [RampLaws.dist_eq_excess]
  rw [integral_add (bddReal_excess h.marks k (.const 0)).integrable (bddReal_excess k h.marks (.const 0)).integrable]
  simpa using add_le_add (excess_le D h k (.const 0)) (excess_le D (h.of_marks k) h.marks (.const 0))

theorem frobenius (T : Frobenius D Z) : T.Calculus where
  avg_eq h t z := avg_eq T h t z
  sqMeasurable_avg := sqMeasurable_avg T
  avg_smul := avg_smul T
  d2_avg_le := d2_avg_le T
  d2_avg_move := d2_avg_move T
  lintegral_avg_le := lintegral_avg_le T
  momentLE_avg := momentLE_avg T
  avg_levels_mem_Icc := avg_levels_mem_Icc T
  norm_avg_le := norm_avg_le T
  lipschitz_avg := lipschitz_avg T
  mean_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _, mean_eq D (s.loaded h.1 t)]
  bundle_avg h t z τ := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact (isSteps D (s.loaded h.1 t) τ).1
  avg_aut h t z τ := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg (h.aut τ)]
    exact map_eq D (s.loaded h.1 t) (Aut.isEmb τ).toIsSpec (MulAction.surjective τ) (fun _ => Aut.bundle_smul_iff₂ τ) (fun _ => Aut.ht_smul τ) fun v a => rampPairing_aut v a τ
  avg_perm h t z g := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg (h.map (Map.isEmb_ofEmb (perm g)).d2_le (by simp)), perm_eq D (s.loaded h.1 t)]
  on_avg h t z o := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact on_of D (s.loaded h.1 t) fun _ => o _
  avg_flat h t z c k i e := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h]; exact flat D (s.loaded h.1 t) c (fun _ => k _) i fun x j => by rw [e x j, s.total _]
  dist_avg_le h k t z := (exists_sees T h.norm k.norm z).elim fun w s => by rw [s.avg h, s.avg k, s.total _]; exact dist_le (s.loaded h.1 t) (k.1.comp (T.measurable_θ.mul measurable_const))
  height_avg_le h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _]; exact height_le D (s.loaded h.1 t)
  le_pair_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.total _]; exact le_pair D (s.loaded h.1 t)
  resp_le h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.resp _]; exact gain_le D (s.loaded h.1 t)
  resp_avg h t z := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h, s.resp _]; exact (gain_average D (s.loaded h.1 t)).2
  avg_rise {m m'} h k t z := (exists_sees T h.norm k.norm z).elim fun w s => by
    rw [s.avg h, s.avg k, s.resp m, s.resp m', s.total _]
    exact ⟨le_rise D (s.loaded h.1 t) (k.1.comp (T.measurable_θ.mul measurable_const)), (rise_le D (s.loaded h.1 t) (k.1.comp (T.measurable_θ.mul measurable_const))).trans (sub_le_self _ (sq_nonneg _))⟩
  d2_avg_unit_sq {m t t'} h z l := (exists_sees T h.norm .zero z).elim fun w s => by
    rw [s.avg h, s.avg h, d2_sq, Flag.pair_comm]
    obtain ⟨f, e⟩ := gain_average D (s.loaded h.1 t)
    have a := e.ge.trans <| le_trans (integral_mono_ae (integrable_gain D (s.loaded h.1 t) _) (integrable_gain D (s.loaded h.1 t') _) <|
      ae_loads.2 fun p n => (ae_ord_pos D p).mono fun v o => rampPairing_anti _ _ _ (by unfold markOrder; positivity) (by unfold markOrder; gcongr))
        (gain_le D (s.loaded h.1 t') f)
    rw [show ∀ x, x / exp (Z.pos z - t') = exp (t' - t) * (x / exp (Z.pos z - t)) from fun x => by simp only [exp_sub]; field_simp] at a
    linarith
  avg_bessel {ι _ m κ ϱ y U δ} h k t z p n o u cover near := (exists_sees T k .zero z).elim fun w s => by
    have θ : Measurable fun ω => T.θ ω * z⁻¹ := T.measurable_θ.mul measurable_const
    obtain ⟨f, e⟩ := gain_average D (s.loaded (k.marked h).1 t)
    have a := gain_le_bessel D (s.loaded h t) (k.1.comp θ) (fun _ => p _) (fun _ => n _) o (fun i => θ (u i)) (fun _ => cover _) (fun i _ => near i _) f
    have j (i) : ∫ ω in (fun ω => T.θ ω * z⁻¹) ⁻¹' U i, κ (T.θ ω * z⁻¹) ∂loads D w = T.total ((U i).indicator κ) z := by
      rw [s.total _, ← integral_indicator (θ (u i))]; rfl
    rw [e, ← s.avg (k.marked h), ← s.total κ] at a
    simp only [j] at a
    have : 0 ≤ δ * T.total κ z := T.total_const_mul z δ ▸ T.total_nonneg (fun ζ => by
      by_cases x : κ ζ = 0; simp [x]; exact (cover ζ x).elim fun i m => mul_nonneg ((d2_nonneg ..).trans (near i ζ m)) (p ζ)) z
    nlinarith [sqrt_nonneg (∑ i, T.total ((U i).indicator κ) z ^ 2)]
  d2_avg_add_le {m κ R} h k t z p n l := (exists_sees T h.norm k z).elim fun w s => by
    rw [s.avg h, s.avg (h.add (k.marked (.const R))), s.total _]
    exact d2_add_smul_le D (s.loaded h.1 t) n (fun _ => l _) (k.1.comp (T.measurable_θ.mul measurable_const)) (fun _ => p _) rfl
  avg_unmarked h t z n l u := (exists_sees T h.norm .zero z).elim fun w s => by rw [s.avg h]; exact unmarked_le D (s.loaded h.1 t) n (fun _ => l _) u

theorem tower (T : Tower D Z) : T.Calculus where
  tendsto_total := tendsto_total T
  tendsto_mean_total := tendsto_mean_total T
  avg_add_apart {m m' S} h k t z o o' := by
    obtain ⟨w, s⟩ := exists_sees T.1 h.norm k.norm z
    have θ : Measurable fun ω => T.θ ω * z⁻¹ := T.measurable_θ.mul measurable_const
    obtain ⟨g, a⟩ := exists_samples h.1 (loads D w) θ
    obtain ⟨g', b⟩ := exists_samples k.1 (loads D w) θ
    have M (g : SimpleFunc Z Z) : IsMarks D fun ω => g (T.θ ω * z⁻¹) :=
      ⟨fun _ => g.finite_range.subset (range_subset_iff.2 fun _ => mem_range_self _), fun p U => T.isPart p (measurable_mul_const z⁻¹ (g.measurableSet_preimage U))⟩
    have A (n) := h.1.comp (g n).measurable
    have B (n) := k.1.comp (g' n).measurable
    rw [s.avg h, s.avg k, s.avg (h.add k)]
    refine Converges.unique (.of_le (by simpa only [add_zero] using a.add b) (.of_forall fun n => ?_))
      ((Converges.of_le a (.of_forall fun n => d2_le D (s.loaded (A n) t) (h.1.comp θ))).add (.of_le b (.of_forall fun n => d2_le D (s.loaded (B n) t) (k.1.comp θ))))
    have i := (((A n).d2 h.1).comp θ).integrable (μ := loads D w)
    have j := (((B n).d2 k.1).comp θ).integrable (μ := loads D w)
    rw [← average_add_apart ⟨s.nonneg, exp_pos _, (M _).map m⟩ ((M _).map m') (fun _ => o _) fun _ => o' _, ← integral_add i j]
    exact (d2_le D (s.loaded ((A n).add (B n)) t) ((h.1.add k.1).comp θ)).trans (integral_mono_of_nonneg (.of_forall (by simp)) (i.add j) (.of_forall fun _ => d2_add_add_le ..))
  continuous_avg {m} h c ε p := by
    obtain ⟨B, b⟩ := h.bounded
    obtain ⟨ξ, s⟩ := h.support
    obtain ⟨C, l⟩ := (T.bddReal_total h.norm measurable_id').bounded
    have u : Tendsto (fun x : Z × Z => |Z.pos x.2|) (comap Z.pos atTop ×ˢ 𝓝 1) (𝓝 0) := (Z.continuous_pos.abs.tendsto' 1 0 (by simp)).comp tendsto_snd
    have t := T.tendsto_total_of_continuously (l := comap Z.pos atTop ×ˢ 𝓝 1) (f := fun (x : Z × Z) ζ => d2 (m ζ) (m (ζ * x.2))) (z := Prod.fst) (g := 0) (ξ := ξ + 1)
      (tendsto_comap.comp tendsto_fst) (fun _ => (h.d2 (h.translate _)).measurable)
      (fun _ _ => (abs_of_nonneg (d2_nonneg ..)).trans_le ((d2_le_norm_add ..).trans (add_le_add (b _) (b _))))
      ((u.eventually_le_const one_pos).mono fun x l ζ n => by have := s ζ; have := s (ζ * x.2); have := Z.pos_mul ζ x.2; rw [Ne, d2_eq_zero] at n; grind)
      (c.mono fun ζ c => by simpa using (c.tendsto.comp tendsto_snd).dist (c.tendsto.comp (f := fun x : (Z × Z) × Z => x.2 * x.1.2)
        (x := (comap Z.pos atTop ×ˢ 𝓝 1) ×ˢ 𝓝 ζ) ((tendsto_snd.mul (tendsto_snd.comp tendsto_fst)).mono_right (by rw [mul_one]))))
    obtain ⟨P, e, Q, q, k⟩ := eventually_prod_iff.1 ((t.add ((u.const_mul 2).mul_const C)).eventually_le_const (u := ε) (by simpa))
    obtain ⟨δ, d, q⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 q
    refine ⟨δ, d, e.mono fun z e t z' n => (d2_avg_move T.1 h h ..).trans (le_trans ?_ (k e (@q (z * z'⁻¹) (by simpa using (dist_mul_right z z' z'⁻¹).trans_le n))))⟩
    grw [le_of_abs_le (l z)]; simp [Frobenius.total, mul_assoc, ← sub_eq_add_neg]

instance : Averaging L := ⟨fun v a _ _ => response_add_pair_le_response_add v a, fun D => ⟨fun h => d2_le D h, dist_le, fun h => gain_le_bessel D h⟩, frobenius, tower⟩

end GaussianFoundations.SlidingFunctions.Averages
end
end

-- SlidingFunctions/Averages/RandomMarks.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory ProbabilityTheory Set Real
open Integers (PrimePlace)
variable {L : Lin} [World L] {Z : Flow} {Ω Ω' X X' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace X']
  {κ : Z → ℝ} {m : X → Z → L.SubspaceFlag}

structure RandomMarks (κ : Z → ℝ) (m : X → Z → L.SubspaceFlag) : Prop where
  confined : Confined κ
  measurable : SqMeasurable fun x : X × Z => m x.1 x.2
  le (x ζ) : ‖m x ζ‖ ≤ κ ζ

namespace RandomMarks
variable (h : RandomMarks κ m)
include h

theorem comp {g : Ω → X} (k : Measurable g) : RandomMarks κ fun x => m (g x) := ⟨h.1, h.2.comp (k.prodMap measurable_id), fun _ => h.3 _⟩
theorem bddFlags : BddFlags fun x : X × Z => m x.1 x.2 := .of_le h.2 (fun _ => h.3 ..) (h.1.1.comp measurable_snd)

theorem marked (x) : Marked (m x) := ⟨(h.bddFlags.comp (measurable_prodMk_left (x := x)) :),
  h.1.2.imp fun _ l ζ n => l ζ fun e => n (Flag.norm_eq_zero.1 (le_antisymm (e ▸ h.le x ζ) (by simp)))⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {y : X → L.SubspaceFlag}

theorem avg : BddFlags fun x => T.avg (m x) t z := ⟨T.sqMeasurable_avg h.2 h.marked measurable_const measurable_const, _,
  fun x => (T.norm_avg_le (h.marked x) t z).trans (T.total_mono (h.marked x).norm h.1 (h.le x) z)⟩

theorem abs_resp_sub (x y y') : |T.resp (m x) t z y - T.resp (m x) t z y'| ≤ T.total κ z * d2 y y' := by
  rw [Frobenius.resp, Frobenius.resp, ← integral_sub (T.integrable_resp (h.marked x) z y) (T.integrable_resp (h.marked x) z y'), ← T.total_mul_const]
  exact norm_integral_le_of_norm_le (G := ℝ) ((T.integrable_total h.1 z).mul_const _)
    (.of_forall fun _ => (abs_rampPairing_sub_right ..).trans (mul_le_mul_of_nonneg_right (h.le ..) (by simp)))

theorem measurable_rampPairing (k : SqMeasurable y) :
    Measurable fun x : X × PrimePlace L => response x.2.2 (D.thick 1 (Z.pos z - t - log x.2.1) x.2) (m x.1 (T.θ x.2 * z⁻¹)) (y x.1) :=
  (h.2.comp (g := fun x : X × PrimePlace L => (x.1, T.θ x.2 * z⁻¹))
    (measurable_fst.prodMk ((T.measurable_θ.comp measurable_snd).mul measurable_const))).response (k.comp measurable_fst) (measurable_snd.comp measurable_snd)
      (measurable_thick_comp measurable_const (measurable_const.sub (measurable_primeCast (measurable_fst.comp measurable_snd)).log) measurable_snd)

theorem resp (k : BddFlags y) : BddReal fun x => T.resp (m x) t z (y x) :=
  ((BddReal.const (T.total κ z)).mul k.norm).of_le (h.measurable_rampPairing T t z k.1).stronglyMeasurable.integral_prod_right'.measurable
    fun x => by simpa [Frobenius.resp] using h.abs_resp_sub T t z x (y x) 0

theorem integral_resp (μ : Measure X) [IsFiniteMeasure μ] (y) :
    ∫ x, T.resp (m x) t z y ∂μ = ∫ ω, ∫ x, response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m x (T.θ ω * z⁻¹)) y ∂μ ∂weights D :=
  integral_integral_swap ((((T.integrable_total h.1 z).mul_const ‖y‖).comp_snd μ).mono' (h.measurable_rampPairing T t z (.const y)).aestronglyMeasurable
    (.of_forall fun _ => (abs_rampPairing_le ..).trans (mul_le_mul_of_nonneg_right (h.le ..) (by simp))))

end RandomMarks

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {part : Z → ι}

theorem RandomMarks.glue {m : ι → X → Z → L.SubspaceFlag} (h : ∀ i, RandomMarks κ (m i)) (p : Measurable part) : RandomMarks κ fun x ζ => m (part ζ) x ζ :=
  ⟨(h (part 1)).1, .choice (fun i => (h i).2) (p.comp measurable_snd), fun _ _ => (h _).3 ..⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z) (t : ℝ) (z : Z) {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {τ : ι → Ω → X} {ε : ℝ} (h : RandomMarks κ m) (p : Measurable part) (k : ∀ i, Measurable (τ i))
  (ind : iIndepFun τ μ) (small : ∀ i, T.total ((part ⁻¹' {i}).indicator κ) z ≤ ε)
include h p k ind small

private theorem auxiliary_le {M : Ω → Z → L.SubspaceFlag} (e : ∀ x ζ, M x ζ = m (τ (part ζ) x) ζ) (H : RandomMarks κ M) :
    ∫ x, T.resp (M x) t z (T.avg (M x) t z) ∂μ ≤ ∫ x, T.resp (M x.1) t z (T.avg (M x.2) t z) ∂μ.prod μ + 2 * ε * T.total κ z := by
  classical
  let N (S : Finset ι) (s : S → X) ζ := if h : part ζ ∈ S then m (s ⟨_, h⟩) ζ else 0
  have nn (x ζ) : 0 ≤ κ ζ := (Flag.norm_nonneg _).trans (H.le x ζ)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have R (S) : RandomMarks κ (N S) := .glue (m := fun i (s : S → X) ζ => if h : i ∈ S then m (s ⟨_, h⟩) ζ else 0)
    (fun i => by split_ifs; exacts [h.comp (by fun_prop), ⟨h.1, .const 0, by simp [nn x₀]⟩]) p
  have c (i) := h.1.indicator (p (measurableSet_singleton i))
  have R₁ (i) : RandomMarks ((part ⁻¹' {i}).indicator κ) (N {i}) :=
    ⟨c i, (R _).2, fun s ζ => le_indicator_apply (fun _ => (R _).3 ..) (by simp +contextual [N])⟩
  let σ (S : Finset ι) x (i : S) := τ i x
  have s (S) : Measurable (σ S) := measurable_pi_iff.2 fun i => k i
  have sum (x y) : T.resp (M x) t z y = ∑ i, T.resp (N {i} (σ _ x)) t z y := Eq.trans
    (integral_congr_ae (.of_forall fun ω => by dsimp only; rw [Fintype.sum_eq_single (part (T.θ ω * z⁻¹)) fun i n => by simp [N, n.symm]]; simp [N, σ, e]))
    (integral_finsetSum _ fun i _ => T.integrable_resp ((R₁ i).marked _) z y)
  have total : T.total κ z = ∑ i, T.total ((part ⁻¹' {i}).indicator κ) z :=
    Eq.trans (by simp [Frobenius.total, indicator]) (integral_finsetSum _ fun i _ => T.integrable_total (c i) z)
  have I (i) {y} (b : BddFlags y) := (((R₁ i).comp (s _)).resp T t z b).integrable (μ := μ)
  have J (i) {y : Ω → L.SubspaceFlag} (b : BddFlags y) := ((((R₁ i).comp (s _)).comp measurable_fst).resp T t z (b.comp measurable_snd)).integrable (μ := μ.prod μ)
  simp only [sum]
  rw [total, integral_finsetSum _ fun i _ => I i (H.avg T t z), integral_finsetSum _ fun i _ => J i (H.avg T t z), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have B := ((R {i}ᶜ).comp (s _)).avg T t z
  have near (x u) := ((R₁ i).abs_resp_sub T t z u _ _).trans <| mul_le_mul_of_nonneg_left (((T.d2_avg_le (H.marked x) ((R {i}ᶜ).marked (σ _ x)) t z).trans
    (T.total_mono ((H.marked x).d2 ((R _).marked _)) (c i) (fun ζ => by by_cases o : part ζ = i <;> simp [N, σ, e, o, h.le]) z)).trans (small i))
      (T.total_nonneg (indicator_nonneg fun ζ _ => nn x₀ ζ) z)
  have a := norm_integral_le_of_norm_le_const (G := ℝ) (μ := μ) (.of_forall fun x => near x (σ _ x))
  have b := norm_integral_le_of_norm_le_const (G := ℝ) (μ := μ.prod μ) (.of_forall fun x => near x.2 (σ _ x.1))
  rw [integral_sub (I i (H.avg T t z)) (I i B)] at a
  rw [integral_sub (J i (H.avg T t z)) (J i B)] at b
  have F := (((R₁ i).comp measurable_fst).resp T t z (((R {i}ᶜ).avg T t z).comp measurable_snd)).1
  have same := integral_map (μ := μ) ((s {i}).prodMk (s {i}ᶜ)).aemeasurable F.aestronglyMeasurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map (s _).aemeasurable (s _).aemeasurable).1 (ind.indepFun_finset _ _ disjoint_compl_right k),
    Measure.map_prod_map _ _ (s _) (s _), integral_map (by fun_prop) F.aestronglyMeasurable] at same
  simp only [Real.norm_eq_abs, abs_le, probReal_univ, Prod.map] at a b same
  linarith

theorem random_le {M' : Ω' → Z → L.SubspaceFlag} (H' : RandomMarks κ M')
    (law : ∀ (ζ) (F : Sq (L.Sub Unit) → ℝ), Continuous F → ∫ x, F ⟨m (τ (part ζ) x) ζ⟩ ∂μ = ∫ x, F ⟨M' x ζ⟩ ∂μ') :
    ∫ x, ‖T.avg (fun ζ => m (τ (part ζ) x) ζ) t z‖ ^ 2 ∂μ - ∫ x, ‖T.avg (M' x) t z‖ ^ 2 ∂μ' ≤ 4 * ε * T.total κ z := by
  let M x ζ := m (τ (part ζ) x) ζ
  have H : RandomMarks κ M := .glue (fun i => h.comp (k i)) p
  have a := auxiliary_le T t z h p k ind small (fun _ _ => rfl) H
  have B := H.avg T t z
  have I := (H.resp T t z B).integrable (μ := μ)
  have J := ((H.comp measurable_fst).resp T t z (B.comp measurable_snd)).integrable (μ := μ.prod μ)
  have K := (B.norm.pow 2).integrable (μ := μ)
  have b := integral_mono (K.add ((J.integral_prod_right.sub I).const_mul 2)) (integrable_const (∫ x, ‖T.avg (M' x) t z‖ ^ 2 ∂μ')) fun x => by
    have e (y) : ∫ x, T.resp (M x) t z y ∂μ = ∫ x, T.resp (M' x) t z y ∂μ' := by
      rw [H.integral_resp, H'.integral_resp]
      exact integral_congr_ae (.of_forall fun ω => law _ _ (continuous_of_le (F := (response _ _ · y)) ‖y‖ fun _ _ => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans
        ((mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)).trans_eq (mul_comm ..))))
    have i := ((H'.resp T t z (.const (T.avg (M x) t z))).integrable (μ := μ')).const_mul 2
    have l := integral_mono (i.fun_add (integrable_const (‖T.avg (M x) t z‖ ^ 2 - 2 * T.resp (M x) t z (T.avg (M x) t z)))) ((H'.avg T t z).norm.pow 2).integrable
      fun x' => by
        dsimp only
        linarith [T.two_mul_resp_le (H'.marked x') t z (T.height_avg_ne_top (H.marked x) t z), T.resp_avg (H.marked x) t z,
          sq_nonneg (d2 (T.avg (M' x') t z) (T.avg (M x) t z))]
    rw [integral_add i (integrable_const _), integral_const_mul, ← e, integral_const, probReal_univ, one_smul] at l
    dsimp only [Pi.add_apply, Pi.sub_apply]; linarith
  rw [integral_add' K ((J.integral_prod_right.sub I).const_mul 2), integral_const_mul, integral_sub' J.integral_prod_right I, ← integral_prod_symm _ J,
    integral_const, probReal_univ, one_smul] at b
  linarith

theorem random_marks {m' : X' → Z → L.SubspaceFlag} {τ' : ι → Ω' → X'} (h' : RandomMarks κ m') (k' : ∀ i, Measurable (τ' i)) (ind' : iIndepFun τ' μ')
    (law : ∀ (ζ) (F : Sq (L.Sub Unit) → ℝ), Continuous F → ∫ x, F ⟨m (τ (part ζ) x) ζ⟩ ∂μ = ∫ x, F ⟨m' (τ' (part ζ) x) ζ⟩ ∂μ') :
    |∫ x, ‖T.avg (fun ζ => m (τ (part ζ) x) ζ) t z‖ ^ 2 ∂μ - ∫ x, ‖T.avg (fun ζ => m' (τ' (part ζ) x) ζ) t z‖ ^ 2 ∂μ'| ≤ 4 * ε * T.total κ z :=
  abs_sub_le_iff.2 ⟨random_le T t z h p k ind small (.glue (fun i => h'.comp (k' i)) p) law,
    random_le T t z h' p k' ind' small (.glue (fun i => h.comp (k i)) p) fun ζ F c => (law ζ F c).symm⟩

end GaussianFoundations.SlidingFunctions.Averages
end
end

-- SlidingFunctions/Box/Means.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn weight_pos)
variable {Z : Flow} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {a b ι ξ P : ℝ}

section
variable {f g : α → ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem mean_mono (l : ∀ᵐ x ∂μ, f x ≤ g x) (h : BddReal f := by fun_prop) (k : BddReal g := by fun_prop) : ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
  integral_mono_ae h.integrable k.integrable l

theorem mean_le (g : α → ℝ) (l : ∀ᵐ x ∂μ, f x ≤ g x) (e : ∫ x, g x ∂μ ≤ a) (h : BddReal f := by fun_prop) (k : BddReal g := by fun_prop) :
    ∫ x, f x ∂μ ≤ a := (mean_mono l h k).trans e

theorem mean_add (h : BddReal f) (k : BddReal g) : ∫ x, f x + g x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add h.integrable k.integrable

theorem mean_sub (h : BddReal f) (k : BddReal g) : ∫ x, f x - g x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub h.integrable k.integrable

theorem mean_swap {f : α → β → ℝ} (h : BddReal fun x : α × β => f x.1 x.2) : ∫ x, ∫ y, f x y ∂ν ∂μ = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  integral_integral_swap h.integrable

theorem abs_mean_sub (h : BddReal f) (a) : |∫ x, f x ∂μ - μ.real univ * a| ≤ ∫ x, |f x - a| ∂μ := by
  simpa [mean_sub h (.const a)] using abs_integral_le_integral_abs (μ := μ) (f := (f · - a))

theorem tendsto_mean {F : ℝ → α → ℝ} (h : BddReal fun x : ℝ × α => F x.1 x.2) (t : ∀ x, Tendsto (F · x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_norm_le_const (.of_forall fun _ => (h.1.comp measurable_prodMk_left).aestronglyMeasurable)
    (h.2.imp fun _ h => .of_forall fun i => .of_forall fun x => h (i, x)) (.of_forall t)

end

theorem mean_translate (f : Z → ℝ) (u ξ) : ∫ z in unitBand Z ξ, f (z * u) = ∫ z in unitBand Z (ξ + Z.pos u), f z := by
  rw [← (measurePreserving_mul_right volume u).setIntegral_preimage_emb (measurableEmbedding_mulRight u) f]
  congr 2; ext; simp [unitBand, Z.pos_mul, add_right_comm]

theorem worst_share {f : Z → ℝ} {k : ℕ} (h : BddReal f) (p : 0 < k) (b0 : 0 ≤ b)
    (l : ∀ E ⊆ unitBand Z ξ, MeasurableSet E → ∫ z in E, f z ≤ a + b * volume.real E ^ 2) : ∫ z in unitBand Z ξ, max (f z) 0 ≤ k * a + b / k := by
  have (i) (o : i ≤ k) : ∫ z in Z.pos ⁻¹' Ico ξ (ξ + i / k), max (f z) 0 ≤ i * (a + b * (1 / k) ^ 2) := by
    induction i with
    | zero => simp
    | succ i ih =>
    have x : ξ ≤ ξ + i / k := by simp; positivity
    have y : ξ + i / k ≤ ξ + (i + 1) / k := by gcongr; simp
    have z : ξ + (i + 1) / k ≤ ξ + 1 := by gcongr; exact div_le_one_of_le₀ (mod_cast o) (by simp)
    have I : IntegrableOn (fun z => max (f z) 0) (unitBand Z ξ) := (h.max (.const 0)).integrable
    have m := measurableSet_le (measurable_const (a := 0)) h.1
    rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico x y, preimage_union, setIntegral_union (Ico_disjoint_Ico_same.preimage _) (Z.measurable_pos measurableSet_Ico)
      (I.mono_set (preimage_mono (Ico_subset_Ico le_rfl (y.trans z)))) (I.mono_set (preimage_mono (Ico_subset_Ico x z))), add_one_mul]
    refine add_le_add (ih (by omega)) (le_trans (le_of_eq ?_) ((l _ (inter_subset_left.trans (preimage_mono (Ico_subset_Ico x z)))
      ((Z.measurable_pos measurableSet_Ico).inter m)).trans ?_))
    · rw [← setIntegral_indicator m]; congr 1; ext; simp [indicator_apply, max_def']
    · gcongr
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans ?_)
      simp [Z.volume_preimage_pos, add_div]
  convert this k le_rfl using 1
  · simp [p.ne', unitBand]
  · field_simp

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {f : PrimePlace L → ℝ}

theorem ae_window (D : PrimeDivisors L Nat.Primes) (ι P) : ∀ᵐ ω ∂window D ι P, log ω.1 ∈ Ico P (P + ι) := by
  rw [window_eq_restrict]; exact ae_restrict_mem (measurableSet_prime fun p => log p ∈ Ico P (P + ι))

theorem window_ae {Q : PrimePlace L → Prop} (h : ∀ p, ∀ᵐ v ∂placesOver D p, Q (p, v)) : ∀ᵐ ω ∂window D ι P, Q ω := by
  rw [window_eq_restrict]; exact ae_restrict_of_ae (ae_weights.2 h)

theorem mass_le (D : PrimeDivisors L Nat.Primes) (P) : (window D 1 P).real univ ≤ 4 := ENNReal.toReal_mono (b := 4) (by simp) (window_one_le D P)

theorem tendsto_mass (D : PrimeDivisors L Nat.Primes) : Tendsto (fun P => (window D 1 P).real univ) atTop (𝓝 1) := by
  simpa using! (ENNReal.tendsto_toReal (by simp)).comp (PrimeWeights.tendsto_window D zero_le_one)

theorem window_le (h : BddReal f) (l : ∀ p ∈ primesIn 1 P, ∫ v, f (p, v) ∂placesOver D p ≤ a) : ∫ ω, f ω ∂window D 1 P ≤ (window D 1 P).real univ * a := by
  have n := Marks.weights_nonneg 1 P
  rw [window_eq_loads, loads_real_univ n, integral_loads n Marks.support_weights.le h.integrable, Marks.degree_eq Marks.support_weights.le, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (l p m) (n p)

theorem thick_pos {ω : PrimePlace L} (o : 0 < D.ord ω.1 ω.2) (h : 0 < a) (ξ) : 0 < D.thick a ξ ω := by
  have := Integers.log_prime_pos ω.1
  unfold PrimeDivisors.thick; positivity

theorem bddReal_window {G : α → PrimePlace L → ℝ} {P : α → ℝ} (h : BddReal fun x : α × _ => G x.1 x.2) (k : Measurable P) :
    BddReal fun x => ∫ ω, G x ω ∂window D 1 (P x) := by
  refine ⟨?_, h.2.elim fun B b => ⟨|B| * 4, fun x => ?_⟩⟩
  · have m : MeasurableSet {x : α × PrimePlace L | log x.2.1 ∈ Ico (P x.1) (P x.1 + 1)} :=
      (measurableSet_le (k.comp measurable_fst) (measurable_primeCast (measurable_fst.comp measurable_snd)).log).inter
        (measurableSet_lt (measurable_primeCast (measurable_fst.comp measurable_snd)).log ((k.comp measurable_fst).add_const 1))
    convert ((h.1.indicator m).stronglyMeasurable.integral_prod_right' (ν := weights D)).measurable using 2 with x
    rw [window_eq_restrict, ← integral_indicator (measurableSet_prime fun p => log p ∈ Ico (P x) (P x + 1))]; rfl
  · grw [← mass_le D (P x)]; exact norm_integral_le_of_norm_le_const (f := G x) (.of_forall fun ω => (b (x, ω)).trans (le_abs_self B))

theorem fubini (T : Frobenius D Z) {G : Z → PrimePlace L → ℝ} (h : BddReal fun x : Z × _ => G x.1 x.2) (s : ∀ z ∉ unitBand Z a, ∀ ω, G z ω = 0) (ξ) :
    ∫ w in unitBand Z ξ, ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂weights D = ∫ z in unitBand Z a, ∫ ω, G z ω ∂window D 1 (ξ - Z.pos z) := by
  classical
  let H := {x : Z × PrimePlace L | x.1 * T.θ x.2 ∈ unitBand Z ξ}.indicator fun x => G x.1 x.2
  have b : BddReal H := h.indicator ((band_measurableSet Z ξ).preimage (measurable_fst.mul (T.measurable_θ.comp measurable_snd)))
  calc _ = ∫ w in unitBand Z ξ, ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂window D 2 (ξ - a - 1) := by
        refine setIntegral_congr_fun (band_measurableSet ..) fun w m => ?_
        rw [window_eq_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => s _ ?_ _]
        simp [unitBand, Z.pos_mul, T.pos_θ] at m n ⊢; grind
    _ = ∫ z in unitBand Z a, ∫ ω, H (z, ω) ∂window D 2 (ξ - a - 1) := by
        rw [mean_swap (f := fun w ω => G (w * (T.θ ω)⁻¹) ω) (h.comp (g := fun x : Z × PrimePlace L => (x.1 * (T.θ x.2)⁻¹, x.2)) ((measurable_fst.mul (T.measurable_θ.comp measurable_snd).inv).prodMk measurable_snd)), mean_swap (f := fun z ω => H (z, ω)) b]
        congr 1; ext ω
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := unitBand Z a) fun z n => by simp [H, s z n], ← integral_indicator (band_measurableSet ..),
          ← integral_mul_right_eq_self _ (T.θ ω)]
        simp [H, indicator_apply]
    _ = _ := by
        refine setIntegral_congr_fun (band_measurableSet ..) fun z m => ?_
        have this (a b) := measurableSet_prime (L := L) fun p => log p ∈ Ico a b
        rw [window_eq_restrict, window_eq_restrict, ← integral_indicator (this ..), ← integral_indicator (this ..)]
        congr 1; ext ω
        simp only [H, indicator_apply, unitBand, Z.pos_mul, T.pos_θ, mem_preimage, mem_Ico, mem_ofPred_eq] at m ⊢; clear * - m; grind

end GaussianFoundations.SlidingFunctions.Box
end
end

-- SlidingFunctions/Box/Heights.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {m : Z → L.SubspaceFlag} {k : ℕ} {a η ξ : ℝ}

abbrev slice (Z : Flow) (k i : ℕ) : Set Z := Z.pos ⁻¹' Ico (i / k) ((i + 1) / k)

theorem measurableSet_slice (Z k i) : MeasurableSet (slice Z k i) := Z.measurable_pos measurableSet_Ico

theorem sum_slice (p : 0 < k) {f : Z → ℝ} {ζ} (h : f ζ ≠ 0 → Z.pos ζ ∈ Ico 0 1) : ∑ i ∈ .range k, (f ζ - (slice Z k i)ᶜ.indicator f ζ) = f ζ := by
  by_cases e : f ζ = 0
  · simp [indicator, e]
  have q : (0 : ℝ) < k := mod_cast p
  have this (i) : ζ ∈ slice Z k i ↔ ⌊Z.pos ζ * k⌋₊ = i := by simp [Nat.floor_eq_iff (mul_nonneg (h e).1 q.le), div_le_iff₀ q, lt_div_iff₀ q]
  simp only [indicator, mem_compl_iff, this, ite_not, sub_ite, sub_self, sub_zero]
  simp [Nat.floor_lt' p.ne', mul_lt_of_lt_one_left q (h e).2]

theorem total_slice : ∃ C > 0, ∀ {m : Z → L.SubspaceFlag} {B}, (∀ ζ, ‖m ζ‖ ≤ B) → ∀ k i z,
    T.total (fun ζ => d2 (m ζ) ((slice Z k i)ᶜ.indicator m ζ)) z ≤ B * ((k : ℝ)⁻¹ + C * exp (-Z.pos z / 4)) := by
  refine (weights_interval D).imp fun C ⟨C0, h⟩ => ⟨C0, fun {m B} b k i z => (T.total_le_weights (B := B) (a := i / k) (b := (i + 1) / k) (fun ζ => ?_)
    (fun ζ n => Ico_subset_Icc_self (by_contra fun k => n (by rw [indicator_of_mem k, d2_self]))) z).trans ?_⟩
  all_goals have := (Flag.norm_nonneg _).trans (b 1)
  · rw [abs_of_nonneg (d2_nonneg ..), indicator]; split_ifs <;> simp [*]
  · gcongr; refine (sub_le_iff_le_add'.1 (le_of_abs_le (h _ _ _ (by gcongr; simp) Ioo_subset_Icc_self le_rfl))).trans (add_le_add (by simp [add_div]) ?_)
    gcongr; simp; positivity

variable [Averaging L]

theorem height_le_cuts (M : Marked m) (p : 0 < k) (s : ∀ ζ, m ζ ≠ 0 → Z.pos ζ ∈ Ico 0 1) (t z)
    (b : ∀ i, T.total (fun ζ => d2 (m ζ) ((slice Z k i)ᶜ.indicator m ζ)) z ≤ a) :
    2 * (‖T.avg m t z‖ ^ 2 + (T.avg m t z).height.toReal / exp (Z.pos z - t)) ≤
      ∑ i ∈ .range k, (‖T.avg m t z‖ ^ 2 - ‖T.avg ((slice Z k i)ᶜ.indicator m) t z‖ ^ 2 + a ^ 2) := by
  have M' (i) := M.indicator (measurableSet_slice Z k i).compl
  have this (y) : ∑ i ∈ .range k, (T.resp m t z y - T.resp ((slice Z k i)ᶜ.indicator m) t z y) = T.resp m t z y := by
    have I {m} (M : Marked m) := T.integrable_resp M z y (a := fun ω => D.thick 1 (Z.pos z - t - log ω.1) ω)
    simp only [Frobenius.resp, ← integral_sub (I M) (I (M' _))]
    rw [← integral_finsetSum _ fun i _ => (I M).sub' (I (M' i))]; congr 1; ext ω
    refine .trans ?_ (sum_slice p (f := fun ζ => response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m ζ) y) fun h => s _ fun e => h (by simp [e]))
    congr! 2; simp only [indicator]; split_ifs <;> simp
  rw [← T.resp_avg M, ← this, Finset.mul_sum]; gcongr with i
  linarith [(T.avg_rise M (M' i) t z).2, pow_le_pow_left₀ (T.total_nonneg (fun _ => d2_nonneg ..) z) (b i) 2]

theorem mean_unit_le (M : Marked m) (p : 0 < η) (norm : ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ η ^ 2)
    (height : ∀ t, ∫ z in unitBand Z ξ, (T.avg m t z).height.toReal / exp (Z.pos z - t) ≤ η ^ 2) (t) (k : ℕ) :
    ∫ z in unitBand Z ξ, d2 (T.avg m (t - k * log 2) z) (T.avg m t z) ≤ k * (3 * η) := by
  induction k with
  | zero => simp
  | succ k ih =>
  rw [Nat.cast_succ, add_one_mul, ← sub_sub]; generalize t - k * log 2 = u at *
  have := T.bddReal_height_avg M (u - log 2)
  have H := height (u - log 2)
  have sq (z) := T.d2_avg_unit_sq M z (sub_le_self u (log_nonneg one_le_two))
  obtain ⟨f, e⟩ : ∃ f : Z → ℝ, ∀ z, (T.avg m (u - log 2) z).height.toReal / exp (Z.pos z - (u - log 2)) = f z := ⟨_, fun _ => rfl⟩
  simp only [e, sub_sub_cancel, exp_log two_pos] at this H sq
  have a₁ (s : ℝ) : BddFlags (T.avg m s) := T.bddFlags_avg M (measurable_const (a := s)) measurable_id
  have b₁ := (BddReal.const (2 * η)).mul ((a₁ u).d2 (a₁ t))
  have b₂ := ((a₁ u).norm.pow 2).sub (.const a) |>.abs
  have b₃ := ((a₁ (u - log 2)).norm.pow 2).sub (.const a) |>.abs
  have b₄ := (BddReal.const 2).mul this
  have b₅ : BddReal fun _ : Z => η ^ 2 := .const _
  have := mean_mono (μ := volume.restrict (unitBand Z ξ)) (f := fun z => 2 * η * d2 (T.avg m (u - log 2) z) (T.avg m t z))
    (g := fun z => 2 * η * d2 (T.avg m u z) (T.avg m t z) + |‖T.avg m u z‖ ^ 2 - a| + |‖T.avg m (u - log 2) z‖ ^ 2 - a| + 2 * f z + η ^ 2)
    (h := (BddReal.const (2 * η)).mul ((a₁ (u - log 2)).d2 (a₁ t)))
    (k := (((b₁.add b₂).add b₃).add b₄).add b₅) <| .of_forall fun z => by
      grw [d2_triangle _ (T.avg m u z)]
      linarith [sq z, sq_nonneg (d2 (T.avg m (u - log 2) z) (T.avg m u z) - η), le_abs_self (‖T.avg m u z‖ ^ 2 - a), neg_abs_le (‖T.avg m (u - log 2) z‖ ^ 2 - a)]
  rw [mean_add (((b₁.add b₂).add b₃).add b₄) b₅, mean_add ((b₁.add b₂).add b₃) b₄, mean_add (b₁.add b₂) b₃, mean_add b₁ b₂] at this
  simp only [integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  grw [ih, norm, norm, H] at this; nlinarith

private theorem mean_three {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : α → β → ℝ) (c : α → ℝ) (r : α → β → ℝ)
    (bf : BddReal fun x : α × β => f x.1 x.2) (bg : BddReal fun x : α × β => g x.1 x.2)
    (bc : BddReal c) (br : BddReal fun x : α × β => r x.1 x.2)
    (l : ∀ x, ∀ᵐ y ∂ν, f x y ≤ c x + (g x y + r x y)) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) ≤ (∫ x, c x ∂μ) + ((∫ x, ∫ y, g x y ∂ν ∂μ) + ∫ x, ∫ y, r x y ∂ν ∂μ) := by
  have gi : BddReal fun x => ∫ y, g x y ∂ν := BddReal.integral (f := g) bg
  have ri : BddReal fun x => ∫ y, r x y ∂ν := BddReal.integral (f := r) br
  rw [← mean_add gi ri, ← mean_add bc (gi.add ri)]
  refine mean_mono (.of_forall fun x => ?_) (BddReal.integral (f := f) bf) (bc.add (gi.add ri))
  have fx : BddReal (f x) := bf.comp (g := fun y => (x, y)) measurable_prodMk_left
  have gx : BddReal (g x) := bg.comp (g := fun y => (x, y)) measurable_prodMk_left
  have rx : BddReal (r x) := br.comp (g := fun y => (x, y)) measurable_prodMk_left
  have t := mean_mono (l x) fx ((BddReal.const (c x)).add (gx.add rx))
  rwa [mean_add (.const _) (gx.add rx), mean_add gx rx, integral_const, probReal_univ, one_smul] at t

set_option maxHeartbeats 850000 in
omit [Averaging L] in
theorem mean_rampDist_le {Y Y' : Z → L.SubspaceFlag} (y : BddFlags Y) (y' : BddFlags Y') (d : ∀ ξ' ≥ ξ, ∫ z in unitBand Z ξ', d2 (Y' z) (Y z) ≤ η) {h h' t t' : ℝ}
    (h0 : 0 < h) (l : h * exp (-t) ≤ h' * exp (-t')) (p k) :
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (Y z) (Y (z * T.θ (p, v) ^ (k : ℕ))) ∂placesOver D p ≤
      (∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick h' (Z.pos z - t') (p, v)) (Y' z) (Y' (z * T.θ (p, v) ^ k)) ∂placesOver D p) + 2 * η := by
  have := Integers.log_prime_pos p
  have shift : Measurable fun x : Z × L.Place => x.1 * T.θ (p, x.2) ^ k :=
    measurable_fst.mul ((T.measurable_θ.comp ((measurable_prodMk_left (x := p)).comp measurable_snd)).pow_const k)
  have rb {Y : Z → L.SubspaceFlag} (y : BddFlags Y) (h t : ℝ) :
      BddReal fun x : Z × L.Place => rampDist x.2 (D.thick h (Z.pos x.1 - t) (p, x.2)) (Y x.1) (Y (x.1 * T.θ (p, x.2) ^ k)) :=
    (y.comp measurable_fst).rampDist (y.comp shift) measurable_snd
      (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t)
        ((measurable_prodMk_left (x := p)).comp measurable_snd))
  have dc := (y'.d2 y).comp shift

  refine (mean_three (μ := volume.restrict (unitBand Z ξ)) (ν := placesOver D p)
    (fun z v => rampDist v (D.thick h (Z.pos z - t) (p, v)) (Y z) (Y (z * T.θ (p, v) ^ k)))
    (fun z v => rampDist v (D.thick h' (Z.pos z - t') (p, v)) (Y' z) (Y' (z * T.θ (p, v) ^ k)))
    (fun z => d2 (Y' z) (Y z)) (fun z v => d2 (Y' (z * T.θ (p, v) ^ k)) (Y (z * T.θ (p, v) ^ k)))
    (rb y h t) (rb y' h' t') (y'.d2 y) dc (fun z => (ae_ord_pos D p).mono fun v o => ?_)).trans ?_
  · refine (rampDist_mono v _ _ (b := D.thick h' (Z.pos z - t') (p, v)) (thick_pos o h0 _) ?_).trans ((rampDist_triangle _ _ _ (Y' z) _).trans (add_le_add
      (d2_comm (Y z) _ ▸ rampDist_le_l2Dist ..) ((rampDist_triangle ..).trans (add_le_add le_rfl (rampDist_le_l2Dist ..)))))
    simp only [PrimeDivisors.thick, sub_eq_add_neg, exp_add]
    linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ log p * exp (Z.pos z) * D.ord p v by positivity)]
  have : ∫ z in unitBand Z ξ, ∫ v, d2 (Y' (z * T.θ (p, v) ^ k)) (Y (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ η := by
    rw [mean_swap (f := fun z v => d2 (Y' (z * T.θ (p, v) ^ k)) (Y (z * T.θ (p, v) ^ k))) dc]; simp only [mean_translate fun z => d2 (Y' z) (Y z), Z.pos_pow, T.pos_θ]
    simpa using d _ (by simp; positivity)
  linarith only [d ξ le_rfl, this]

end GaussianFoundations.SlidingFunctions.Box
end
end

-- SlidingFunctions/Box/FlagOfValues.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Metric
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {m y : Z → L.SubspaceFlag}
  {B a b h t ξ ξ₀ ε : ℝ} {x : L.SubspaceFlag}

def energy (m : Z → L.SubspaceFlag) : ℝ := limUnder atTop fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m 0 z‖ ^ 2

abbrev reply (m : Z → L.SubspaceFlag) (h t : ℝ) (x : L.SubspaceFlag) (z : Z) (ω : PrimePlace L) : ℝ :=
  response ω.2 (D.thick h (Z.pos z - t) ω) x (T.avg m t (z * T.θ ω))

def Contains (m y : Z → L.SubspaceFlag) (h t ξ ε : ℝ) : Prop :=
  ∀ᶠ P in atTop, ∫ z in unitBand Z ξ, ∫ ω, max (1 - reply T m h t (y z⁻¹) z ω) 0 ∂window D 1 P ≤ ε

theorem abs_response_sub_rescale_le (v : L.Place) (p : 0 < a) (q : 0 < b) (x Y Y' : L.SubspaceFlag) :
    |response v a x Y - response v (b * a) x Y'| ≤ ‖x‖ * (d2 Y Y' + 2 * |b - 1| * ‖Y‖) := by
  have h := (abs_rampPairing_sub_left v a (b • x) ((1 : ℝ) • x) Y).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Flag.norm_nonneg _))
  rw [d2_smul_smul _ q.le zero_le_one, rampPairing_smul_left _ _ _ p q.le, Flag.one_smul] at h
  have k := mul_le_mul_of_nonneg_left (abs_rampPairing_le v (b * a) x Y) (abs_nonneg (b - 1))
  have l := abs_rampPairing_sub_right v (b * a) x Y Y'
  rw [← abs_mul] at k; rw [abs_le] at h k l ⊢; constructor <;> linarith

variable [Averaging L] [Values T] {T}

theorem tendsto_energy' (k : IsMarking B ξ₀ m) (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) atTop (𝓝 (energy T m)) := by
  have := k.marked
  obtain ⟨a, l⟩ := Values.limit (T := T) k
  have this (t) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) atTop (𝓝 a) := nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (l ε e).mono fun ξ l => by simpa using! (abs_mean_sub ((T.bddFlags_avg k.marked (measurable_const (a := t)) measurable_id).norm.pow 2) a).trans (l t)
  rw [energy, (this 0).limUnder_eq]; exact this t

variable (T) in
theorem far_energy : ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ t, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - energy T m| ≤ (j : ℝ)⁻¹ := by
  obtain ⟨ε, e, h⟩ := Values.norm (T := T)
  filter_upwards [h, e.add e 1] with j h e H m f t ξ l
  have := f.1.marked
  obtain ⟨a, h⟩ := h H m f
  have k : |energy T m - a| ≤ ε j := le_of_tendsto ((tendsto_energy' f.1 0).sub_const a).abs <| (eventually_ge_atTop _).mono fun ξ l => by
    simpa using (abs_mean_sub ((T.bddFlags_avg f.1.marked (measurable_const (a := (0 : ℝ))) measurable_id).norm.pow 2) a).trans (h 0 ξ l)
  have u := (T.bddFlags_avg f.1.marked (measurable_const (a := t)) measurable_id).norm.pow 2
  refine (mean_mono (.of_forall fun z => abs_sub_le _ a _) (u.sub (.const (energy T m))).abs
    (((u.sub (.const a)).abs).add (.const |a - energy T m|))).trans ?_
  rw [mean_add (u.sub (.const a)).abs (.const _)]
  (simp (disch := fun_prop) only [Box.mean_add, Box.mean_sub, integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]); grind [h t ξ l]

theorem exists_value_zero (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : x.In (Neutral ·)) (p : 0 < h) (z) :
    ∃ V, Tendsto (fun P => ∫ ω, |reply T m h 0 x z ω - V| ∂window D 1 P) atTop (𝓝 0) := by
  have M := k.marked
  obtain ⟨r, l⟩ := Values.responses (T := T) k c n p
  obtain ⟨K, hK⟩ := (T.bddFlags_avg M (measurable_const (a := 0)) measurable_id').2
  refine ⟨r z⁻¹, nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_⟩
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (show 0 < ε / 8 by positivity) (‖x‖ * (1 + 2 * K) + 1)
  obtain ⟨δ₀, d0, u⟩ := T.continuous_avg M c η η0
  obtain ⟨δ, d, near⟩ := eventually_nhds_iff_ball.1 <| show ∀ᶠ w in 𝓝 z, dist z w < δ₀ ∧ |r w⁻¹ - r z⁻¹| < η ∧ |exp (Z.pos w - Z.pos z) - 1| < η by
    have c₀ := Z.continuous_pos
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  have v : 0 < volume.real (ball z δ) := ENNReal.toReal_pos (measure_ball_pos _ _ d).ne' measure_ball_lt_top.ne
  let C := |Z.pos z| + δ + 1
  let r' := (Z.pos ⁻¹' Icc (-C) C).indicator r
  have hr : BddReal r' := ⟨r.2.measurable.indicator (Z.measurable_pos measurableSet_Icc),
    ((Z.isCompact_preimage_pos isCompact_Icc).exists_bound_of_continuousOn r.2.continuousOn).elim fun A h =>
      ⟨|A|, fun ζ => by by_cases m : ζ ∈ Z.pos ⁻¹' Icc (-C) C; exacts [by simpa [r', m] using (h ζ m).trans (le_abs_self A), by simp [r', m]]⟩⟩
  let φ (w ω) := |response ω.2 (D.thick h (Z.pos w - log ω.1) ω) x (T.avg m 0 w) - r' (T.θ ω * w⁻¹)|
  have hφ : BddReal fun a : Z × _ => φ a.1 a.2 :=
    (((BddFlags.const x).response (T.bddFlags_avg M (measurable_const (a := (0 : ℝ))) measurable_fst) (measurable_snd.comp measurable_snd)
      (measurable_thick_comp (D := D) (measurable_const (a := h))
        ((Z.measurable_pos.comp measurable_fst).sub (measurable_primeCast (measurable_fst.comp measurable_snd)).log) measurable_snd)).sub
      (hr.comp ((T.measurable_θ.comp measurable_snd).mul measurable_fst.inv))).abs
  have bu : BddReal fun ω => |reply T m h 0 x z ω - r z⁻¹| :=
    (((BddFlags.const x).response (T.bddFlags_avg M (measurable_const (a := (0 : ℝ))) ((measurable_const (a := z)).mul T.measurable_θ))
      measurable_snd (measurable_thick_comp (D := D) (measurable_const (a := h)) (measurable_const (a := Z.pos z - 0)) measurable_id)).sub (.const (r z⁻¹))).abs
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_comap.1 (u.and ((l C).eventually_le_const (show 0 < volume.real (ball z δ) * (ε / 2) / (2 * δ + 1) by positivity))))
  filter_upwards [eventually_ge_atTop (A + δ - Z.pos z)] with P hP
  let S := Z.pos ⁻¹' Icc (P + Z.pos z - δ) (P + Z.pos z + δ + 1)
  have vS : volume S = .ofReal (2 * δ + 1) := by rw [Z.volume_preimage_pos measurableSet_Icc, volume_Icc]; ring_nf
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (by simp [vS])
  have : IsFiniteMeasure (volume.restrict (ball z δ)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have mem {w} {ω : PrimePlace L} (a : w ∈ S) (b : log ω.1 ∈ Ico P (P + 1)) : |log ω.1 - Z.pos w| ≤ C := by
    simp only [S, C, mem_preimage] at a ⊢; clear * - a b; grind
  have eq {w} {ω : PrimePlace L} (a : |log ω.1 - Z.pos w| ≤ C) : r' (T.θ ω * w⁻¹) = r (T.θ ω * w⁻¹) :=
    indicator_of_mem (by rw [mem_preimage, T.pos_θ_mul_inv]; exact abs_le.1 a) _
  have upper : ∫ w in S, ∫ ω, φ w ω ∂window D 1 P ≤ ∫ w in S, volume.real (ball z δ) * (ε / 2) / (2 * δ + 1) := by
    refine mean_mono (ae_restrict_of_forall_mem (Z.measurable_pos measurableSet_Icc) fun w a => le_trans ?_ (hA _ (by linarith [a.1]) w rfl).2) hφ.integral (.const _)
    rw [window_eq_restrict]
    exact (setIntegral_mono_set (t := {ω : PrimePlace L | |log ω.1 - Z.pos w| ≤ C}) (hφ.comp measurable_prodMk_left).integrable
      (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => mem a)).trans_eq
      (setIntegral_congr_fun (measurableSet_prime fun p => |log p - Z.pos w| ≤ C) fun ω a => by simp only [φ, eq a])
  have lower : ∫ ω, volume.real (ball z δ) * (|reply T m h 0 x z ω - r z⁻¹| - ε / 8) ∂window D 1 P ≤ ∫ ω, (∫ w in S, φ w ω) ∂window D 1 P := by
    refine mean_mono ?_ ((BddReal.const (volume.real (ball z δ))).mul (bu.sub (.const (ε / 8)))) (hφ.comp measurable_swap).integral
    filter_upwards [ae_window D 1 P, window_ae (Q := fun ω => 0 < D.ord ω.1 ω.2) (ae_ord_pos D)] with ω a o
    have sub (w) (b : w ∈ ball z δ) : w * T.θ ω ∈ S := by
      have := abs_le.1 ((Z.abs_pos_sub_le w z).trans (mem_ball.1 b).le)
      rw [mem_preimage, Z.pos_mul, T.pos_θ]; constructor <;> linarith [a.1, a.2]
    have i := measurePreserving_mul_right volume (T.θ ω)
    rw [← i.setIntegral_preimage_emb (measurableEmbedding_mulRight _), ← smul_eq_mul, ← setIntegral_const]
    refine le_trans ?_ (setIntegral_mono_set ((i.integrableOn_comp_preimage (measurableEmbedding_mulRight _)).2
      (hφ.comp measurable_prodMk_right).integrable) (.of_forall fun _ => abs_nonneg _) (.of_forall sub))
    refine mean_mono (μ := volume.restrict (ball z δ)) (ae_restrict_of_forall_mem measurableSet_ball fun w b => ?_) (.const _)
      (hφ.comp (g := fun w => (w * T.θ ω, ω)) (by fun_prop))
    obtain ⟨n1, n2, n3⟩ := near w b
    have := abs_response_sub_rescale_le ω.2 (thick_pos o p (Z.pos z)) (exp_pos (Z.pos w - Z.pos z)) x (T.avg m 0 (z * T.θ ω)) (T.avg m 0 (w * T.θ ω))
    have x0 := Flag.norm_nonneg x; have Y0 := Flag.norm_nonneg (T.avg m 0 (z * T.θ ω))
    grw [n3.le, hK, (hA _ (by rw [Z.pos_mul, T.pos_θ]; linarith [a.1]) (z * T.θ ω) rfl).1 0 (w * T.θ ω) (by simpa using n1.le),
      show exp (Z.pos w - Z.pos z) * D.thick h (Z.pos z) ω = D.thick h (Z.pos w) ω by simp only [PrimeDivisors.thick, exp_sub]; field_simp] at this
    simp only [Function.comp, φ, eq (mem (sub w b) a), reply]
    simp only [Z.pos_mul, T.pos_θ, add_sub_cancel_right, sub_zero, mul_inv_rev, mul_inv_cancel_left]
    rw [sub_le_iff_le_add]; grw [abs_sub_le _ (response ω.2 (D.thick h (Z.pos w) ω) x (T.avg m 0 (w * T.θ ω))), this, abs_sub_le _ (r w⁻¹)]
    linarith
  rw [mean_swap hφ, setIntegral_const, measureReal_def _ S, vS, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_div_cancel₀ _ (by positivity)] at upper
  have := le_of_mul_le_mul_left (integral_const_mul _ (_ : _ → ℝ) ▸ lower.trans upper) v
  rw [mean_sub bu (.const _), integral_const, smul_eq_mul] at this
  rw [mem_closedBall_zero_iff, norm_of_nonneg (by positivity)]; nlinarith [mass_le D P]

theorem exists_value (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : x.In (Neutral ·)) (p : 0 < h) (t z) :
    ∃ V, Tendsto (fun P => ∫ ω, |reply T m h t x z ω - V| ∂window D 1 P) atTop (𝓝 0) := by
  have : IsMarking B (ξ₀ + |t|) fun ζ => m (ζ * Z.real (-t)) := ⟨k.1.comp_measurable (measurable_mul_const _), fun _ => k.2 _, fun _ => k.3 _, fun _ => k.4 _,
    fun h => by have := k.5 h; rw [Z.pos_mul, Z.pos_real] at this; clear * - this; grind⟩
  simpa [reply, T.avg_translate, mul_assoc, Z.pos_mul, neg_add_eq_sub] using exists_value_zero (T := T) this
    (((measurePreserving_mul_right volume (Z.real (-t))).quasiMeasurePreserving.ae c).mono fun ζ h => h.comp (f := (· * _)) (by fun_prop)) n p (Z.real (-t) * z)

end GaussianFoundations.SlidingFunctions.Box
end
end

-- SlidingFunctions/Box/EnergyGrowth.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z} {m y : Z → L.SubspaceFlag}
  {B K a e h t ξ ξ₀ ε η : ℝ} {E : Set Z}

def extra (E : Set Z) (h : ℝ) (ζ : Z) : ℝ := E.indicator (fun _ => h) ζ⁻¹

theorem extra_nonneg (p : 0 < h) (ζ) : 0 ≤ extra E h ζ := indicator_nonneg (fun _ _ => p.le) _

theorem confined_extra (s : E ⊆ unitBand Z ξ) (k : MeasurableSet E) (h) : Confined (extra E h) :=
  ⟨((BddReal.const h).indicator k).comp measurable_inv, |ξ| + 1, fun ζ n => by have := s (mem_of_indicator_ne_zero n); simp [unitBand] at this; grind⟩

theorem integral_extra (k : MeasurableSet E) (h) : ∫ ζ, extra E h ζ = volume.real E * h :=
  (integral_inv_eq_self ..).trans (integral_indicator_const _ k)

variable [Averaging L]

theorem bdd_reply (T : Tower D Z) (M : Marked m) (Y : BddFlags y) (h t : ℝ) :
    BddReal fun x : Z × PrimePlace L => reply T m h t (y x.1⁻¹) x.1 x.2 :=
  (Y.comp measurable_fst.inv).response
    (T.bddFlags_avg M (measurable_const (a := t)) (measurable_fst.mul (T.measurable_θ.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

theorem bdd_ramp (T : Tower D Z) (M : Marked m) (h t : ℝ) :
    BddReal fun x : Z × PrimePlace L => rampDist x.2.2 (D.thick h (Z.pos x.1 - t) x.2)
      (T.avg m t x.1) (T.avg m t (x.1 * T.θ x.2)) :=
  (T.bddFlags_avg M (measurable_const (a := t)) measurable_fst).rampDist
    (T.bddFlags_avg M (measurable_const (a := t)) (measurable_fst.mul (T.measurable_θ.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)
    (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const t) measurable_snd)

theorem tendsto_sq_total {f : Z → ℝ} (k : Confined f) : Tendsto (fun ξ => ∫ z in unitBand Z ξ, T.total f z ^ 2) atTop (𝓝 ((∫ ζ, f ζ) ^ 2)) := by
  obtain ⟨B, b⟩ := (show BddReal fun z => T.total f z + ∫ ζ, f ζ from .add (T.bddReal_total k measurable_id') (.const _)).2
  have := (T.tendsto_mean_total k).const_mul B
  generalize ∫ ζ, f ζ = a at *
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun ξ => ?_) (mul_zero B ▸ this))
  rw [← integral_const_mul]
  simpa using (abs_mean_sub (μ := volume.restrict (unitBand Z ξ)) (f := (T.total f · ^ 2)) ((T.bddReal_total k measurable_id').pow 2) (a ^ 2)).trans
    (mean_mono (g := fun z => B * |T.total f z - a|) (.of_forall fun z => by grw [sq_sub_sq, abs_mul, b])
      (((T.bddReal_total k measurable_id').pow 2).sub (.const (a ^ 2))).abs
      ((BddReal.const B).mul ((T.bddReal_total k measurable_id').sub (.const a)).abs))

theorem mean_rise (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (p : 0 < h) (s : E ⊆ unitBand Z a) (k : MeasurableSet E) (f : ∀ z ∈ E, m z⁻¹ = 0) (t ξ) :
    ∫ z in unitBand Z ξ, ‖T.avg (fun ζ => m ζ + extra E h ζ • y ζ) t z‖ ^ 2 ≤ (∫ z in unitBand Z ξ, ‖T.avg m t z‖ ^ 2) +
      2 * (h * ∫ z in E, ∫ ω, reply T m h t (y z⁻¹) z ω ∂window D 1 (ξ - Z.pos z)) + ∫ z in unitBand Z ξ, T.total (extra E h) z ^ 2 := by
  have c := confined_extra s k h
  have M' := c.marked Y
  have M'' := M.add M'
  have i := (BddReal.const h).indicator k
  let G (z ω) := E.indicator (fun _ => h) z * reply T m h t (y z⁻¹) z ω
  have b : BddReal fun x : Z × _ => G x.1 x.2 := (i.comp measurable_fst).mul (bdd_reply T M Y h t)
  have e (w) : T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) = ∫ ω, G (w * (T.θ ω)⁻¹) ω ∂weights D := by
    refine integral_congr_ae (((ae_weights (P := fun ω => 0 < D.ord ω.1 ω.2)).2 (ae_ord_pos D)).mono fun ω o => ?_)
    dsimp only; rw [rampPairing_smul_left _ _ _ (thick_pos o one_pos _) (extra_nonneg p _)]
    simp only [G, extra, reply, mul_inv_rev, inv_inv, inv_mul_cancel_right, Z.pos_mul, Z.pos_inv, T.pos_θ, PrimeDivisors.thick]
    unfold indicator; split_ifs <;> ring_nf
  have r : BddReal fun w => T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) := by
    refine .of_le (g := fun w => T.total (fun ζ => ‖extra E h ζ • y ζ‖) w * ‖T.avg m t w‖)
      ((T.bddReal_total M'.norm measurable_id').mul (T.bddFlags_avg M (measurable_const (a := t)) measurable_id').norm) ?_ fun w => ?_
    · simp only [e]; exact ((b.comp (g := fun x : Z × PrimePlace L => (x.1 * (T.θ x.2)⁻¹, x.2)) ((measurable_fst.mul (T.measurable_θ.comp measurable_snd).inv).prodMk measurable_snd)).1.stronglyMeasurable.integral_prod_right').measurable
    · rw [← T.total_mul_const]; exact norm_integral_le_of_norm_le (G := ℝ) ((T.integrable_total M'.norm w).mul_const _) (.of_forall fun _ => abs_rampPairing_le ..)
  have u := (T.bddFlags_avg M (measurable_const (a := t)) measurable_id').norm.pow 2
  have v := (BddReal.const 2).mul r
  have v' := (T.bddReal_total c measurable_id').pow 2
  refine (mean_mono (g := fun w => ‖T.avg m t w‖ ^ 2 + 2 * T.resp (fun ζ => extra E h ζ • y ζ) t w (T.avg m t w) + T.total (extra E h) w ^ 2)
    (.of_forall fun w => ?_) ((T.bddFlags_avg M'' (measurable_const (a := t)) measurable_id').norm.pow 2) ((u.add v).add v')).trans_eq ?_
  · linarith [(T.avg_further M M' t w fun ζ => (em (ζ⁻¹ ∈ E)).imp (inv_inv ζ ▸ f _ ·) (by simp +contextual [extra])).2,
      pow_le_pow_left₀ (T.total_nonneg (fun _ => Flag.norm_nonneg _) w) (T.total_mono M'.norm c (fun ζ => by
        rw [Flag.norm_smul _ (extra_nonneg p _)]; exact mul_le_of_le_one_right (extra_nonneg p _) (n ζ)) w) 2]
  · rw [mean_add (u.add v) v', mean_add u v, integral_const_mul]; congr 3
    rw [funext e, fubini T.toFrobenius b (a := a) (fun z n _ => by simp [G, mt (@s z) n]), ← integral_const_mul, ← inter_eq_right.2 s, ← setIntegral_indicator k]
    congr 1; ext z; by_cases m : z ∈ E <;> simp [G, m, integral_const_mul]

private theorem measurableBoundedLimit {F : ℝ → Z → ℝ} {V : Z → ℝ}
    (bv : BddReal (fun x : ℝ × Z => F x.1 x.2))
    (lv : ∀ z : Z, Tendsto (fun P => F P z) atTop (𝓝 (V z))) : BddReal V := by
  refine ⟨measurable_of_tendsto_metrizable' (f := F) (g := V) atTop ?_ (tendsto_pi_nhds.2 lv), ?_⟩
  · intro P
    have hp := bv.1.comp (measurable_prodMk_left (x := P))
    simp only [Function.comp_def] at hp
    exact hp
  · obtain ⟨B, hB⟩ := bv.2
    exact ⟨B, fun z => le_of_tendsto' (lv z).abs fun P => hB (P, z)⟩

theorem contains_of_rise [Values T] {k : ℕ} (M : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1)
    (o : ∀ ζ, (y ζ).In (Neutral ·)) (p : 0 < h) (f : ∀ z ∈ unitBand Z ξ, m z⁻¹ = 0) (k0 : 0 < k) (small : k * (e / h) + h / 2 / k < ε)
    (rise : ∀ E ⊆ unitBand Z ξ, MeasurableSet E → let m' (ζ) := m ζ + extra E h ζ • y ζ
      (∃ B ξ, IsMarking B ξ m') ∧ energy T m + 2 * (volume.real E * h - e) ≤ energy T m') (t) : Contains T m y h t ξ ε := by
  have := M.marked
  choose V v using fun z => exists_value (T := T) M c (o z⁻¹) p t z
  have b : BddReal fun x : Z × _ => reply T m h t (y x.1⁻¹) x.1 x.2 := bdd_reply T M.marked Y h t
  have lim {φ : ℝ → ℝ} (l : LipschitzWith 1 φ) (z) : Tendsto (fun P => ∫ ω, φ (reply T m h t (y z⁻¹) z ω) ∂window D 1 P) atTop (𝓝 (φ (V z))) := by
    refine (one_mul (φ (V z)) ▸ (tendsto_mass D).mul_const (φ (V z)) :).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun P => ?_) (v z))
    have := (b.comp (measurable_prodMk_left (x := z))).map φ l.continuous
    rw [dist_comm]
    exact (abs_mean_sub this _).trans (mean_mono (.of_forall fun _ => (l.dist_le_mul _ _).trans_eq (one_mul _)) (this.sub (.const _)).abs ((b.comp (measurable_prodMk_left (x := z))).sub (.const (V z))).abs)
  have b' := b.comp (g := fun x : (ℝ × Z) × PrimePlace L => (x.1.2, x.2)) (by fun_prop)
  have bd {P : ℝ × Z → ℝ} (k : Measurable P) := bddReal_window (D := D) (G := fun (x : ℝ × Z) => reply T m h t (y x.2⁻¹) x.2) b' k
  let Fv : ℝ → Z → ℝ := fun P z => ∫ ω, reply T m h t (y z⁻¹) z ω ∂window D 1 P
  have lv (z : Z) : Tendsto (fun P => Fv P z) atTop (𝓝 (V z)) := lim (φ := id) .id z
  have bv : BddReal (fun x : ℝ × Z => Fv x.1 x.2) := bd measurable_fst
  have hV : BddReal V := measurableBoundedLimit (F := Fv) bv lv

  refine (tendsto_mean (F := fun P z => ∫ ω, max (1 - reply T m h t (y z⁻¹) z ω) 0 ∂window D 1 P) (bddReal_window (((BddReal.const 1).sub b').max (.const 0)) measurable_fst)
    (lim (φ := fun x => max (1 - x) 0) ((IsometryEquiv.subLeft (1 : ℝ)).isometry.lipschitzWith.max_const 0))).eventually_le_const
    ((worst_share (f := (1 - V ·)) ((BddReal.const 1).sub hV) k0 (by positivity) fun E s k => ?_).trans_lt small)
  obtain ⟨⟨_, _, M'⟩, l⟩ := rise E s k
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_of_le _ (Measure.restrict_mono s le_rfl)
  have := le_of_tendsto_of_tendsto' (tendsto_energy' M' t) (((tendsto_energy' M t).add (((tendsto_mean (μ := volume.restrict E) (f := V)
    (F := fun ξ z => ∫ ω, reply T m h t (y z⁻¹) z ω ∂window D 1 (ξ - Z.pos z)) (bd (measurable_fst.sub (Z.measurable_pos.comp measurable_snd)))
    fun z => (lv z).comp (tendsto_atTop_add_const_right _ _ tendsto_id)).const_mul h).const_mul 2)).add (tendsto_sq_total (confined_extra s k h)))
    (mean_rise M.marked Y n p s k (fun z m => f z (s m)) t)
  rw [integral_extra k] at this; rw [mean_sub (.const 1) hV, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]; field_simp; linarith

private theorem response_max {P R D H A Q : ℝ} (ha : R ≤ Q + H)
    (hb : -D ≤ A - Q) (hc : P ≤ A) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    max (1 - P) 0 + P - H ≤ max (1 - R) 0 + D + A := by
  rcases max_choice (1 - P) 0 with x | x <;>
    linarith only [x,ha,hb,hc,hd,hh,le_max_left (1 - R) 0,le_max_right (1 - R) 0]

private theorem slice_bounded {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {F : α × (β × γ) → ℝ}
    (b : BddReal F) (p : β) : BddReal fun x : α × γ => F (x.1, p, x.2) :=
  b.comp (g := fun x : α × γ => (x.1, p, x.2)) (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

private theorem slice_bounded_fixed {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {F : α × (β × γ) → ℝ}
    (b : BddReal F) (q : α) (p : β) : BddReal fun x : γ => F (q, p, x) :=
  b.comp (g := fun x : γ => (q, p, x)) (measurable_const.prodMk (measurable_const.prodMk measurable_id'))

private theorem integral_response_point {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g r : α → ℝ} (bf : BddReal f) (bg : BddReal g) (br : BddReal r)
    (a b c d : ℝ) (q : (∫ v, r v ∂μ) ≤ b + d)
    (p : ∀ᵐ v ∂μ, a + b - c ≤ f v + g v + r v) :
    a ≤ (∫ v, f v ∂μ) + (∫ v, g v ∂μ) + (c + d) := by
  have l := mean_mono (μ := μ) (f := fun _ => a + b - c) (g := fun v => f v + g v + r v)
    p (.const _) ((bf.add bg).add br)
  rw [mean_add (bf.add bg) br, mean_add bf bg, integral_const, probReal_univ, one_smul] at l
  linarith only [l, q]

private theorem integral_response_total {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g r : α → ℝ} (bf : BddReal f) (bg : BddReal g) (br : BddReal r)
    (a b : ℝ) (q : (∫ v, r v ∂μ) ≤ b)
    (p : ∀ v, f v ≤ g v + r v + a) :
    -(∫ v, g v ∂μ) ≤ b + a - ∫ v, f v ∂μ := by
  have l := mean_mono (μ := μ) (f := f) (g := fun v => g v + r v + a) (.of_forall p)
    bf ((bg.add br).add (.const _))
  rw [mean_add (bg.add br) (.const _), mean_add bg br, integral_const, probReal_univ, one_smul] at l
  linarith only [l, q]

set_option maxHeartbeats 900000 in
private theorem response_point (M : Marked m) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (o : ∀ ζ, (y ζ).In (Neutral ·))
    (p : 0 < h) (k : ∀ z, ‖T.avg m t z‖ ≤ K)
    (q : Nat.Primes) (z : Z) {H : ℝ}
    (hH : ∀ z, |(T.avg m t z).height.toReal / exp (Z.pos z - t)| ≤ H)
    (e0 : 0 < e) (large : 2 * H / h / log q ≤ e ^ 2) :
    max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 ≤ (∫ v, max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 ∂placesOver D q) +
      (∫ v, rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) ∂placesOver D q) + (h / 2 * K ^ 2 + e) := by
  have q0 := Integers.log_prime_pos q
  have typical := integral_rampPairing_le_pair D q (Δ := h * log q * exp (Z.pos z - t)) (by positivity) (T.height_avg_ne_top M t z)
    (z := y z⁻¹) (by simp [height_eq_zero.2 (o _)])
  rw [height_eq_zero.2 (o _), ENNReal.toReal_zero, zero_div, add_zero,
    show ∀ x, 2 * x / (h * log q * exp (Z.pos z - t)) = 2 * (x / exp (Z.pos z - t)) / h / log q by intro; simp only [div_eq_mul_inv, mul_inv_rev]; ring] at typical
  grw [n, le_of_abs_le (hH z), large, sqrt_sq e0.le] at typical
  have bu : BddReal fun v => max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 :=
    ((BddReal.const 1).sub (slice_bounded_fixed (bdd_reply T M (BddFlags.const (y z⁻¹)) 1 t) z q)).max (.const 0)
  have bv : BddReal fun v => rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) :=
    slice_bounded_fixed (bdd_ramp T M h t) z q
  have bw : BddReal fun v => response v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (y z⁻¹) :=
    (BddFlags.const (T.avg m t z)).response (.const (y z⁻¹)) measurable_id' (measurable_thick_comp (D := D) (measurable_const (a := h)) (measurable_const (a := Z.pos z - t)) (measurable_prodMk_left (x := q)))
  refine integral_response_point (μ := placesOver D q) bu bv bw _ (Flag.pair (T.avg m t z) (y z⁻¹)) (h / 2 * K ^ 2) e ?_
    ((ae_ord_pos D q).mono fun v v0 => ?_)
  · simpa only [PrimeDivisors.thick, one_mul] using typical
  ·
    have a := rampPairing_exchange v (y z⁻¹) (T.avg m t (z * T.θ (q, v))) (thick_pos (ω := (q, v)) v0 one_pos (Z.pos z - t)) p
    have b := abs_rampPairing_sub_left v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) (y z⁻¹) |>.trans
      (mul_le_of_le_one_right (rampDist_nonneg ..) (n _)) |> neg_le_of_abs_le
    have := Flag.norm_nonneg (T.avg m t (z * T.θ (q, v)))
    grw [k, show h * D.thick 1 (Z.pos z - t) (q, v) = D.thick h (Z.pos z - t) (q, v) by unfold PrimeDivisors.thick; ring] at a
    exact response_max (R := reply T m 1 t (y z⁻¹) z (q, v)) a b
      (pair_le_rampPairing v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (y z⁻¹))
      (rampDist_nonneg v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))))
      (mul_nonneg (by positivity) (sq_nonneg K))

private theorem signed_limit (D : PrimeDivisors L Nat.Primes) (ξ : ℝ)
    (f : Z → PrimePlace L → ℝ) (b : BddReal fun x : Z × PrimePlace L => f x.1 x.2)
    (a : ℝ) (c : ∀ᶠ P in atTop, ∫ z in unitBand Z ξ, ∫ ω, f z ω ∂window D 1 P ≤ ε)
    (h : ∀ᶠ q in cofinite, -(∫ z in unitBand Z ξ, ∫ v, f z (q,v) ∂placesOver D q) ≤ a) : -ε ≤ a := by
  let g (ω) := ∫ z in unitBand Z ξ, f z ω
  have bf : BddReal g := BddReal.integral (μ := volume.restrict (unitBand Z ξ)) (f := fun ω z => f z ω)
    (b.comp (g := fun x : PrimePlace L × Z => (x.2,x.1)) measurable_swap)
  have hm : ∀ᶠ q in cofinite, ∫ v, -g (q,v) ∂placesOver D q ≤ a := h.mono fun q e => by
    unfold g
    rw [integral_neg, ← mean_swap (f := fun z v => f z (q,v)) (slice_bounded b q)]
    exact e
  have hc := ge_of_tendsto (b := -ε) ((tendsto_mass D).mul_const a) ((Integers.eventually_primesIn hm 1).mp (c.mono fun P k l =>
    le_trans (by unfold g; rwa [integral_neg, neg_le_neg_iff, ← mean_swap (f := f) b]) (window_le (f := (-g ·)) bf.neg l)))
  rwa [one_mul] at hc

set_option maxHeartbeats 1100000 in
theorem Contains.pair (c : Contains T m y 1 t ξ ε) (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (o : ∀ ζ, (y ζ).In (Neutral ·)) (p : 0 < h)
    (k : ∀ z, ‖T.avg m t z‖ ≤ K) (thin : ∀ᶠ p in cofinite, ∫ z in unitBand Z ξ,
      ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.avg m t z) (T.avg m t (z * T.θ (p, v))) ∂placesOver D p ≤ η) :
    ∫ z in unitBand Z ξ, max (1 - pair (T.avg m t z) (y z⁻¹)) 0 ≤ ε + η + h / 2 * K ^ 2 := by
  refine le_of_forall_pos_le_add fun e e0 => ?_
  obtain ⟨H, hH⟩ := (T.bddReal_height_avg M t).2
  have b : BddReal fun x : Z × PrimePlace L => max (1 - reply T m 1 t (y x.1⁻¹) x.1 x.2) 0 :=
    ((BddReal.const 1).sub (bdd_reply T M Y 1 t)).max (.const 0)
  suffices -ε ≤ η + h / 2 * K ^ 2 + e - ∫ z in unitBand Z ξ, max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 by
    linarith only [this]
  refine signed_limit D ξ (fun z ω => max (1 - reply T m 1 t (y z⁻¹) z ω) 0) b _ c ?_
  filter_upwards [thin, (Integers.tendsto_log_prime.const_div_atTop (2 * H / h)).eventually_le_const (pow_pos e0 2)] with q thin large
  have q0 := Integers.log_prime_pos q
  have ub : BddReal fun x : Z × L.Place => max (1 - reply T m 1 t (y x.1⁻¹) x.1 (q, x.2)) 0 :=
    slice_bounded b q
  have u : BddReal fun z => ∫ v, max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 ∂placesOver D q :=
    BddReal.integral (μ := placesOver D q) (f := fun z v => max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0) ub
  have v : BddReal fun z => ∫ v, rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) ∂placesOver D q :=
    BddReal.integral (μ := placesOver D q) (f := fun z v => rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))))
      (slice_bounded (bdd_ramp T M h t) q)
  suffices ∀ z, max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 ≤ (∫ v, max (1 - reply T m 1 t (y z⁻¹) z (q, v)) 0 ∂placesOver D q) +
      (∫ v, rampDist v (D.thick h (Z.pos z - t) (q, v)) (T.avg m t z) (T.avg m t (z * T.θ (q, v))) ∂placesOver D q) + (h / 2 * K ^ 2 + e) by
    have fr : BddReal fun z => max (1 - Flag.pair (T.avg m t z) (y z⁻¹)) 0 :=
      ((BddReal.const 1).sub ((T.bddFlags_avg M (measurable_const (a := t)) measurable_id').pair (Y.comp measurable_inv))).max (.const 0)
    rw [add_assoc η]
    exact integral_response_total (μ := volume.restrict (unitBand Z ξ)) fr u v _ η thin this
  exact fun z => response_point M n o p k q z hH e0 large

end GaussianFoundations.SlidingFunctions.Box
end
end

-- SlidingFunctions/Digits/Staircase.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
end GaussianFoundations.SlidingFunctions
section
open GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory
variable {L : Lin} [World L] {ℓ m n s N A B : ℕ} {α ι G : Type} [Fintype ι]

namespace GaussianFoundations.SlidingFunctions.Stair
end GaussianFoundations.SlidingFunctions.Stair
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Stair
variable [Fact (1 < ℓ)] {J : Type} [Fintype J] (φ : J ↪ Digit) {F F' : State ℓ → J → Fin ℓ} {γ γ' : Gate Digit (Fin ℓ)} (R : Digits L ℓ)

theorem GaussianFoundations.SlidingFunctions.Stair.exists_chart (h : Reads F (Fintype.card J)) : ∃ γ : Gate Digit (Fin ℓ), ∀ x j, γ.1 x (φ j) = F x j := by
  have r : Reads (fun (x : State ℓ) j => x (φ j)) (Fintype.card J) := by
    simpa using Reads.of_digits (k := fun (x : State ℓ) j => x (φ j)) (T := .map φ .univ) (by simp [funext_iff, -Sum.forall, EqOn])
  obtain ⟨T, d⟩ := r.1.pair h.1
  obtain ⟨γ, -, e⟩ := exists_gate_of_law_eq (dependsOn_map d (·.1)) (dependsOn_map d (·.2)) fun a =>
    (r.law (by simp [Nat.card_fun]) a).trans (h.law (by simp [Nat.card_fun]) a).symm
  exact ⟨γ, fun x => congrFun (e x)⟩

omit [Fintype J]
variable {φ} (g : ∀ x j, γ.1 x (φ j) = F x j)
include g

theorem GaussianFoundations.SlidingFunctions.Stair.flag_eq {k : State ℓ → α} {T : Finset J} (e : ∀ x y, k x = k y ↔ EqOn (F x) (F y) T) :
    Reads k T.card ∧ R.flag k = R.gate γ⁻¹ • R.q ((ones T).embDomain φ) := by
  classical
  have q x y : k x = k y ↔ EqOn (γ.1 x) (γ.1 y) (T.map φ) := by simp [e, EqOn, -Sum.forall, g]
  refine ⟨by simpa using Reads.of_iff_gate_eqOn q, (R.flag_eq q).trans ?_⟩
  congr; ext i
  by_cases m : i ∈ range φ
  · obtain ⟨j, rfl⟩ := m; simp [ones_apply]
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ m, ones_of_notMem (by grind)]

omit [Fact (1 < ℓ)] in
theorem GaussianFoundations.SlidingFunctions.Stair.chart_eq (g' : ∀ x j, γ'.1 x (φ j) = F' x j) {w : J →₀ ℝ} (p : ∀ j, 0 ≤ w j)
    (e : ∀ τ x y, EqOn (F x) (F y) {j | τ ≤ w j} ↔ EqOn (F' x) (F' y) {j | τ ≤ w j}) :
    R.gate γ⁻¹ • R.q (w.embDomain φ) = R.gate γ'⁻¹ • R.q (w.embDomain φ) := R.gate_inv_smul_q_eq_of_eqOn_iff fun τ x y => by
  have : {i | τ ≤ w.embDomain φ i} = if τ ≤ 0 then univ else φ '' {j | τ ≤ w j} := Set.ext fun i => by
    by_cases m : i ∈ range φ
    · obtain ⟨j, rfl⟩ := m; split_ifs with t <;> simp; exact t.trans (p j)
    · rw [mem_ofPred_eq, Finsupp.embDomain_of_notMem_range _ _ _ m]; grind
  rw [this]; split_ifs
  · simp
  · simpa [EqOn, -Sum.forall, g, g'] using e τ x y

end

theorem GaussianFoundations.SlidingFunctions.Digits.exists_stair [Fact (1 < ℓ)] (R : Digits L ℓ) {k₀ : State ℓ → α} {k : Fin A → ι → State ℓ → G} (card : Nat.card G = ℓ ^ B)
    (r : Reads k₀ m) (h : Reads (fun x => (k₀ x, fun a i => k a i x)) (m + A * Fintype.card ι * B)) :
    ∃ ϱ, IsOrthogonalStaircase ϱ (fun i => (√(A * B : ℕ))⁻¹ • R.flag fun x a => k a i x) ∧ ∀ i (k' : Fin A → State ℓ → G),
      (∀ a x y, k₀ x = k₀ y → (∀ a' < a, ∀ j, k a' j x = k a' j y) → (k' a x = k' a y ↔ k a i x = k a i y)) →
        Reads (fun x a => k' a x) (A * B) ∧
          ϱ + (√(A * B : ℕ))⁻¹ • R.flag (fun x a => k' a x) = ϱ + (√(A * B : ℕ))⁻¹ • R.flag fun x a => k a i x := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ NeZero.ne _)
  obtain ⟨e⟩ : Nonempty (G ≃ (Fin B → Fin ℓ)) := Finite.card_eq.1 (by simp [card])
  obtain ⟨S, rfl⟩ := Infinite.exists_subset_card_eq Digit m
  obtain ⟨f, hf⟩ := r.exists_digitRegister_labelling
  let J := S ⊕ Fin A × ι × Fin B
  obtain ⟨φ⟩ : Nonempty (J ↪ Digit) := (nonempty_embedding_nat J).map (·.trans .inr)
  let F (k : Fin A → ι → State ℓ → G) x : J → Fin ℓ := Sum.elim (f x) fun p => e (k p.1 p.2.1 x) p.2.2
  have E u v : (∀ b, e u b = e v b) ↔ u = v := by simp [← funext_iff]
  have H : Reads (F k) (Fintype.card J) := by
    convert h.congr (k' := F k) (by simp [F, ← hf, funext_iff, J, E]); simp [J, mul_assoc]
  obtain ⟨γ, g⟩ := Stair.exists_chart φ H
  let T i : Finset J := .map .inr (.univ ×ˢ {i} ×ˢ .univ)
  have flag {k} {γ : Gate Digit (Fin ℓ)} (g : ∀ x j, γ.1 x (φ j) = F k x j) i :=
    Stair.flag_eq R g (k := fun x a => k a i x) (T := T i) (by simp [T, F, J, EqOn, funext_iff, ← E]; grind)
  let w (u : ι → ℝ) : J →₀ ℝ := Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => A) fun p => A - 1 - p.1 + u p.2.1)
  have lt (a : Fin A) : (a : ℝ) + 1 ≤ A := mod_cast a.2
  have pos {u} (p : ∀ i, 0 ≤ u i) : ∀ j, 0 ≤ w u j := by rintro (_ | ⟨a, i, _⟩) <;> simp [w]; linarith [lt a, p i]
  have t : 0 ≤ (√(A * B : ℕ))⁻¹ := by positivity
  have C := isFlatCone_chart R.toCharts (R.gate γ⁻¹)
  have mem {v : J →₀ ℝ} (p : 0 ≤ v) := C.smul t ⟨v.embDomain φ, by simpa [Finsupp.embDomain_eq_mapDomain] using Finsupp.mapDomain_nonneg p, rfl⟩
  refine ⟨_, ⟨⟨_, C, mem (pos (u := 0) (by simp)), fun i => (flag g i).2 ▸ mem fun j => by rw [ones_apply]; split <;> simp⟩, fun i => ?_,
    fun i j n => ?_⟩, fun i k' q => ?_⟩
  · rw [Flag.norm_smul _ t, R.norm_flag (flag g i).1, show (T i).card = A * B by simp [T]]; exact inv_mul_le_one
  · beta_reduce
    rw [pair_smul_left _ _ t, pair_smul_right _ _ t, (flag g i).2, (flag g j).2, pair_aut, R.pair_q, Finsupp.sum_embDomain, sum_ones]
    simp [T, ones_apply, n, n.symm]
    right; rintro x a b rfl a' b' h; exact n (congrArg (fun p => p.2.1) (Embedding.inr.injective h)).symm
  let K a j := if j = i then k' a else k a j
  have key (U : Fin A → ι → Prop) (low : ∀ a j, U a j → ∀ a' < a, ∀ j', U a' j') {x y} (z : ∀ a j, U a j → k₀ x = k₀ y) :
      (∀ a j, U a j → K a j x = K a j y) ↔ ∀ a j, U a j → k a j x = k a j y := by
    have step a j (u : U a j) (p : ∀ a' < a, ∀ j, U a' j → k a' j x = k a' j y) : K a j x = K a j y ↔ k a j x = k a j y := by
      simp only [K]; split_ifs with c; exacts [c ▸ q a x y (z a j u) fun a' l j' => p a' l j' (low a j u a' l j'), .rfl]
    refine ⟨fun p a => ?_, fun p a j u => (step a j u fun a' _ => p a').2 (p a j u)⟩
    induction a using WellFoundedLT.induction with | _ a ih => exact fun j u => (step a j u ih).1 (p a j u)
  obtain ⟨γ', g'⟩ := Stair.exists_chart φ (H.congr (k' := F K) fun x y => by
    have := fun z : k₀ x = k₀ y => key (fun _ _ => True) (by simp) fun _ _ _ => z
    simpa [F, ← hf, funext_iff, J, E] using this)
  have same {u : ι → ℝ} (p : ∀ i, u i ∈ Icc 0 1) := Stair.chart_eq R g' g (pos fun i => (p i).1) fun τ x y => by
    have o (k) : EqOn (F k x) (F k y) {j | τ ≤ w u j} ↔ (τ ≤ A → k₀ x = k₀ y) ∧ ∀ (a : Fin A) j, τ ≤ A - 1 - a + u j → k a j x = k a j y := by
      simp [EqOn, F, J, w, ← hf, ← E, funext_iff, -Subtype.forall]; grind
    rw [o, o]
    refine and_congr_right fun z => key _ (fun a j l a' b j' => ?_) fun a j l => z (by linarith [(p j).2, a.1.cast_nonneg (α := ℝ)])
    linarith [show (a' : ℝ) + 1 ≤ a from mod_cast b, (p j).2, (p j').1]
  have add : w 0 + ones (T i) = w (Pi.single i 1) := by ext (_ | ⟨a, j, b⟩) <;> simp [w, T, J, ones_apply, Pi.single_apply, eq_comm]
  obtain ⟨r', e'⟩ := flag g' i
  simp only [K, ↓reduceIte] at r' e'
  refine ⟨by simpa [T] using r', ?_⟩
  beta_reduce; nth_rw 1 [← same (u := 0) (by simp)]
  simp only [e', (flag g i).2, ← Flag.smul_add _ _ t, ← aut_add, ← R.q_add, ← Finsupp.embDomain_add, add]
  rw [same fun j => by rw [Pi.single_apply]; split <;> simp]

variable [Fact ℓ.Prime] {R : Digits L ℓ}

theorem GaussianFoundations.SlidingFunctions.Stair.exists_digits (ℓ N : ℕ) [Fact ℓ.Prime] : ∃ d : Fin N → ZMod (ℓ ^ N) → Fin ℓ,
    ∀ a ≤ N, ∀ u v, (∀ i : Fin N, i < a → d i u = d i v) ↔ (ℓ : ZMod (ℓ ^ N)) ^ a ∣ v - u := by
  choose d e using fun u : ZMod (ℓ ^ N) => Boxes.exists_numeral u.val_lt
  refine ⟨fun i u => d u i.rev, fun a l u v => .trans (.trans ?_ (Boxes.dvd_numeral_sub (d u) (d v) l).symm) ?_⟩
  · rw [Fin.rev_surjective.forall]; simp only [Fin.rev_rev]; simp only [Fin.forall_iff, Fin.val_rev]; grind
  rw [e, e]
  refine ⟨fun h => by simpa using Int.cast_dvd_cast (α := ZMod (ℓ ^ N)) _ _ h, fun h => ?_⟩
  have := map_dvd (ZMod.castHom (pow_dvd_pow ℓ l) (ZMod (ℓ ^ a))) h
  rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub] at this
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; simpa

theorem GaussianFoundations.Motives.Boxes.Register.exists_reads {I V W : Type} [AddCommGroup V] [AddCommGroup W] (K : Register I (Fin ℓ) V) (f : V →+ W) :
    ∃ m, Reads (fun x => f (K.read x)) m :=
  let ⟨m, _, e⟩ := (Nat.dvd_prime_pow Fact.out).1 (K.card_eq ▸ AddSubgroup.card_range_dvd f); ⟨m, K.reads_hom f e⟩

theorem GaussianFoundations.SlidingFunctions.Lead.exists_stair (c : Lead R) {b : ι → Fin s → ℤ_[ℓ]} (h : LinearIndependent ℤ_[ℓ] b) :
    ∃ a, ∀ N > 0, ∀ n ≥ N + a, ∀ K : Finset ℕ, ∃ (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag), IsOrthogonalStaircase ϱ y ∧ ∀ i (e : ι → ℤ_[ℓ]) δ, DependsOn δ K →
      d2 (ϱ + c.mark N n (b i + ∑ j, (ℓ * e j) • b j) δ) (ϱ + y i) ≤ c.C / √N := by
  classical
  obtain ⟨a, solve⟩ := exists_solve h
  refine ⟨a, fun N p n l K => ?_⟩
  obtain ⟨d, D⟩ := Stair.exists_digits ℓ N
  have inj u v : (∀ i, d i u = d i v) ↔ u = v := by
    simpa only [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero, eq_comm (a := v), Fin.is_lt, true_imp_iff] using D N le_rfl u v
  let k₀ (x : State ℓ) := (fun j => ℓ ^ N • coefficient 0 n (b j) x, K.restrict (x ∘ .inr))
  let k j x := lead (ℓ ^ N) (coefficient 0 n (b j) x)
  obtain ⟨m, r⟩ : ∃ m, Reads k₀ m := by
    obtain ⟨m, r⟩ := (register ℓ 0 s n).exists_reads (.mk' (fun v j => ℓ ^ N • (residue n (b j) ⬝ᵥ v).toAddCircle) (by simp [Pi.add_def (ι := ι)]))
    exact ⟨_, (r.pair (Reads.digits K).controls (dependsOn_map (register ℓ 0 s n).dependsOn _)
      ((dependsOn_inr _).mono (by simp [subset_def]))).congr (by simp [k₀, coefficient_eq_read])⟩
  have H := reads_of_gates (a := fun x j => k j x) (m := N * Fintype.card ι * 1) r
    ⟨block 0 s 0 n, fun x y e => by simp [k, dependsOn_coefficient _ _ _ e]⟩ (by simp [pow_mul]) fun w => by
      obtain ⟨t, rfl⟩ := exists_add_of_le l
      obtain ⟨v, e⟩ := solve fun j => ℓ ^ t * (w j).val
      have q j : fracPow (N + a + t) (b j ⬝ᵥ v) = (w j).toAddCircle := by
        rw [e, ← mul_assoc, ← pow_add, add_assoc, fracPow_pow_mul, fracPow_apply, map_natCast, ZMod.natCast_zmod_val]
      have z j : ℓ ^ N • (w j).toAddCircle = 0 := by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self]; simp
      refine ⟨(push 0 (N + a + t) fun _ => v)⁻¹, fun x => ?_⟩
      rw [← pull]; simp [k₀, k, coefficient_push (.const v), q, z, lead_add_toAddCircle, funext_iff]
  obtain ⟨ϱ, S, E⟩ := R.exists_stair (k := fun a j x => d a (k j x)) (B := 1) (by simp) r
    (H.congr fun x y => by simp only [Prod.mk.injEq, funext_iff, ← inj]; grind)
  refine ⟨ϱ, _, S, fun i e δ f => ?_⟩
  let X (x : State ℓ) := coefficient 0 n (b i + ∑ j, (ℓ * e j) • b j) x + δ (x ∘ .inr)
  have V : IsVariable N X := by
    have u : IsUnit (1 + ℓ * e i) := by
      simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -e i) PadicInt.p_nonunit)
    obtain ⟨w, q⟩ := u.exists_right_inv
    obtain ⟨v, k⟩ := solve (Pi.single i w)
    refine (Ample.of_eq (v := v) ?_ p l).isVariable ⟨K, f⟩
    simp [sum_dotProduct, k, Pi.single_apply]; linear_combination (ℓ : ℤ_[ℓ]) ^ a * q
  let z j := (PadicInt.toZModPow n (e j)).val
  have lin x : X x = coefficient 0 n (b i) x + ∑ j, (ℓ * z j) • coefficient 0 n (b j) x + δ (x ∘ .inr) := by
    simp only [X, coefficient_eq, add_dotProduct, sum_dotProduct, map_add, map_sum, smul_dotProduct, ← map_nsmul]; simp [fracPow_apply, z]
  have diff {x y} (q : k₀ x = k₀ y) : lead (ℓ ^ N) (X y) - lead (ℓ ^ N) (X x) = k i y - k i x + ∑ j, (ℓ * z j) • (k j y - k j x) := by
    obtain ⟨q, u⟩ := Prod.mk.inj q
    have t j : coefficient 0 n (b j) y = coefficient 0 n (b j) x + (k j y - k j x).toAddCircle := by
      obtain ⟨t, -, e⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos (ℓ ^ N))).1 ((smul_sub ..).trans (sub_eq_zero.2 (congrFun q j).symm))
      rw [mul_one, ← ZMod.toAddCircle_natCast, eq_sub_iff_add_eq'] at e
      simp [k, ← e, lead_add_toAddCircle]
    rw [sub_eq_iff_eq_add', ← lead_add_toAddCircle]; congr 1
    simp only [lin, t, f (restrict_eq_iff_eqOn.1 u), map_add, map_sum, map_nsmul, smul_add, Finset.sum_add_distrib]; abel
  obtain ⟨-, E⟩ := E i (fun a x => d a (lead (ℓ ^ N) (X x))) fun a x y q u => by
    have t j := (D a a.2.le _ _).1 fun a' l => u a' l j
    have S : (ℓ : ZMod (ℓ ^ N)) ^ (a.1 + 1) ∣ ∑ j, (ℓ * z j) • (k j y - k j x) :=
      Finset.dvd_sum fun j _ => by rw [pow_succ', nsmul_eq_mul]; exact mul_dvd_mul (by simp) (t j)
    have next {u v} (h : (ℓ : ZMod (ℓ ^ N)) ^ a.1 ∣ v - u) : d a u = d a v ↔ (ℓ : ZMod (ℓ ^ N)) ^ (a.1 + 1) ∣ v - u := by
      rw [← D _ a.2]; rw [← D _ a.2.le] at h
      exact ⟨fun e i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (h i) (Fin.ext · ▸ e), fun h => h a (by simp)⟩
    rw [next (t i), next (diff q ▸ (t i).add ((pow_dvd_pow _ (by simp)).trans S)), diff q, dvd_add_left S]
  grw [← E, d2_add_add_le, R.flag_congr (k' := fun x => lead (ℓ ^ N) (X x)) (by simp only [funext_iff, inj, implies_true])]
  simpa [mark] using c.near V

end
end
end

-- SlidingFunctions/Purity/Cancellation.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window primesIn mem_primesIn eventually_primesIn)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {S : GaloisData ⊥ ℓ} {ι : ℚ_[ℓ] →+* ℂ} {x : Fin M.s → ℤ_[ℓ]} {ξ a : ℕ → ℝ}

theorem ae_isFrobMod (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, IsFrobMod p (T.galois (T.θ (p, v))) := T.isFrobenius p

theorem integral_places {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : PrimePlace L → E} {len P : ℝ}
    (h : ∀ p ∈ primesIn len P, Integrable (fun v => F (p, v)) (placesOver D p)) :
    ∫ ω, F ω ∂window D len P = ∑ p ∈ primesIn len P, (log p / p) • ∫ v, F (p, v) ∂placesOver D p := by
  have e : window D len P = ∑ p ∈ primesIn len P, ENNReal.ofReal (log p / p) • (placesOver D p).map (Prod.mk p) := by
    ext s
    simp [Integers.window_apply, (measurableEmbedding_prodMk_left _).map_apply, preimage]
  rw [e, integral_finsetSum_measure fun p m => ((measurableEmbedding_prodMk_left p).integrable_map_iff.2 (h p m)).smul_measure (by simp)]
  simp only [integral_smul_measure, (measurableEmbedding_prodMk_left _).integral_map, ENNReal.toReal_ofReal (Integers.weight_pos _).le]

theorem integral_primes {F : PrimePlace L → ℝ} {f : Nat.Primes → ℝ} {len P : ℝ} (h : ∀ p ∈ primesIn len P, ∀ᵐ v ∂placesOver D p, f p = F (p, v)) :
    ∫ ω, F ω ∂window D len P = ∑ p ∈ primesIn len P, (log p / p) • f p := by
  rw [integral_places fun p m => (integrable_const _).congr (h p m)]
  exact Finset.sum_congr rfl fun p m => by simp [← integral_congr_ae (h p m)]

theorem measurable_int (x i) : Measurable fun θ => (M.int x i (T.galois θ) : ℝ) := by
  borelize ℤ_[ℓ]
  classical
  have m : Measurable fun y : ℤ_[ℓ] => ((if h : ∃ a : ℤ, y = a then h.choose else 0 : ℤ) : ℝ) :=
    (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne <| (countable_range (Int.cast : ℤ → ℤ_[ℓ])).mono fun y h => by
      by_contra n
      exact h (by rw [dite_eq_right fun ⟨a, e⟩ => n ⟨a, e.symm⟩, Int.cast_zero])
  exact m.comp (f := fun θ => M.form i (T.galois θ) ⬝ᵥ x) (Continuous.measurable (by unfold Coefs.form; fun_prop))

theorem exists_space (M : Coefs ℓ) [Space T c M] : ∃ V : Submodule ℂ (Z → ℂ), FiniteDimensional ℂ V ∧
    ∀ φ, φ ∈ V ↔ Continuous φ ∧ T.Slide c M (fun _ ζ => (φ ζ).re) ∧ T.Slide c M fun _ ζ => (φ ζ).im := by
  let V : Submodule ℂ (Z → ℂ) := {
    carrier := {φ | Continuous φ ∧ T.Slide c M (fun _ ζ => (φ ζ).re) ∧ T.Slide c M fun _ ζ => (φ ζ).im}
    zero_mem' := ⟨continuous_const, Space.zero, Space.zero⟩, add_mem' h k := ⟨h.1.add k.1, Space.add h.2.1 k.2.1, Space.add h.2.2 k.2.2⟩
    smul_mem' a φ h := ⟨h.1.const_smul a, by convert Space.add (Space.smul a.re h.2.1) (Space.smul (-a.im) h.2.2); simp [sub_eq_add_neg],
      Space.add (Space.smul a.re h.2.2) (Space.smul a.im h.2.1)⟩ }
  refine ⟨V, ?_, fun _ => .rfl⟩
  obtain ⟨𝒮, _, -, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  let f : V →ₗ[ℝ] 𝒮 × 𝒮 := {
    toFun φ := (⟨fun _ => ⟨_, Complex.continuous_re.comp φ.2.1⟩, (h _).2 φ.2.2.1⟩, ⟨fun _ => ⟨_, Complex.continuous_im.comp φ.2.1⟩, (h _).2 φ.2.2.2⟩)
    map_add' _ _ := rfl
    map_smul' _ _ := by ext <;> simp }
  have : FiniteDimensional ℝ V := .of_injective f fun φ ψ e => Subtype.ext <| funext fun ζ =>
    Complex.ext (congrArg (·.1.1 0 ζ) e) (congrArg (·.2.1 0 ζ) e)
  exact .right ℝ ℂ V

section
variable [Space T c M] [Tate T c] (of : M.IsModuleOfSystem S) (t : M.t = 0) (no : ∀ j : ℤ, cyclo ι ^ j ∉ pieces ⊤ (S.char ι))
include of t no

theorem integral_slide {φ : Z → ℝ} (h : T.Slide c M fun _ => φ) {g : ℝ → ℝ} (cg : Continuous g) (a b : ℝ) :
    ∫ ζ in Z.pos ⁻¹' Ico a b, φ ζ * g (Z.pos ζ) = 0 := by
  obtain ⟨ψ, e⟩ := Space.exists_continuous h
  have s : T.Slide c M fun _ => ψ 0 := Space.congr h fun _ => ⟨(ψ 0).measurable, Means.locallyBounded (ψ 0).2, e 0⟩
  obtain ⟨V, _, m⟩ := exists_space T c M
  by_contra ne
  obtain ⟨α, k⟩ := exists_exp V (fun φ k => ((m φ).1 k).1) (fun z φ k => by
      rw [m] at k ⊢; exact ⟨k.1.comp (by fun_prop), Space.translate z k.2.1, Space.translate z k.2.2⟩)
    (φ := fun ζ => ψ 0 ζ) ((m _).2 ⟨by fun_prop, s, Space.zero⟩) cg (a := a) (b := b) (by
      simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_ne_zero]
      rw [← integral_indicator (Z.measurable_pos measurableSet_Ico)] at ne
      refine ne_of_eq_of_ne (integral_congr_ae ((e 0).mono fun ζ k => ?_)) ne
      by_cases h : Z.pos ζ ∈ Ico a b <;> simp [h, k, -mem_Ico])
  obtain ⟨j, -, k⟩ := Tate.out (T := T) (c := c) ι of t ((m _).1 k).2.1 ((m _).1 k).2.2
  exact no j k

variable [MeansSlide T c M] (int : M.IsIntegral x)
include c int

theorem tendsto_window (r : Tendsto ξ atTop atTop)
    (b : ∀ B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |log ω.1 - ξ i| ≤ B → |a i * M.int x 0 (T.galois (T.θ ω))| ≤ C)
    {g : ℝ → ℝ} (cg : Continuous g) (s len : ℝ) :
    Tendsto (fun i => ∫ ω, a i * M.int x 0 (T.galois (T.θ ω)) * g (log ω.1 - ξ i) ∂window D len (ξ i + s)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun n l => ?_
  obtain ⟨k, -, φ, h⟩ := T.exists_hasMean (ψ := fun i θ => a (n i) * M.int x 0 (T.galois θ)) (r.comp l)
    (fun _ => (measurable_int T x 0).const_mul _) fun B => (b B).imp fun _ h => l.eventually h
  have sl : T.Slide c M fun _ => φ := MeansSlide.out int fun i => by rwa [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)]
  have := (h.mul_continuous (cg.comp Z.continuous_pos)).tendsto_window s len
  simp only [Function.comp_apply, integral_slide T c of t no sl cg, Means.pos_div, Z.pos_real] at this
  exact ⟨k, this⟩

include T in
theorem cancels {u : Nat.Primes → ℝ} (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int x 0 σ = u p) : Cancels u := by
  intro ξ a r b len g cg
  refine (tendsto_window T c of t no int (a := a) r (fun B => (b B).imp fun C k => ?_) cg 0 len).congr' ?_
  · filter_upwards [(tendsto_atTop_add_const_right _ (-B) r).eventually (eventually_primesIn e (2 * B + 1))] with i e
    refine ae_weights.2 fun p => (ae_isFrobMod T p).mono fun v f l => ?_
    rw [e p (mem_primesIn.2 (by simp only at l; grind)) _ f]
    exact k i p l
  · filter_upwards [r.eventually (eventually_primesIn e len)] with i e
    rw [add_zero, integral_primes (f := fun p => a i * u p * g (log p - ξ i))]
    · rfl
    · exact fun p m => (ae_isFrobMod T p).mono fun v f => by simp only [e p m _ f]

end

theorem flat [TraceLocalUpperBound T M] {u : Nat.Primes → ℝ} (e : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = u p) : Flat u := by
  obtain ⟨δ, pos, h⟩ := TraceLocalUpperBound.out (T := T) (M := M)
  refine ⟨δ, pos, ?_⟩
  filter_upwards [h, e, (tendsto_atTop_add_const_right _ (-1) Integers.tendsto_log_prime).eventually (eventually_primesIn e 1)] with p h e e'
  obtain ⟨v, h, f⟩ := (h.and (ae_isFrobMod T p)).exists
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun q _ => (Integers.weight_pos q).le),
    ENNReal.ofReal_sum_of_nonneg fun q _ => (Integers.weight_pos q).le, Finset.sum_filter]
  rw [e _ f, Integers.window_apply] at h
  refine h.trans (Finset.sum_le_sum fun q m => ?_)
  split_ifs with l
  · exact mul_le_of_le_one_right' prob_le_one
  · rw [measure_eq_zero_iff_ae_notMem.2 ((ae_isFrobMod T q).mono fun v f => by simpa only [mem_ofPred_eq, e' q m _ f]), mul_zero]

variable (ℓ) in
class Cancellation : Prop where
  cancels {S : GaloisData ⊥ ℓ} {M : Coefs ℓ} {ι x} {u : Nat.Primes → ℝ} : M.IsModuleOfSystem S → M.t = 0 → (∀ j : ℤ, cyclo ι ^ j ∉ pieces ⊤ (S.char ι)) →
    M.IsIntegral x → (∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int x 0 σ = u p) → Cancels u
  flat {S : GaloisData ⊥ ℓ} {M : Coefs ℓ} {u : Nat.Primes → ℝ} : M.IsModuleOfSystem S → M.t = 0 →
    (∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = u p) → Flat u

theorem cancellation [Tate T c] (h : ∀ (S : GaloisData ⊥ ℓ) (M : Coefs ℓ), M.IsModuleOfSystem S → M.t = 0 → Space T c M ∧ MeansSlide T c M ∧ TraceLocalUpperBound T M) :
    Cancellation ℓ where
  cancels of t no int e := by obtain ⟨_, _, _⟩ := h _ _ of t; exact cancels T c of t no int e
  flat of t e := by obtain ⟨_, _, _⟩ := h _ _ of t; exact flat T e

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Purity/Weight.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter Real NumberField IsDedekindDomain
open IntermediateField (fixingSubgroup_bot)
open scoped Classical
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {M : Coefs ℓ} {w : ℤ}

theorem int_eq {S : GaloisData k ℓ} (of : M.IsModuleOfSystem S) {a : ℤ} (e : S.f σ = a) : M.int M.f 0 σ = a := by
  have h : M.form 0 σ ⬝ᵥ M.f = a := Subtype.ext ((of σ).trans e)
  have x : ∃ a : ℤ, M.form 0 σ ⬝ᵥ M.f = a := ⟨a, h⟩
  simp only [Coefs.int, x, dite_true]
  exact_mod_cast x.choose_spec.symm.trans h

theorem isFrobenius_normOf {𝔭} {σ : k.fixingSubgroup} (h : IsFrobAt 𝔭 σ) : IsFrobenius (normOf 𝔭) σ := by
  obtain ⟨P, a, b, c⟩ := h
  exact ⟨P, a, by simpa [normOf] using (P.mem_of_liesOver 𝔭.asIdeal _).1 𝔭.asIdeal.absNorm_mem, c⟩

theorem isSystem_top (S : GaloisData ⊥ ℓ) (ι) : IsSystem ι ⊤ (S.char ι) := by simpa using S.isSystem ι

def tr (f : GalQ → ℂ) (p : ℕ) : ℝ := (f (frobOf p)).re

variable [Calculus]

theorem mult_cycloPow {g : GalQ → ℂ} (c : IsChar ⊤ f) (d : IsChar ⊤ g) (w) :
    mult ⊤ (f * g) (cycloPow ι w) = ((pieces ⊤ g).map fun u => mult ⊤ f (⇑(cycloPow ι w) * dual u)).sum := by
  refine (d.map_eq (fun g => mult ⊤ (f * g) (cycloPow ι w)) fun x y a b => by simp only [mul_add, (c.mul a).mult_add (c.mul b)]).trans ?_
  refine congrArg _ (Multiset.map_congr rfl fun u m => ?_)
  have i := (isIrr_of_mem m).dual.twist (cycloPow ι w)
  rw [← Products.mult_mul_dual c i, ← (c.mul i.isChar.dual).mult_twist (cycloPow ι w)]
  congr 1 <;> funext σ
  · have : cycloPow ι w σ ≠ 0 := zpow_ne_zero _ cyclo_ne_zero
    simp only [Pi.mul_apply, dual, inv_inv, map_inv]; field_simp
  · simp

theorem cycloPow_frob (hp : p.Prime) (n : p ≠ ℓ) (h : IsFrobMod p σ) : cycloPow ι w σ = (p : ℂ) ^ w := by
  rw [cycloPow_apply, Operations.cyclo_frob hp n h]

variable [IntegerFacts]

theorem cast_int {S : GaloisData k ℓ} (ι) (of : M.IsModuleOfSystem S) (g : S.Good p) (h : IsFrobMod p σ) : M.int M.f 0 σ = S.char ι σ := by
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g h 1
  rw [pow_one] at e
  simp [int_eq of e, GaloisData.char, e]

section
variable {S : GaloisData ⊥ ℓ}

theorem char_frob (g : S.Good p) (h : IsFrobMod p σ) : S.char ι σ = tr (S.char ι) p := by
  have := (g.isGood ι).frob_pow (isSystem_top S ι).isChar.mem_classes h (isFrobenius_frobOf g.prime).mod 1
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g h 1
  simp only [pow_one] at this e
  rw [tr, ← this]
  simp [GaloisData.char, e]

theorem int_tr (ι) (of : M.IsModuleOfSystem S) : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobMod p σ → M.int M.f 0 σ = tr (S.char ι) p :=
  (eventually_good S).mono fun _ g _ h => mod_cast (cast_int ι of g h).trans (char_frob g h)

theorem grows_of_small {β} (h : SmallTraces S.ρ β) : Grows (fun p => tr (S.char ι) p) β := by
  refine grows_of_eventually (C := S.r) ((eventually_good S).mono fun p g => ?_)
  obtain ⟨a, e, l⟩ := IntegerFacts.f_pow g (isFrobenius_frobOf g.prime).mod 1
  rw [pow_one] at e
  simpa [tr, GaloisData.char, e, rpow_def_of_pos (Integers.prime_pos p), mul_comm] using l β h

theorem small_of_grows {β} (h : Grows (fun p => tr (S.char ι) p) β) : SmallTraces S.ρ β := by
  obtain ⟨C, -, h⟩ := h
  refine ⟨C, Densities.densityOne_iff.2 <| (usual_of_cofinite (eventually_good S)).mono ?_⟩
  rintro _ g 𝔭 rfl σ f
  have f := (isFrobenius_normOf f).mod
  obtain ⟨a, e, -⟩ := IntegerFacts.f_pow g f 1
  rw [pow_one] at e
  have t : (a : ℂ) = tr (S.char ι) (normOf 𝔭) := by rw [← char_frob g f]; simp [GaloisData.char, e]
  refine ⟨a, by simpa only [GaloisData.f, σ.2, dite_true] using e, ?_⟩
  rw [show (a : ℝ) = tr (S.char ι) (normOf 𝔭) from mod_cast t, rpow_def_of_pos (mod_cast g.prime.pos), mul_comm _ β]
  exact h ⟨_, g.prime⟩

variable [Relations] [Cancellation ℓ]

theorem small_of_square (r : 0 < S.r) {γ : ℝ} (h : ∀ j : ℤ, ⇑(cycloPow ι j) ∈ pieces ⊤ (S.char ι * S.char ι) → j ≤ 2 * γ) :
    SmallTraces S.ρ γ := by
  have vsq := (isSystem_top S ι).mul (isSystem_top S ι)
  obtain ⟨S', e, mem⟩ := exists_without vsq
  obtain ⟨M, of, t⟩ := Links.exists_coefs r
  obtain ⟨β, b⟩ := S.small
  refine small_of_grows (ι := ι) (rankin (b := fun p => tr (S'.char ι) p) (grows_of_small b) (Cancellation.flat of t (int_tr ι of)) ?_ ?_)
  · obtain z | r := S'.r.eq_zero_or_pos
    · simp [(S'.isChar ι).eq_zero_of_dim (by simpa), tr, Cancels]
    obtain ⟨M, of, t⟩ := Links.exists_coefs r
    exact Cancellation.cancels (ι := ι) of t (fun j m => ((mem _).1 m).2 j rfl) (IntegerFacts.integral of t).trace (int_tr ι of)
  have s := Multiset.sum_filter_add_sum_filter_not (s := pieces ⊤ (S.char ι * S.char ι)) (∀ j, · ≠ ⇑(cycloPow ι j))
  rw [← e, vsq.isChar.sum_pieces, ← eq_sub_iff_add_eq'] at s
  set rest := (pieces ⊤ (S.char ι * S.char ι)).filter fun a => ¬∀ j, a ≠ ⇑(cycloPow ι j)
  refine grows_of_eventually (C := rest.card) ?_
  filter_upwards [eventually_good S, eventually_good S'] with p g g'
  have f := (isFrobenius_frobOf p.2).mod
  have := congrArg (‖· (frobOf p)‖) s
  simp only [Pi.sub_apply, Pi.mul_apply, char_frob g f, char_frob g' f, Pi.multiset_sum_apply] at this
  norm_cast at this
  rw [sq, ← Real.norm_eq_abs, ← this]
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (exp (2 * γ * log p)) ?_).trans (by simp))
  simp only [Multiset.forall_mem_map_iff, rest, Multiset.mem_filter, not_forall, not_not]
  rintro _ ⟨m, j, rfl⟩
  rw [cycloPow_frob p.2 g.ne f, norm_zpow, Complex.norm_natCast, ← rpow_intCast, rpow_def_of_pos (Integers.prime_pos p), mul_comm]
  grw [h j m]

theorem exists_pair (ι : ℚ_[ℓ] →+* ℂ) (r : 0 < S.r) :
    ∃ w : ℤ, SmallTraces S.ρ (w / 2) ∧ ∃ u ∈ pieces ⊤ (S.char ι), ⇑(cycloPow ι w) * dual u ∈ pieces ⊤ (S.char ι) := by
  obtain ⟨p, g⟩ := (eventually_good S).exists
  have f := (isFrobenius_frobOf p.2).mod
  have c := (isSystem_top S ι).isChar
  have one : (1 : ℝ) < p := mod_cast p.2.one_lt
  have fin : {j | ⇑(cycloPow ι j) ∈ pieces ⊤ (S.char ι * S.char ι)}.Finite := (Multiset.finite_toSet _).preimage fun a _ b _ e => by
    have := congrArg (‖· (frobOf p)‖) e
    simp only [cycloPow_frob p.2 g.ne f, norm_zpow, Complex.norm_natCast] at this
    exact (zpow_right_strictMono₀ one).injective this
  obtain ⟨w, m, top⟩ := Set.exists_max_image _ id fin <| by
    by_contra no
    obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (eigen (S.char ι) (frobOf p ^ 1)).card by simpa [c.card_eigen trivial])
    have := norm_eigen_le g f (by simp) e (small_of_square (ι := ι) (γ := logb p ‖z‖ - 1) r fun j m => (no ⟨j, m⟩).elim)
    rw [pow_one, ← logb_le_iff_le_rpow one (norm_pos_iff.2 (c.mem_eigen_dual trivial e).1)] at this
    linarith
  refine ⟨w, small_of_square (ι := ι) r fun j m => by rw [mul_div_cancel₀ _ two_ne_zero]; exact_mod_cast top j m, ?_⟩
  have := (mult_pos.2 m).ne'
  rw [mult_cycloPow c c] at this
  contrapose! this
  exact Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun u m => mult_eq_zero.2 (this u m))

theorem pure_rational (m : u ∈ pieces ⊤ (S.char ι)) :
    ∃ w, ∀ p σ, S.Good p → IsFrobMod p σ → ∀ z ∈ eigen u σ, ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ = radius p w := by
  obtain ⟨S', good, m, -, conj⟩ := (S.relations ι).orbit u (by simpa)
  obtain ⟨w, small, v, a, b⟩ := exists_pair ι (r_pos m)
  obtain ⟨κ, k⟩ := conj u m v (by simpa)
  refine ⟨w, fun p σ g f z e τ => ?_⟩
  have g := good p g
  have c := (isSystem_top S' ι).isChar
  have le {y} (e : y ∈ eigen (S'.char ι) σ) (τ : ℂ ≃+* ℂ) : ‖τ y‖ ≤ radius p w := by
    simpa [radius] using norm_eigen_le (j := 1) (ι := ι) g f (by simp) (map_mem_eigen g f (by simp) (by simpa) τ) small
  have i := (isIrr_of_mem a).isChar
  obtain ⟨n, d⟩ := i.mem_eigen_dual trivial (((S'.relations ι).eigen z m k (g.frobPow f) (by simp)).2 e)
  have := le (mem_eigen c b trivial (i.dual.eigen_twist trivial _ ▸ Multiset.mem_map_of_mem _ d)) (κ.symm.trans τ)
  simp only [cycloPow_frob g.prime g.ne f, map_mul, map_zpow₀, map_natCast, map_inv₀, RingEquiv.trans_apply, κ.symm_apply_apply, norm_mul,
    norm_zpow, Complex.norm_natCast, norm_inv, ← radius_sq] at this
  rw [mul_inv_le_iff₀ (by simpa using n), sq, mul_le_mul_iff_right₀ (radius_pos g.prime w)] at this
  exact (le (mem_eigen c (by simpa using m) trivial e) τ).antisymm this

end

omit [IntegerFacts] in
theorem exists_induced (S : GaloisData k ℓ) (ι) : ∃ S' : GaloisData ⊥ ℓ, S'.char ι = induce k.fixingSubgroup ⊤ (S.char ι) ∧
    S'.r = k.fixingSubgroup.index * S.r ∧ ∀ {p}, S.Good p → S'.Good p := by
  obtain ⟨S', e⟩ := ((S.isSystem ι).induce le_top).exists_rational
  refine ⟨S', e, ?_, fun g => Links.good_iff.2 ⟨by simp, g.prime, g.ne, S'.kernel_char ι ▸ e ▸ (g.isGood ι).induce.le⟩⟩
  have := congrFun e 1
  simp only [induce_apply, mul_one, inv_mul_cancel, ← (S.isChar ι).cast_dim, ← (S'.isChar ι).cast_dim, GaloisData.dim_char, Finset.sum_const,
    card_reps (relIndex_ne_zero k.fixingSubgroup ⊤), Subgroup.relIndex_top_right, nsmul_eq_mul] at this
  exact_mod_cast this

theorem pure [Relations] [Cancellation ℓ] {S : GaloisData k ℓ} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) :
    ∃ w, ∀ p σ (j : ℕ), S.Good p → IsFrobMod p σ → σ ^ j ∈ k.fixingSubgroup → ∀ z ∈ eigen u (σ ^ j), ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ = radius p w ^ j := by
  obtain ⟨S', e, -, good⟩ := exists_induced S ι
  have i := isIrr_of_mem m
  obtain ⟨v, a, b⟩ := Multiset.mem_bind.1 ((i.isChar.induce le_top).pieces_restrict (H := k.fixingSubgroup) le_top ▸ i.mem_restrict_induce le_top)
  obtain ⟨w, h⟩ := pure_rational (S := S') (ι := ι) (u := v) (by rw [e, (S.isChar ι).pieces_induce le_top]; exact Multiset.mem_bind.2 ⟨u, m, a⟩)
  refine ⟨w, fun p σ j g f l z e τ => ?_⟩
  have c := (isIrr_of_mem a).isChar
  have := mem_eigen (c.restrict le_top) b l e
  rw [eigen_congr (v := v) (τ := σ ^ j) fun n => by simp [pow_mem l n], c.eigen_pow trivial] at this
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 this
  rw [map_pow, norm_pow, h p σ (good g) f y hy]

end GaussianFoundations.SlidingFunctions.Rankin
end
end

-- SlidingFunctions/Purity/Conjugates.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Filter NumberField IsDedekindDomain
open scoped Classical ComplexConjugate
variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ j : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : GaloisData k ℓ} {σ : GalQ} {z : ℂ}
  {f u v : GalQ → ℂ} {H : Subgroup GalQ} {w : ℤ} {τ : ℂ ≃+* ℂ} [Calculus]

omit [Calculus] in
open Polynomial Matrix in
theorem eigen_dual (c : IsChar H u) (i : σ ∈ H) : eigen (dual u) σ = (eigen u σ).map (·⁻¹) := by
  have ne {z} (e : z ∈ eigen u σ) := (c.mem_eigen_dual i e).1
  rw [eigen_congr (u := dual u) (v := u) (τ := σ⁻¹) fun j => by rw [inv_pow, dual]]
  obtain ⟨n, ρ, rfl⟩ := c
  lift σ to H using i
  simp only [← H.coe_inv, eigen_char] at ne ⊢
  have inv : ρ σ⁻¹ * ρ σ = 1 := by simp [← map_mul]
  rw [← roots_multiset_prod_X_sub_C (Multiset.map ..)]
  refine congrArg _ (eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_))
  intro x h
  change x ≠ 0 at h
  refine mul_right_cancel₀ (det_ne_zero_of_left_inverse inv) ?_
  have : (scalar _ x - ρ σ⁻¹) * ρ σ = -x • (scalar _ x⁻¹ - ρ σ) := by
    simp [sub_mul, inv, ← smul_one_eq_diagonal, smul_sub, h, neg_add_eq_sub]
  have card : (-x) ^ Fintype.card (Fin n) = ((ρ σ).charpoly.roots.map fun _ => -x).prod := by simp [IsAlgClosed.card_roots_eq_natDegree]
  rw [eval_charpoly, ← det_mul, this, det_smul, ← eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (charpoly_monic _), card,
    det_eq_prod_roots_charpoly, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  conv_rhs => rhs; rw [← Multiset.map_id (roots _)]
  simp only [← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun z e => by have := ne e; simp; field_simp; ring)

theorem exists_linear (i : IsIrr H u) : ∃ Λ : (GalQ → ℂ) →ₗ[ℂ] ℂ, ∀ f, IsChar H f → Λ f = mult H f u := by
  obtain ⟨g, e⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.1 (Characters.independent H))
  refine ⟨Finsupp.lapply ⟨u, i⟩ ∘ₗ g, fun f c => ?_⟩
  rw [c.map_eq _ fun x y _ _ => map_add _ x y, c.map_eq (fun f => (mult H f u : ℂ)) fun x y a b => by simp [a.mult_add b]]
  refine congrArg _ (Multiset.map_congr rfl fun v m => ?_)
  have : g v = .single ⟨v, isIrr_of_mem m⟩ 1 := by simpa using LinearMap.congr_fun e (.single ⟨v, isIrr_of_mem m⟩ 1)
  simp [this, (isIrr_of_mem m).mult_eq, Finsupp.single_apply, eq_comm]

theorem good_of_mem (g : S.Good p) (m : u ∈ pieces k.fixingSubgroup (S.char ι)) : IsGood ℓ u p := (g.isGood ι).of_mem (S.isChar ι) m

theorem exists_pow (U : Motive S ι) {𝔭 σ} (g : S.GoodAt 𝔭) (h : IsFrobAt 𝔭 σ) : ∃ (p : ℕ) (F : GalQ) (j : ℕ), S.Good p ∧ IsFrobMod p F ∧
    F ^ j ∈ k.fixingSubgroup ∧ (U.ρ σ).charpoly.roots = eigen U.char (F ^ j) ∧ normOf 𝔭 = p ^ j := by
  have g := GaloisData.goodAt_iff.1 g
  obtain ⟨F, s, i⟩ := Ideals.isFrobAt_exists_pow h g.inertia_le
  exact ⟨_, F, _, g, s.isFrobenius.mod, s.pow_mem.2 dvd_rfl, (eigen_char U.ρ σ).symm.trans (eigen_congr ((good_of_mem g U.char_mem).apply_pow i)),
    Ideals.normOf_eq 𝔭⟩

variable [IntegerFacts] [Relations] [Cancellation ℓ]

section
variable (m : u ∈ pieces k.fixingSubgroup (S.char ι))
include m

theorem ofWeight_of_mem : ∃ w, OfWeight u w := (pure m).imp fun _ h =>
  (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun p g σ j f i z e => h p σ j g f i z e 1

variable (h : OfWeight u w)
include h

theorem norm_map_eigen (g : S.Good p) (f : IsFrobMod p σ) (i : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen u (σ ^ j)) (τ : ℂ ≃+* ℂ) :
    ‖τ z‖ = radius p w ^ j := by
  obtain ⟨w', t⟩ := pure m
  rw [t p σ j g f i z e, h.unique (w' := w') _ (isIrr_of_mem m)]
  exact (isIrr_of_mem m).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun p g σ j f i z e => t p σ j g f i z e 1

theorem conj_map_eigen (g : S.Good p) (f : IsFrobMod p σ) (i : σ ^ j ∈ k.fixingSubgroup) (e : z ∈ eigen u (σ ^ j)) (τ : ℂ ≃+* ℂ) :
    conj (τ z) = τ (cycloPow ι w (σ ^ j) * z⁻¹) := by
  have n : τ z ≠ 0 := by simpa using ((isIrr_of_mem m).isChar.mem_eigen_dual i e).1
  rw [map_mul, map_inv₀, eq_mul_inv_iff_mul_eq₀ n, Complex.conj_mul', norm_map_eigen m h g f i e, map_pow, cycloPow_frob g.prime g.ne f,
    ← Complex.ofReal_pow, pow_right_comm, radius_sq]
  simp

theorem conj_map (f : S.FrobPow σ) (τ : ℂ ≃+* ℂ) : conj (τ (u σ)) = τ ((⇑(cycloPow ι w) * dual u) σ) := by
  obtain ⟨p, F, j, g, f, e⟩ := f
  have a := (good_of_mem g m).apply_pow e 1
  have b := (((Operations.isGood_cyclo (ι := ι) g.prime g.ne).comp (· ^ w)).mul (good_of_mem g m).dual).apply_pow e 1
  simp only [pow_one] at a b
  rw [a, show (⇑(cycloPow ι w) * dual u) σ = cycloPow ι w (F ^ j) * dual u (F ^ j) from b]
  have c := (isIrr_of_mem m).isChar
  by_cases i : F ^ j ∈ k.fixingSubgroup
  swap; · simp [c.eq_zero i, c.dual.eq_zero i]
  rw [← c.sum_eigen i, ← c.dual.sum_eigen i, eigen_dual c i, ← Multiset.sum_map_mul_left]
  simp only [map_multiset_sum, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun z e => conj_map_eigen m h g f i e τ)

theorem conj_eq (f : S.FrobPow σ) : conj (u σ) = (⇑(cycloPow ι w) * dual u) σ := conj_map m h f 1

theorem weight_nonneg : 0 ≤ w := by
  obtain ⟨p, g⟩ := (eventually_good S).exists
  obtain ⟨j, pos, -, i⟩ := k.fixingSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (frobOf p)
  obtain ⟨z, e⟩ := Multiset.card_pos_iff_exists_mem.1 ((isIrr_of_mem m).isChar.card_eigen i ▸ (isIrr_of_mem m).dim_pos)
  have f := (isFrobenius_frobOf p.2).mod
  have int := isIntegral_eigen g f i (mem_eigen (S.isChar ι) m i e)
  have := (int.map (starRingEnd ℂ).toIntAlgHom).mul int
  rw [RingHom.toIntAlgHom_apply, Complex.conj_mul', show ‖z‖ = _ from norm_map_eigen m h g f i e 1, ← Complex.ofReal_pow, pow_right_comm,
    radius_sq] at this
  obtain ⟨a, e⟩ := this.exists_int_iff_exists_rat.1 ⟨((p : ℚ) ^ w) ^ j, by simp⟩
  replace e : ((p : ℝ) ^ w) ^ j = a := Complex.ofReal_injective e.symm
  have pp := Integers.prime_pos p
  by_contra! neg
  have : (0 : ℝ) < a ∧ (a : ℝ) < 1 := e ▸ ⟨by positivity, pow_lt_one₀ (by positivity) (zpow_lt_one_of_neg₀ (mod_cast p.2.one_lt) neg) pos.ne'⟩
  norm_cast at this
  omega

theorem mult_dual : mult k.fixingSubgroup (S.char ι) (⇑(cycloPow ι w) * dual u) = mult k.fixingSubgroup (S.char ι) u := by
  obtain ⟨v, c⟩ := (S.relations ι).conjugates starRingAut u m
  have adic {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) := IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (weight_nonneg m h)
  obtain ⟨a, b⟩ := eq_of_traces S ((isIrr_of_mem m).dual.twist (cycloPow ι n)) (isIrr_of_mem c.mem)
    (mul_mem (pow_mem (Operations.cyclo (ι := ι)).mem_adic n) (comp_mem_adic (adic m) continuous_inv)) (adic c.mem) (mult_pos.2 m)
    fun σ f => conj_eq m h f ▸ c.eq f
  rw [a, b]

theorem dual_mem : ⇑(cycloPow ι w) * dual u ∈ pieces k.fixingSubgroup (S.char ι) := mult_pos.1 (mult_dual m h ▸ mult_pos.2 m)

theorem ofWeight_conjugates (c : S.Conjugates ι τ u v) : OfWeight v w :=
  (isIrr_of_mem c.mem).isChar.ofWeight_iff.2 <| (eventually_good S).mono fun _ g _ j f i => τ.surjective.forall.2 fun z e =>
    norm_map_eigen m h g f i (((S.relations ι).eigen z m c ((g.frobPow f).pow j) i).1 e) τ

end

theorem exists_moved {Λ : (GalQ → ℂ) →ₗ[ℂ] ℂ} (h : ∀ f, IsChar k.fixingSubgroup f → Λ f = mult k.fixingSubgroup f (⇑(cycloPow ι w) * unit k.fixingSubgroup))
    (τ : ℂ ≃+* ℂ) (c : IsChar k.fixingSubgroup f) (l : pieces k.fixingSubgroup f ⊆ pieces k.fixingSubgroup (S.char ι)) :
    ∃ y ∈ adic ι, Λ y = Λ f ∧ ∀ σ, S.FrobPow σ → τ (f σ) = y σ := by
  rw [← c.sum_pieces]
  refine Multiset.sum_induction (fun f : GalQ → ℂ => ∃ y ∈ adic ι, Λ y = Λ f ∧ ∀ σ, S.FrobPow σ → τ (f σ) = y σ) _
    (fun f f' ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨_, add_mem a a', by simp [b, b'], fun σ f => by simp [e σ f, e' σ f]⟩) ⟨0, by simp⟩ fun u m => ?_
  have m := l m
  by_cases e : u = ⇑(cycloPow ι w) * unit k.fixingSubgroup
  · refine ⟨u, IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩, rfl, fun σ ⟨p, F, j, g, f, i⟩ => ?_⟩
    rw [eq_of_mem_kernel ((good_of_mem g m).le i), e, Pi.mul_apply, map_pow, cycloPow_frob g.prime g.ne f, unit_apply]
    split_ifs <;> simp
  obtain ⟨v, c⟩ := (S.relations ι).conjugates τ u m
  have e' : v ≠ ⇑(cycloPow ι w) * unit k.fixingSubgroup := fun x => e <| by
    rw [← mul_cyclo_zpow] at x ⊢; exact (S.relations ι).power w m (x ▸ c)
  refine ⟨(mult k.fixingSubgroup (S.char ι) v / mult k.fixingSubgroup (S.char ι) u : ℂ) • v,
    Subalgebra.smul_mem _ (IsMotive.mem_adic ⟨_, S.isSystem ι, c.mem⟩) _, ?_, fun σ f => ?_⟩
  · simp [h _ (isIrr_of_mem m).isChar, h _ (isIrr_of_mem c.mem).isChar, (isIrr_of_mem m).mult_eq, (isIrr_of_mem c.mem).mult_eq, Ne.symm e, e'.symm]
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← c.eq f, mul_div_cancel_left₀ _ (mod_cast (mult_pos.2 m).ne')]

theorem mult_conjugates (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (c : S.Conjugates ι τ u v) :
    mult k.fixingSubgroup (S.char ι) u = mult k.fixingSubgroup (S.char ι) v := by
  obtain ⟨w, h⟩ := ofWeight_of_mem m
  have h' := ofWeight_conjugates m h c
  obtain ⟨Λ, hΛ⟩ := exists_linear ((isIrr_unit (H := k.fixingSubgroup)).twist (cycloPow ι w))
  have one {u} (i : IsIrr k.fixingSubgroup u) : Λ (u * (⇑(cycloPow ι w) * dual u)) = 1 := by
    rw [mul_left_comm, hΛ _ ((i.isChar.mul i.isChar.dual).twist _), (i.isChar.mul i.isChar.dual).mult_twist, i.mult_mul_dual i]; simp
  obtain ⟨S', e⟩ := ((S.isSystem ι).mul (S.isSystem ι)).exists_system rfl
  obtain ⟨y, a, b, t⟩ := exists_moved (S := S') hΛ τ ((isIrr_of_mem m).isChar.mul (isIrr_of_mem (dual_mem m h)).isChar) fun x i => by
    rw [e, (S.isChar ι).pieces_mul (S.isChar ι)]; exact Multiset.mem_bind.2 ⟨_, m, Multiset.mem_bind.2 ⟨_, dual_mem m h, i⟩⟩
  have : mult k.fixingSubgroup (S.char ι) u ^ 2 • y = mult k.fixingSubgroup (S.char ι) v ^ 2 • (v * (⇑(cycloPow ι w) * dual v)) := by
    refine eq_of_adic (nsmul_mem a _) (nsmul_mem (mul_mem (IsMotive.mem_adic ⟨_, S.isSystem ι, c.mem⟩)
      (IsMotive.mem_adic ⟨_, S.isSystem ι, dual_mem c.mem h'⟩)) _) ?_
    filter_upwards [usual_of_cofinite (eventually_good S), usual_of_cofinite (eventually_good S')] with p g g' σ f
    have F := g.frobPow f.mod
    have := congrArg (fun z => z * conj z) (c.eq F)
    simp only [map_mul, map_natCast, conj_map m h F, conj_eq c.mem h' F] at this
    simp only [Pi.smul_apply, ← t σ (g'.frobPow f.mod), Pi.mul_apply u, Pi.mul_apply v, map_mul, nsmul_eq_mul, Nat.cast_pow]
    linear_combination this
  have := congrArg Λ this
  rw [map_nsmul, map_nsmul, b, one (isIrr_of_mem m), one (isIrr_of_mem c.mem), nsmul_one, nsmul_one] at this
  exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective this)

theorem hasWeight {U : Motive S ι} (h : OfWeight U.char w) : U.HasWeight w := fun 𝔭 σ g f z e => by
  obtain ⟨p, F, j, g, f, i, r, n⟩ := exists_pow U g f
  rw [n, Nat.cast_pow, ← Real.rpow_pow_comm p.cast_nonneg]
  exact norm_map_eigen U.char_mem h g f i (r ▸ e) 1

theorem hasWeight_iff {U : Motive S ι} : U.HasWeight w ↔ OfWeight U.char w := by
  refine ⟨fun h => ?_, hasWeight⟩
  obtain ⟨w', h'⟩ := ofWeight_of_mem U.char_mem
  obtain ⟨p, g⟩ := (eventually_good S).exists
  obtain ⟨𝔭, e, -⟩ := Ideals.exists_selects (k := k) p.2 (isFrobenius_frobOf p.2) g.inertia_le
  have g : S.GoodAt (𝔭 1) := GaloisData.goodAt_iff.2 ((e _).2 ⟨1, rfl⟩ ▸ g)
  have f : IsFrobAt (𝔭 1) (frobAt (𝔭 1)) := @Ideals.isFrobAt_frobAt k ‹_› _ _
  obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 (U.isMotive.isChar.card_eigen (frobAt (𝔭 1)).2 ▸ U.isMotive.isIrr.dim_pos)
  rw [eigen_char] at m
  have one : (1 : ℝ) < normOf (𝔭 1) := by
    rw [Ideals.normOf_eq]; exact_mod_cast one_lt_pow₀ (Ideals.prime_primeOf _).one_lt (Ideals.degOf_pos _).ne'
  have := (Real.rpow_right_inj (by positivity) one.ne').1 ((h _ _ g f z m).symm.trans (hasWeight h' _ _ g f z m))
  rwa [show w = w' by simpa using this]

end Rankin

open GaussianFoundations.Motives Systems Rankin
variable [Calculus] [IntegerFacts] [Relations] [∀ (ℓ : ℕ) [Fact ℓ.Prime], Cancellation ℓ]

theorem Rankin.purity : Purity := fun k _ ℓ _ S ι U => by
  obtain ⟨w, h⟩ := ofWeight_of_mem U.char_mem
  refine ⟨w, hasWeight h, fun 𝔭 σ g f z e => ?_⟩
  obtain ⟨p, F, j, g, f, i, r, -⟩ := exists_pow U g f
  rw [r] at e
  refine ⟨isIntegral_eigen g f i (mem_eigen (S.isChar ι) U.char_mem i e), fun z' m => ?_⟩
  obtain ⟨τ, rfl⟩ := Relations.exists_automorphism_root m
  exact (norm_map_eigen U.char_mem h g f i e τ).trans (norm_map_eigen U.char_mem h g f i e 1).symm

theorem Rankin.traceFields : TraceFields := fun k _ ℓ _ S ι U => by
  obtain ⟨E, n, h⟩ := (S.relations ι).field
  refine ⟨E, n, fun 𝔭 σ g f => by simpa using h _ U.char_mem _ ((S.relations ι).frobPow g f), fun φ => ?_⟩
  obtain ⟨τ, e⟩ := Relations.exists_automorphism φ
  obtain ⟨v, c⟩ := (S.relations ι).conjugates τ _ U.char_mem
  obtain ⟨U', rfl⟩ := Links.mem_pieces.1 c.mem
  refine ⟨U', fun 𝔭 σ g f t x => ?_⟩
  simpa [mult_conjugates U.char_mem c, (mult_pos.2 c.mem).ne', ← x, e] using c.eq ((S.relations ι).frobPow g f)

end GaussianFoundations.SlidingFunctions
end
end

