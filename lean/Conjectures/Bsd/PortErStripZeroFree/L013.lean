import Conjectures.Bsd.PortErStripZeroFree.L008

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Flag/Finite.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {y z : Flag α} {S T : Set ℝ} {φ : ℝ → ℝ} {a b s t : ℝ} {P : α → Prop}

theorem Between.ext_iff {A B : α} {X Y : Between A B} : X = Y ↔ X.val = Y.val :=
  ⟨fun e => congrArg Between.val e, Between.ext⟩

theorem LawSupportedIn.mono (h : y.LawSupportedIn S) (l : S ⊆ T) : y.LawSupportedIn T := Eventually.mono h l

theorem LawSupportedIn.step_eq (h : y.LawSupportedIn S) (e : ∀ x ∈ S, s ≤ x ↔ t ≤ x) : y s = y t := by
  have : rk (y s) = rk (y t) := by simp only [← law_Ici]; exact measureReal_congr (Eventually.set_eq (Eventually.mono h e))
  obtain l | l := le_total s t
  exacts [(eq_of_le_of_rk_le (y.antitone l) this.le).symm, eq_of_le_of_rk_le (y.antitone l) this.ge]

theorem lawSupportedIn_Ici_iff : y.LawSupportedIn (Ici a) ↔ y a = ⊤ := by
  rw [← dist_eq_zero, dist_of_le le_top, ← law_Iio, measureReal_eq_zero_iff, ← compl_Ici]; rfl
theorem lawSupportedIn_Iio_iff : y.LawSupportedIn (Iio a) ↔ y a = ⊥ := by rw [← rk_eq_zero, ← law_Ici, measureReal_eq_zero_iff, ← compl_Iio]; rfl

theorem lawSupportedIn_Iic_iff : y.LawSupportedIn (Iic b) ↔ ∀ t > b, y t = ⊥ :=
  ⟨fun h _ l => lawSupportedIn_Iio_iff.1 (h.mono (Iic_subset_Iio.2 l)), fun h =>
    (ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun l => lawSupportedIn_Iio_iff.2 (h q l)).mono fun _ h => le_of_forall_lt_rat_imp_le fun q l => le_of_lt (h q l)⟩

theorem lawSupportedIn_Icc_iff : y.LawSupportedIn (Icc a b) ↔ y a = ⊤ ∧ ∀ t > b, y t = ⊥ := eventually_and.trans (and_congr lawSupportedIn_Ici_iff lawSupportedIn_Iic_iff)

theorem LawSupportedIn.comp (H : y.LawSupportedIn S) (h : Score φ) (m : MeasurableSet T) (e : MapsTo φ S T) : (y.comp φ h).LawSupportedIn T := by
  rw [LawSupportedIn, law_comp]; exact (ae_map_iff h.mono.measurable.aemeasurable m).2 (Filter.Eventually.mono H fun _ hx => e hx)

theorem lawSupportedIn_comp (y : Flag α) (h : Score φ) (m : MeasurableSet T) (e : ∀ x, φ x ∈ T) : (y.comp φ h).LawSupportedIn T :=
  LawSupportedIn.comp (S := univ) univ_mem h m fun x _ => e x

theorem LawSupportedIn.integrable (h : y.LawSupportedIn (Icc a b)) {f : ℝ → ℝ} (c : Continuous f) : Integrable f y.law :=
  Measure.restrict_eq_self_of_ae_mem h ▸ c.integrableOn_Icc

theorem LawSupportedIn.mean_mem (h : y.LawSupportedIn (Icc a b)) : y.mean ∈ Icc (rk (⊤ : α) * a) (rk (⊤ : α) * b) :=
  ⟨by simpa [mean] using integral_mono_ae (integrable_const a) y.integrable (Eventually.mono h fun _ h => h.1),
    by simpa [mean] using integral_mono_ae y.integrable (integrable_const b) (Eventually.mono h fun _ h => h.2)⟩

theorem d2_sq_le_dist (h : y.LawSupportedIn (Icc a b)) (h' : z.LawSupportedIn (Icc a b)) : d2 y z ^ 2 ≤ (b - a) * dist y z := by
  rw [d2_sq_eq_integral, dist_def, ← integral_const_mul]
  refine integral_mono_ae (memLp_sub y z).integrable_sq (((memLp_sub y z).integrable one_le_two).abs.const_mul _) ?_
  filter_upwards [ae_fst y z h, ae_snd y z h'] with p h h'
  rw [← sq_abs, sq]; gcongr ?_ * _; exact Real.dist_le_of_mem_Icc h h'

def IsFinite (y : Flag α) : Prop := (range y).Finite

theorem LawSupportedIn.isFinite (h : y.LawSupportedIn S) (f : S.Finite) : y.IsFinite := ((f.image y).insert ⊥).subset <| range_subset_iff.2 fun t => by
  by_cases n : (S ∩ Ici t).Nonempty
  · obtain ⟨s, m, l⟩ := exists_min_image _ id (f.inter_of_left _) n
    exact .inr ⟨s, m.1, h.step_eq fun x hx => ⟨le_trans m.2, fun e => l x ⟨hx, e⟩⟩⟩
  · exact .inl (lawSupportedIn_Iio_iff.1 (h.mono fun x hx => mem_Iio.2 (lt_of_not_ge fun l => n ⟨x, hx, l⟩)))

def round (δ R x : ℝ) : ℝ := δ * ⌊δ⁻¹ * max (min x R) (-R)⌋

theorem score_round_of_nonneg {δ : ℝ} (h : 0 ≤ δ) (R : ℝ) : Score (round δ R) :=
  (Score.mul h).comp (Score.floor.comp ((Score.mul (inv_nonneg.2 h)).comp ((Score.max _).comp (.min R))))

theorem finite_round {δ : ℝ} (h : 0 ≤ δ) (R : ℝ) : (range (round δ R)).Finite :=
  ((finite_Icc ⌊δ⁻¹ * -R⌋ ⌊δ⁻¹ * max R (-R)⌋).image fun k : ℤ => δ * k).subset <| range_subset_iff.2 fun x =>
    ⟨⌊δ⁻¹ * max (min x R) (-R)⌋, ⟨by gcongr; simp, by gcongr; simp⟩, rfl⟩

theorem round_mem {δ : ℝ} (h : 0 < δ) (R x : ℝ) : round δ R x ∈ Ioc (max (min x R) (-R) - δ) (max (min x R) (-R)) :=
  ⟨by have := (inv_mul_lt_iff₀ h).1 (Int.lt_floor_add_one (δ⁻¹ * max (min x R) (-R))); unfold round; linarith,
    (le_inv_mul_iff₀ h).1 (Int.floor_le _)⟩

theorem exists_round (y : Flag α) {ε : ℝ} (h : 0 < ε) : ∃ φ, Score φ ∧ (range φ).Finite ∧ ∫ x, (φ x - x) ^ 2 ∂y.law ≤ ε := by
  have : Tendsto (fun R => ∫ x, (round R⁻¹ R x - x) ^ 2 ∂y.law) atTop (𝓝 (∫ _, 0 ^ 2 ∂y.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (|x| + 1) ^ 2) ((eventually_ge_atTop 0).mono fun R l => ?_)
      ((eventually_ge_atTop 1).mono fun R l => .of_forall fun x => ?_) (y.memLp.abs.add (memLp_const 1)).integrable_sq (.of_forall fun x => .pow ?_ 2)
    · exact (((score_round_of_nonneg (inv_nonneg.2 l) R).mono.measurable.sub measurable_id).pow_const 2).aestronglyMeasurable
    · obtain ⟨_, _⟩ := round_mem (δ := R⁻¹) (by positivity) R x; have := inv_le_one_of_one_le₀ l
      rw [norm_pow, Real.norm_eq_abs]; gcongr; generalize R⁻¹ = δ at *; grind
    · refine squeeze_zero_norm' ((eventually_gt_atTop |x|).mono fun R l => ?_) tendsto_inv_atTop_zero
      obtain ⟨_, _⟩ := round_mem (inv_pos.2 ((abs_nonneg x).trans_lt l)) R x
      rw [Real.norm_eq_abs]; generalize R⁻¹ = δ at *; grind
  obtain ⟨R, e, l⟩ := ((this.eventually_le_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
  exact ⟨_, score_round_of_nonneg (inv_nonneg.2 l) R, finite_round (inv_nonneg.2 l) R, e⟩

theorem isFinite_comp (y : Flag α) (h : Score φ) (f : (range φ).Finite) : (y.comp φ h).IsFinite :=
  (y.lawSupportedIn_comp h f.measurableSet mem_range_self).isFinite f

theorem exists_finite (y : Flag α) {ε : ℝ} (h : 0 < ε) : ∃ φ h, (range φ).Finite ∧ d2 (y.comp φ h) y ≤ ε :=
  let ⟨φ, s, f, e⟩ := y.exists_round (pow_pos h 2)
  ⟨φ, s, f, le_of_sq_le_sq (by rwa [d2_comp_sq]) h.le⟩

theorem eq_const (h : ∀ t, y t = ⊤ ∨ y t = ⊥) : ∃ c, y = const c := by
  by_cases n : rk (⊤ : α) = 0
  · have := subsingleton_of_top_eq_bot (rk_eq_zero.1 n); exact ⟨0, ext fun _ => Subsingleton.elim ..⟩
  have e s t : rk (⊤ : α) * rk (y s ⊓ y t) - rk (y s) * rk (y t) = 0 := by obtain e | e := h s <;> simp [e]
  have v := hoeffding y y; simp only [e, integral_zero] at v
  refine ⟨y.mean / rk (⊤ : α), eq_of_le_pair (le_of_eq ?_)⟩
  simp only [← pair_self, pair_const_right, mean_const]; field_simp; linarith

structure Chain (P : α → Prop) (W : ℕ → α) (n : ℕ) : Prop where
  mono : Monotone W
  bot : W 0 = ⊥
  top : W n = ⊤
  mem (i) : P (W i)

theorem Chain.grades {W : ℕ → α} {n} (h : Chain P W n) : Grades (Finset.range n) (fun _ => 1) fun i => induce (W i) (W (i + 1)) :=
  grades_chain h.mono h.bot h.top

theorem Chain.refine {W : ℕ → α} {n} (h : Chain P W n) (hP : IsLat P) {F : Set α} (f : F.Finite) (m : ∀ X ∈ F, P X) :
    ∃ V m, Chain P V m ∧ range W ⊆ range V ∧ ∀ X ∈ F, ∀ i, V (i + 1) ≤ X ⊓ V (i + 1) ⊔ V i ∨ X ⊓ V (i + 1) ≤ V i := by
  induction F, f using Set.Finite.induction_on with
  | empty => exact ⟨W, n, h, le_rfl, by simp⟩
  | @insert X F _ _ ih =>
  obtain ⟨V, n, h, sub, d⟩ := ih fun Y hY => m Y (.inr hY)
  have := RankLattice.isModular (α := α)
  obtain ⟨U, e, o⟩ : ∃ U : ℕ → α, (∀ i, U (2 * i) = V i) ∧ ∀ i, U (2 * i + 1) = X ⊓ V (i + 1) ⊔ V i :=
    ⟨fun i => if i % 2 = 0 then V (i / 2) else X ⊓ V (i / 2 + 1) ⊔ V (i / 2), by simp, by simp [Nat.mul_add_div]⟩
  have c j : ∃ i, U j = V i ∧ U (j + 1) = X ⊓ V (i + 1) ⊔ V i ∨ U j = X ⊓ V (i + 1) ⊔ V i ∧ U (j + 1) = V (i + 1) := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    exacts [⟨i, .inl ⟨e i, o i⟩⟩, ⟨i, .inr ⟨o i, e (i + 1)⟩⟩]
  have b j : ∃ i, V i ≤ U j ∧ U j ≤ U (j + 1) ∧ U (j + 1) ≤ V (i + 1) := (c j).imp fun i e => by
    obtain e | e := e <;> simp [e, h.mono i.le_succ]
  refine ⟨U, 2 * n, ⟨monotone_nat_of_le_succ fun j => (b j).elim fun _ h => h.2.1, (e 0).trans h.bot, (e n).trans h.top, fun j => ?_⟩,
    sub.trans (range_subset_iff.2 fun i => ⟨_, e i⟩), forall_mem_insert.2 ⟨fun j => ?_, fun Y hY j => ?_⟩⟩
  · obtain ⟨i, e | e⟩ := c j <;> rw [e.1]
    exacts [h.mem i, hP.sup (hP.inf (m X (.inl rfl)) (h.mem _)) (h.mem i)]
  · obtain ⟨i, e | e⟩ := c j <;> rw [e.1, e.2]
    exacts [.inl (sup_le_sup_right (le_inf inf_le_left le_sup_left) _), .inr le_sup_left]
  · obtain ⟨i, b1, b2, b3⟩ := b j
    refine (d Y hY i).imp (fun l => ?_) fun l => ((inf_le_inf_left Y b3).trans l).trans b1
    rw [sup_comm, ← sup_inf_assoc_of_le _ b2, sup_comm]; exact le_inf ((b3.trans l).trans (sup_le_sup inf_le_left b1)) le_rfl

theorem induce_inf {A B X : α} (l : A ≤ B) (h : X ≤ A ∨ B ≤ X) (Y : α) : induce A B (X ⊓ Y) = induce A B X ⊓ induce A B Y := by
  apply Between.ext; simp only [val_induce, Between.val_inf]; obtain h | h := h <;> order

structure Graded {ι : Type*} (P : α → Prop) (y : ι → Flag α) (W : ℕ → α) (n : ℕ) (c : ℕ → ι → ℝ) : Prop extends Chain P W n where
  const (k b) : (y b).map (induce (W k) (W (k + 1))) = const (c k b)

theorem exists_graded {ι : Type*} [Finite ι] {y : ι → Flag α} (hP : IsLat P) (f : ∀ b, (y b).IsFinite) (m : ∀ b, (y b).In P) (b : ι) :
    ∃ W n c, Graded P y W n c ∧ range (y b) ⊆ range W := by
  have start (A : Finset ℝ) : ∃ W n, Chain P W n ∧ ∀ t ∈ A, y b t ∈ range W := by
    induction A using Finset.induction_on_max with
    | empty => exact ⟨fun | 0 => ⊥ | _ + 1 => ⊤, 1, ⟨monotone_nat_of_le_succ (by simp), rfl, rfl, fun | 0 => hP.bot | _ + 1 => hP.top⟩, by simp⟩
    | insert a A lt ih =>
    obtain ⟨W, n, h, r⟩ := ih
    refine ⟨fun | 0 => ⊥ | i + 1 => W i ⊔ y b a, n + 1, ⟨monotone_nat_of_le_succ fun | 0 => bot_le | i + 1 => sup_le_sup_right (h.mono i.le_succ) _,
      rfl, by simp [h.top], fun | 0 => hP.bot | i + 1 => hP.sup (h.mem i) (m b a)⟩, (Finset.forall_mem_insert ..).2 ⟨⟨1, by simp [h.bot]⟩, fun t ht => ?_⟩⟩
    obtain ⟨i, e⟩ := r t ht
    exact ⟨i + 1, by simp [e, (y b).antitone (lt t ht).le]⟩
  obtain ⟨A, -, fA, e⟩ := Set.Finite.exists_subset_finite_image_eq (f b) (image_univ (f := y b)).ge
  obtain ⟨W, n, h, r⟩ := start fA.toFinset
  obtain ⟨V, n, h, sub, d⟩ := h.refine hP (finite_iUnion f) fun X hX => let ⟨b, t, e⟩ := mem_iUnion.1 hX; e ▸ m b t
  choose c hc using fun k b => eq_const (y := (y b).map (induce (V k) (V (k + 1)))) fun t => (d (y b t) (mem_iUnion.2 ⟨b, t, rfl⟩) k).imp
    (fun l => top_unique (Between.le_def.2 (by simpa [h.mono k.le_succ]))) fun l => bot_unique (Between.le_def.2 (by simpa [h.mono k.le_succ]))
  exact ⟨V, n, c, ⟨h, hc⟩, e ▸ image_subset_iff.2 fun t ht => sub (r t (by simpa))⟩

theorem sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {w : ℕ → ℝ} (h : ∀ k, 0 ≤ w k) (x : ℕ → X) (n : ℕ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : X → ℝ, ∫ x, f x ∂μ = ∑ k ∈ .range n, w k * f (x k) :=
  ⟨∑ k ∈ .range n, (w k).toNNReal • Measure.dirac (x k), inferInstance, fun f => by
    rw [integral_finsetSum_measure fun _ _ => (integrable_dirac (by simp)).smul_measure_nnreal]; simp [NNReal.smul_def, h]⟩

namespace Graded
variable {ι : Type*} {y : ι → Flag α} {W : ℕ → α} {n k : ℕ} {c : ℕ → ι → ℝ} (h : Graded P y W n c) {b : ι}
include h

theorem induce_eq (k b t) : induce (W k) (W (k + 1)) (y b t) = if t ≤ c k b then ⊤ else ⊥ := by rw [← map_apply, h.const, const_apply]

theorem sup_eq (l : t ≤ c k b) : y b t ⊓ W (k + 1) ⊔ W k = W (k + 1) := by
  simpa [l, h.mono k.le_succ] using congrArg Between.val (h.induce_eq k b t)
theorem inf_le (l : c k b < t) : y b t ⊓ W (k + 1) ≤ W k := by
  simpa [l.not_ge, h.mono k.le_succ] using congrArg Between.val (h.induce_eq k b t)

theorem mem_of_lawSupportedIn (H : (y b).LawSupportedIn S) (ne : W k ≠ W (k + 1)) : c k b ∈ S := by
  have H := H.map (induce (W k) (W (k + 1)))
  have e : ∀ᵐ x ∂((y b).map (induce (W k) (W (k + 1)))).law, x = c k b :=
    h.const k b ▸ lawSupportedIn_comp _ _ (measurableSet_singleton (c k b)) fun _ => rfl
  by_contra n
  have := lawSupportedIn_Iio_iff (a := c k b).1 ((e.and H).mono fun x h => (n (h.1 ▸ h.2)).elim)
  exact ne.symm (by simpa [h.induce_eq, Between.ext_iff, h.mono k.le_succ] using this)

theorem integral (b : ι) (f : ℝ → ℝ) : ∫ x, f x ∂(y b).law = ∑ k ∈ .range n, (rk (W (k + 1)) - rk (W k)) * f (c k b) := by
  obtain ⟨μ, _, e⟩ := sum_dirac (fun k => sub_nonneg.2 (rk_mono (h.mono k.le_succ))) (c · b) n
  rw [← e, (y b).law_eq (μ := μ) fun t => ?_]
  rw [← integral_indicator_one measurableSet_Ici, e, ← h.grades.rk_eq (y b t)]
  exact Finset.sum_congr rfl fun k _ => by by_cases l : t ≤ c k b <;> simp [h.induce_eq, l, Between.rk_def, h.mono k.le_succ]

theorem integral_joint (r : range (y b) ⊆ range W) (b' : ι) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂joint (y b) (y b') = ∑ k ∈ .range n, (rk (W (k + 1)) - rk (W k)) * f (c k b, c k b') := by
  obtain ⟨μ, _, e⟩ := sum_dirac (fun k => sub_nonneg.2 (rk_mono (h.mono k.le_succ))) (fun k => (c k b, c k b')) n
  rw [← e, joint_eq (y b) (y b') (J := μ) fun s t => ?_]
  rw [← integral_indicator_one (by measurability), e, ← h.grades.rk_eq (_ ⊓ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨i, e⟩ := r (mem_range_self s)
  rw [induce_inf (h.mono k.le_succ) (e ▸ (le_or_gt i k).imp (h.mono ·) (h.mono ·))]
  by_cases l : s ≤ c k b <;> by_cases l' : t ≤ c k b' <;> simp [h.induce_eq, l, l', Between.rk_def, h.mono k.le_succ]

end Graded

end GaussianFoundations.Flag
end
end

-- Flag/Main.lean
section
noncomputable section
namespace GaussianFoundations.Flag
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι : Type} [Finite ι]

theorem isLat_true {α : Type*} [Lattice α] [BoundedOrder α] : IsLat fun _ : α => True := by constructor <;> simp

theorem IsLat.and {α : Type*} [Lattice α] [BoundedOrder α] {P Q : α → Prop} (h : IsLat P) (h' : IsLat Q) : IsLat fun a => P a ∧ Q a :=
  ⟨⟨h.bot, h'.bot⟩, ⟨h.top, h'.top⟩, fun a b => ⟨h.inf a.1 b.1, h'.inf a.2 b.2⟩, fun a b => ⟨h.sup a.1 b.1, h'.sup a.2 b.2⟩⟩

theorem isLat_class (P : Class L) : IsLat fun X : L.Sub ι => P X := ⟨P.bot, P.top, P.inf, P.sup⟩

namespace Map

def ofSpec (φ : Spec L L') : Map (L.Sub ι) (L'.Sub ι) := ofRk (fun X => φ X) (fun _ _ => φ.mono) φ.map_top φ.rk_eq
def ofEmb (φ : Emb L L') : Map (L.Sub ι) (L'.Sub ι) := ofSpec φ.toSpec

@[simp] theorem ofSpec_apply (φ : Spec L L') (X : L.Sub ι) : ofSpec φ X = φ X := rfl
@[simp] theorem ofEmb_apply (φ : Emb L L') (X : L.Sub ι) : ofEmb φ X = φ X := rfl
theorem isSpec_ofSpec (φ : Spec L L') : (ofSpec (ι := ι) φ).IsSpec := ⟨φ.rk_eq⟩
theorem isEmb_ofEmb (φ : Emb L L') : (ofEmb (ι := ι) φ).IsEmb := ⟨⟨φ.rk_eq⟩, φ.map_inf⟩

end Map
end GaussianFoundations.Flag
end
end

-- Motives/FlagAutomorphisms.lean
section
noncomputable section
namespace GaussianFoundations

abbrev Lin.SubspaceFlag (L : Lin) [Ranked L] := Flag (L.Sub Unit)

namespace Motives
open Lin.Map
variable {L : Lin} [World L]

variable (L) in
def Aut : Subgroup (L.Map Unit Unit)ˣ where
  carrier := {τ | Neutral.HasMap τ.1 ∧ Neutral.HasMap τ⁻¹.1}
  one_mem' := by simp
  mul_mem' h k := ⟨h.1.comp k.1, k.2.comp h.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

namespace Aut
variable (τ : Aut L) (X Y : L.Sub Unit)

abbrev graph : L.Sub (Unit ⊕ Unit) := τ.1.1.graph

instance : MulAction (Aut L) (L.Sub Unit) where
  smul τ X := τ.1.1.image X
  one_smul _ := image_one ..
  mul_smul _ _ _ := image_comp ..

theorem smul_def : τ • X = τ.1.1.image X := rfl

@[simp] theorem smul_le_smul {X Y : L.Sub Unit} : τ • X ≤ τ • Y ↔ X ≤ Y :=
  ⟨fun h => by simpa using show τ⁻¹ • τ • X ≤ τ⁻¹ • τ • Y from image_mono _ h, image_mono _⟩

def iso : L.Sub Unit ≃o L.Sub Unit := ⟨MulAction.toPerm τ, smul_le_smul τ⟩

@[simp] theorem smul_inf : τ • (X ⊓ Y) = τ • X ⊓ τ • Y := (iso τ).map_inf X Y
@[simp] theorem smul_sup : τ • (X ⊔ Y) = τ • X ⊔ τ • Y := (iso τ).map_sup X Y
@[simp] theorem smul_top : τ • (⊤ : L.Sub Unit) = ⊤ := (iso τ).map_top
@[simp] theorem smul_bot : τ • (⊥ : L.Sub Unit) = ⊥ := (iso τ).map_bot

@[simp] theorem rk_smul : rk (τ • X) = rk X :=
  have h (τ : Aut L) (X : L.Sub Unit) : rk (τ • X) ≤ rk X := rk_image_le ..
  (h τ X).antisymm (by simpa using h τ⁻¹ (τ • X))

def toMap : Flag.Map (L.Sub Unit) (L.Sub Unit) := .ofRk (τ • ·) (iso τ).monotone (smul_top τ) (rk_smul τ)

instance : MulAction (Aut L) L.SubspaceFlag where
  smul τ y := y.map (toMap τ)
  one_smul y := Flag.ext fun t => one_smul (Aut L) (y t)
  mul_smul σ τ y := Flag.ext fun t => mul_smul σ τ (y t)

theorem smul_flag (y : L.SubspaceFlag) : τ • y = y.map (toMap τ) := rfl
@[simp] theorem smul_apply (y : L.SubspaceFlag) (t) : (τ • y) t = τ • y t := rfl

end Aut
end Motives
end GaussianFoundations
end
end

-- Motives/FlagGeometry/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open MeasureTheory Filter Topology ENNReal

namespace Flag
variable {α Ω : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [MeasurableSpace Ω]

def mid [CompleteSpace α] (y z : Flag α) : Flag α := (2⁻¹ : ℝ) • (y + z)

instance instInhabited : Inhabited (Flag α) := ⟨0⟩

def bary (μ : Measure Ω) (y : Ω → Flag α) : Flag α :=
  Classical.epsilon fun b => ∀ z, ∫ ω, d2 (y ω) b ^ 2 ∂μ ≤ ∫ ω, d2 (y ω) z ^ 2 ∂μ

def excess (y z : Flag α) (c : ℝ) : ℝ := ∫ p, max (p.1 - p.2 - c) 0 ∂joint y z

def cost (φ : ℝ → ℝ) (y z : Flag α) : ℝ≥0∞ := ∫⁻ p, .ofReal (φ (p.1 - p.2)) ∂joint y z

def dk (k : ℝ) (y z : Flag α) : ℝ≥0∞ := cost (|·| ^ k) y z ^ k⁻¹

structure IsYoung (φ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ .univ φ
  zero : φ 0 = 0
  nonneg (x) : 0 ≤ φ x

variable (α) in
structure Sq where
  val : Flag α

theorem Sq.ext {X Y : Sq α} (e : X.val = Y.val) : X = Y := by
  cases X; cases Y; exact congrArg Sq.mk e

instance : MetricSpace (Sq α) where
  dist y z := d2 y.1 z.1
  dist_self _ := d2_self _
  dist_comm _ _ := d2_comm ..
  dist_triangle _ _ _ := d2_triangle ..
  eq_of_dist_eq_zero h := Sq.ext (d2_eq_zero.1 h)

@[simp] theorem Sq.dist_eq (y z : Sq α) : dist y z = d2 y.1 z.1 := rfl

def Converges {ι : Type*} (y : ι → Flag α) (l : Filter ι) (z : Flag α) : Prop := Tendsto (fun i => d2 (y i) z) l (𝓝 0)

structure Random (μ : Measure Ω) (y : Ω → Flag α) : Prop where
  measurable : AEStronglyMeasurable (fun ω => Sq.mk (y ω)) μ
  memLp : MemLp (fun ω => ‖y ω‖) 2 μ

structure Factors (P Q : α → Prop) : Prop where
  left : IsLat P
  right : IsLat Q
  closed_left : IsClosed {a | P a}
  closed_right : IsClosed {a | Q a}
  rk_inf {a b} : P a → Q b → rk (a ⊓ b) = rk a * rk b

end Flag

variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι]

open Classical in
def Flag.extendedHeight (X : L.Sub ι) : ℝ≥0∞ := if Bdl X then .ofReal (ht X) else ∞

def Flag.height (y : Flag (L.Sub ι)) : ℝ≥0∞ := ∫⁻ t, Flag.extendedHeight (y t)

structure Flag.Simple (y : Flag (L.Sub ι)) : Prop where
  scores : ∃ S : Finset ℝ, y.LawSupportedIn S
  bdl (t) : Bdl (y t)

end GaussianFoundations
end
end

-- Motives/FlagGeometry/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {P : α → Prop}

section
variable [CompleteSpace α] (x y y' z z' a a' b b' : Flag α)

theorem d2_add_sq_le : d2 x (y + z) ^ 2 ≤ d2 x y ^ 2 + ‖z‖ ^ 2 + 2 * pair y z - 2 * pair x z := by
  rw [d2_sq, d2_sq, Flag.norm_add_sq]; linarith [le_pair_add_right x y z]

theorem d2_add_add_le : d2 (y + z) (y' + z') ≤ d2 y y' + d2 z z' :=
  (d2_triangle _ (y' + z) _).trans (add_le_add (d2_add_le ..) (by simpa only [add_comm y'] using d2_add_le z z' y'))

theorem dist_add_add_le : dist (y + z) (y' + z') ≤ dist y y' + dist z z' :=
  (dist_triangle _ (y' + z) _).trans (add_le_add (dist_add_le ..) (by simpa only [add_comm y'] using dist_add_le z z' y'))

theorem le_pair_add_add : pair y z + pair y z' + pair y' z + pair y' z' ≤ pair (y + y') (z + z') := by
  linarith [le_pair_add_left y y' (z + z'), le_pair_add_right y z z', le_pair_add_right y' z z']

private theorem cross_le : pair a b - pair a' b - pair a b' + pair a' b' ≤ d2 a a' * d2 b b' := by
  obtain h | h := le_total (pair a b - pair a' b - pair a b' + pair a' b') 0
  · exact h.trans (mul_nonneg (by simp) (by simp))
  refine le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
  rw [mul_pow]
  refine sq_le_of_quad fun t => ?_
  obtain l | l := le_total t 0
  · nlinarith [sq_nonneg (d2 a a' * t), sq_nonneg (d2 b b')]
  have e := d2_sq (t • a + b') (t • a' + b)
  have k := le_pair_add_add (t • a) b' (t • a') b
  simp only [Flag.norm_add_sq, Flag.norm_smul _ l, pair_smul_left _ _ l, pair_smul_right _ _ l, pair_comm b'] at e k
  rw [d2_sq, d2_sq]; linarith [sq_nonneg (d2 (t • a + b') (t • a' + b))]

theorem mid_comm : mid y z = mid z y := by rw [mid, add_comm, mid]
@[simp] theorem mid_self : mid y y = y := by rw [mid, add_self, Flag.smul_smul _ (by simp) (by simp)]; simp
theorem two_smul_mid : (2 : ℝ) • mid y z = y + z := by rw [mid, Flag.smul_smul _ (by simp) (by simp)]; simp
@[simp] theorem mean_mid : (mid y z).mean = (y.mean + z.mean) / 2 := by rw [mid, mean_smul _ (by simp), mean_add]; ring
theorem pair_mid : pair (mid y z) x = pair (y + z) x / 2 := by rw [mid, pair_smul_left _ _ (by simp)]; ring

theorem smul_mid {c : ℝ} (h : 0 ≤ c) : c • mid y z = mid (c • y) (c • z) := by
  rw [mid, mid, ← Flag.smul_add _ _ h, Flag.smul_smul _ h (by simp), Flag.smul_smul _ (by simp) h, mul_comm]

theorem le_pair_mid : (pair y x + pair z x) / 2 ≤ pair (mid y z) x := by rw [pair_mid]; linarith [le_pair_add_left y z x]

theorem norm_mid_sq : ‖mid y z‖ ^ 2 = (‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2) / 4 := by
  rw [mid, Flag.norm_smul _ (by simp), mul_pow, Flag.norm_add_sq]; ring

theorem norm_mid_le : ‖mid y z‖ ≤ (‖y‖ + ‖z‖) / 2 := by rw [mid, Flag.norm_smul _ (by simp)]; linarith [y.norm_add_le z]

theorem d2_mid_sq_le : d2 x (mid y z) ^ 2 ≤ d2 x y ^ 2 / 2 + d2 x z ^ 2 / 2 - d2 y z ^ 2 / 4 := by
  simp only [d2_sq, norm_mid_sq, pair_comm x]; linarith [le_pair_mid x y z]

@[simp] theorem d2_mid_left : d2 (mid y z) y = d2 y z / 2 := by
  rw [← sq_eq_sq₀ (by simp) (div_nonneg (by simp) (by simp)), div_pow, d2_sq, d2_sq, norm_mid_sq, pair_mid, pair_add_self]; ring

@[simp] theorem d2_mid_right : d2 (mid y z) z = d2 y z / 2 := by rw [mid_comm, d2_mid_left, d2_comm]

theorem d2_mid_mid_le : d2 (mid a a') (mid b b') ≤ (d2 a b + d2 a' b') / 2 := by
  rw [mid, mid, d2_smul _ _ (by simp)]; linarith [d2_add_add_le a b a' b']

theorem dist_mid_mid_le : dist (mid a a') (mid b b') ≤ (dist a b + dist a' b') / 2 := by
  rw [mid, mid, Flag.dist_smul _ _ (by simp)]; linarith [dist_add_add_le a b a' b']

theorem d2_mid_mid_sq_le : d2 (mid a a') (mid b b') ^ 2 ≤ d2 a b ^ 2 / 2 + d2 a' b' ^ 2 / 2 - (d2 a a' - d2 b b') ^ 2 / 4 := by
  rw [mid, mid, d2_smul _ _ (by simp), mul_pow, sub_sq]
  simp only [d2_sq, Flag.norm_add_sq]; linarith [cross_le a a' b b', le_pair_add_add a a' b b']

variable {y z} in
theorem In.mid (h : y.In P) (h' : z.In P) (hP : IsLat P) (c : IsClosed {a | P a}) : (mid y z).In P := (h.add h' hP c).smul hP _

theorem Map.IsEmb.map_mid [CompleteSpace β] {f : Map α β} (h : f.IsEmb) (y z : Flag α) : (mid y z).map f = mid (y.map f) (z.map f) := by
  simp [mid, h.map_add]

end

theorem abs_pair_cross_le (a a' b b' : Flag α) : |pair a b - pair a' b - pair a b' + pair a' b'| ≤ d2 a a' * d2 b b' := by
  have h (a a' : Flag α) := cross_le (a.map Compl.emb) (a'.map Compl.emb) (b.map Compl.emb) (b'.map Compl.emb)
  simp only [Compl.isEmb.pair, Compl.isEmb.d2] at h
  exact abs_le.2 ⟨by linarith [d2_comm a a' ▸ h a' a], h a a'⟩

theorem d2_cross_le (a a' b b' : Flag α) : d2 a b' ^ 2 + d2 a' b ^ 2 ≤ d2 a b ^ 2 + d2 a' b' ^ 2 + 2 * d2 a a' * d2 b b' := by
  simp only [d2_sq]; linarith [le_of_abs_le (abs_pair_cross_le a a' b b')]

theorem dist_le_d2 (y z : Flag α) : dist y z ≤ √(rk (⊤ : α)) * d2 y z :=
  le_of_sq_le_sq (by simpa [mul_pow] using dist_sq_le y z) (mul_nonneg (by simp) (by simp))

theorem d2_le_norm_add (y z : Flag α) : d2 y z ≤ ‖y‖ + ‖z‖ := by simpa [d2_comm 0] using d2_triangle y 0 z

theorem smul_max (y : Flag α) (c : ℝ) : max c 0 • y = c • y := by simp [smul_def]

theorem d2_smul_smul (y : Flag α) {c d : ℝ} (h : 0 ≤ c) (k : 0 ≤ d) : d2 (c • y) (d • y) = |c - d| * ‖y‖ := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg (by simp) (by simp)), d2_sq, Flag.norm_smul _ h, Flag.norm_smul _ k, pair_smul_left _ _ h,
    pair_smul_right _ _ k, pair_self, mul_pow |_|, sq_abs]; ring

theorem d2_shift_shift (y : Flag α) (c d : ℝ) : d2 (y.shift c) (y.shift d) = |c - d| * √(rk (⊤ : α)) := by
  rw [← sq_eq_sq₀ (by simp) (by positivity), d2_sq, norm_shift_sq, norm_shift_sq, pair_shift_left, pair_shift_right]
  simp [mul_pow]; ring

namespace Sq
variable {T : Type*} [TopologicalSpace T]

theorem lipschitz_val : LipschitzWith (√(rk (⊤ : α))).toNNReal (val : Sq α → Flag α) := .of_dist_le' fun _ _ => dist_le_d2 ..
theorem continuous_val : Continuous (val : Sq α → Flag α) := lipschitz_val.continuous
theorem continuous_norm : Continuous fun y : Sq α => ‖y.1‖ := by simpa using continuous_id.dist (continuous_const (y := (⟨0⟩ : Sq α)))
theorem continuous_d2 : Continuous fun p : Sq α × Sq α => d2 p.1.1 p.2.1 := continuous_dist (α := Sq α)

theorem continuous_pair : Continuous fun p : Sq α × Sq α => pair p.1.1 p.2.1 :=
  ((((continuous_norm.fst'.pow 2).add (continuous_norm.snd'.pow 2)).sub (continuous_d2.pow 2)).div_const 2).congr fun p => by
    simp [d2_sq]

private theorem continuous_of {f : T → Sq α} (g : T → T → ℝ) (h : ∀ s t, dist (f s) (f t) ≤ g s t) (c : ∀ t, Continuous (g · t))
    (z : ∀ t, g t t = 0) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (h · t) (z t ▸ (c t).tendsto t))

theorem continuous_smul : Continuous fun p : ℝ × Sq α => mk (p.1 • p.2.1) :=
  continuous_of (fun p q => max p.1 0 * dist p.2 q.2 + |max p.1 0 - max q.1 0| * ‖q.2.1‖) (fun p q => by
    rw [dist_eq, dist_eq, ← d2_smul _ _ (by simp), ← d2_smul_smul _ (by simp) (by simp)]; simpa only [smul_max] using d2_triangle ..)
    (by fun_prop) (by simp)

theorem continuous_shift : Continuous fun p : Sq α × ℝ => mk (p.1.1.shift p.2) :=
  continuous_of (fun p q => dist p.1 q.1 + |p.2 - q.2| * √(rk (⊤ : α))) (fun p q => by
    rw [dist_eq, dist_eq, ← d2_shift_shift q.1.1, ← d2_shift p.1.1 _ p.2]; exact d2_triangle ..) (by fun_prop) (by simp)

variable [CompleteSpace α]

theorem continuous_add : Continuous fun p : Sq α × Sq α => mk (p.1.1 + p.2.1) :=
  continuous_of (fun p q => dist p.1 q.1 + dist p.2 q.2) (fun _ _ => d2_add_add_le ..) (by fun_prop) (by simp)

end Sq

theorem continuous_mean : Continuous (mean : Flag α → ℝ) := (LipschitzWith.mk_one abs_mean_sub_le).continuous

theorem continuous_flagMap (f : Map α β) (h : f.IsSpec) : Continuous fun y : Sq α => Sq.mk (y.1.map f) :=
  (LipschitzWith.mk_one fun _ _ => h.d2_le ..).continuous

theorem exists_dist_step_le (y z : Flag α) {s t : ℝ} (l : s < t) : ∃ u ∈ Ioo s t, dist (y u) (z u) ≤ dist y z / (t - s) := by
  have i := integrates_dist y z
  obtain ⟨u, m, h⟩ := exists_le_setAverage (s := Ioo s t) (by simpa) (by simp) i.1.integrableOn
  refine ⟨u, m, h.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioo_of_le l.le, smul_eq_mul, inv_mul_eq_div, ← i.2]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral i.1 (.of_forall fun _ => dist_nonneg)) (by linarith)

theorem isClosed_in (c : IsClosed {a | P a}) : IsClosed {y : Flag α | y.In P} := by
  refine isClosed_of_closure_subset fun y h t => c.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨s, l, k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 (y.tendsto_lt t) _ (half_pos p))
  obtain ⟨z, m, d⟩ := Metric.mem_closure_iff.1 h (ε / 2 * (t - s)) (mul_pos (half_pos p) (sub_pos.2 l))
  obtain ⟨u, hu, e⟩ := exists_dist_step_le y z l
  have : dist (y u) (y t) < ε / 2 := k hu
  exact ⟨z u, m u, by linarith [dist_triangle_left (y t) (z u) (y u), (div_lt_iff₀ (sub_pos.2 l)).2 d]⟩

variable {l : Filter ι} {y z : ι → Flag α} {a b : Flag α}

theorem converges_iff : Converges y l a ↔ Tendsto (fun i => Sq.mk (y i)) l (𝓝 ⟨a⟩) := (tendsto_iff_dist_tendsto_zero (α := Sq α) (a := ⟨a⟩)
  (f := fun i => ⟨y i⟩)).symm

theorem converges_iff_eventually : Converges y l a ↔ ∀ ε > 0, ∀ᶠ i in l, d2 (y i) a < ε := converges_iff.trans Metric.tendsto_nhds

namespace Converges

theorem const (a : Flag α) : Converges (fun _ => a) l a := converges_iff.2 tendsto_const_nhds

theorem of_le {e : ι → ℝ} (t : Tendsto e l (𝓝 0)) (h : ∀ᶠ i in l, d2 (y i) a ≤ e i) : Converges y l a := squeeze_zero' (by simp) h t

variable (h : Converges y l a) (k : Converges z l b)
include h

theorem sq : Tendsto (fun i => Sq.mk (y i)) l (𝓝 ⟨a⟩) := converges_iff.1 h
theorem tendsto : Tendsto y l (𝓝 a) := (Sq.continuous_val.tendsto (Sq.mk a)).comp h.sq
protected theorem norm : Tendsto (fun i => ‖y i‖) l (𝓝 ‖a‖) := (Sq.continuous_norm.tendsto (Sq.mk a)).comp h.sq
protected theorem mean : Tendsto (fun i => (y i).mean) l (𝓝 a.mean) := (continuous_mean.tendsto a).comp h.tendsto

theorem of_near (t : Tendsto (fun i => d2 (z i) (y i)) l (𝓝 0)) : Converges z l a :=
  of_le (by simpa using t.add h) (.of_forall fun i => d2_triangle _ (y i) _)

theorem isIn [l.NeBot] (c : IsClosed {a | P a}) (m : ∀ᶠ i in l, (y i).In P) : a.In P := (isClosed_in c).mem_of_tendsto h.tendsto m

protected theorem map {f : Map α β} (s : f.IsSpec) : Converges (fun i => (y i).map f) l (a.map f) := of_le h (.of_forall fun _ => s.d2_le ..)

set_option maxHeartbeats 800000 in
protected theorem smul {c : ι → ℝ} {d : ℝ} (t : Tendsto c l (𝓝 d)) : Converges (fun i => c i • y i) l (d • a) :=
  converges_iff.2 ((Sq.continuous_smul.tendsto (d, Sq.mk a)).comp (t.prodMk_nhds h.sq))

protected theorem shift {c : ι → ℝ} {d : ℝ} (t : Tendsto c l (𝓝 d)) : Converges (fun i => (y i).shift (c i)) l (a.shift d) :=
  converges_iff.2 ((Sq.continuous_shift.tendsto (Sq.mk a, d)).comp (h.sq.prodMk_nhds t))

theorem unique [l.NeBot] (h' : Converges y l b) : a = b := tendsto_nhds_unique h.tendsto h'.tendsto

include k

protected theorem d2 : Tendsto (fun i => d2 (y i) (z i)) l (𝓝 (d2 a b)) := h.sq.dist k.sq
protected theorem pair : Tendsto (fun i => Flag.pair (y i) (z i)) l (𝓝 (Flag.pair a b)) := by
  have e (v w : Flag α) : Flag.pair v w = (‖v‖ ^ 2 + ‖w‖ ^ 2 - Flag.d2 v w ^ 2) / 2 := by
    rw [Flag.d2_sq]
    ring
  simp_rw [e]
  exact (((h.norm.pow 2).add (k.norm.pow 2)).sub ((h.d2 k).pow 2)).div_const 2

variable [CompleteSpace α]

protected theorem add : Converges (fun i => y i + z i) l (a + b) := by
  have t₁ : Tendsto (fun i => Flag.d2 (y i) a) l (𝓝 0) := h
  have t₂ : Tendsto (fun i => Flag.d2 (z i) b) l (𝓝 0) := k
  have hs := t₁.add t₂
  rw [zero_add] at hs
  exact of_le hs (.of_forall fun i => d2_add_add_le (y i) a (z i) b)
protected theorem mid : Converges (fun i => mid (y i) (z i)) l (mid a b) := (h.add k).smul tendsto_const_nhds

end Converges
end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/YoungConvexFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Flag.IsYoung
open MeasureTheory Set Filter Topology ENNReal
variable {φ : ℝ → ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem rpow {k : ℝ} (h : 1 ≤ k) : IsYoung (|·| ^ k) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b p q e => ?_⟩, by simp [(one_pos.trans_le h).ne'], fun _ => by positivity⟩
  refine le_trans ?_ ((convexOn_rpow h).2 (abs_nonneg x) (abs_nonneg y) p q e)
  dsimp; gcongr; simpa [abs_of_nonneg p, abs_of_nonneg q] using abs_add_le (a * x) (b * y)

theorem sq : IsYoung (· ^ 2) := by simpa using rpow one_le_two

theorem exp : IsYoung fun x => Real.exp x - 1 - x :=
  ⟨(convexOn_exp.sub (concaveOn_const 1 convex_univ)).sub (concaveOn_id convex_univ), by simp, fun x => by linarith [x.add_one_le_exp]⟩

theorem of_convex (h : ConvexOn ℝ univ φ) : ∃ a, IsYoung fun x => φ x - φ 0 - a * x := by
  refine ⟨derivWithin φ (Ioi 0) 0, (h.sub (concaveOn_const _ convex_univ)).sub ((LinearMap.mul ℝ ℝ _).concaveOn convex_univ), by simp, fun x => ?_⟩
  obtain l | rfl | l := lt_trichotomy x 0
  · have := (h.slope_le_leftDeriv_of_mem_interior trivial (by simp) l).trans (h.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith
  · simp
  · have := h.rightDeriv_le_slope_of_mem_interior (by simp) trivial l
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith

variable (h : IsYoung φ)
include h

theorem mul (c : ℝ) : IsYoung fun x => φ (c * x) := ⟨h.convex.comp_linearMap (LinearMap.mul ℝ ℝ c), by simp [h.zero], fun _ => h.nonneg _⟩
theorem neg : IsYoung fun x => φ (-x) := by simpa using h.mul (-1)
theorem continuous : Continuous φ := continuousOn_univ.1 (h.convex.continuousOn isOpen_univ)

theorem exists_measure : ∃ m : Measure ℝ, SFinite m ∧ (∀ᵐ c ∂m, 0 ≤ c) ∧ ∀ x, ∫⁻ c, .ofReal (x - c) ∂m = .ofReal (φ (max x 0)) := by
  let g x := derivWithin φ (Ioi x) x
  have mono : Monotone g := fun x y => h.convex.monotoneOn_rightDeriv (by simp) (by simp)
  have der x : HasDerivWithinAt φ (g x) (Ioi x) x := h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have pos {x} (l : 0 ≤ x) : 0 ≤ g x := le_trans (ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (der 0))
    (eventually_nhdsWithin_of_forall fun x l => by simpa [slope_def_field, h.zero] using div_nonneg (h.nonneg x) (le_of_lt l))) (mono l)
  have M : Monotone ((Ici 0).indicator g) := fun x y l => by
    simp only [indicator_apply, mem_Ici]; split_ifs with a b b; exacts [mono l, (b (a.trans l)).elim, pos b, le_rfl]
  have low {x} (l : x < 0) : M.stieltjesFunction x = 0 :=
    le_antisymm ((M.rightLim_le (by linarith : x < x / 2)).trans (indicator_of_notMem (by simp; linarith) _).le)
      ((indicator_of_notMem (by simpa) _).ge.trans (M.le_rightLim le_rfl))
  let m := M.stieltjesFunction.measure
  have e x : m (Iic x) = .ofReal (M.stieltjesFunction x) := by
    simpa using M.stieltjesFunction.measure_Iic (l := 0) (tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun _ l => (low l).symm)) x
  refine ⟨m, inferInstance, ?_, fun x => ?_⟩
  · refine measure_null_of_locally_null _ fun x (l : ¬0 ≤ x) => ⟨Iic (x / 2), nhdsWithin_le_nhds (Iic_mem_nhds (by linarith)), ?_⟩
    rw [e, low (by linarith), ofReal_zero]
  have S : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ x} := (measurableSet_le measurable_fst measurable_snd).inter (measurable_snd measurableSet_Iic)
  calc _ = m.prod volume {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ x} := by rw [Measure.prod_apply S]; simp [Icc_def]
    _ = ∫⁻ u, (Icc 0 x).indicator (fun u => .ofReal (g u)) u := by
      rw [Measure.prod_apply_symm S]
      refine lintegral_congr_ae ((M.countable_not_continuousAt.ae_notMem _).mono fun u c => ?_)
      have : M.stieltjesFunction u = _ := M.continuousWithinAt_Ioi_iff_rightLim_eq.1 (not_not.1 c).continuousWithinAt
      by_cases l : u ≤ x <;> by_cases p : 0 ≤ u <;> simp [l, p, Iic_def, e, this]
    _ = ∫⁻ u in Ioc 0 (max x 0), .ofReal (g u) := by
      rw [lintegral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc]; congr 2; grind
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal mono.intervalIntegrable.1 (ae_restrict_of_forall_mem measurableSet_Ioc fun _ l => pos l.1.le),
        ← intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_eq_sub_of_hasDeriv_right h.continuous.continuousOn
          (fun x _ => der x) mono.intervalIntegrable, h.zero, sub_zero]

def upper : Measure ℝ := h.exists_measure.choose

instance : SFinite h.upper := h.exists_measure.choose_spec.1
theorem ae_nonneg : ∀ᵐ c ∂h.upper, 0 ≤ c := h.exists_measure.choose_spec.2.1

theorem ofReal_eq (x : ℝ) : .ofReal (φ x) = ∫⁻ c, .ofReal (x - c) ∂h.upper + ∫⁻ c, .ofReal (-x - c) ∂h.neg.upper := by
  rw [upper, upper, h.exists_measure.choose_spec.2.2, h.neg.exists_measure.choose_spec.2.2]
  obtain l | l := le_total x 0 <;> simp [l, h.zero]

theorem lintegral_eq {μ : Measure Ω} [SFinite μ] {X : Ω → ℝ} (m : Measurable X) : ∫⁻ ω, .ofReal (φ (X ω)) ∂μ =
    ∫⁻ c, ∫⁻ ω, .ofReal (X ω - c) ∂μ ∂h.upper + ∫⁻ c, ∫⁻ ω, .ofReal (-X ω - c) ∂μ ∂h.neg.upper := by
  simp only [h.ofReal_eq]
  rw [lintegral_add_left (Measurable.lintegral_prod_right (by fun_prop))]
  congr 1 <;> exact lintegral_lintegral_swap (by fun_prop)

theorem lintegral_le {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν] {X : Ω → ℝ} {Y : Ω' → ℝ} (m : Measurable X) (m' : Measurable Y)
    (up : ∀ c ≥ 0, ∫⁻ ω, .ofReal (X ω - c) ∂μ ≤ ∫⁻ ω, .ofReal (Y ω - c) ∂ν)
    (down : ∀ c ≥ 0, ∫⁻ ω, .ofReal (-X ω - c) ∂μ ≤ ∫⁻ ω, .ofReal (-Y ω - c) ∂ν) :
    ∫⁻ ω, .ofReal (φ (X ω)) ∂μ ≤ ∫⁻ ω, .ofReal (φ (Y ω)) ∂ν := by
  rw [h.lintegral_eq m, h.lintegral_eq m']
  exact add_le_add (lintegral_mono_ae (h.ae_nonneg.mono up)) (lintegral_mono_ae (h.neg.ae_nonneg.mono down))

end GaussianFoundations.Flag.IsYoung
end
end

-- Motives/FlagGeometry/Moments.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal
variable {α β γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [BoundedOrder γ] [RankLattice γ] {φ : ℝ → ℝ} {k s t : ℝ} {f : Map α β} (x y y' z z' : Flag α) (a b c : ℝ)

theorem integrable_excess : Integrable (fun p => max (p.1 - p.2 - c) 0) (joint y z) :=
  (((memLp_sub y z).integrable one_le_two).sub' (integrable_const c)).pos_part

@[simp] theorem excess_nonneg : 0 ≤ excess y z c := integral_nonneg fun _ => le_max_right ..
theorem integrates_excess : Integrates (fun t => exc (y (t + c)) (z t)) (excess y z c) := integrates_excess_shift y z c

theorem excess_eq : excess y z c = (dist (y.shift (-c)) z + y.mean - z.mean - rk (⊤ : α) * c) / 2 := by
  have := ((integrates_excess y z c).mul 2).unique ((integrates_dist (y.shift (-c)) z).add (integrates_rk_sub (y.shift (-c)) z))
    fun t => by simp [dist_eq_two_mul_excess]
  rw [mean_shift] at this; linarith

theorem excess_triangle : excess x z (a + b) ≤ excess x y a + excess y z b := by
  simp only [excess_eq, neg_add, ← shift_shift]
  linarith [dist_triangle ((x.shift (-a)).shift (-b)) (y.shift (-b)) z, dist_shift (x.shift (-a)) y (-b)]

theorem excess_add_le [CompleteSpace α] : excess (y + y') (z + z') (a + b) ≤ excess y z a + excess y' z' b := by
  have := dist_add_add_le (y.shift (-a)) z (y'.shift (-b)) z'
  rw [add_shift, shift_add, shift_shift] at this
  simp only [excess_eq, neg_add, mean_add]; linarith

theorem excess_smul (h : 0 ≤ s) : excess (s • y) (s • z) (s * c) = s * excess y z c := by
  rw [excess, excess, smul_eq _ h, smul_eq _ h, integral_joint_comp .., ← integral_const_mul]
  simp [mul_max_of_nonneg _ _ h, mul_sub]

theorem excess_self (h : 0 ≤ s) : excess y y s = 0 := (integrates_excess y y s).unique .zero fun _ => excess_eq_zero₂.2 (y.step_le (by simpa))

theorem Map.IsSpec.excess_le (h : f.IsSpec) (y z : Flag α) (c) : excess (y.map f) (z.map f) c ≤ excess y z c := by
  simp only [excess_eq, h.mean, ← map_shift, ← h.rk_eq ⊤, f.top]; gcongr; exact h.dist_le ..

theorem antitone_excess : Antitone (excess y z) := fun _ _ l => (integrates_excess ..).le (integrates_excess ..) fun _ => excess_mono₃ (y.antitone (add_le_add le_rfl l)) le_rfl

theorem continuous_excess : Continuous fun p : Flag α × Flag α => excess p.1 p.2 c := by
  have : Continuous fun y : Flag α => y.shift (-c) := (Isometry.of_dist_eq (by simp)).continuous
  have := this.fst'.dist continuous_snd
  simp only [excess_eq]; have hc := continuous_mean (α := α); fun_prop

theorem ofReal_excess : .ofReal (excess y z c) = ∫⁻ p, .ofReal (p.1 - p.2 - c) ∂joint y z := by
  rw [excess, ofReal_integral_eq_lintegral_ofReal (integrable_excess ..) (.of_forall (by simp))]; simp

theorem cost_diffMean_swap (φ : ℝ → ℝ) : cost φ z y = cost (fun x => φ (-x)) y z := by
  rw [cost, joint_swap y z]; exact (lintegral_map_equiv _ .prodComm).trans (by simp [cost, MeasurableEquiv.prodComm])

theorem IsYoung.cost_meanDeviation_eq_lintegral_excess (h : IsYoung φ) (y z : Flag α) :
    cost φ y z = ∫⁻ c, .ofReal (excess y z c) ∂h.upper + ∫⁻ c, .ofReal (excess z y c) ∂h.neg.upper := by
  rw [cost, h.lintegral_eq (by fun_prop)]; simp only [ofReal_excess]
  exact congrArg _ (lintegral_congr fun c => (cost_diffMean_swap y z (· - c)).symm)

theorem cost_functional_comp_eq {ψ χ : ℝ → ℝ} (h : Score ψ) (h' : Score χ) (m : Measurable φ) :
    cost φ (y.comp ψ h) (z.comp χ h') = ∫⁻ p, .ofReal (φ (ψ p.1 - χ p.2)) ∂joint y z := by
  have := h.mono.measurable; have := h'.mono.measurable
  rw [cost, joint_comp, lintegral_map (by fun_prop) (by fun_prop)]

theorem cost_differenceMean_smul (m : Measurable φ) (h : 0 ≤ s) : cost φ (s • y) (s • z) = cost (fun x => φ (s * x)) y z := by
  rw [smul_eq _ h, smul_eq _ h, cost_functional_comp_eq _ _ _ _ m]; simp [cost, mul_sub]

theorem cost_auxFunctional_shift (m : Measurable φ) : cost φ (y.shift c) (z.shift c) = cost φ y z := by
  rw [shift, shift, cost_functional_comp_eq _ _ _ _ m]; simp [cost]

theorem cost_differenceMean_zero (m : Measurable φ) : cost φ y 0 = ∫⁻ x, .ofReal (φ x) ∂y.law := by
  rw [← joint_fst y y, lintegral_map (by fun_prop) measurable_fst]; simpa using cost_functional_comp_eq y y .id (.const 0) m

theorem cost_diffMean_sq : cost (· ^ 2) y z = .ofReal (d2 y z ^ 2) := by
  rw [d2_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (memLp_sub y z).integrable_sq (.of_forall fun _ => sq_nonneg _), cost]

theorem Map.IsEmb.cost (h : f.IsEmb) (φ) (y z : Flag α) : cost φ (y.map f) (z.map f) = cost φ y z := by simp only [Flag.cost, h.joint]

namespace IsYoung
variable (h : IsYoung φ)
include h

theorem cost_differenceMean_mono {y y' : Flag α} {z z' : Flag β} (up : ∀ c ≥ 0, excess y y' c ≤ excess z z' c) (down : ∀ c ≥ 0, excess y' y c ≤ excess z' z c) :
    cost φ y y' ≤ cost φ z z' := by
  rw [h.cost_meanDeviation_eq_lintegral_excess, h.cost_meanDeviation_eq_lintegral_excess]
  exact add_le_add (lintegral_mono_ae (h.ae_nonneg.mono fun c l => ofReal_le_ofReal (up c l)))
    (lintegral_mono_ae (h.neg.ae_nonneg.mono fun c l => ofReal_le_ofReal (down c l)))

theorem cost_meanDeviation_le_of_excess_le {x x' : Flag α} {y y' : Flag β} {z z' : Flag γ} (p : 0 ≤ s) (q : 0 ≤ t)
    (up : ∀ c, excess x x' c ≤ s * excess y y' c + t * excess z z' c) (down : ∀ c, excess x' x c ≤ s * excess y' y c + t * excess z' z c) :
    cost φ x x' ≤ .ofReal s * cost φ y y' + .ofReal t * cost φ z z' := by
  have key (m : Measure ℝ) {F G H : ℝ → ℝ} (a : Antitone G) (l : ∀ c, F c ≤ s * G c + t * H c) :
      ∫⁻ c, .ofReal (F c) ∂m ≤ .ofReal s * ∫⁻ c, .ofReal (G c) ∂m + .ofReal t * ∫⁻ c, .ofReal (H c) ∂m := by
    rw [← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_add_left (a.measurable.ennreal_ofReal.const_mul _)]
    exact lintegral_mono fun c => (ofReal_le_ofReal (l c)).trans (ofReal_add_le.trans (by rw [ofReal_mul p, ofReal_mul q]))
  simp only [h.cost_meanDeviation_eq_lintegral_excess]
  exact (add_le_add (key _ (antitone_excess _ _) up) (key _ (antitone_excess _ _) down)).trans (le_of_eq (by ring))

theorem cost_diffMean_self (y : Flag α) : cost φ y y = 0 := by
  have := h.continuous
  rw [cost, joint_self, lintegral_map (by fun_prop) (by fun_prop)]; simp [h.zero]

theorem cost_diffMean_map_le (s : f.IsSpec) (y z : Flag α) : cost φ (y.map f) (z.map f) ≤ cost φ y z :=
  h.cost_differenceMean_mono (fun _ _ => s.excess_le ..) fun _ _ => s.excess_le ..

set_option maxHeartbeats 750000 in
theorem lowerSemicontinuous : LowerSemicontinuous fun p : Flag α × Flag α => cost φ p.1 p.2 := by
  let e (p : Flag α × Flag α) (c : ℝ) := ENNReal.ofReal (excess p.1 p.2 c)
  have hc (c : ℝ) : Continuous (fun p => e p c) :=
    continuous_ofReal.comp (continuous_excess (α := α) c)
  have hm (p) : Measurable (e p) := (antitone_excess p.1 p.2).measurable.ennreal_ofReal
  have key (m : Measure ℝ) : LowerSemicontinuous fun p => ∫⁻ c, e p c ∂m := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro p
    refine le_trans ?_ (lintegral_liminf_le (μ := m) (u := 𝓝 p) (f := e) hm)
    apply lintegral_mono
    intro c
    exact ((hc c).tendsto p).liminf_eq.ge
  have bound := (key h.upper).add ((key h.neg.upper).comp (continuous_swap (X := Flag α) (Y := Flag α)))
  simp only [h.cost_meanDeviation_eq_lintegral_excess]
  exact bound

theorem cost_diffMean_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {y z : ι → Flag α} {a b : Flag α} {C} (hy : Tendsto y l (𝓝 a))
    (hz : Tendsto z l (𝓝 b)) (e : ∀ᶠ i in l, cost φ (y i) (z i) ≤ C) : cost φ a b ≤ C :=
  by
    have cl : IsClosed {p : Flag α × Flag α | cost φ p.1 p.2 ≤ C} :=
      (h.lowerSemicontinuous (α := α)).isClosed_preimage C
    have ht : Tendsto (fun i => (y i, z i)) l (𝓝 (a, b)) := hy.prodMk_nhds hz
    have hmem := cl.mem_of_tendsto (x := (a,b)) (f := fun i => (y i, z i)) ht e
    exact hmem

variable [CompleteSpace α]

theorem cost_differenceMean_add_le (y z x : Flag α) : cost φ (y + x) (z + x) ≤ cost φ y z := by
  apply h.cost_differenceMean_mono <;> intro c _ <;> simpa [excess_self] using excess_add_le _ x _ x c 0

theorem cost_diffMean_convex (y y' z z' : Flag α) (p : 0 ≤ s) (q : 0 ≤ t) (e : s + t = 1) :
    cost φ (s • y + t • y') (s • z + t • z') ≤ .ofReal s * cost φ y z + .ofReal t * cost φ y' z' := by
  apply h.cost_meanDeviation_le_of_excess_le p q <;> intro c <;> rw [← excess_smul _ _ _ p, ← excess_smul _ _ _ q] <;>
    exact le_trans (by rw [← add_mul, e, one_mul]) (excess_add_le ..)

theorem cost_diffMean_mid_le (y y' z z' : Flag α) : 2 * cost φ (mid y y') (mid z z') ≤ cost φ y z + cost φ y' z' := by
  have := h.cost_diffMean_convex (s := 2⁻¹) (t := 2⁻¹) y y' z z' (by simp) (by simp) (by norm_num)
  rw [← Flag.smul_add _ _ (by simp), ← Flag.smul_add _ _ (by simp), ← mul_add, ofReal_inv_of_pos two_pos, ofReal_ofNat] at this
  exact (mul_le_iff_le_inv (by simp) (by simp)).2 this

end IsYoung

theorem momentDist_comm (k) : dk k y z = dk k z y := by rw [dk, cost_diffMean_swap]; simp [dk]
theorem momentDist_self (h : 1 ≤ k) : dk k y y = 0 := by simp [dk, (IsYoung.rpow h).cost_diffMean_self, one_pos.trans_le h]
theorem Map.IsEmb.dk (h : f.IsEmb) (k) (y z : Flag α) : dk k (y.map f) (z.map f) = dk k y z := by simp only [Flag.dk, h.cost]

theorem Map.IsSpec.momentDist_map_le (h : f.IsSpec) (l : 1 ≤ k) (y z : Flag α) : dk k (y.map f) (z.map f) ≤ dk k y z :=
  rpow_le_rpow ((IsYoung.rpow l).cost_diffMean_map_le h y z) (by positivity)

variable {y z} in
theorem momentDist_le_iff (h : 0 < k) {C} : dk k y z ≤ C ↔ cost (|·| ^ k) y z ≤ C ^ k := rpow_inv_le_iff h

theorem momentDist_eq_eLpNorm (h : 0 ≤ k) : dk k y z = eLpNorm' (fun p => p.1 - p.2) k (joint y z) := by
  simp [dk, cost, eLpNorm', Real.enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg _) h]

@[simp] theorem momentDist_one : dk 1 y z = .ofReal (dist y z) := by
  rw [dist_def, ofReal_integral_eq_lintegral_ofReal ((memLp_sub y z).integrable one_le_two).abs (.of_forall (by simp))]; simp [dk, cost]

@[simp] theorem momentDist_two : dk 2 y z = .ofReal (d2 y z) := by
  simpa [dk, cost_diffMean_sq, ofReal_pow] using rpow_rpow_inv two_ne_zero (.ofReal (d2 y z))

variable {y z} in
theorem momentDist_eq_zero (h : 1 ≤ k) : dk k y z = 0 ↔ y = z := by
  refine ⟨fun e => ?_, fun e => e ▸ momentDist_self y h⟩
  rw [momentDist_eq_eLpNorm _ _ (by linarith), eLpNorm'_eq_zero_iff (by linarith) (by fun_prop)] at e
  exact eq_of_ae (e.mono fun _ => sub_eq_zero.1)

theorem momentDist_smul (h : 0 < k) (p : 0 ≤ s) : dk k (s • y) (s • z) = .ofReal s * dk k y z := by
  rw [dk, cost_differenceMean_smul _ _ (by fun_prop) p, ← rpow_rpow_inv h.ne' (.ofReal s), dk, ← mul_rpow_of_nonneg _ _ (by positivity), ofReal_rpow_of_nonneg p h.le]
  simp only [cost, ← lintegral_const_mul' _ _ ofReal_ne_top, abs_mul, abs_of_nonneg p, Real.mul_rpow p (abs_nonneg _), ofReal_mul (Real.rpow_nonneg p k)]

theorem momentDist_le_add (h : 1 ≤ k) {x x' : Flag α} {y y' : Flag β} {z z' : Flag γ} (up : ∀ a b, excess x x' (a + b) ≤ excess y y' a + excess z z' b)
    (down : ∀ a b, excess x' x (a + b) ≤ excess y' y a + excess z' z b) : dk k x x' ≤ dk k y y' + dk k z z' := by
  have pos : 0 < k := by linarith
  have key {A B : ℝ} (a : dk k y y' < .ofReal A) (b : dk k z z' < .ofReal B) : dk k x x' ≤ .ofReal (A + B) := by
    have pA := ofReal_pos.1 (pos_of_gt a); have pB := ofReal_pos.1 (pos_of_gt b)
    obtain ⟨s, t, p, q, e, eA, eB⟩ : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ s⁻¹ * A = A + B ∧ t⁻¹ * B = A + B :=
      ⟨A / (A + B), B / (A + B), by positivity, by positivity, by field_simp, by field_simp, by field_simp⟩
    have a : dk k (s⁻¹ • y) (s⁻¹ • y') ≤ .ofReal (A + B) := by rw [momentDist_smul _ _ pos (by positivity), ← eA, ofReal_mul' pA.le]; gcongr
    have b : dk k (t⁻¹ • z) (t⁻¹ • z') ≤ .ofReal (A + B) := by rw [momentDist_smul _ _ pos (by positivity), ← eB, ofReal_mul' pB.le]; gcongr
    rw [momentDist_le_iff pos] at *
    refine ((IsYoung.rpow h).cost_meanDeviation_le_of_excess_le p.le q.le ?_ ?_).trans ((add_le_add (mul_le_mul_right a _) (mul_le_mul_right b _)).trans ?_)
    rotate_right; rw [← add_mul, ← ofReal_add p.le q.le, e, ofReal_one, one_mul]
    all_goals intro c; rw [← excess_smul _ _ _ p.le, ← excess_smul _ _ _ q.le]
    · simpa [Flag.smul_smul, p.le, q.le, p.ne', q.ne', ← add_mul, e] using up (s * c) (t * c)
    · simpa [Flag.smul_smul, p.le, q.le, p.ne', q.ne', ← add_mul, e] using down (s * c) (t * c)
  refine le_of_forall_gt_imp_ge_of_dense fun C l => ?_
  obtain ⟨A, a, B, b, l⟩ := exists_add_lt_of_add_lt l
  obtain ⟨A, -, a, a'⟩ := lt_iff_exists_real_btwn.1 a
  obtain ⟨B, -, b, b'⟩ := lt_iff_exists_real_btwn.1 b
  exact (key a b).trans (ofReal_add_le.trans ((add_le_add a'.le b'.le).trans l.le))

theorem momentDist_triangle (h : 1 ≤ k) : dk k x z ≤ dk k x y + dk k y z :=
  momentDist_le_add h (excess_triangle x y z) fun a b => by simpa only [add_comm] using excess_triangle z y x b a

theorem d2_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {y z : ι → Flag α} {a b : Flag α} {C} (hy : Tendsto y l (𝓝 a))
    (hz : Tendsto z l (𝓝 b)) (e : ∀ᶠ i in l, d2 (y i) (z i) ≤ C) : d2 a b ≤ C := by
  have := IsYoung.sq.cost_diffMean_le_of_tendsto (C := .ofReal (C ^ 2)) hy hz (e.mono fun i l => by rw [cost_diffMean_sq]; gcongr; simp)
  rw [cost_diffMean_sq, ofReal_le_ofReal_iff (sq_nonneg C)] at this
  exact le_of_sq_le_sq this ((d2_nonneg ..).trans e.exists.choose_spec)

variable [CompleteSpace α]

theorem momentDist_add_add_le (h : 1 ≤ k) : dk k (y + y') (z + z') ≤ dk k y z + dk k y' z' :=
  momentDist_le_add h (fun _ _ => excess_add_le ..) fun _ _ => excess_add_le ..

theorem momentDist_add_le (h : 1 ≤ k) : dk k (y + x) (z + x) ≤ dk k y z := by simpa [momentDist_self _ h] using momentDist_add_add_le y x z x h

theorem momentDist_mid_le (h : 1 ≤ k) : 2 * dk k (mid y y') (mid z z') ≤ dk k y z + dk k y' z' := by
  rw [← ofReal_ofNat, ← momentDist_smul _ _ (by linarith) (by simp), two_smul_mid, two_smul_mid]; exact momentDist_add_add_le _ _ _ _ h

end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/Completeness.lean
section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : ℕ → Flag α}

theorem ae_summable (h : Summable fun n => dist (y n) (z n)) : ∀ᵐ t, Summable fun n => dist (y n t) (z n t) := by
  have i n := integrates_dist (y n) (z n)
  have m n := (i n).1.aemeasurable.ennreal_ofReal
  refine (ae_lt_top' (AEMeasurable.tsum m) ?_).mono fun t l => by simpa using ENNReal.summable_toReal l.ne
  rw [lintegral_tsum m]; convert h.tsum_ofReal_ne_top with n
  rw [← (i n).2, ofReal_integral_eq_lintegral_ofReal (i n).1 (.of_forall (by simp))]

theorem exists_ae_tendsto {C : Set (Flag α)} {z : Flag α} (h : z ∈ closure C) :
    ∃ y : ℕ → Flag α, (∀ n, y n ∈ C) ∧ ∀ᵐ t, Tendsto (y · t) atTop (𝓝 (z t)) := by
  choose y m d using fun n : ℕ => Metric.mem_closure_iff.1 h ((1 / 2) ^ n) (by positivity)
  exact ⟨y, m, (ae_summable (y := y) (z := fun _ => z) (summable_geometric_two.of_nonneg_of_le (by simp) fun n => dist_comm z _ ▸ (d n).le)).mono
    fun t s => tendsto_iff_dist_tendsto_zero.2 s.tendsto_atTop_zero⟩

variable [CompleteSpace α]

theorem exists_tendsto_of_summable {C : ℝ} (s : Summable fun n => dist (y n) (y (n + 1))) (b : ∀ n, ‖y n‖ ≤ C) : ∃ z, Tendsto y atTop (𝓝 z) := by
  have : Nonempty α := ⟨⊥⟩
  let X t := limUnder atTop (y · t)
  let G := {t | Tendsto (y · t) atTop (𝓝 (X t))}
  have ae : ∀ᵐ t, t ∈ G := (ae_summable s).mono fun t s => (cauchySeq_of_summable_dist (f := (y · t)) s).tendsto_limUnder
  let Y t := lub fun s : {s ∈ G | t ≤ s} => X s
  have anti : Antitone Y := fun s t l => lub_le fun u => le_lub (fun s : {u ∈ G | s ≤ u} => X s) ⟨u, u.2.1, l.trans u.2.2⟩
  have lim : ∀ᵐ t, Tendsto (y · t) atTop (𝓝 (Y t)) := ae.mono fun t m => by
    rwa [show Y t = X t from le_antisymm (lub_le fun s => le_of_tendsto_of_tendsto' s.2.1 m fun n => (y n).step_le s.2.2)
      (le_lub (fun s : {s ∈ G | t ≤ s} => X s) ⟨t, m, le_rfl⟩)]
  have mono {Y : ℝ → α} (h : Antitone Y) : Antitone (tails Y) := fun s t l => add_le_add (rk_mono (h l)) (sub_le_sub_left (rk_mono (h (neg_le_neg l))) _)
  choose u hu m using fun k : ℕ => (Measure.dense_of_ae (lim.and ((Measure.measurePreserving_neg _).quasiMeasurePreserving.ae lim))).exists_between
    (lt_add_one (k : ℝ))
  have S : Summable fun k : ℕ => k * tails Y (u k) := summable_of_sum_range_le (c := C ^ 2) (fun k => mul_nonneg (by simp) (tails_nonneg ..)) fun N => by
    refine le_of_tendsto' (tendsto_finsetSum _ fun (k : ℕ) _ => ((tendsto_rk (hu k).1).add ((tendsto_rk (hu k).2).const_sub _)).const_mul (k : ℝ)) fun n => ?_
    refine le_trans ?_ ((sum_tails_le (y n) N).trans (pow_le_pow_left₀ (by simp) (b n) 2))
    rw [Finset.sum_range_succ]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mono (y n).antitone (m k).1.le) (by simp))
      (mul_nonneg (by simp) (tails_nonneg ..))
  have T : Tame Y := ⟨anti, (summable_nat_add_iff 1).1 <| (S.mul_left 2).of_norm_bounded_eventually_nat <| (eventually_ge_atTop 1).mono fun k l => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tails_nonneg ..)), ← mul_assoc]
    exact mul_le_mul (by norm_cast; omega) (mono anti (by simpa using (m k).2.le)) (tails_nonneg ..) (by positivity)⟩
  refine ⟨reg Y T, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 (cauchySeq_of_summable_dist s) ε p
  have e (y z : Flag α) : ENNReal.ofReal (dist y z) = ∫⁻ t, edist (y t) (z t) := by
    rw [← (integrates_dist y z).2, ofReal_integral_eq_lintegral_ofReal (integrates_dist y z).1 (.of_forall (by simp))]; simp only [edist_dist]
  filter_upwards [eventually_ge_atTop N] with n l
  rw [Metric.mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff p.le, e]
  calc _ = ∫⁻ t, liminf (fun m => edist (y n t) (y m t)) atTop := lintegral_congr_ae <| by
        filter_upwards [lim, reg_ae T] with t l e using e ▸ (tendsto_const_nhds.edist l).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le' fun m => by simpa only [edist_dist] using (integrates_dist (y n) (y m)).1.aemeasurable.ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' ((eventually_ge_atTop N).mono fun m k => e .. ▸ ENNReal.ofReal_le_ofReal (h n l m k).le).frequently

theorem exists_tendsto_of_cauchy {C : ℝ} (c : CauchySeq y) (b : ∀ n, ‖y n‖ ≤ C) : ∃ z, Tendsto y atTop (𝓝 z) := by
  obtain ⟨f, m, s⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq y c
  obtain ⟨z, t⟩ := exists_tendsto_of_summable (y := y ∘ f) (s.congr fun _ => dist_comm ..) fun _ => b _
  exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq c m.tendsto_atTop t⟩

instance : CompleteSpace (Sq α) := Metric.complete_of_cauchySeq_tendsto fun y c => by
  obtain ⟨C, b⟩ := c.isBounded_range.subset_closedBall ⟨0⟩
  obtain ⟨z, t⟩ := exists_tendsto_of_cauchy (C := C) (Sq.lipschitz_val.cauchySeq_comp c) fun n => by simpa using b ⟨n, rfl⟩
  refine ⟨⟨z⟩, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 c ε p
  exact (eventually_ge_atTop N).mono fun n l => d2_le_of_tendsto tendsto_const_nhds t ((eventually_ge_atTop N).mono fun m k => (h n l m k).le)

theorem exists_converges (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, d2 (y n) (y N) < ε) : ∃ z, Converges y atTop z :=
  let ⟨z, t⟩ := cauchySeq_tendsto_of_complete ((Metric.cauchySeq_iff' (u := fun n => Sq.mk (y n))).2 h); ⟨z.1, converges_iff.2 t⟩

theorem exists_converges_of_summable {e : ℕ → ℝ} (s : Summable e) (h : ∀ n, d2 (y n) (y (n + 1)) ≤ e n) :
    ∃ z, Converges y atTop z ∧ ∀ n, d2 (y n) z ≤ ∑' m, e (n + m) :=
  let ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (f := fun n => Sq.mk (y n)) e h s)
  ⟨z.1, converges_iff.2 t, dist_le_tsum_of_dist_le_of_tendsto (f := fun n => Sq.mk (y n)) e h s t⟩

end GaussianFoundations.Flag
end

-- Motives/FlagGeometry/Height.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

theorem measurableSet_step (y : Flag α) {U : Set α} (h : IsOpen U) : MeasurableSet {t | y t ∈ U} :=
  MeasurableSet.of_mem_nhdsGT (α := ℝᵒᵈ) fun t m => y.tendsto_lt t (h.mem_nhds m)

variable [CompleteSpace α]

theorem inf_add_sup (y z : Flag α) : y ⊓ z + y ⊔ z = y + z := by
  refine (add_eq (fun a b => ?_) ?_).symm
  · obtain l | l := le_total a b
    · exact le_trans (by have := z.step_le l; simp only [Flag.inf_apply, Flag.sup_apply]; order) (inf_le_add _ _ le_rfl)
    · exact le_trans (by have := y.step_le l; simp only [Flag.inf_apply, Flag.sup_apply]; order) (inf_le_add _ _ (add_comm a b).le)
  have := (integrates_rk_sub (y ⊔ z) z).unique (integrates_rk_sub y (y ⊓ z)) fun t => excess_eq_rank_sub_rank_inf₂ (y t) (z t)
  rw [mean_add]; linarith

theorem exists_fold {p : Flag α → Flag α → Prop} (fold : ∀ y z c, p y z → p ((y ⊓ z).shift c) ((y ⊔ z).shift (-c))) {y z : Flag α} (h : p y z)
    {ε : ℝ} (pos : 0 < ε) : ∃ y z, p y z ∧ dist y z < ε := by
  by_contra! far
  have r : 0 < rk (⊤ : α) := (rk_nonneg _).lt_of_ne fun e => by have := dist_sq_le y z; rw [← e] at this; nlinarith [far y z h]
  have step y z (h : p y z) : ∃ y' z', p y' z' ∧ d2 y' z' ^ 2 + ε ^ 2 / rk (⊤ : α) ≤ d2 y z ^ 2 := by
    refine ⟨_, _, fold y z (ε / rk (⊤ : α) / 2) h, ?_⟩
    have a := congrArg (‖·‖ ^ 2) (inf_add_sup y z)
    have b : ‖y ⊓ z‖ ^ 2 + ‖y ⊔ z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [norm_sq, norm_sq, law_inf, law_sup, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
        ← integral_add (by exact ((memLp_fst y z).inf (memLp_snd y z)).integrable_sq) (by exact ((memLp_fst y z).sup (memLp_snd y z)).integrable_sq),
        integral_quad y z 1 0 1 0 0 0 (by grind)]; ring
    have c := (integrates_dist y z).unique (integrates_rk_sub (y ⊔ z) (y ⊓ z)) fun t => dist_eq_rk ..
    obtain ⟨δ, p, rfl⟩ : ∃ δ > 0, ε = δ * rk (⊤ : α) := ⟨ε / rk (⊤ : α), by positivity, by field_simp⟩
    rw [pow_two (δ * _), mul_div_assoc (δ * _), mul_div_cancel_right₀ _ r.ne']
    simp only [Flag.norm_add_sq, d2_sq, norm_shift_sq, pair_shift_left, pair_shift_right, mean_shift] at a ⊢
    linarith [mul_le_mul_of_nonneg_left (c ▸ far y z h) p.le]
  have all (n : ℕ) : ∃ y' z', p y' z' ∧ d2 y' z' ^ 2 + n * (ε ^ 2 / rk (⊤ : α)) ≤ d2 y z ^ 2 := by
    induction n with
    | zero => exact ⟨y, z, h, by simp⟩
    | succ n ih => obtain ⟨y, z, h, l⟩ := ih; obtain ⟨y, z, h, k⟩ := step y z h; exact ⟨y, z, h, by push_cast; linarith⟩
  obtain ⟨n, l⟩ := exists_lt_nsmul (by positivity : 0 < ε ^ 2 / rk (⊤ : α)) (d2 y z ^ 2)
  obtain ⟨y', z', -, k⟩ := all n
  rw [nsmul_eq_mul] at l; linarith [sq_nonneg (d2 y' z')]

end

section
variable {L L' : Lin} [Ranked L] [Degrees L] [Ranked L'] [Degrees L'] {ι κ : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {c : ℝ}

theorem eht_eq_ofReal_of_finiteHeight (h : Bdl X) : extendedHeight X = .ofReal (ht X) := by simp [extendedHeight, h]
theorem eheight_ne_top : extendedHeight X ≠ ∞ ↔ Bdl X := by simp [extendedHeight]
theorem eheight_le_iff (h : 0 ≤ c) : extendedHeight X ≤ .ofReal c ↔ Bdl X ∧ ht X ≤ c := by by_cases b : Bdl X <;> simp [extendedHeight, b, h]
theorem eheight_eq_zero : extendedHeight X = 0 ↔ Neutral X := by simpa [neutral_iff_le] using eheight_le_iff (X := X) le_rfl
@[simp] theorem eheight_top : extendedHeight (⊤ : L.Sub ι) = 0 := eheight_eq_zero.2 Neutral.top
@[simp] theorem eheight_bot : extendedHeight (⊥ : L.Sub ι) = 0 := eheight_eq_zero.2 Neutral.bot

theorem le_eheight {Y : L'.Sub κ} (h : Bdl Y → Bdl X ∧ ht X ≤ ht Y) : extendedHeight X ≤ extendedHeight Y := by
  by_cases b : Bdl Y
  · rw [eht_eq_ofReal_of_finiteHeight b, eheight_le_iff (ht_nonneg b)]; exact h b
  · simp [extendedHeight, b]

theorem lowerSemicontinuous_eheight : LowerSemicontinuous (extendedHeight : L.Sub ι → _) := lowerSemicontinuous_iff_isClosed_preimage.2 fun c => by
  cases c with
  | top => simp
  | coe c => convert Degrees.closed (L := L) (ι := ι) c using 1; ext X; simpa using eheight_le_iff (X := X) c.coe_nonneg

theorem eheight_inf_add_sup (X Y : L.Sub ι) : extendedHeight (X ⊓ Y) + extendedHeight (X ⊔ Y) ≤ extendedHeight X + extendedHeight Y := by
  by_cases a : Bdl X; by_cases b : Bdl Y
  · simp only [eht_eq_ofReal_of_finiteHeight, a, b, Bdl.inf a b, Bdl.sup a b, ← ofReal_add, ht_nonneg]; exact ofReal_le_ofReal (by linarith [ht_sup_add_inf a b])
  all_goals simp [extendedHeight, *]

theorem eheight_inf_le (X Y : L.Sub ι) : extendedHeight (X ⊓ Y) ≤ extendedHeight X + extendedHeight Y := le_self_add.trans (eheight_inf_add_sup X Y)
theorem eheight_sup_le (X Y : L.Sub ι) : extendedHeight (X ⊔ Y) ≤ extendedHeight X + extendedHeight Y := le_add_self.trans (eheight_inf_add_sup X Y)

variable (y z : Flag (L.Sub ι))

theorem measurable_extendedHeight : Measurable fun t => extendedHeight (y t) :=
  measurable_of_Ioi fun c => y.measurableSet_step (lowerSemicontinuous_eheight.isOpen_preimage c)

variable {y} in
theorem height_eq_zero : y.height = 0 ↔ y.In fun X => Neutral X := by
  rw [height, lintegral_eq_zero_iff y.measurable_extendedHeight]
  exact ⟨fun h => y.in_of_ae (closed_neutral ι) (h.mono fun _ => eheight_eq_zero.1), fun h => .of_forall fun t => eheight_eq_zero.2 (h t)⟩

variable {y} in
theorem ae_finiteHeight (h : y.height ≠ ∞) : ∀ᵐ t, Bdl (y t) := (ae_lt_top y.measurable_extendedHeight h).mono fun _ l => eheight_ne_top.1 l.ne

variable {y} in
theorem integrates_ht (h : y.height ≠ ∞) : Integrates (fun t => ht (y t)) y.height.toReal := by
  have e : ∀ᵐ t, (extendedHeight (y t)).toReal = ht (y t) := (ae_finiteHeight h).mono fun t b => by simp [extendedHeight, b, ht_nonneg]
  have m := y.measurable_extendedHeight
  exact ⟨(integrable_toReal_of_lintegral_ne_top m.aemeasurable h).congr e, (integral_congr_ae e).symm.trans (integral_toReal m.aemeasurable (ae_lt_top m h))⟩

@[simp] theorem height_const (c) : (const c : Flag (L.Sub ι)).height = 0 := height_eq_zero.2 ((isLat_class _).const c)
@[simp] theorem height_zero : (0 : Flag (L.Sub ι)).height = 0 := height_const 0
@[simp] theorem height_shift (c) : (y.shift c).height = y.height := by simpa [height] using lintegral_sub_right_eq_self (fun t => extendedHeight (y t)) c

@[simp] theorem height_smul (c : ℝ) : (c • y).height = .ofReal c * y.height := by
  obtain l | l := le_or_gt c 0
  · rw [← smul_max]; simp [l, ofReal_of_nonpos]
  simp only [height, y.smul_apply l, div_eq_inv_mul]
  rw [← lintegral_map y.measurable_extendedHeight (by fun_prop), Real.map_volume_mul_left (by positivity)]; simp [abs_of_pos l]

@[simp] theorem height_ind (X : L.Sub ι) : (ind X).height = extendedHeight X := by
  have e t : extendedHeight (ind X t) = (Ioc (0 : ℝ) 1).indicator (fun _ => extendedHeight X) t := by
    rw [ind_apply, indicator_apply]; split_ifs <;> first | (exfalso; grind) | simp
  simp [height, e]

theorem height_inf_add_sup : (y ⊓ z).height + (y ⊔ z).height ≤ y.height + z.height := by
  simp only [height, ← lintegral_add_left (measurable_extendedHeight _)]; exact lintegral_mono fun _ => eheight_inf_add_sup ..

theorem height_inf_le : (y ⊓ z).height ≤ y.height + z.height := le_self_add.trans (height_inf_add_sup y z)
theorem height_sup_le : (y ⊔ z).height ≤ y.height + z.height := le_add_self.trans (height_inf_add_sup y z)

theorem height_min_le (c) : (y.comp _ (.min c)).height ≤ y.height := lintegral_mono fun t => by
  obtain l | l := le_or_gt t c
  · rw [y.comp_apply (a := t) _ (by grind)]
  · rw [y.comp_apply_bot _ (by grind)]; simp

theorem height_max_le (c) : (y.comp _ (.max c)).height ≤ y.height := lintegral_mono fun t => by
  obtain l | l := le_or_gt t c
  · rw [y.comp_apply_top _ (by grind)]; simp
  · rw [y.comp_apply (a := t) _ (by grind)]

theorem height_map_le {f : Map (L.Sub ι) (L'.Sub κ)} (h : ∀ X, Bdl X → Bdl (f X) ∧ ht (f X) ≤ ht X) : (y.map f).height ≤ y.height :=
  lintegral_mono fun _ => le_eheight (h _)

theorem lowerSemicontinuous_height : LowerSemicontinuous (height : Flag (L.Sub ι) → _) :=
  lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun z h => by
    obtain ⟨y, m, t⟩ := exists_ae_tendsto h
    exact (lintegral_mono_ae (t.mono fun t l => (lowerSemicontinuous_eheight.le_liminf _).trans (liminf_le_liminf_of_le l))).trans <|
      (lintegral_liminf_le (u := atTop) fun n => (y n).measurable_extendedHeight).trans (liminf_le_of_frequently_le' (.of_forall m))

theorem height_le_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {y : I → Flag (L.Sub ι)} {z C} (t : Tendsto y l (𝓝 z))
    (h : ∀ᶠ i in l, (y i).height ≤ C) : z.height ≤ C := (lowerSemicontinuous_height.isClosed_preimage C).mem_of_tendsto t h

variable [Complete L]

theorem height_add_le : (y + z).height ≤ y.height + z.height := by
  refine (lowerSemicontinuous_height.isClosed_preimage _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨a, b, ⟨e, h⟩, d⟩ := exists_fold (p := fun a b => a + b = y + z ∧ a.height + b.height ≤ y.height + z.height)
    (fun a b c h => ⟨by simp [shift_add, add_shift, inf_add_sup, h.1], by simpa using (height_inf_add_sup a b).trans h.2⟩) ⟨rfl, le_rfl⟩ p
  wlog l : a.height ≤ b.height generalizing a b
  · exact this b a (by rwa [dist_comm]) (by rwa [add_comm]) (by rwa [add_comm]) (le_of_not_ge l)
  refine ⟨a + a, le_trans ?_ h, by rw [← e, add_comm a]; exact (dist_add_le ..).trans_lt (by rwa [dist_comm])⟩
  rw [add_self, height_smul, ofReal_ofNat, two_mul]; gcongr

theorem height_mid_le : 2 * (mid y z).height ≤ y.height + z.height := by simpa [← two_smul_mid] using height_add_le y z

end

variable {L : Lin} [World L] {ι : Type} [Finite ι]

@[simp] theorem eheight_perm (g) (X : L.Sub ι) : extendedHeight (perm g X) = extendedHeight X := by by_cases b : Bdl X <;> simp [extendedHeight, b, ht_perm]
@[simp] theorem height_perm (g) (y : Flag (L.Sub ι)) : (y.map (.ofEmb (perm g))).height = y.height := by simp [height]

end GaussianFoundations.Flag
end
end

-- Motives/FlagGeometry/FiniteFlagDensity.lean
section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {δ : ℝ}

theorem IsFinite.exists_finset_lawSupportedIn (h : y.IsFinite) : ∃ S : Finset ℝ, y.LawSupportedIn S := by
  have f : {x : ℝ | ∀ q : ℚ, x < q → y x ≠ y q}.Finite := .of_finite_image (f := y) (Set.Finite.subset h (image_subset_range ..)) <|
    StrictAntiOn.injOn fun s m t _ l => let ⟨q, a, b⟩ := exists_rat_btwn l; (y.step_le b.le).trans_lt ((y.step_le a.le).lt_of_ne' (m q a))
  refine ⟨f.toFinset, ?_⟩
  rw [f.coe_toFinset]
  refine ae_all_iff.2 fun q => measure_null_of_locally_null _ fun x m => ?_
  have null {x} (m : ¬(x < (q : ℝ) → y x ≠ y q)) : y.law (Ico x q) = 0 := by
    push Not at m; rw [← measureReal_eq_zero_iff, y.law_Ico m.1.le, m.2, sub_self]
  by_cases e : ∃ s < x, ¬(s < (q : ℝ) → y s ≠ y q)
  · obtain ⟨s, l, k⟩ := e
    exact ⟨_, nhdsWithin_le_nhds (Ico_mem_nhds l (Classical.not_imp.1 m).1), null k⟩
  · exact ⟨Ico x q, mem_of_superset self_mem_nhdsWithin fun s k => ⟨not_lt.1 fun l => e ⟨s, l, k⟩, (Classical.not_imp.1 k).1⟩, null m⟩

theorem IsFinite.eventually_eq (h : y.IsFinite) (t : ℝ) : ∀ᶠ s in 𝓝[<] t, y s = y t :=
  ((y.tendsto_lt t).eventually ((Set.Finite.sdiff h (t := {y t})).isClosed.compl_mem_nhds (by simp))).mono fun s k => by_contra fun n => k ⟨⟨s, rfl⟩, n⟩

theorem IsFinite.in_of_ae (h : y.IsFinite) {P : α → Prop} (e : ∀ᵐ t, P (y t)) : y.In P := fun t =>
  (y.in_of_ae (P := fun a => a ∈ range y ∧ P a) (Set.Finite.inter_of_left h _).isClosed (by simpa using e) t).2

theorem comp_mem (y : Flag α) {φ} (h : Score φ) (t) : y.comp φ h t ∈ insert ⊥ (insert ⊤ (range y)) := by
  rw [comp_eq_on, on]; split_ifs <;> simp

theorem d2_le_of_shift (p : 0 ≤ δ) (h : ∀ t, y (t + δ) ≤ z t) (k : ∀ t, z (t + δ) ≤ y t) : d2 y z ≤ δ * √(rk (⊤ : α)) := by
  have key {y z : Flag α} (h : ∀ t, y (t + δ) ≤ z t) : ∀ᵐ p ∂joint y z, p.1 - p.2 ≤ δ :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) (integrable_excess y z δ)).1 ((integrates_excess y z δ).unique .zero (by simpa))).mono
      fun _ e => sub_nonpos.1 (max_eq_right_iff.1 e)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [d2_sq_eq_integral]
  refine (integral_mono_ae (memLp_sub y z).integrable_sq (integrable_const (δ ^ 2)) ?_).trans_eq (by simp [mul_pow, mul_comm])
  filter_upwards [key h, ae_of_ae_map measurable_swap.aemeasurable (joint_swap y z ▸ key k)] with x a b
  exact sq_le_sq' (by dsimp at b; linarith) a

theorem exists_shift (y z : Flag α) : ∃ c, (y.shift c).mean = z.mean ∧ d2 (y.shift c) z ≤ d2 y z := by
  obtain ⟨c, e⟩ : ∃ c, y.mean + rk (⊤ : α) * c = z.mean := by
    obtain e | n := eq_or_ne (rk (⊤ : α)) 0
    · have k (y : Flag α) : y.mean = 0 := by have := y.mean_sq_le; rw [e] at this; nlinarith
      exact ⟨0, by simp [k]⟩
    · exact ⟨(z.mean - y.mean) / rk (⊤ : α), by field_simp; ring⟩
  refine ⟨c, by simpa, le_of_sq_le_sq ?_ (by simp)⟩
  rw [d2_sq, d2_sq, norm_shift_sq, pair_shift_left, ← e]; linarith [mul_nonneg (rk_nonneg (⊤ : α)) (sq_nonneg c)]

theorem converges_cut (y : Flag α) : Converges (fun R => (y.comp _ (.min R)).comp _ (.max (-R))) atTop y := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := y.law) (l := atTop) (F := fun R x => (max (min x R) (-R) - x) ^ 2) (f := 0) _
    (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun R p => .of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]; grind) y.integrable_sq
    (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop |x|).mono fun R l => by simp [abs_le.1 l]))
  simpa only [Converges, comp_comp, ← Real.sqrt_sq (d2_nonneg (y.comp ..) y) ▸ congrArg Real.sqrt (d2_comp_sq y _).symm, Pi.zero_apply, integral_zero,
    Real.sqrt_zero] using this.sqrt

theorem exists_stairs {X : ℤ → α} (anti : Antitone X) {a b} (top : X a = ⊤) (bot : X b = ⊥) (p : 0 < δ) :
    ∃ z : Flag α, z.IsFinite ∧ ∀ t, z t = X ⌈t / δ⌉ := by
  refine ⟨δ • ofSteps (fun t => X ⌈t⌉) (.of_bounded (a := a) (b := b) (anti.comp_monotone Int.ceil_mono) (by simpa) (by simpa)) fun t =>
    tendsto_const_nhds.congr' ((tendsto_pure.1 ((tendsto_ceil_left_pure_ceil t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self))).mono
      fun _ e => by simp [e]), ((finite_Icc (min a b) (max a b)).image X).subset ?_, Flag.smul_apply _ p⟩
  rintro _ ⟨t, rfl⟩; rw [Flag.smul_apply _ p, coe_ofSteps]
  obtain l | l := le_total ⌈t / δ⌉ a
  · exact ⟨a, by simp, (anti l).antisymm (by simp [top])⟩
  obtain k | k := le_total b ⌈t / δ⌉
  · exact ⟨b, by simp, (anti k).antisymm' (by simp [bot])⟩
  · exact ⟨_, by simp [l, k], rfl⟩

theorem IsFinite.exists_top (h : y.IsFinite) : ∃ t, y t = ⊤ :=
  (Set.Finite.isClosed h).mem_of_tendsto y.tendsto_atBot (.of_forall mem_range_self)

theorem IsFinite.exists_bot (h : y.IsFinite) : ∃ t, y t = ⊥ :=
  (Set.Finite.isClosed h).mem_of_tendsto y.tendsto_atTop (.of_forall mem_range_self)

theorem IsFinite.climb (h : y.IsFinite) {p : ℝ → Prop} (base : ∀ b, y b = ⊤ → p b) (step : ∀ a b, a < b → (∀ t ∈ Ioc a b, y t = y b) → p a → p b)
    (b) : p b := by
  obtain ⟨S, h⟩ := h.exists_finset_lawSupportedIn
  obtain ⟨T, m, l⟩ : ∃ T : Finset ℝ, (∀ x ∈ S, x < b → x ∈ T) ∧ ∀ x ∈ T, x < b := ⟨{x ∈ S | x < b}, by grind⟩
  induction T using Finset.induction_on_max generalizing b with
  | empty => exact base b (lawSupportedIn_Ici_iff.1 (h.mono fun x k => by simpa using m x k))
  | insert a T top ih => exact step a b (l a (by simp)) (fun t k => h.step_eq (by grind)) (ih a (by grind) top)

theorem ind_step (y : Flag α) (b : ℝ) : ∃ h, ind (y b) = y.comp (fun x => if b ≤ x then 1 else 0) h := by
  refine ⟨⟨fun _ _ _ => by grind, fun t => ?_, 0, 1, by grind⟩, ext fun t => ?_⟩
  · exact ((isClosed_Ici (a := b)).upperSemicontinuous_indicator zero_le_one).isClosed_preimage t
  rw [ind_apply, eq_comm]; split_ifs
  exacts [comp_apply_top _ _ (by grind), comp_apply _ _ (by grind), comp_apply_bot _ _ (by grind)]

theorem Score.sum {φ ψ} (h : Score φ) (k : Score ψ) : Score fun x => φ x + ψ x :=
  ⟨h.mono.add k.mono, ((upperSemicontinuous_iff_isClosed_preimage.2 h.closed).add (upperSemicontinuous_iff_isClosed_preimage.2 k.closed)).isClosed_preimage,
    let ⟨A, B, a⟩ := h.growth; let ⟨C, D, b⟩ := k.growth; ⟨A + C, B + D, fun x => by linarith [a x, b x, abs_add_le (φ x) (ψ x)]⟩⟩

variable [CompleteSpace α]

theorem IsFinite.add_mem (h : y.IsFinite) (k : z.IsFinite) (t) : (y + z) t ∈ infClosure (insert ⊤ (image2 (· ⊔ ·) (range y) (range z))) :=
  ((Set.Finite.image2 _ h k).insert ⊤).infClosure.isClosed.mem_of_tendsto (tendsto_finset_inf_glb _) <| .of_forall fun _ =>
    Finset.inf_mem _ (subset_infClosure (Set.mem_insert ⊤ (image2 (· ⊔ ·) (range y) (range z)))) (fun _ a _ b => infClosed_infClosure a b) _ _ fun _ _ =>
      subset_infClosure (Set.mem_insert_of_mem ⊤ (mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩))

theorem IsFinite.induction (h : y.IsFinite) {p : Flag α → Prop} (const : ∀ c, p (const c)) (step : ∀ z, ∀ c > (0 : ℝ), ∀ t, p z → p (z + c • ind (y t))) :
    p y := by
  obtain ⟨b, e⟩ := h.exists_bot
  convert h.climb (p := fun b => p (y.comp _ (.min b))) (fun b e => ?_) (fun a b l e ih => ?_) b
  · rw [eq_comm, ← dist_eq_zero, dist_comp]; exact integral_eq_zero_of_ae (Eventually.mono (lawSupportedIn_Iio_iff.2 e) fun x (k : x < b) => by simp [k.le])
  · convert const b; rw [← y.comp_const (.const b), ← dist_eq_zero, dist_def, integral_joint_comp_self ..]
    exact integral_eq_zero_of_ae (Eventually.mono (lawSupportedIn_Ici_iff.2 e) fun x (k : b ≤ x) => by simp [k])
  convert step _ (b - a) (by linarith) b ih
  obtain ⟨s, q⟩ := y.ind_step b
  rw [q, smul_eq _ (sub_pos.2 l).le, comp_comp, y.comp_add_comp _ _ ((Score.min a).sum ((Score.mul (sub_pos.2 l).le).comp s)) fun _ => rfl]
  simp only [mul_ite, mul_one, mul_zero]; apply GaussianFoundations.Flag.ext; intro t
  obtain k | k := le_or_gt t a
  · rw [y.comp_apply (a := t) _ (by grind), y.comp_apply (a := t) _ (by grind)]
  obtain m | m := le_or_gt t b
  · rw [y.comp_apply (a := t) _ (by grind), y.comp_apply (a := b) _ (by grind), e t ⟨k, m⟩]
  · rw [y.comp_apply_bot _ (by grind), y.comp_apply_bot _ (by grind)]

end

variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι] {y z : Flag (L.Sub ι)} {ε δ : ℝ}

theorem IsFinite.simple (h : y.IsFinite) (b : y.In fun X => Bdl X) : y.Simple := ⟨h.exists_finset_lawSupportedIn, b⟩
theorem IsFinite.simple_of_height (h : y.IsFinite) (b : y.height ≠ ∞) : y.Simple := h.simple (h.in_of_ae (ae_finiteHeight b))

namespace Simple

theorem isFinite (h : y.Simple) : y.IsFinite := let ⟨S, k⟩ := h.scores; k.isFinite S.finite_toSet

protected theorem comp (h : y.Simple) {φ} (s : Score φ) : (y.comp φ s).Simple :=
  IsFinite.simple (((Set.Finite.insert _ h.isFinite).insert _).subset (range_subset_iff.2 (y.comp_mem s))) (In.comp h.bdl (isLat_class _) s)

protected theorem shift (h : y.Simple) (c) : (y.shift c).Simple := h.comp _
protected theorem smul (h : y.Simple) (c : ℝ) : (c • y).Simple := h.comp _

protected theorem ind {X : L.Sub ι} (b : Bdl X) : (ind X).Simple :=
  IsFinite.simple ((toFinite {⊤, X, ⊥}).subset (range_subset_iff.2 fun t => by rw [ind_apply]; split_ifs <;> simp)) ((isLat_class _).ind b)

protected theorem const (c) : (const c : Flag (L.Sub ι)).Simple := (Simple.ind Bdl.bot).comp _

protected theorem add [Complete L] (h : y.Simple) (k : z.Simple) : (y + z).Simple :=
  have m := h.isFinite.add_mem k.isFinite
  IsFinite.simple (((Set.Finite.image2 _ h.isFinite k.isFinite).insert ⊤).infClosure.subset (range_subset_iff.2 m)) fun t =>
    infClosure_min (t := {X : L.Sub ι | Bdl X}) (by simpa [insert_subset_iff] using fun s t => Bdl.sup (h.bdl s) (k.bdl t)) (fun _ a _ b => Bdl.inf a b) (m t)

theorem height_ne_top [Complete L] (h : y.Simple) : y.height ≠ ∞ := h.isFinite.induction (p := (·.height ≠ ∞)) (by simp) fun z c _ t n =>
  ne_top_of_le_ne_top (by simp [n, mul_eq_top, eheight_ne_top.2 (h.bdl t)]) (height_add_le ..)

end Simple

theorem exists_sample {a b} (top : y a = ⊤) (bot : y b = ⊥) (p : 0 < δ) :
    ∃ z : Flag (L.Sub ι), z.IsFinite ∧ z.height ≤ y.height ∧ ∀ t, ∃ u ∈ Icc (t - δ) (t + δ), z t = y u := by
  let I (k : ℤ) := Ioc ((k - 1) * δ) (k * δ)
  have mem {t k} : t ∈ I k ↔ ⌈t / δ⌉ = k := by rw [Int.ceil_eq_iff, lt_div_iff₀ p, div_le_iff₀ p]; rfl
  choose u m l using fun k => exists_le_setLAverage (μ := volume) (s := I k) (by simp [I, p]) (by simp [I]) y.measurable_extendedHeight.aemeasurable
  have mono : Monotone u := monotone_int_of_le_succ fun k => (m k).2.trans (by simpa using (m (k + 1)).1.le)
  have near t : u ⌈t / δ⌉ ∈ Icc (t - δ) (t + δ) := by
    obtain ⟨_, _⟩ := m ⌈t / δ⌉; obtain ⟨_, _⟩ := (mem (t := t)).2 rfl; constructor <;> linarith
  obtain ⟨z, f, e⟩ := exists_stairs (y.antitone.comp_monotone mono) (a := ⌈(a - δ) / δ⌉) (b := ⌈(b + δ) / δ⌉)
    (eq_top_mono (y.step_le (by simpa using (near (a - δ)).2)) top) (eq_bot_mono (y.step_le (by simpa using (near (b + δ)).1)) bot) p
  refine ⟨z, f, ?_, fun t => ⟨_, near t, e t⟩⟩
  have sum (y : Flag (L.Sub ι)) : y.height = ∑' k, ∫⁻ t in I k, extendedHeight (y t) := by
    rw [← lintegral_iUnion (s := I) (fun _ => measurableSet_Ioc) fun i j n => disjoint_left.2 fun t a b => n ((mem.1 a).symm.trans (mem.1 b)),
      iUnion_eq_univ_iff.2 fun t => ⟨_, mem.2 rfl⟩, setLIntegral_univ, height]
  rw [sum, sum]; refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← measure_mul_setLAverage (fun t => extendedHeight (y t)) (by simp [I]), mul_comm, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun t h => by rw [e, mem.1 h]; exact l k

theorem exists_isFinite (y : Flag (L.Sub ι)) (p : 0 < ε) : ∃ z : Flag (L.Sub ι), z.IsFinite ∧ d2 z y ≤ ε ∧ z.mean = y.mean ∧ z.height ≤ y.height ∧
    ∀ P, IsLat P → y.In P → z.In P := by
  obtain ⟨R, d, r⟩ := ((converges_iff_eventually.1 y.converges_cut _ (half_pos p)).and (eventually_ge_atTop 0)).exists
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) √(rk (⊤ : L.Sub ι))
  set w := (y.comp _ (.min R)).comp _ (.max (-R)) with e
  obtain ⟨z, f, l, h⟩ := exists_sample (y := w) (a := -R) (b := R + 1) (comp_apply_top _ _ (by simp))
    (by rw [e, comp_comp]; exact comp_apply_bot _ _ (by grind)) q
  choose u m k using h
  have := d2_le_of_shift (y := z) (z := w) q.le (fun t => k _ ▸ w.step_le (by simpa using (m (t + δ)).1)) fun t => k _ ▸ w.step_le (m t).2
  obtain ⟨c, a, b⟩ := exists_shift z y
  exact ⟨z.shift c, Set.Finite.subset f (by simp [range_subset_iff]), by linarith [d2_triangle z w y], a,
    by simpa using l.trans ((height_max_le ..).trans (height_min_le ..)), fun P hP h => In.shift (fun t => k t ▸ (h.comp hP _).comp hP _ _) c⟩

theorem exists_simple [Complete L] (y : Flag (L.Sub ι)) (p : 0 < ε) : ∃ z : Flag (L.Sub ι), z.Simple ∧ d2 z y ≤ ε ∧ z.mean = y.mean ∧ z.height ≤ y.height := by
  obtain ⟨w, f, d, m, l, -⟩ := y.exists_isFinite (half_pos p)
  obtain n | e := ne_or_eq y.height ∞
  · exact ⟨w, f.simple_of_height (ne_top_of_le_ne_top n l), by linarith, m, l⟩
  obtain ⟨z, s, t⟩ := f.induction (p := fun w => ∃ z : ℕ → Flag (L.Sub ι), (∀ n, (z n).Simple) ∧ Converges z atTop w)
    (fun c => ⟨_, fun _ => .const c, .const _⟩) fun _ c _ u ⟨z, s, t⟩ => by
      obtain ⟨X, b, k⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense (w u))
      exact ⟨_, fun n => (s n).add ((Simple.ind (b n)).smul c),
        t.add (Converges.smul (by simpa [Converges] using (tendsto_iff_dist_tendsto_zero.1 k).sqrt) tendsto_const_nhds)⟩
  obtain ⟨n, k⟩ := (converges_iff_eventually.1 t _ (half_pos p)).exists
  obtain ⟨c, a, b⟩ := exists_shift (z n) y
  exact ⟨_, (s n).shift c, by linarith [d2_triangle (z n) w y], a, by simp [e]⟩

end GaussianFoundations.Flag
end

-- Motives/Readings/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set MeasureTheory ProbabilityTheory
variable {I A α β : Type} {S T : Set I} {γ δ : Equiv.Perm (I → A)}

structure GateOn (T : Set I) (γ : Equiv.Perm (I → A)) : Prop where
  writes (x) : ∀ i ∉ T, γ x i = x i
  reads {x y} : EqOn x y T → EqOn (γ x) (γ y) T

theorem GateOn.one : GateOn T (1 : Equiv.Perm (I → A)) := ⟨by simp, id⟩

theorem GateOn.mul (h : GateOn T γ) (k : GateOn T δ) : GateOn T (γ * δ) :=
  ⟨fun x i m => (h.writes _ i m).trans (k.writes x i m), fun e => h.reads (k.reads e)⟩

theorem GateOn.mono (h : GateOn S γ) (l : S ⊆ T) : GateOn T γ := ⟨fun x i m => h.writes x i (mt (@l i) m), fun e i m => by
  by_cases s : i ∈ S; exacts [h.reads (e.mono l) s, by rw [h.writes _ i s, h.writes _ i s, e m]]⟩

theorem GateOn.eqOn (h : GateOn T γ) {x y} : EqOn (γ x) (γ y) T ↔ EqOn x y T := by
  classical
  refine ⟨fun e => ?_, h.reads⟩
  have : γ x = γ (T.piecewise y x) := funext fun i => by
    by_cases s : i ∈ T; exacts [(e s).trans (h.reads (T.piecewise_eqOn y x) s).symm, by simp [h.writes _ i s, s]]
  exact γ.injective this ▸ T.piecewise_eqOn y x

theorem GateOn.inv (h : GateOn T γ) : GateOn T γ⁻¹ :=
  ⟨fun x i m => by simpa using (h.writes (γ⁻¹ x) i m).symm, fun e => h.eqOn.1 (by simpa)⟩

variable (I A) in
def Gate : Subgroup (Equiv.Perm (I → A)) where
  carrier := {γ | ∃ T : Set I, T.Finite ∧ GateOn T γ}
  one_mem' := ⟨∅, finite_empty, .one⟩
  mul_mem' := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, s.union t, (h.mono subset_union_left).mul (k.mono subset_union_right)⟩
  inv_mem' := fun ⟨_, s, h⟩ => ⟨_, s, h.inv⟩

def Finitary (k : (I → A) → α) : Prop := ∃ T : Finset I, DependsOn k T

def ones (T : Finset I) : I →₀ ℝ := Finsupp.indicator T fun _ _ => 1

section
variable [MeasurableSpace A] [Fintype A]

def unif : Measure (I → A) := Measure.infinitePi fun _ => uniformOn univ

structure Reads (k : (I → A) → α) (n : ℕ) : Prop where
  finitary : Finitary k
  fibre (x) : unif.real {y | k y = k x} = (Fintype.card A : ℝ)⁻¹ ^ n

def condEntropy (k : (I → A) → α) (k' : (I → A) → β) : ℝ :=
  ∫ x, Real.logb (Fintype.card A) (unif.real {y | k' y = k' x} / unif.real {y | k y = k x ∧ k' y = k' x}) ∂unif

end

structure Charts (L : Lin) [World L] (ℓ : ℕ) (I : Type) where
  gate : Gate I (Fin ℓ) →* Aut L
  q : (I →₀ ℝ) → L.SubspaceFlag
  neutral_q (c) : (q c).In (Neutral ·)
  law_q (c) : (q c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal
  pair_q (c c') : (q c).pair (q c') = c.sum fun i a => a * c' i
  gate_q {γ : Gate I (Fin ℓ)} {c c' : I →₀ ℝ} : (∀ τ x y, EqOn x y {i | τ ≤ c i} ↔ EqOn (γ.1 x) (γ.1 y) {i | τ ≤ c' i}) → gate γ • q c = q c'

def Charts.flags {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) (S : Set I) : Set L.SubspaceFlag :=
  {y | ∃ (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ), GateOn S γ.1 ∧ ↑c.support ⊆ S ∧ R.gate γ • R.q c = y}

def Charts.flag {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) (k : (I → Fin ℓ) → α) : L.SubspaceFlag :=
  @Classical.epsilon _ ⟨0⟩ fun z => ∃ (γ : Gate I (Fin ℓ)) (T : Finset I),
    (∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) ∧ z = R.gate γ⁻¹ • R.q (ones T)

def Charts.Entropic {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) : Prop := ∀ {α β : Type} {k : _ → α} {k' : _ → β} {n n'},
  Reads k n → Reads k' n' → (R.flag k).d2 (R.flag k') ≤ √(condEntropy k k') + √(condEntropy k' k)

structure Readings (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Charts L ℓ I where
  d2_flag_le : toCharts.Entropic
  site : I → Site
  on_site (γ c) : (gate γ • q c).In (On (range site) ·)
  split (S : Set I) : ∃ (τ : Aut L) (U : Set Site), (∀ y ∈ toCharts.flags S, (τ • y).In (On U ·)) ∧ ∀ y ∈ toCharts.flags Sᶜ, (τ • y).In (On Uᶜ ·)

structure SitedCharts (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Charts L ℓ I where
  site : I ↪ Site
  on_q (c) : (q c).In (On (site '' c.support) ·)
  on_gate {γ : Gate I (Fin ℓ)} {T} : GateOn T γ.1 → On (site '' T) (Aut.graph (gate γ))

class HasReadings (L : Lin) [World L] : Prop where
  sited (ℓ : ℕ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I] : ∃ R : SitedCharts L ℓ I, R.Entropic

end GaussianFoundations.Motives
end
end

-- Motives/Readings/Probabilities.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory
variable {I A B α β : Type} {S T : Finset I} {k f g : (I → A) → α} {k' : (I → A) → β} {p q : (I → A) → Prop} {n n' : ℕ} {γ : Gate I A}

theorem restrict_eq_iff_eqOn {x y : I → A} : T.restrict x = T.restrict y ↔ EqOn x y T := by simp [funext_iff, EqOn]
@[simp] theorem restrict_update [DecidableEq I] (x : I → A) (z) : T.restrict (updateFinset x T z) = z := by ext; simp [updateFinset]
@[simp] theorem update_update [DecidableEq I] (x : I → A) (z w) : updateFinset (updateFinset x T z) T w = updateFinset x T w := by
  ext; simp +contextual [updateFinset]

theorem dependsOn_digits (T : Finset I) : DependsOn (T.restrict : (I → A) → _) T := fun _ _ e => restrict_eq_iff_eqOn.2 e

section
variable {S T : Set I}

theorem dependsOn_map (h : DependsOn k S) (F : α → β) : DependsOn (fun x => F (k x)) S := fun _ _ e => congrArg F (h e)
theorem dependsOn_pair (h : DependsOn k S) (h' : DependsOn k' S) : DependsOn (fun x => (k x, k' x)) S := fun _ _ e => Prod.ext (h e) (h' e)

theorem dependsOn_union (h : DependsOn k S) (h' : DependsOn k' T) : DependsOn (fun x => (k x, k' x)) (S ∪ T) :=
  dependsOn_pair (h.mono subset_union_left) (h'.mono subset_union_right)

theorem dependsOn_inter (h : DependsOn k S) (h' : DependsOn k T) : DependsOn k (S ∩ T) := fun x y e => by
  classical
  exact (h (S.piecewise_eqOn x y)).symm.trans (h' fun i m => by by_cases s : i ∈ S <;> simp [s, m, e i])

theorem GateOn.dependsOn {γ} (g : GateOn T γ) (h : DependsOn k T) : DependsOn (fun x => k (γ x)) T := fun _ _ e => h (g.reads e)

theorem GateOn.fix {γ} (g : GateOn T γ) (h : DependsOn k S) (d : Disjoint S T) (x) : k (γ x) = k x :=
  h fun i m => g.writes x i (d.notMem_of_mem_left m)

end

theorem Gate.exists_finset (γ : Gate I A) : ∃ T : Finset I, GateOn T γ.1 := let ⟨_, f, h⟩ := γ.2; ⟨f.toFinset, by simpa⟩

namespace Finitary

theorem const (a : α) : Finitary fun _ : I → A => a := ⟨∅, fun _ _ _ => rfl⟩
theorem digit (i : I) : Finitary fun x : I → A => x i := ⟨{i}, fun _ _ e => e i (by simp)⟩
theorem digits (T : Finset I) : Finitary (T.restrict : (I → A) → _) := ⟨T, dependsOn_digits T⟩
theorem of_factors (h : Finitary k) (e : k'.FactorsThrough k) : Finitary k' := h.imp fun _ d _ _ s => e (d s)
theorem map (h : Finitary k) (F : α → β) : Finitary fun x => F (k x) := h.imp fun _ d => dependsOn_map d F

theorem pair (h : Finitary k) (h' : Finitary k') : Finitary fun x => (k x, k' x) := by
  classical
  obtain ⟨⟨S, s⟩, T, t⟩ := And.intro h h'
  exact ⟨S ∪ T, by simpa using dependsOn_union s t⟩

theorem exists_dependsOn_and_gateOn (h : Finitary k) (γ : Gate I A) : ∃ T : Finset I, DependsOn k T ∧ GateOn T γ.1 := by
  classical
  obtain ⟨⟨S, s⟩, T, t⟩ := And.intro h (Gate.exists_finset γ)
  exact ⟨S ∪ T, s.mono (by simp), t.mono (by simp)⟩

theorem gate (h : Finitary k) (γ : Gate I A) : Finitary fun x => k (γ.1 x) := (h.exists_dependsOn_and_gateOn γ).imp fun _ h => h.2.dependsOn h.1

theorem exists_subset (h : Finitary k) {S : Set I} (s : DependsOn k S) : ∃ T : Finset I, ↑T ⊆ S ∧ DependsOn k T :=
  let ⟨T, t⟩ := h; ⟨(T.finite_toSet.inter_of_left S).toFinset, by simp, by simpa using dependsOn_inter t s⟩

theorem finite_range (h : Finitary k) [Finite A] : (range k).Finite := by
  classical
  obtain ⟨T, t⟩ := h
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (I → A); · exact toFinite _
  exact (Set.finite_range fun z => k (updateFinset o T z)).subset
    (range_subset_iff.2 fun x => ⟨T.restrict x, t fun i (m : i ∈ T) => by simp [updateFinset, m]⟩)

end Finitary

section
variable [DecidableEq I]

def Gate.ofPerm (T : Finset I) : Equiv.Perm (T → A) →* Gate I A :=
  let F : Equiv.Perm (T → A) →* Function.End (I → A) := ⟨⟨fun σ x => updateFinset x T (σ (T.restrict x)),
    funext fun x => show _ = x by simp⟩, fun σ τ => funext fun x => show _ = updateFinset _ T _ by simp⟩
  F.toHomPerm.codRestrict _ fun σ => ⟨T, T.finite_toSet, fun _ _ m => dite_eq_right m, fun e i m =>
    (dite_eq_left m).trans (.trans (by rw [restrict_eq_iff_eqOn.2 e]) (dite_eq_left m).symm)⟩

theorem Gate.ofPerm_apply (σ) (x : I → A) : (Gate.ofPerm T σ).1 x = updateFinset x T (σ (T.restrict x)) := rfl
@[simp] theorem Gate.restrict_ofPerm (σ) (x : I → A) : T.restrict ((Gate.ofPerm T σ).1 x) = σ (T.restrict x) := by simp [ofPerm_apply]

theorem Gate.ofPerm_on (σ : Equiv.Perm (T → A)) : GateOn T (Gate.ofPerm T σ).1 :=
  ⟨fun _ _ m => dite_eq_right m, by simp [← restrict_eq_iff_eqOn]⟩

theorem GateOn.exists_perm [Finite A] [Nonempty A] (h : GateOn T γ.1) : ∃ σ, Gate.ofPerm T σ = γ := by
  inhabit A
  have i : Injective fun z => T.restrict (γ.1 (updateFinset default T z)) := fun a b e => by
    simpa using restrict_eq_iff_eqOn.2 (h.eqOn.1 (restrict_eq_iff_eqOn.1 e))
  refine ⟨.ofBijective _ i.bijective_of_finite, ?_⟩
  ext x j; by_cases m : j ∈ T
  · exact (dite_eq_left m).trans (h.reads (x := updateFinset default T (T.restrict x)) (y := x) (fun i m => dite_eq_left m) m)
  · exact (dite_eq_right m).trans (h.writes x j m).symm

end

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

instance : IsProbabilityMeasure (unif : Measure (I → A)) := by unfold unif; infer_instance

theorem Finitary.measurable [MeasurableSpace α] (h : Finitary k) : Measurable k := by
  obtain ⟨T, t⟩ := h
  have : Nonempty α := .map k inferInstance
  obtain ⟨F, e⟩ := (factorsThrough_iff (f := T.restrict) k).1 fun _ _ e => t (restrict_eq_iff_eqOn.1 e)
  exact e ▸ (measurable_of_finite F).comp T.measurable_restrict

theorem Finitary.measurableSet (h : Finitary p) : MeasurableSet {x | p x} := h.measurable.setOf

theorem Finitary.integrable {k : (I → A) → ℝ} (h : Finitary k) : Integrable k unif :=
  let ⟨C, b⟩ := (h.map (‖·‖)).finite_range.bddAbove
  .of_bound h.measurable.aestronglyMeasurable C (.of_forall fun x => b ⟨x, rfl⟩)

theorem unif_eq_card [DecidableEq I] (h : DependsOn p T) (o : I → A) :
    unif.real {x | p x} = Nat.card {z // p (updateFinset o T z)} * (Fintype.card A : ℝ)⁻¹ ^ T.card := by
  classical
  have e : {x | p x} = T.restrict ⁻¹' ↑({z | p (updateFinset o T z)} : Finset _) := by
    ext x; simpa using h (y := updateFinset o T (T.restrict x)) fun i (m : i ∈ T) => by simp [updateFinset, m]
  rw [e, ← map_measureReal_apply T.measurable_restrict .of_discrete, unif, Measure.infinitePi_map_restrict, ← sum_measureReal_singleton]
  simp [measureReal_def, uniformOn_univ, Fintype.card_subtype]

theorem unif_real_comp_gate (h : Finitary p) (γ : Gate I A) : unif.real {x | p (γ.1 x)} = unif.real {x | p x} := by
  classical
  inhabit A
  obtain ⟨T, d, g⟩ := h.exists_dependsOn_and_gateOn γ
  rw [unif_eq_card d default, unif_eq_card (g.dependsOn d) default]
  obtain ⟨σ, rfl⟩ := g.exists_perm
  congr 2; exact Nat.card_congr (σ.subtypeEquiv fun z => by simp [Gate.ofPerm_apply])

theorem exists_gate_of_law_eq (h : DependsOn f T) (h' : DependsOn g T) (e : ∀ a, unif.real {x | f x = a} = unif.real {x | g x = a}) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x, f (γ.1 x) = g x := by
  classical
  inhabit A
  have c a : Nonempty ({z // g (updateFinset default T z) = a} ≃ {z // f (updateFinset default T z) = a}) := by
    have := e a
    rw [unif_eq_card (dependsOn_map h (· = a)) default, unif_eq_card (dependsOn_map h' (· = a)) default] at this
    exact Finite.card_eq.1 (Nat.cast_injective (mul_right_cancel₀ (by positivity) this.symm))
  refine ⟨_, Gate.ofPerm_on (.ofFiberEquiv fun a => (c a).some), fun x => ?_⟩
  refine .trans (h ?_) ((Equiv.ofFiberEquiv_map (fun a => (c a).some) (T.restrict x)).trans (h' fun i m => dite_eq_left m))
  exact restrict_eq_iff_eqOn.1 (by simp)

theorem exists_gateOn_of_exists_gate (h : DependsOn f T) (h' : DependsOn g T) (e : ∀ x, f (γ.1 x) = g x) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x, f (γ.1 x) = g x :=
  exists_gate_of_law_eq h h' fun a => by simp only [← e]; exact (unif_real_comp_gate ⟨T, dependsOn_map h (· = a)⟩ γ).symm

theorem unif_and (h : DependsOn p S) (h' : DependsOn q T) (d : Disjoint S T) :
    unif.real {x | p x ∧ q x} = unif.real {x | p x} * unif.real {x | q x} := by
  obtain ⟨P, rfl⟩ := (factorsThrough_iff (f := S.restrict) p).1 fun _ _ e => h (restrict_eq_iff_eqOn.1 e)
  obtain ⟨Q, rfl⟩ := (factorsThrough_iff (f := T.restrict) q).1 fun _ _ e => h' (restrict_eq_iff_eqOn.1 e)
  have i : iIndepFun (fun i (x : I → A) => x i) unif := iIndepFun_infinitePi (X := fun _ a => a) fun _ => measurable_id
  simp only [measureReal_def, ← ENNReal.toReal_mul]; congr 1
  exact (i.indepFun_finset S T d measurable_pi_apply).measure_inter_preimage_eq_mul {z | P z} {z | Q z} .of_discrete .of_discrete

theorem Finitary.integral_eq (h : Finitary k) {s : Finset α} (m : ∀ x, k x ∈ s) (F : α → ℝ) :
    ∫ x, F (k x) ∂unif = ∑ a ∈ s, unif.real {x | k x = a} * F a := by
  classical
  have M a := (h.map (· = a)).measurableSet
  simp only [← smul_eq_mul, ← integral_indicator_const _ (M _)]
  rw [← integral_finsetSum _ fun a _ => (integrable_const _).indicator (M a)]; simp [indicator_apply, m]

theorem Finitary.sum_unif (h : Finitary k) {s : Finset α} (m : ∀ x, k x ∈ s) : ∑ a ∈ s, unif.real {x | k x = a} = 1 := by
  simpa using (h.integral_eq m fun _ => 1).symm

namespace Reads

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem congr (h : Reads k n) (e : ∀ x y, k' x = k' y ↔ k x = k y) : Reads k' n :=
  ⟨h.finitary.of_factors fun _ _ => (e ..).2, by simpa only [e] using h.fibre⟩

theorem gate (h : Reads k n) (γ : Gate I A) : Reads (fun x => k (γ.1 x)) n :=
  ⟨h.finitary.gate γ, fun x => (unif_real_comp_gate (h.finitary.map (· = k (γ.1 x))) γ).trans (h.fibre _)⟩

theorem digits (T : Finset I) : Reads (T.restrict : (I → A) → _) T.card := ⟨.digits T, fun x => by
  classical
  rw [unif_eq_card (dependsOn_map (dependsOn_digits T) (· = T.restrict x)) x]; simp⟩

theorem of_digits (e : ∀ x y, k x = k y ↔ EqOn x y T) : Reads k T.card := (digits T).congr (by simp [e, restrict_eq_iff_eqOn])

theorem of_iff_gate_eqOn (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : Reads k T.card :=
  ((digits T).gate γ).congr (by simp [e, restrict_eq_iff_eqOn])

theorem pair (h : Reads k n) (h' : Reads k' n') {S : Set I} (s : DependsOn k S) (t : DependsOn k' Sᶜ) :
    Reads (fun x => (k x, k' x)) (n + n') := ⟨h.finitary.pair h'.finitary, fun x => by
  obtain ⟨⟨T, l, d⟩, T', l', d'⟩ := And.intro (h.finitary.exists_subset s) (h'.finitary.exists_subset t)
  simp only [Prod.mk.injEq]
  rw [unif_and (dependsOn_map d (· = k x)) (dependsOn_map d' (· = k' x)) (Finset.disjoint_coe.1 (disjoint_compl_right.mono l l')),
    h.fibre, h'.fibre, pow_add]⟩

theorem card_range (h : Reads k n) : Nat.card (range k) = Fintype.card A ^ n := by
  have e := h.finitary.sum_unif (s := h.finitary.finite_range.toFinset) (by simp)
  rw [Finset.sum_eq_card_nsmul (b := (Fintype.card A : ℝ)⁻¹ ^ n) (by simp [h.fibre]), nsmul_eq_mul, inv_pow, mul_inv_eq_one₀ (by positivity)] at e
  rw [Nat.card_eq_card_finite_toFinset h.finitary.finite_range]; exact_mod_cast e

theorem law [Finite α] (h : Reads k n) (c : Nat.card α = Fintype.card A ^ n) (a) : unif.real {x | k x = a} = (Fintype.card A : ℝ)⁻¹ ^ n := by
  obtain ⟨x, rfl⟩ := range_eq_univ.1 ((eq_univ_iff_ncard (range k)).2 (h.card_range.trans c.symm)) a
  exact h.fibre x

theorem exists_digitRegister_labelling (h : Reads k T.card) : ∃ f : (I → A) → T → A, ∀ x y, f x = f y ↔ k x = k y := by
  have := h.finitary.finite_range.to_subtype
  obtain ⟨e⟩ : Nonempty (range k ≃ (T → A)) := Finite.card_eq.1 (h.card_range.trans (by simp [Nat.card_fun]))
  exact ⟨fun x => e ⟨k x, x, rfl⟩, fun _ _ => e.injective.eq_iff.trans Subtype.ext_iff⟩

theorem exists_chart_on (h : Reads k S.card) (d : DependsOn k T) (l : S ⊆ T) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S := by
  obtain ⟨f, e⟩ := h.exists_digitRegister_labelling
  have c : Nat.card (S → A) = Fintype.card A ^ S.card := by simp [Nat.card_fun]
  obtain ⟨γ, o, E⟩ := exists_gate_of_law_eq (g := f) ((dependsOn_digits S).mono l) (fun _ _ s => (e ..).2 (d s)) fun a => by
    rw [(digits S).law c, (h.congr e).law c]
  exact ⟨γ, o, by simp [← restrict_eq_iff_eqOn, E, e]⟩

theorem exists_chart₂ (h : Reads k S.card) (h' : Reads k' T.card) (H : Reads (fun x => (k x, k' x)) (S.card + T.card)) (d : Disjoint S T) :
    ∃ γ : Gate I A, ∀ x y, (k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S) ∧ (k' x = k' y ↔ EqOn (γ.1 x) (γ.1 y) T) := by
  obtain ⟨⟨f, e⟩, f', e'⟩ := And.intro h.exists_digitRegister_labelling h'.exists_digitRegister_labelling
  have c : Nat.card ((S → A) × (T → A)) = Fintype.card A ^ (S.card + T.card) := by simp [Nat.card_fun, pow_add]
  have r := H.congr (k' := fun x => (f x, f' x)) (by simp [e, e'])
  have r' := (digits (A := A) S).pair (digits T) (dependsOn_digits S) ((dependsOn_digits T).mono (Finset.disjoint_coe.2 d).subset_compl_left)
  obtain ⟨U, u⟩ := r'.finitary.pair r.finitary
  obtain ⟨γ, -, E⟩ := exists_gate_of_law_eq (dependsOn_map u Prod.fst) (dependsOn_map u Prod.snd) fun a => (r'.law c a).trans (r.law c a).symm
  simp only [Prod.mk.injEq] at E
  exact ⟨γ, by simp [← restrict_eq_iff_eqOn, E, e, e']⟩

variable [Nontrivial A]

theorem le (h : Reads k n) (h' : Reads k' n') (e : k.FactorsThrough k') : n ≤ n' := by
  inhabit A
  have : unif.real {y | k' y = k' default} ≤ unif.real {y | k y = k default} := measureReal_mono fun _ m => e m
  rwa [h.fibre, h'.fibre, pow_le_pow_iff_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast Fintype.one_lt_card))] at this

theorem le_card (h : Reads k n) (d : DependsOn k T) : n ≤ T.card := h.le (digits T) fun _ _ e => d (restrict_eq_iff_eqOn.1 e)

theorem exists_chart (h : Reads k n) (d : DependsOn k T) :
    ∃ (γ : Gate I A) (S : Finset I), GateOn T γ.1 ∧ S ⊆ T ∧ S.card = n ∧ ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S := by
  obtain ⟨S, l, rfl⟩ := T.exists_subset_card_eq (h.le_card d)
  obtain ⟨γ, o, e⟩ := h.exists_chart_on d l
  exact ⟨γ, S, o, l, rfl, e⟩

theorem exists_nested (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : ∃ (γ : Gate I A) (S T : Finset I), S ⊆ T ∧
    S.card = n ∧ T.card = n' ∧ ∀ x y, (k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S) ∧ (k' x = k' y ↔ EqOn (γ.1 x) (γ.1 y) T) := by
  obtain ⟨γ, T, -, -, c, e⟩ := h'.exists_chart h'.finitary.choose_spec
  obtain ⟨δ, S, o, l, c', e'⟩ := (h.gate γ⁻¹).exists_chart (T := T) fun x y s => f ((e ..).2 (by simpa [EqOn] using s))
  exact ⟨δ * γ, S, T, l, c', c, fun x y => ⟨by simpa using e' (γ.1 x) (γ.1 y), (e x y).trans o.eqOn.symm⟩⟩

end Reads
end GaussianFoundations.Motives
end
end

-- Motives/Ramps/Means.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {A B : α} (c : ℝ)

theorem meanOn_shift (A : α) : (y.shift c).meanOn A = y.meanOn A + c * rk A := by simpa using pair_shift_left y (ind A) c

theorem meanOn_sub_le (l : A ≤ B) : y.meanOn B - y.meanOn A ≤ z.meanOn B - z.meanOn A + c * (rk B - rk A) + excess y z c := by
  have i (y : Flag α) := (integrates_meanOn y B).sub (integrates_meanOn y A)
  have := (i (y.shift (-c))).le ((i z).add (integrates_excess y z c)) fun t => by
    have a := rectangle (le_sup_left : y (t + c) ≤ _ ⊔ z t) l
    have b := rectangle (le_sup_right : z t ≤ y (t + c) ⊔ _) (le_top (a := B))
    simp only [shift_apply, sub_neg_eq_add, exc, inf_top_eq] at b ⊢
    linarith [rk_mono (inf_le_inf_right A (le_sup_right : z t ≤ y (t + c) ⊔ _))]
  simp only [meanOn_shift] at this; linarith

theorem meanOn_apply_eq_mul_rk_add_excess : y.meanOn (y c) = c * rk (y c) + excess y 0 c := by
  have := (integrates_meanOn (y.shift (-c)) (y c)).unique (integrates_excess y 0 c) fun t => by
    by_cases h : t ≤ 0
    · simp [h, Flag.zero_apply, y.step_le (show t + c ≤ c by linarith), exc]
    · simp [h, Flag.zero_apply, y.step_le (show c ≤ t + c by linarith)]
  rw [meanOn_shift] at this; linarith

theorem excess_swap : excess y z c - excess z y (-c) = y.mean - z.mean - rk (⊤ : α) * c := by
  rw [excess_eq, excess_eq, dist_comm, ← dist_shift _ _ c]; simp; ring

theorem dist_eq_excess : dist y z = excess y z 0 + excess z y 0 := by simp [excess_eq, dist_comm z]; ring

theorem meanOn_supermodular (A B : α) : y.meanOn A + y.meanOn B ≤ y.meanOn (A ⊔ B) + y.meanOn (A ⊓ B) :=
  ((integrates_meanOn y A).add (integrates_meanOn y B)).le ((integrates_meanOn y _).add (integrates_meanOn y _)) fun t => by
    have e := rk_sup_add_inf (y t ⊓ A) (y t ⊓ B)
    rw [← inf_inf_distrib_left] at e
    split_ifs <;> linarith [rk_sup_add_inf A B, rk_mono (le_inf_sup (a := y t) (b := A) (c := B))]

theorem abs_meanOn_sub_le_dist (A : α) : |y.meanOn A - z.meanOn A| ≤ dist y z := by
  have a := meanOn_sub_le y z 0 (bot_le (a := A))
  have b := meanOn_sub_le z y 0 (bot_le (a := A))
  simp only [meanOn_bot] at a b
  rw [abs_le, dist_eq_excess]; constructor <;> linarith [excess_nonneg y z 0, excess_nonneg z y 0]

theorem excess_mid_le [CompleteSpace α] (y' z' : Flag α) : excess (mid y y') (mid z z') c ≤ (excess y z c + excess y' z' c) / 2 := by
  have := excess_smul (s := 2⁻¹) (y + y') (z + z') (c + c) (by norm_num)
  rw [show 2⁻¹ * (c + c) = c by ring] at this
  unfold mid; linarith [excess_add_le y y' z z' c c]

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Averages/Steps.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Averages
open GaussianFoundations.Flag MeasureTheory Set Filter Topology RampLaws
variable {L : Lin} [World L] {s c t : ℝ} {g g' : L.Sub Unit → ℝ} {X : L.Sub Unit} {Y : L.SubspaceFlag}

structure IsGain (s : ℝ) (g : L.Sub Unit → ℝ) : Prop where
  pos : 0 < s
  bot : g ⊥ = 0
  supermodular {X Z : L.Sub Unit} : Bdl X → Bdl Z → g X - ht X / s + (g Z - ht Z / s) ≤ g (X ⊔ Z) - ht (X ⊔ Z) / s + (g (X ⊓ Z) - ht (X ⊓ Z) / s)
  bound : ∃ (C : ℕ) (E : ℕ → ℝ), Summable E ∧ ∀ (k : ℕ) (X Z), X ≤ Z → |g Z - g X| ≤ (k + C) * (rk Z - rk X) + E k

def IsSteps (s : ℝ) (g : L.Sub Unit → ℝ) (Y : L.SubspaceFlag) : Prop :=
  ∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → g X - ht X / s - t * rk X ≤ g (Y t) - ht (Y t) / s - t * rk (Y t)

private theorem whole : HarderNarasimhanLattice.Pair (fun X : L.Sub Unit => Bdl X) ⊥ ⊤ := ⟨by simp, by simp, le_top⟩

namespace IsGain
variable (h : IsGain s g)
include h

theorem continuous : Continuous g := Metric.continuous_iff'.2 fun X ε p => by
  obtain ⟨C, E, e, b⟩ := h.bound
  obtain ⟨k, l⟩ := (e.tendsto_atTop_zero.eventually_lt_const (half_pos p)).exists
  have c : Continuous fun Z => (k + C : ℝ) * (rk (Z ⊔ X) - rk Z) + E k + ((k + C) * (rk (Z ⊔ X) - rk X) + E k) := by have hc := @continuous_rk.{0}; fun_prop
  exact ((c.tendsto X).eventually_lt_const (by simp; linarith)).mono fun Z =>
    ((dist_triangle_left _ _ (g (Z ⊔ X))).trans (add_le_add (b k _ _ le_sup_left) (b k _ _ le_sup_right))).trans_lt (c := ε)

def hn : HarderNarasimhanLattice (fun X : L.Sub Unit => Bdl X) rk fun X => g X - ht X / s := .ofRank (fun x z => ⟨Bdl.sup x z, Bdl.inf x z, h.supermodular x z⟩) <| by
  obtain ⟨C, E, -, b⟩ := h.bound
  refine ⟨C * rk (⊤ : L.Sub Unit) + E 0, fun X x => (sub_le_self _ (div_nonneg (ht_nonneg x) h.pos.le)).trans ?_⟩
  grw [← rk_le_top X]; simpa [h.bot] using le_of_abs_le (b 0 ⊥ X bot_le)

instance : h.hn.IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ fun c => IsSeqClosed.isClosed fun Z X z t => by
  simp only [mem_ofPred_eq, le_sub_comm (a := c), div_le_iff₀ h.pos] at z ⊢
  exact bdl_and_height_le_of_tendsto t ((((h.continuous.tendsto X).comp t).sub_const c).mul_const s) (.of_forall z)

theorem tame : Tame (h.hn.step ⊥ ⊤) := by
  obtain ⟨C, E, e, b⟩ := h.bound
  have n (k : ℕ) := add_nonneg (h.hn.h0_nonneg whole (-k)) (h.hn.h1_nonneg whole k)
  refine .of_sub (h.hn.step_anti whole) n ((summable_nat_add_iff C).1 ((e.add e).of_nonneg_of_le (fun _ => n _) fun k => add_le_add (h.hn.h0_le whole fun X x _ _ => ?_) (h.hn.h1_le whole fun X x _ _ => ?_))) fun k => ?_
  · push_cast; rw [ht_bot, zero_div]; linarith [le_of_abs_le (b k ⊥ X bot_le), div_nonneg (ht_nonneg x) h.pos.le]
  · push_cast; rw [ht_top, zero_div]; linarith [neg_le_of_abs_le (b k X ⊤ le_top), div_nonneg (ht_nonneg x) h.pos.le]
  · have a := h.hn.le_h0 whole (h.hn.step_mem whole (k + 1)) bot_le le_top (-k)
    have b := h.hn.le_h1 whole (h.hn.step_mem whole (-(k + 1))) bot_le le_top k
    have c := h.hn.h0_step whole (k + 1)
    have d := h.hn.h1_step whole (-(k + 1))
    simp only [neg_neg, rk_bot, tails, Nat.cast_succ] at a c d ⊢; linarith

def flag : L.SubspaceFlag := ofSteps _ h.tame fun t => (h.hn.tendsto_step whole t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem bundle_flag (t) : Bdl (h.flag t) := h.hn.step_mem whole t

theorem le_step (t) (x : Bdl X) : g X - ht X / s - t * rk X ≤ g (h.flag t) - ht (h.flag t) / s - t * rk (h.flag t) := by
  simpa only [h.bot, ht_bot, zero_div, rk_bot, sub_zero, neg_mul, ← sub_eq_add_neg, flag, coe_ofSteps] using
    (h.hn.le_h0 whole x bot_le le_top (-t)).trans_eq (h.hn.h0_step whole t)

theorem greatest (x : Bdl X) (l : g (h.flag t) - ht (h.flag t) / s - t * rk (h.flag t) ≤ g X - ht X / s - t * rk X) : X ≤ h.flag t :=
  h.hn.le_step_of_max whole x bot_le le_top (by simp only [flag, coe_ofSteps] at l; linarith [h.hn.h0_step whole t])

theorem isSteps : IsSteps s g h.flag := fun t => ⟨h.bundle_flag t, fun _ => h.le_step t⟩

theorem eq_flag (k : IsSteps s g Y) : Y = h.flag := by
  have l (t) : Y t ≤ h.flag t := h.greatest (k t).1 ((k t).2 _ (h.bundle_flag t))
  refine Flag.ext fun t => eq_of_le_of_rk_le (l t) (ge_of_tendsto (tendsto_rk (Y.tendsto_lt t)) (eventually_nhdsWithin_of_forall fun r (i : r < t) => ?_))
  nlinarith [(k r).2 _ (h.bundle_flag t), h.le_step t (k r).1]

theorem law_flag : h.flag.law = h.hn.law ⊥ ⊤ := law_eq _ fun t => by simp [h.hn.law_Ici whole, flag]

theorem mean_flag : h.flag.mean = g ⊤ := by simp [Flag.mean, law_flag, h.hn.integral_law whole (h.hn.saturated ⊥ ⊤), h.bot, ht_top]

theorem meanOn_step (t) : g (h.flag t) = h.flag.meanOn (h.flag t) + ht (h.flag t) / s := by
  have e := (h.hn.h0_step whole t).symm.trans (h.hn.h0_eq_integral whole (h.hn.saturated ⊥ ⊤) _)
  rw [meanOn_apply_eq_mul_rk_add_excess, excess, ← Flag.const_zero, integral_joint_const _ _ _, law_flag]
  simp only [h.bot, ht_bot, zero_div, rk_bot, sub_zero, ← sub_eq_add_neg, flag, coe_ofSteps] at e ⊢; linarith

theorem le_meanOn (x : Bdl X) : g X ≤ h.flag.meanOn X + ht X / s := by
  let f t := g (X ⊓ h.flag t) - ht (X ⊓ h.flag t) / s - h.flag.meanOn (X ⊓ h.flag t)
  have step {t r} (l : t ≤ r) : f t - f r ≤ (r - t) * (rk (X ⊓ h.flag t) - rk (X ⊓ h.flag r)) := by
    have i := Bdl.inf x (h.bundle_flag t)
    have a := h.supermodular i (h.bundle_flag r)
    have b := congrArg (r * ·) (rk_sup_add_inf (X ⊓ h.flag t) (h.flag r))
    simp only [inf_assoc, inf_of_le_right (h.flag.step_le l)] at a b
    have j (y : L.SubspaceFlag) := (integrates_meanOn y (X ⊓ h.flag t)).sub (integrates_meanOn y (X ⊓ h.flag r))
    have c := (j (const t)).le (j h.flag) fun u => by
      rw [const_apply]; by_cases k : u ≤ t
      · simp [k, inf_le_of_right_le (h.flag.step_le k), inf_le_of_right_le (h.flag.step_le (k.trans l))]
      · simp only [k, ite_false, bot_inf_eq]; linarith [rk_mono (inf_le_inf_left (h.flag u) (inf_le_inf_left X (h.flag.step_le l)))]
    simp only [meanOn_const, f] at c ⊢; linarith [h.le_step r (Bdl.sup i (h.bundle_flag r))]
  have mono {t r} (l : t ≤ r) : f t ≤ f r := by
    simpa using HarderNarasimhanLattice.le_of_increments (f := fun t => f (-t)) (m := fun t => rk (X ⊓ h.flag (-t))) (neg_le_neg l) fun a b _ l _ =>
      (step (neg_le_neg l)).trans_eq (by ring)
  have c := h.continuous
  have neg (t) : f t ≤ 0 := by
    have := ((show Continuous fun Z => g (X ⊓ Z) - h.flag.meanOn (X ⊓ Z) from (c.comp (continuous_const.inf continuous_id)).sub (h.flag.continuous_meanOn.comp (continuous_const.inf continuous_id))).tendsto' ⊥ 0 (by simp [h.bot])).comp h.flag.tendsto_atTop
    exact ge_of_tendsto this ((eventually_ge_atTop t).mono fun r l => (mono l).trans
      (sub_le_sub_right (sub_le_self _ (div_nonneg (ht_nonneg (Bdl.inf x (h.bundle_flag r))) h.pos.le)) _))
  refine ge_of_tendsto (((show Continuous fun Z => h.flag.meanOn (X ⊓ Z) + ht X / s from (h.flag.continuous_meanOn.comp (continuous_const.inf continuous_id)).add continuous_const).tendsto' ⊤ _ (by simp)).comp h.flag.tendsto_atBot)
    ((eventually_le_atBot 0).mono fun t l => ?_)
  have := neg t
  simp only [f, Function.comp] at this ⊢
  nlinarith [h.supermodular x (h.bundle_flag t), h.le_step t (Bdl.sup x (h.bundle_flag t)), rk_mono (le_sup_right : h.flag t ≤ X ⊔ _)]

theorem shift_le (k : IsGain s g') (l : ∀ X Z, X ≤ Z → g Z - g X + c * (rk Z - rk X) ≤ g' Z - g' X) : h.flag.shift c ≤ k.flag := Flag.le_def.2 fun t => by
  rw [shift_apply]
  refine le_sup_left.trans (k.greatest (Bdl.sup (h.bundle_flag _) (k.bundle_flag t)) ?_)
  linarith [k.supermodular (h.bundle_flag (t - c)) (k.bundle_flag t), l _ _ (inf_le_left : h.flag (t - c) ⊓ k.flag t ≤ _),
    h.le_step (t - c) (Bdl.inf (h.bundle_flag (t - c)) (k.bundle_flag t)), congrArg (t * ·) (rk_sup_add_inf (h.flag (t - c)) (k.flag t))]

end IsGain
end GaussianFoundations.Motives.Averages
end
end

-- Motives/GaloisMarks/LatticeExpressions.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Marks

theorem excess_inf_le_sum₇ {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (x : α) (s : Finset I) (f : I → α) :
    exc x (s.inf f) ≤ ∑ i ∈ s, exc x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]

inductive Term (I : Type*) | leaf (i : I) | sup (s t : Term I) | inf (s t : Term I)

namespace Term
variable {I α β : Type*} [Lattice α] [Lattice β] (t : Term I) {x y : I → α} {f g : I → ℝ}

@[simp] def eval (x : I → α) : Term I → α
  | leaf i => x i
  | sup s t => s.eval x ⊔ t.eval x
  | inf s t => s.eval x ⊓ t.eval x

@[simp] def sum (f : I → ℝ) : Term I → ℝ
  | leaf i => f i
  | sup s t | inf s t => s.sum f + t.sum f

@[simp] def size : Term I → ℝ
  | leaf _ => 1
  | sup s t | inf s t => s.size + t.size

theorem one_le_size : 1 ≤ t.size := by induction t <;> simp <;> linarith
theorem size_pos : 0 < t.size := one_pos.trans_le t.one_le_size

theorem sum_le {c : ℝ} (h : ∀ i, f i ≤ c) : t.sum f ≤ t.size * c := by induction t <;> simp [h] <;> linarith
theorem sum_mono (h : ∀ i, f i ≤ g i) : t.sum f ≤ t.sum g := by induction t <;> simp [h] <;> linarith
theorem sum_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ t.sum f := by induction t <;> simp [h] <;> linarith
theorem sum_div (c : ℝ) : t.sum f / c = t.sum fun i => f i / c := by induction t <;> simp [add_div, *]

open scoped BigOperators in
theorem expect_sum_le {G : Type*} [Fintype G] {f : G → I → ℝ} {c : ℝ} (h : ∀ i, 𝔼 g, f g i ≤ c) : 𝔼 g, t.sum (f g) ≤ t.size * c := by
  induction t <;> simp only [sum, size, Finset.expect_add_distrib, one_mul, h] <;> linarith

theorem eval_mono (h : ∀ i, x i ≤ y i) : t.eval x ≤ t.eval y := by induction t <;> simp only [eval, h] <;> gcongr
@[simp] theorem eval_const (a : α) : t.eval (fun _ => a) = a := by induction t <;> simp [*]
theorem le_eval {a : α} (h : ∀ i, a ≤ x i) : a ≤ t.eval x := t.eval_const a ▸ t.eval_mono h

theorem eval_mem [BoundedOrder α] {P : α → Prop} (hP : Flag.IsLat P) (h : ∀ i, P (x i)) : P (t.eval x) := by
  induction t with
  | leaf i => exact h i
  | sup s t a b => exact hP.sup a b
  | inf s t a b => exact hP.inf a b

theorem map_eval [BoundedOrder α] {P : α → Prop} (hP : Flag.IsLat P) (h : ∀ i, P (x i)) (φ : α → β)
    (hs : ∀ a b, P a → P b → φ (a ⊔ b) = φ a ⊔ φ b) (hi : ∀ a b, P a → P b → φ (a ⊓ b) = φ a ⊓ φ b) :
    φ (t.eval x) = t.eval fun i => φ (x i) := by
  induction t <;> simp [eval_mem _ hP h, *]

theorem exc_eval_le_sum [OrderBot α] [RankLattice α] (x y : I → α) : exc (t.eval x) (t.eval y) ≤ t.sum fun i => exc (x i) (y i) := by
  induction t with
  | leaf i => rfl
  | sup s t a b => exact (excess_sup_sup ..).trans (add_le_add a b)
  | inf s t a b => exact (excess_inf_inf ..).trans (add_le_add a b)

theorem dist_le [OrderBot α] [RankLattice α] (x y : I → α) : dist (t.eval x) (t.eval y) ≤ t.sum fun i => dist (x i) (y i) := by
  induction t with
  | leaf i => rfl
  | sup s t a b => exact (dist_sup_sup ..).trans (add_le_add a b)
  | inf s t a b => exact (dist_inf_inf ..).trans (add_le_add a b)

theorem remark {d : Term I → ℝ} {e : ℝ} (he : 0 ≤ e) (add : ∀ s t, d (sup s t) + d (inf s t) = d s + d t)
    (leaves : ∀ i, d (leaf i) ≤ e) (lower : ∀ s, s.size ≤ t.size → -(s.size ^ 2 * e) ≤ d s) : d t ≤ t.size ^ 3 * e := by
  have key (s t : Term I) : s.size ^ 3 * e + t.size ^ 3 * e + (s.size + t.size) ^ 2 * e ≤ (s.size + t.size) ^ 3 * e := by
    have a := s.one_le_size; have b := t.one_le_size
    have : s.size + t.size ≤ 3 * (s.size * t.size) := by nlinarith
    rw [← add_mul, ← add_mul]; gcongr ?_ * e; nlinarith
  induction t with
  | leaf i => simpa using leaves i
  | sup s t a b | inf s t a b =>
    have x := lower (inf s t) le_rfl; have y := lower (sup s t) le_rfl
    simp only [size] at *
    linarith [add s t, key s t, a fun u l => lower u (by linarith [t.size_pos]), b fun u l => lower u (by linarith [s.size_pos])]

@[simp] def sups (f : ℕ → Term I) : ℕ → Term I
  | 0 => f 0
  | n + 1 => sup (sups f n) (f (n + 1))

theorem eval_sups [OrderBot α] (f : ℕ → Term I) (n) : (sups f n).eval x = (Finset.range (n + 1)).sup fun i => (f i).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.range_add_one]; simp [ih, sup_comm]

theorem size_sups {f : ℕ → Term I} {c : ℝ} {n} (h : ∀ i ≤ n, (f i).size ≤ c) : (sups f n).size ≤ (n + 1) * c := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp; linarith [ih fun i l => h i (by omega), h _ le_rfl]

def plus (a b : ℕ → Term I) (k : ℕ) : Term I := sups (fun i => inf (a i) (b (k - i))) k

theorem size_plus {a b : ℕ → Term I} {c : ℝ} {n : ℕ} (ha : ∀ k < n, (a k).size ≤ c) (hb : ∀ k < n, (b k).size ≤ c) (k) (h : k < n) :
    (plus a b k).size ≤ n * (2 * c) := by
  have := (a k).size_pos.trans_le (ha k h)
  refine (size_sups (c := 2 * c) fun i l => ?_).trans (by gcongr; exact_mod_cast h)
  simp only [size]; linarith [ha i (by omega), hb (k - i) (by omega)]

end Term
end GaussianFoundations.Motives.Marks
end
end

-- Motives/Readings/Splitting/DigitTransfer.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Set Function
variable {I I' A : Type} {p p' : I → I'} {S S' T T' : Set I} {γ γ' : Gate I A} {δ δ' : Gate I' A} {c c' : I →₀ ℝ}

def Takes (γ : Gate I A) (S S' : Set I) : Prop := ∀ x y, EqOn x y S ↔ EqOn (γ.1 x) (γ.1 y) S'

def Relates (γ : Gate I A) (c c' : I →₀ ℝ) : Prop := ∀ τ, Takes γ {i | τ ≤ c i} {i | τ ≤ c' i}

theorem Relates.inv (h : Relates γ c c') : Relates γ⁻¹ c' c := fun τ x y => by simpa using (h τ (γ⁻¹.1 x) (γ⁻¹.1 y)).symm

theorem Takes.inter (h : Takes γ S S') (g : GateOn T γ.1) : Takes γ (S ∩ T) (S' ∩ T) := fun x y => by
  classical
  have e := g.reads (T.piecewise_eqOn y x)
  refine Iff.trans (forall_congr' fun i => ?_) ((h x (T.piecewise y x)).trans (forall_congr' fun i => ?_)) <;> by_cases m : i ∈ T
  exacts [by simp [m], by simp [m], by simp [m, e m], by simp [m, g.writes]]

theorem Takes.of_inter (h : Takes γ (S ∩ T) (S' ∩ T)) (g : GateOn T γ.1) (e : ∀ i ∉ T, i ∈ S ↔ i ∈ S') : Takes γ S S' := fun x y => by
  rw [← inter_union_compl S T, ← inter_union_compl S' T, eqOn_union, eqOn_union, h x y]
  exact and_congr_right' (forall_congr' fun i => by by_cases m : i ∈ T <;> simp [m, e, g.writes])

theorem relates_self (g : GateOn T γ.1) (e : ∀ i ∈ T, ∀ j ∈ T, c i = c j) : Relates γ c c := fun τ => by
  refine .of_inter ?_ g (by simp)
  obtain h | h : {i | τ ≤ c i} ∩ T = ∅ ∨ {i | τ ≤ c i} ∩ T = T := (eq_empty_or_nonempty _).imp_right fun ⟨i, m⟩ => by grind
  all_goals simp [h, Takes, g.eqOn]

theorem relates_perm (σ : Equiv.Perm I) (h : ∀ x, γ.1 x ∘ σ = x) : Relates γ c (c.equivMapDomain σ) := fun τ x y => by
  have h x i : γ.1 x (σ i) = x i := congrFun (h x) i
  exact σ.forall_congr (by simp [h])

theorem exists_gate_comp_perm_eq (σ : Equiv.Perm I) {T : Finset I} (h : ∀ i ∉ T, σ i = i) : ∃ γ : Gate I A, ∀ x, γ.1 x ∘ σ = x :=
  ⟨⟨σ.arrowCongr (.refl _), T, T.finite_toSet, fun x i m => congrArg x (σ.symm_apply_eq.2 (h i m).symm),
    fun e i m => e (by_contra fun n => n (by rwa [← h _ n, Equiv.apply_symm_apply]))⟩, fun x => by ext; simp⟩

theorem commute_gates (h : GateOn S γ.1) (h' : GateOn T γ'.1) (d : Disjoint S T) : Commute γ γ' := by
  have k {S T} {γ δ : Equiv.Perm (I → A)} (h : GateOn S γ) (h' : GateOn T δ) (d : Disjoint S T) x i (m : i ∈ S) : γ (δ x) i = δ (γ x) i :=
    (h.reads (fun _ m => h'.writes x _ (d.notMem_of_mem_left m)) m).trans (h'.writes _ _ (d.notMem_of_mem_left m)).symm
  ext x i
  by_cases s : i ∈ S; exact k h h' d x i s
  by_cases t : i ∈ T; exact (k h' h d.symm x i t).symm
  simp [h.writes _ _ s, h'.writes _ _ t]

instance [Countable I] [Finite A] [Nonempty A] : Countable (Gate I A) := by
  classical
  exact Surjective.countable (f := fun x : Σ T : Finset I, _ => Gate.ofPerm (A := A) x.1 x.2) fun γ =>
    let ⟨T, h⟩ := Gate.exists_finset γ; let ⟨σ, e⟩ := h.exists_perm; ⟨⟨T, σ⟩, e⟩

structure Moves (p : I → I') (T : Set I) (γ : Gate I A) (δ : Gate I' A) : Prop where
  lies : GateOn T γ.1
  writes (x) : ∀ j ∉ p '' T, δ.1 x j = x j
  apply (x) : ∀ i ∈ T, δ.1 x (p i) = γ.1 (x ∘ p) i

theorem exists_moves (g : GateOn T γ.1) (f : T.Finite) (inj : InjOn p T) : ∃ δ, Moves p T γ δ := by
  let w (γ : Gate I A) (x : I' → A) := extend (fun i : T => p i) (γ.1 (x ∘ p) ·) x
  have a γ x : EqOn (w γ x ∘ p) (γ.1 (x ∘ p)) T := fun i m => inj.injective.extend_apply (γ.1 (x ∘ p) ·) x ⟨i, m⟩
  have b γ x j (m : j ∉ p '' T) : w γ x j = x j := extend_apply' _ _ _ fun ⟨i, e⟩ => m ⟨i, i.2, e⟩
  have inv {γ : Gate I A} (g : GateOn T γ.1) x : w γ⁻¹ (w γ x) = x := funext fun j => by
    obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T)
    exacts [(a _ _ m).trans ((g.inv.reads (a γ x) m).trans (by simp)), by rw [b _ _ _ m, b _ _ _ m]]
  exact ⟨⟨⟨w γ, w γ⁻¹, inv g, inv (γ := γ⁻¹) g.inv⟩, _, f.image p, b γ, fun e => forall_mem_image.2 <|
    (a ..).trans ((g.reads fun i m => e ⟨i, m, rfl⟩).trans (a ..).symm)⟩, g, b γ, fun x _ m => a γ x m⟩

namespace Moves
variable (h : Moves p T γ δ)
include h

theorem gateOn_image : GateOn (p '' T) δ.1 := ⟨h.writes, fun e => forall_mem_image.2 fun i m => by
  rw [h.apply _ i m, h.apply _ i m]; exact h.lies.reads (fun i m => e ⟨i, m, rfl⟩) m⟩

theorem unique (k : Moves p' T γ δ') (e : EqOn p p' T) : δ = δ' := by
  ext x j
  obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T)
  · rw [h.apply _ i m, e m, k.apply _ i m]; exact h.lies.reads e.comp_left m
  · rw [h.writes _ _ m, k.writes _ _ (e.image_eq ▸ m)]

theorem mul (k : Moves p T γ' δ') : Moves p T (γ * γ') (δ * δ') :=
  ⟨h.lies.mul k.lies, fun x j m => (h.writes _ j m).trans (k.writes x j m), fun x i m => (h.apply _ i m).trans (h.lies.reads (k.apply x) m)⟩

theorem comp {I'' : Type} {q : I' → I''} {ε : Gate I'' A} (k : Moves q (p '' T) δ ε) : Moves (q ∘ p) T γ ε :=
  ⟨h.lies, image_comp q p T ▸ k.writes, fun x i m => (k.apply x _ ⟨i, m, rfl⟩).trans (h.apply _ i m)⟩

theorem change (g : GateOn T' γ.1) (inj : InjOn p (T ∪ T')) : Moves p T' γ δ := by
  refine ⟨g, fun x j n => ?_, fun x i m => ?_⟩
  · obtain ⟨i, m, rfl⟩ | m := em (j ∈ p '' T); exacts [(h.apply x i m).trans (g.writes _ _ fun k => n ⟨i, k, rfl⟩), h.writes x j m]
  · by_cases k : i ∈ T; exact h.apply x i k
    rw [h.lies.writes _ _ k, h.writes _ _ fun ⟨j, n, e⟩ => k (inj (.inl n) (.inr m) e ▸ n), comp_apply]

theorem relates (inj : InjOn p T) (s : ↑c.support ⊆ T) (s' : ↑c'.support ⊆ T) (r : Relates γ c c') :
    Relates δ (c.mapDomain p) (c'.mapDomain p) := fun τ => by
  classical
  have a {c : I →₀ ℝ} (s : ↑c.support ⊆ T) : {j | τ ≤ c.mapDomain p j} ∩ p '' T = p '' ({i | τ ≤ c i} ∩ T) := by
    have e i (m : i ∈ T) := Finsupp.mapDomain_apply' T c s inj m
    grind
  have b {c : I →₀ ℝ} (s : ↑c.support ⊆ T) {j} (m : j ∉ p '' T) : c.mapDomain p j = 0 :=
    Finsupp.notMem_support_iff.1 fun k => m (image_mono s (by simpa using Finsupp.mapDomain_support k))
  refine .of_inter (fun x y => ?_) h.gateOn_image fun j m => by simp [b s m, b s' m]
  rw [a s, a s', ← eqOn_comp_right_iff, ← eqOn_comp_right_iff, (r τ).inter h.lies]
  exact forall₂_congr fun i m => by simp [h.apply _ i m.2]

end Moves

def push (p : I → I') (γ : Gate I A) : Gate I' A := Classical.epsilon (Moves p (Gate.exists_finset γ).choose γ)

theorem exists_push (γ : Gate I A) : ∃ S : Finset I, ∀ {p : I → I'} {T}, GateOn T γ.1 → InjOn p (S ∪ T) → Moves p T γ (push p γ) :=
  ⟨_, fun g inj => (Classical.epsilon_spec (exists_moves (Gate.exists_finset γ).choose_spec (by simp) (inj.mono subset_union_left))).change g inj⟩

theorem moves_push (e : I ↪ I') (g : GateOn T γ.1) : Moves e T γ (push e γ) := (exists_push γ).choose_spec g e.injective.injOn

theorem gateOn_univ_of_gate (γ : Gate I A) : GateOn univ γ.1 := γ.2.choose_spec.2.mono (subset_univ _)

def pushHom (e : I ↪ I') : Gate I A →* Gate I' A := .mk' (push e) fun _ _ =>
  (moves_push e (gateOn_univ_of_gate _)).unique ((moves_push e (gateOn_univ_of_gate _)).mul (moves_push e (gateOn_univ_of_gate _))) (eqOn_refl ..)

end GaussianFoundations.Motives.Split
end
end

