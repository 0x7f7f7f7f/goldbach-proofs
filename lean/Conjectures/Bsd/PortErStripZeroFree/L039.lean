import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L025
import Conjectures.Bsd.PortErStripZeroFree.L026
import Conjectures.Bsd.PortErStripZeroFree.L027

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Cube/Volumes/MaximumOfRanks.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
end GaussianFoundations.Cube.CubeVolumes
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {K A s ι κ : Type} [Field K] [Ring A] [DecidableEq s] [Fintype ι] [Fintype κ]

theorem GaussianFoundations.Cube.CubeVolumes.eq_exp {φ : ℝ → ℝ} (h : Antitone φ) (H : ∀ (n : ℕ) e, 0 < n → n * φ (Real.log n + e) = φ e) (e : ℝ) :
    φ e = Real.exp (-e) * φ 0 := by
  have key (d e : ℝ) : Real.exp d * φ (d + e) ≤ φ e := by
    refine le_of_tendsto (((tendsto_nat_floor_mul_div_atTop (Real.exp_nonneg d)).comp
      tendsto_natCast_atTop_atTop).mul_const _) ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_nat_floor_mul_atTop _ (Real.exp_pos d)).eventually_gt_atTop 0]
      with q hq hp
    have := Real.log_le_log (Nat.cast_pos.2 hp) (Nat.floor_le (by positivity))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    have e1 := H q (e - Real.log q) hq
    rw [add_sub_cancel, ← H _ (e - _) hp] at e1
    rw [Function.comp_apply, div_mul_eq_mul_div, div_le_iff₀' (by positivity), e1]
    exact mul_le_mul_of_nonneg_left (h (by linarith)) (by positivity)
  refine le_antisymm ?_ (by simpa using key (-e) e)
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos e)]; simpa using key e 0

theorem GaussianFoundations.Cost.IsComplexityMeasure.mono' {O O' : Subring (Lam A s)} {c} (h : IsComplexityMeasure O O' c) : Mono O O' c :=
  ⟨h.left, h.right⟩

theorem GaussianFoundations.Cube.CubeVolumes.exists_isRank {O O' : Subring (Lam A s)} {c : MatFun (Lam A s)} (h : IsComplexityMeasure O O' c) (H : Orders O O')
    (h1 : 1 ≤ c (1 : Matrix Unit Unit (Lam A s))) (m : Matrix ι κ (Lam A s)) :
    ∃ r, (IsRank O O' r ∧ r ≤ c) ∧ r m = c m := by
  let C := h.mono'.lift
  have add (a b) : C (a + b) ≤ C a + C b := by induction a using Cls.ind; induction b using Cls.ind; exact h.add ..
  have mono (a z) : C z ≤ C (a + z) := by
    induction a using Cls.ind with | h a => induction z using Cls.ind with | h z =>
    exact h.mono'.le (m' := fromBlocks a.m 0 0 z.m) .inr .inr fun _ _ => rfl
  have copies (n : ℕ) (hn : 0 < n) (a : Mx (Lam A s)) (z) :
      C (n • cls (shift A s (Real.log n) • a.m) + z) = C (cls a.m + z) := by
    induction z using Cls.ind with | h z =>
    rw [show n • cls (shift A s (Real.log n) • a.m) = cls (blockDiagonal fun _ : Fin n => shift A s (Real.log n) • a.m) by
      simp [cls_sum]]
    exact h.copies n hn a.m z.m
  have smul (n : ℕ) (a) : C (n • a) = n * C a := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have := h.smul (-Real.log 2) (0 : Matrix Empty Empty (Lam A s))
      rw [smul_zero, neg_neg, Real.exp_log two_pos] at this
      have : C 0 = 2 * C 0 := this
      simp; linarith
    induction a using Cls.ind with | h a =>
    simpa [smul_smul, ← shift_add, C, h.smul, Real.exp_log (Nat.cast_pos.2 hn)] using
      copies n hn ⟨shift A s (-Real.log n) • a.m⟩ 0
  obtain ⟨R, hm, rule⟩ := exists_additive C add smul mono (cls m)
  have le (a) : R a ≤ C a := by simpa using rule a 0 (C a) fun z => by simpa [add_comm] using add a z
  have rule' (a b : Mx (Lam A s)) (H : ∀ z : Mx (Lam A s), c (fromBlocks a.m 0 0 z.m) ≤ c (fromBlocks b.m 0 0 z.m)) :
      R (cls a.m) ≤ R (cls b.m) := by
    simpa using rule (cls a.m) (cls b.m) 0 fun z => by induction z using Cls.ind; rw [add_zero]; exact H _
  have M : Mono O O' fun _ _ _ _ m => R (cls m) := by
    classical
    refine ⟨fun f m hf => rule' ⟨f * m⟩ ⟨m⟩ fun z => ?_, fun m a ha => rule' ⟨m * a⟩ ⟨m⟩ fun z => ?_⟩
    · simpa [fromBlocks_multiply] using h.left (fromBlocks f 0 0 (1 : Matrix z.ι z.ι (Lam A s)))
        (fromBlocks m 0 0 z.m) (by simp [hf])
    · simpa [fromBlocks_multiply] using h.right (fromBlocks m 0 0 z.m)
        (fromBlocks a 0 0 (1 : Matrix z.κ z.κ (Lam A s))) (by simp [ha])
  refine ⟨_, ⟨⟨M, H, ?_, fun m => ?_, fun a b => R.map_add (cls a) (cls b), fun a x b => ?_, fun e m => ?_⟩,
    fun _ _ _ _ m => le (cls m)⟩, hm⟩
  · refine ((le _).trans h.one).antisymm ?_
    simpa using rule 0 (cls (1 : Matrix Unit Unit (Lam A s))) (-1) fun z => by
      induction z using Cls.ind with | h z =>
      have a : 0 < C (cls z.m) → 1 + C (cls z.m) ≤ C (cls (1 : Matrix Unit Unit (Lam A s)) + cls z.m) := h.unit z.m
      have b := h1.trans (mono (cls z.m) (cls (1 : Matrix Unit Unit (Lam A s))))
      rw [add_comm] at b
      rw [zero_add]; by_contra!; linarith [a (by linarith)]
  · simpa using rule 0 (cls m) 0 (by simpa using mono _)
  · rw [← map_add]
    refine rule' ⟨fromBlocks a 0 0 b⟩ ⟨fromBlocks a x 0 b⟩ fun z => ?_
    convert h.tri a (fromCols x (0 : Matrix _ z.κ _)) (fromBlocks b 0 0 z.m) using 1 <;>
      exact h.mono'.eq (.sumAssoc ..) (.sumAssoc ..) (by simp)
  · refine (eq_exp (φ := fun e => R (cls (shift A s e • m))) (fun a b l => M.le_of_cols fun k =>
      ⟨k, _, H.shift (sub_nonneg.2 l), fun i => ?_⟩) (fun n e hn => ?_) e).trans (by simp)
    · rw [shift_comm]; simp [← mul_assoc, ← shift_add]
    · have := copies n hn ⟨shift A s e • m⟩
      rw [shift_add, mul_smul, ← nsmul_eq_mul, ← map_nsmul]
      exact le_antisymm (by simpa only [add_zero] using rule _ _ 0 fun z => ((this z).trans (add_zero _).symm).le)
        (by simpa only [add_zero] using rule _ _ 0 fun z => ((this z).symm.trans (add_zero _).symm).le)

variable [Fintype s] (𝒞 : ComplexityMeasureFamily K) (Φ : Coeffs K A)

variable (s) in
def GaussianFoundations.Cube.CubeVolumes.ranks (j : ℕ) (v : AbsoluteValue K ℝ) (ε : ℝ) : Set (MatFun (Lam A s)) :=
  {r | IsRank (Φ.int s v ε) (Φ.intLoc s v ε) r ∧ r ≤ 𝒞.cost Φ s j v ε}

variable (s) in
abbrev GaussianFoundations.Cube.CubeVolumes.ranks₀ (j : ℕ) := ranks s 𝒞 Φ j (zero K) 1

@[simp] theorem GaussianFoundations.Cube.CubeVolumes.combo_apply {Λ : Type} (a b : ℝ) (x y : MatFun Λ) (m : Matrix ι κ Λ) :
    (a • x + b • y) m = a * x m + b * y m := rfl

theorem GaussianFoundations.Cube.CubeVolumes.convex_ranks (j v ε) : Convex ℝ (ranks s 𝒞 Φ j v ε) := by
  rintro x ⟨h, l⟩ y ⟨h', l'⟩ a b ha hb e
  refine ⟨⟨⟨fun f m H => ?_, fun m f H => ?_⟩, h.orders, ?_, fun m => ?_, fun m n => ?_, fun m z n => ?_, fun e m => ?_⟩,
    fun ι κ _ _ m => ?_⟩ <;> simp only [combo_apply]
  · grw [h.left f m H, h'.left f m H]
  · grw [h.right m f H, h'.right m f H]
  · simpa [h.one, h'.one]
  · have := h.nonneg m; have := h'.nonneg m; positivity
  · rw [h.add, h'.add]; ring
  · grw [← h.tri m z n, ← h'.tri m z n]; linarith
  · rw [h.smul, h'.smul]; ring
  · grw [l ι κ _ _ m, l' ι κ _ _ m, ← add_mul, e, one_mul]

theorem GaussianFoundations.Cube.CubeVolumes.isComplexityMeasure_zero_place_for_cost (j) : IsComplexityMeasure (Φ.int s (zero K) 1) (Φ.intLoc s (zero K) 1) (𝒞.cost Φ s j (zero K) 1) :=
  𝒞.isComplexityMeasure₂Cost _ _ _ _ _ (bounded_zero Φ) one_pos

theorem GaussianFoundations.Cube.CubeVolumes.cost_one_le_maxRank_one (j) : 1 ≤ 𝒞.cost Φ s j (zero K) 1 (1 : Matrix Unit Unit (Lam A s)) := by
  obtain ⟨L, n, γ, h⟩ := 𝒞.lower Φ
  have c := isComplexityMeasure_zero_place_for_cost (s := Fin L) 𝒞 Φ 0
  have c' := (isComplexityMeasure_zero_place_for_cost (s := s) 𝒞 Φ j).mono'
  have h1 := (c.unit _ (one_pos.trans h)).trans (c.add _ _)
  refine (le_of_add_le_add_right h1).trans <| le_trans ?_ <|
    (𝒞.same Φ Φ 0 j (∅ : Finset (Fin L)) (∅ : Finset s) (fun _ : Unit => 0) rfl rfl (by simp)).trans ?_
  · exact c.mono'.le (fun _ => ((), ())) (fun _ => (false, ())) (by simp [mergeRow])
  · exact c'.le (fun _ => ()) (fun _ => ()) (by simp [mergeRow, blockDiagonal_apply])

theorem GaussianFoundations.Cube.CubeVolumes.cost_one_le_constant {P : Type} [Fintype P] {v : P → AbsoluteValue K ℝ} (hv : Φ.Covers v) (j p) {ε : ℝ}
    (hε : 0 < ε) : 1 ≤ 𝒞.cost Φ s j (v p) ε (1 : Matrix Unit Unit (Lam A s)) :=
  (eq_of_mean (fun p => (𝒞.isComplexityMeasure₂Cost Φ s j (v p) ε (hv.bounded p) hε).one)
    (le_trans (by gcongr; exact cost_one_le_maxRank_one ..) (𝒞.product Φ s j v ε _ hv hε)) p).ge

theorem GaussianFoundations.Cube.CubeVolumes.exists_rank₀ (j) (m : Matrix ι κ (Lam A s)) : ∃ r ∈ ranks₀ s 𝒞 Φ j, r m = 𝒞.cost Φ s j (zero K) 1 m :=
  exists_isRank (isComplexityMeasure_zero_place_for_cost ..) (orders (bounded_zero Φ) one_pos) (cost_one_le_maxRank_one ..) m

def GaussianFoundations.Cube.CubeVolumes.τ (j : ℕ) : ℝ := (2 ^ j)⁻¹

theorem GaussianFoundations.Cube.CubeVolumes.τ_pos (j) : 0 < τ j := by unfold τ; positivity

def GaussianFoundations.Cube.CubeVolumes.Tails (C : ℝ) : Prop := 0 ≤ C ∧ ∀ {A s : Type} [Ring A] [Fintype s] [DecidableEq s] (Φ : Coeffs K A) (j) (x : s) (a : ℝ),
  0 ≤ a → 𝒞.cost Φ s j (zero K) 1 (mergeRow A {x} (τ j * a)) ≤ 1 + C * Real.exp (-a) * τ j

theorem GaussianFoundations.Cube.CubeVolumes.exists_tails : ∃ C, Tails 𝒞 C := by
  obtain ⟨C, h⟩ := 𝒞.upper
  refine ⟨|C|, abs_nonneg C, fun {A s} _ _ _ Φ j x a ha => ?_⟩
  have := 𝒞.same Φ Φ j j {x} {()} (fun _ : Unit => τ j * a) rfl rfl (by simp)
  rw [← (isComplexityMeasure_zero_place_for_cost 𝒞 Φ j).mono'.lift_cls, ← (isComplexityMeasure_zero_place_for_cost 𝒞 Φ j).mono'.lift_cls] at this
  simp only [cls_sum, Fintype.sum_unique, Mono.lift_cls] at this
  grw [this, h Φ j _ (mul_nonneg (τ_pos j).le ha)]
  rw [τ, mul_inv_cancel_left₀ (by positivity), div_eq_mul_inv, mul_right_comm]
  gcongr; exact le_abs_self C

end
end
end

-- Cube/Volumes/Compactness.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology GaussianFoundations.Cost

variable {K A s ι κ : Type} [Field K] [Ring A] [DecidableEq s] [Fintype ι] [Fintype κ]

theorem continuous_at {Λ : Type} (m : Matrix ι κ Λ) : Continuous fun w : MatFun Λ => w m :=
  (continuous_apply m).comp <| (continuous_apply _).comp <| (continuous_apply _).comp <|
    (continuous_apply κ).comp <|
      continuous_apply (A := fun ι : Type => ∀ ⦃κ : Type⦄ [Fintype ι] [Fintype κ], Matrix ι κ Λ → ℝ) ι

theorem τ_le (j) : τ j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem tendsto_τ : Tendsto τ (hyperfilter ℕ) (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop

theorem tendsto_slope (d : ℝ) : Tendsto (fun j => (1 - Real.exp (-(τ j * d))) / τ j) (hyperfilter ℕ) (𝓝 d) := by
  have := (((hasDerivAt_mul_const (x := 0) d).neg.exp).const_sub 1).tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_τ, .of_forall τ_pos⟩)
  simpa [Function.comp_def, div_eq_inv_mul] using this

open Classical in
def zoom (j : ℕ) (r : MatFun (Lam A s)) : MatFun (Lam A s) := fun ι _ _ _ m =>
  if Full m then (r (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j else 0

theorem zoom_eq {m : Matrix ι κ (Lam A s)} (h : Full m) (j r) :
    zoom j r m = (r (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j := ite_eq_left h

theorem zoom_mono (j) {r r' : MatFun (Lam A s)} (h : r ≤ r') (m : Matrix ι κ (Lam A s)) :
    zoom j r m ≤ zoom j r' m := by
  have := τ_pos j
  unfold zoom; split_ifs
  · gcongr; exact h _ _ _ _ _
  · rfl

theorem full_rows {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ) :
    Full (.of fun i k => shift A s (d i) * m i k) := by
  classical
  obtain ⟨a, ha, e⟩ := full_iff.1 h
  refine full_iff.2 ⟨a * diagonal fun i => shift A s (-d i), fun k i => ?_, ?_⟩
  · rw [mul_diagonal]; exact mul_mem (ha _ _) (Subring.subset_closure ⟨1, 1, 1, _, rfl⟩)
  · rw [show (of fun i k => shift A s (d i) * m i k) = (diagonal fun i => shift A s (d i)) * m from
      Matrix.ext (by simp), Matrix.mul_assoc, ← Matrix.mul_assoc m, e]
    simp [← shift_add]

variable [Fintype s] (𝒞 : ComplexityMeasureFamily K) (Φ : Coeffs K A) (v : AbsoluteValue K ℝ) (ε : ℝ) (e : ℕ → ℝ)

variable (s) in
structure Scales : Prop where
  bounded : Φ.Bounded v
  pos : 0 < ε
  pos' (j) : 0 < e j
  small (j a b) : Φ.Small v a (b / ε) → Φ.Small v a (τ j * b / e j)
  one (j) : 1 ≤ 𝒞.cost Φ s j v (e j) (1 : Matrix Unit Unit (Lam A s))

variable (s) in
def limits : Set (MatFun (Lam A s)) := {w | ∃ r : ℕ → MatFun (Lam A s), (∀ j, r j ∈ ranks s 𝒞 Φ j v (e j)) ∧
  Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w)}

variable (s) in
def volumes : Set (MatFun (Lam A s)) := closure (limits s 𝒞 Φ v e)

variable (s) in
abbrev volumes₀ := volumes s 𝒞 Φ (zero K) fun _ => 1

variable (s) in
theorem scales₀ : Scales s 𝒞 Φ (zero K) 1 fun _ => 1 :=
  ⟨bounded_zero Φ, one_pos, fun _ => one_pos, fun j a b h => by simpa using small_zero_mul h (τ_pos j).le,
    cost_one_le_maxRank_one 𝒞 Φ⟩

theorem convex_volumes : Convex ℝ (volumes s 𝒞 Φ v e) := by
  refine Convex.closure ?_
  rintro x ⟨r, hr, l⟩ y ⟨r', hr', l'⟩ a b ha hb h
  refine ⟨fun j => a • r j + b • r' j, fun j => convex_ranks _ _ _ _ _ (hr j) (hr' j) ha hb h,
    ((l.const_smul a).add (l'.const_smul b)).congr fun j => ?_⟩
  funext ι κ _ _ m
  obtain rfl : b = 1 - a := by linarith
  simp only [combo_apply, zoom]; split_ifs <;> ring

namespace Scales
variable {𝒞 Φ v ε e} (H : Scales s 𝒞 Φ v ε e)
include H

theorem gates_le : ∃ B ≥ 0, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), r (allGates A s) ≤ 1 + B * τ j := by
  obtain ⟨n, hn⟩ := allGates_le A s
  obtain ⟨C, -, hC⟩ := exists_tails 𝒞
  refine ⟨|n * C|, abs_nonneg _, fun j r h => (hn (δ := C * τ j) h.1 fun x => (h.2 _ _ _ _ _).trans ?_).trans ?_⟩
  · refine (𝒞.compare Φ s j v _ _ 0 H.bounded (H.pos' j) (fun _ => le_rfl) fun _ b => short_sized ?_).trans ?_
    · cases b
      exacts [one_mem _, Subring.subset_closure ⟨_, _, rfl⟩]
    · simpa [mergeRow] using hC Φ j x 0 le_rfl
  · have := τ_pos j
    rw [← mul_assoc]; gcongr; exact le_abs_self _

theorem between [DecidableEq ι] {m : Matrix ι κ (Lam A s)} (h : Full m) :
    ∃ c, ∀ j, Between (Φ.intLoc s v (e j)) (τ j * c) (m.map (magnusAuxiliaryRingMap (τ j))) :=
  ((orders H.bounded H.pos).between h).imp fun _ h j => h.magnusAuxiliaryRingMap fun _ => magnification_mem_intLoc (H.small j)

theorem exists_box : ∃ a b, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), zoom j r ∈ Set.Icc a b := by
  classical
  obtain ⟨B, B0, hB⟩ := H.gates_le
  have (m : Mx (Lam A s)) : ∃ a b, ∀ j, ∀ r ∈ ranks s 𝒞 Φ j v (e j), a ≤ zoom j r m.m ∧ zoom j r m.m ≤ b := by
    by_cases h : Full m.m; swap
    · exact ⟨0, 0, by simp [zoom, h]⟩
    obtain ⟨c, hc⟩ := H.between h
    refine ⟨Fintype.card m.ι * -c, Fintype.card m.ι * (Real.exp c * (1 + B) + B), fun j r hr => ?_⟩
    have t0 := τ_pos j; have t1 := τ_le j
    obtain ⟨l, u⟩ := (hr.1.bounds (hc j) (d := 0) fun _ => le_rfl).1
    rw [zoom_eq h, le_div_iff₀ t0, div_le_iff₀ t0]
    constructor
    · grw [← l, ← Real.add_one_le_exp]; linarith
    · have := convexOn_exp.2 (Set.mem_univ c) (Set.mem_univ 0) t0.le (sub_nonneg.2 t1) (by ring)
      have : Real.exp (τ j * c) ≤ τ j * Real.exp c + 1 := by simp at this; linarith
      grw [u, hB j r hr, this]
      have : 0 ≤ Fintype.card m.ι * Real.exp c * B * τ j := by positivity
      nlinarith
  choose a b h using this
  exact ⟨fun _ _ _ _ m => a ⟨m⟩, fun _ _ _ _ m => b ⟨m⟩, fun j r hr =>
    ⟨fun _ _ _ _ m => (h ⟨m⟩ j r hr).1, fun _ _ _ _ m => (h ⟨m⟩ j r hr).2⟩⟩

theorem isCompact : IsCompact (volumes s 𝒞 Φ v e) := by
  obtain ⟨a, b, h⟩ := H.exists_box
  exact (isCompact_Icc (a := a) (b := b)).closure_of_subset fun w ⟨r, hr, l⟩ =>
    isClosed_Icc.mem_of_tendsto l (.of_forall fun j => h j _ (hr j))

theorem exists_limit {r : ℕ → MatFun (Lam A s)} (hr : ∀ j, r j ∈ ranks s 𝒞 Φ j v (e j)) :
    ∃ w ∈ volumes s 𝒞 Φ v e, Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w) := by
  obtain ⟨a, b, h⟩ := H.exists_box
  obtain ⟨w, -, l⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun j => zoom j (r j)) (Ultrafilter.mem_map.2 (univ_mem' fun j => h j _ (hr j)))
  exact ⟨w, subset_closure ⟨r, hr, l⟩, l⟩

theorem exists_max (m : Matrix ι κ (Lam A s)) : ∃ w ∈ volumes s 𝒞 Φ v e,
    Tendsto (fun j => zoom j (𝒞.cost Φ s j v (e j)) m) (hyperfilter ℕ) (𝓝 (w m)) ∧
      ∀ w' ∈ volumes s 𝒞 Φ v e, w' m ≤ w m := by
  choose r hr eq using fun j => exists_isRank (𝒞.isComplexityMeasure₂Cost Φ s j v _ H.bounded (H.pos' j))
    (orders H.bounded (H.pos' j)) (H.one j) (m.map (magnusAuxiliaryRingMap (τ j)))
  obtain ⟨w, hw, l⟩ := H.exists_limit hr
  have l : Tendsto (fun j => zoom j (𝒞.cost Φ s j v (e j)) m) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => by simp [zoom, eq]
  refine ⟨w, hw, l, le_on_closure (f := fun w : MatFun (Lam A s) => w m) (fun w' ⟨r, hr, l'⟩ => ?_)
    (continuous_at m).continuousOn continuousOn_const⟩
  exact le_of_tendsto_of_tendsto' (((continuous_at m).tendsto w').comp l') l fun j => zoom_mono j (hr j).2 m

theorem isVolume_of_limit {w} (hw : w ∈ limits s 𝒞 Φ v e) : IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w := by
  obtain ⟨r, hr, l⟩ := hw
  have L {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} (h : Full m) :
      Tendsto (fun j => (r j (m.map (magnusAuxiliaryRingMap (τ j))) - Fintype.card ι) / τ j) (hyperfilter ℕ) (𝓝 (w m)) :=
    (((continuous_at m).tendsto w).comp l).congr fun j => zoom_eq h ..
  have rows {ι κ : Type} [Fintype ι] [Fintype κ] {m : Matrix ι κ (Lam A s)} (h : Full m) (d : ι → ℝ)
      (hd : ∀ i, 0 ≤ d i) : w m - w (.of fun i k => shift A s (d i) * m i k) = ∑ i, d i := by
    classical
    obtain ⟨B, -, hB⟩ := H.gates_le
    obtain ⟨c, hc⟩ := H.between h
    have b (j) := ((hr j).1.bounds (hc j) (d := fun i => τ j * d i) fun i => mul_nonneg (τ_pos j).le (hd i)).2
    have eq (j) : (of fun i k => shift A s (d i) * m i k).map (magnusAuxiliaryRingMap (τ j)) =
      of fun i k => shift A s (τ j * d i) * m.map (magnusAuxiliaryRingMap (τ j)) i k := Matrix.ext (by simp)
    have S := tendsto_finsetSum .univ fun i _ => tendsto_slope (d i)
    have l1 := (tendsto_τ.mul_const c).neg.rexp.mul S
    have l2 := ((tendsto_τ.mul_const c).rexp.mul ((tendsto_τ.const_mul B).const_add 1)).mul S
    simp only [zero_mul, mul_zero, add_zero, neg_zero, Real.exp_zero, one_mul, ← Finset.sum_div,
      ← mul_div_assoc] at l1 l2
    refine tendsto_nhds_unique ((L h).sub (L (full_rows h d)))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun j => ?_) fun j => ?_) <;>
      simp only [← sub_div, sub_sub_sub_cancel_right, eq] <;> refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
    · exact (b j).1
    · refine (b j).2.trans ?_
      gcongr
      · exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (τ_pos j).le (hd i)
      · exact hB j _ (hr j)
  refine ⟨?_, fun f m c hf h h' => ?_, fun m a ha h h' => ?_, fun a x b ha hb h => ?_, fun a b ha hb => ?_,
    fun d m h => ?_⟩
  · exact tendsto_nhds_unique (L full_one) (by simp [(hr _).1.one])
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [Matrix.map_mul, c]
    exact sub_le_sub_right ((hr j).1.left _ _ fun _ _ => magnification_mem_int (H.small j) (hf _ _)) _
  · refine le_of_tendsto_of_tendsto' (L h') (L h) fun j => div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [Matrix.map_mul]
    exact sub_le_sub_right ((hr j).1.right _ _ fun _ _ => magnification_mem_intLoc (H.small j) (ha _ _)) _
  · refine le_of_tendsto_of_tendsto' ((L ha).add (L hb)) (L h) fun j => ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
    rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    grw [← (hr j).1.tri]; simp; linarith
  · refine tendsto_nhds_unique (L (full_add ha hb)) (((L ha).add (L hb)).congr fun j => ?_)
    simp [fromBlocks_map, (hr j).1.add]; ring
  · obtain ⟨c, c0, hc⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (-d i))).exists
    have h1 := rows h (fun i => c + d i) fun i => by linarith [hc i]
    have h2 := rows (full_rows h d) (fun _ => c) fun _ => c0
    simp only [of_apply, ← mul_assoc, ← shift_add] at h2
    rw [Finset.sum_add_distrib] at h1; linarith

theorem isVolume {w} (hw : w ∈ volumes s 𝒞 Φ v e) : IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w := by
  have key {p : MatFun (Lam A s) → Prop} (c : IsClosed {w | p w})
      (h : ∀ w, IsVolume (Φ.int s v ε) (Φ.intLoc s v ε) w → p w) : p w :=
    closure_minimal (fun w hw => h w (H.isVolume_of_limit hw)) c hw
  exact ⟨key (isClosed_eq (continuous_at _) continuous_const) fun _ h => h.one,
    fun f m a b c d => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.left f m a b c d,
    fun f m a b c => key (isClosed_le (continuous_at _) (continuous_at _)) fun _ h => h.right f m a b c,
    fun f x m a b c => key (isClosed_le ((continuous_at _).add (continuous_at _)) (continuous_at _))
      fun _ h => h.tri f x m a b c,
    fun f m a b => key (isClosed_eq (continuous_at _) ((continuous_at _).add (continuous_at _))) fun _ h => h.add f m a b,
    fun d m a => key (isClosed_eq (continuous_at _) ((continuous_at _).sub continuous_const)) fun _ h => h.rows d m a⟩

end Scales
end GaussianFoundations.Cube.CubeVolumes
end
end

-- Cube/Centre/ShortLattices.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Matrix GaussianFoundations.Cost CubeVolumes Space.Order
open scoped symmDiff

section
variable {Λ V κ : Type} [Ring Λ] [AddCommGroup V] [Module Λ V]

def box (X : κ → AddSubgroup V) : AddSubgroup (κ → V) := .pi .univ X
@[simp] theorem mem_box {X : κ → AddSubgroup V} {x} : x ∈ box X ↔ ∀ k, x k ∈ X k := by simp [box, AddSubgroup.mem_pi]

def mulBy (r : Λ) (X : AddSubgroup V) : AddSubgroup V := X.map (DistribSMul.toAddMonoidHom V r)
theorem mem_mulBy {r : Λ} {X : AddSubgroup V} {y} : y ∈ mulBy r X ↔ ∃ x ∈ X, r • x = y := .rfl
@[simp] theorem mulBy_mulBy (r r' : Λ) (X : AddSubgroup V) : mulBy r (mulBy r' X) = mulBy (r * r') X := by ext; simp [mem_mulBy, mul_smul]
@[simp] theorem mulBy_one (X : AddSubgroup V) : mulBy (1 : Λ) X = X := by ext; simp [mem_mulBy]
@[simp] theorem mulBy_sup (r : Λ) (X Y : AddSubgroup V) : mulBy r (X ⊔ Y) = mulBy r X ⊔ mulBy r Y := AddSubgroup.map_sup ..
theorem mulBy_inf (r : Λ) (X Y : AddSubgroup V) : mulBy r (X ⊓ Y) ≤ mulBy r X ⊓ mulBy r Y := AddSubgroup.map_inf_le ..
theorem mulBy_mono (r : Λ) {X Y : AddSubgroup V} (h : X ≤ Y) : mulBy r X ≤ mulBy r Y := AddSubgroup.map_mono h

theorem box_inf (X Y : κ → AddSubgroup V) : (box fun k => X k ⊓ Y k) = box X ⊓ box Y := by ext; simp [forall_and]
theorem box_sup (X Y : κ → AddSubgroup V) : (box fun k => X k ⊔ Y k) = box X ⊔ box Y := by
  ext; simp [AddSubgroup.mem_sup, Classical.skolem, forall_and, funext_iff]
theorem box_mulBy [Fintype κ] [DecidableEq κ] (r : Λ) (X : κ → AddSubgroup V) :
    (box fun k => mulBy r (X k)) = (box X).map (act (r • (1 : Matrix κ κ Λ))) := by
  ext; simp [mem_mulBy, Classical.skolem, forall_and, funext_iff]

def incl (Λ : Type) [Ring Λ] [DecidableEq κ] (k : κ) : Matrix κ Unit Λ := .of fun i _ => if i = k then 1 else 0
theorem act_incl [DecidableEq κ] (k : κ) (x : Unit → V) : act (incl Λ k) x = Pi.single k (x ()) := by
  ext; simp [act_apply, incl, Pi.single_apply]
theorem comap_incl [DecidableEq κ] (k : κ) (X : κ → AddSubgroup V) : (box X).comap (act (incl Λ k)) = box fun _ => X k := by
  ext; simp only [AddSubgroup.mem_comap, act_incl, box, AddSubgroup.single_mem_pi]; simp [AddSubgroup.mem_pi, Unique.forall_iff]

theorem box_le [Fintype κ] [DecidableEq κ] {X : κ → AddSubgroup V} {Y} : box X ≤ Y ↔ ∀ k, (box fun _ => X k).map (act (incl Λ k)) ≤ Y :=
  ⟨fun h k => (AddSubgroup.map_le_iff_le_comap.2 (comap_incl ..).ge).trans h, fun h x hx =>
    Finset.univ_sum_single x ▸ sum_mem fun k _ => h k ⟨fun _ => x k, by simp [mem_box.1 hx], act_incl ..⟩⟩

end

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Volumes s Φ v C D}

structure IsShort (X : Spot Φ → AddSubgroup (Univ (Lam A s))) : Prop where
  df : Def (Spot.order s) (shorts A s) fun ω => box fun _ : Unit => X ω
  thick (ω : Spot Φ) : ∀ᶠ e in atTop, mulBy (shift A s e) (ω.order s).unit ≤ X ω
  stable (ω : Spot Φ) (a e) : Φ.Small ω.w a (e / ω.ε) → mulBy (term a 1 e : Lam A s) (X ω) ≤ X ω

theorem IsShort.tw {X : Spot Φ → AddSubgroup (Univ (Lam A s))} (h : IsShort X) (c : ℝ) : IsShort fun ω => mulBy (shift A s c) (X ω) where
  df := by simpa only [box_mulBy] using h.df.map (f := shift A s c • 1) (by simp [shift, term_short])
  thick ω := ((tendsto_atTop_add_const_left _ (-c) tendsto_id).eventually (h.thick ω)).mono fun e h => by
    simpa [← shift_add] using mulBy_mono (shift A s c) h
  stable ω a e k := by simpa [shift, add_comm] using mulBy_mono (shift A s c) (h.stable ω a e k)

def Lat (_ : Volumes s Φ v C D) : Type := {X : Spot Φ → AddSubgroup (Univ (Lam A s)) // IsShort X}

instance : Lattice (Lat G) :=
  Subtype.lattice
    (fun X Y h h' => ⟨by simpa only [Pi.sup_apply, box_sup] using h.df.sup h'.df, fun ω => (h.thick ω).mono fun _ => le_sup_of_le_left,
      fun ω a e k => (mulBy_sup ..).le.trans (sup_le_sup (h.stable ω a e k) (h'.stable ω a e k))⟩)
    fun X Y h h' => ⟨by
      simpa only [Pi.inf_apply, box_inf] using h.df.inf h'.df fun ω =>
        let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (h'.thick ω)).exists
        ⟨_, ⟨e, h0, rfl⟩, fun y hy => mem_box.2 fun k => l ⟨_, hy k, rfl⟩⟩,
      fun ω => ((h.thick ω).and (h'.thick ω)).mono fun _ => le_inf_iff.2,
      fun ω a e k => (mulBy_inf ..).trans (inf_le_inf (h.stable ω a e k) (h'.stable ω a e k))⟩

namespace Lat

def on (X : Lat G) (ω : Spot Φ) : AddSubgroup (Univ (Lam A s)) := X.1 ω
theorem is (X : Lat G) : IsShort X.on := X.2
theorem ext {X Y : Lat G} (h : ∀ ω, X.on ω = Y.on ω) : X = Y := Subtype.ext (funext h)
theorem le_def {X Y : Lat G} : X ≤ Y ↔ ∀ ω, X.on ω ≤ Y.on ω := .rfl
@[simp] theorem on_sup (X Y : Lat G) (ω) : (X ⊔ Y).on ω = X.on ω ⊔ Y.on ω := rfl
@[simp] theorem on_inf (X Y : Lat G) (ω) : (X ⊓ Y).on ω = X.on ω ⊓ Y.on ω := rfl

abbrev sum (X : κ → Lat G) (ω : Spot Φ) := box fun k => (X k).on ω

theorem def_sum (X : κ → Lat G) : Def (Spot.order s) (shorts A s) (sum X) := by
  classical
  convert Def.finsetSup .univ fun k => (X k).is.df.map (f := incl (Lam A s) k) fun i _ => Def.one_mem i k with ω
  exact eq_of_forall_ge_iff fun Y => by simp [box_le (Λ := Lam A s) (Y := Y)]

theorem isLat (X : κ → Lat G) (ω : Spot Φ) : (ω.order s).IsLat (sum X ω) :=
  let ⟨e, h0, l⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k => (X k).is.thick ω)).exists
  ⟨(def_sum X).one ω, _, ⟨e, h0, rfl⟩, fun _ hy => mem_box.2 fun k => l k ⟨_, hy k, rfl⟩⟩

def twist (c : ℝ) (X : Lat G) : Lat G := ⟨_, X.is.tw c⟩
theorem on_twist (c : ℝ) (X : Lat G) (ω) : (twist c X).on ω = mulBy (shift A s c) (X.on ω) := rfl

instance : Building (Lat G) where
  vl X := (Model.base G).measure.vol (sum (fun _ : Unit => X) (Model.base G).spot)
  tw := twist
  volume_mono₂ h := Measure.vol_mono _ (isLat ..) (isLat ..) fun _ hx => mem_box.2 fun k => h _ (mem_box.1 hx k)
  volume_modular X Y := by simpa only [sum, on_sup, on_inf, box_sup, box_inf] using Measure.vol_modular _ (isLat ..) (isLat ..)
  volume_twist₂ a X := by
    have := (isLat (fun _ : Unit => twist a X) (Model.base G).spot).thick
    simp only [sum, on_twist, box_mulBy] at this ⊢
    rw [Model.vol_shift _ (isLat ..) a this]; simp
  tw_zero X := ext (by simp [on_twist])
  tw_tw a b X := ext (by simp [on_twist, shift_add])
  tw_mono {a b X Y} h l := le_def.2 fun ω => by
    simpa [on_twist, shift] using mulBy_mono (shift A s b)
      ((X.is.stable ω 1 (a - b) (small_one (div_nonneg (sub_nonneg.2 h) ω.pos.le))).trans (le_def.1 l ω))

@[simp] theorem on_tw (c : ℝ) (X : Lat G) (ω) : (tw c X).on ω = mulBy (shift A s c) (X.on ω) := rfl

theorem mem_tw {c : ℝ} {X : Lat G} {ω x} : x ∈ (tw c X).on ω ↔ shift A s (-c) • x ∈ X.on ω :=
  mem_mulBy.trans ⟨by rintro ⟨x, h, rfl⟩; simpa [smul_smul, ← shift_add] using h, fun h => ⟨_, h, by simp [smul_smul, ← shift_add]⟩⟩

theorem vol_one (ω : Model G) (X : Lat G) : ω.measure.vol (sum (fun _ : Unit => X) ω.spot) = vl X :=
  ω.vol_short (def_sum _) fun ω => (isLat _ ω).thick

theorem vol_sum (ω : Model G) {X Y : κ → Lat G} (h : Y ≤ X) :
    ω.measure.vol (sum X ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k, (vl (X k) - vl (Y k)) := by
  classical
  suffices ∀ t : Finset κ, ω.measure.vol (sum (t.piecewise X Y) ω.spot) = ω.measure.vol (sum Y ω.spot) + ∑ k ∈ t, (vl (X k) - vl (Y k)) by
    simpa using this .univ
  intro t; induction t using Finset.induction with
  | empty => simp
  | insert k t hk ih =>
    have e := ω.measure.vol_exact (isLat (fun _ => X k) _) (isLat (t.piecewise X Y) _) (incl _ k)
    rw [comap_incl, ← box_inf] at e
    simp only [t.piecewise_eq_of_notMem _ _ hk, inf_eq_right.2 (le_def.1 (h k) ω.spot)] at e
    rw [vol_one, vol_one] at e
    have : sum ((insert k t).piecewise X Y) ω.spot = (sum (fun _ => X k) ω.spot).map (act (incl (Lam A s) k)) ⊔ sum (t.piecewise X Y) ω.spot := by
      refine eq_of_forall_ge_iff fun Z => ?_
      have l := AddSubgroup.map_mono (f := act (incl (Lam A s) k)) (show sum (fun _ => Y k) ω.spot ≤ sum (fun _ => X k) ω.spot from
        fun _ hx => mem_box.2 fun i => h k _ (mem_box.1 hx i))
      rw [sup_le_iff, box_le (Λ := Lam A s), box_le (Λ := Lam A s)]
      refine ⟨fun g => ⟨by simpa using g k, fun i => ?_⟩, fun g i => ?_⟩ <;> obtain rfl | n := eq_or_ne i k
      · simpa [hk] using l.trans (by simpa using g i)
      · simpa [n] using g i
      · simpa using g.1
      · simpa [n] using g.2 i
    rw [this, Finset.sum_insert hk]; linarith [e (isLat ..).thick]

theorem latticeVolume_eq_of_gate {X Y : Lat G} (γ : Gam s) (h : ∀ ω, Y.on ω = mulBy (term 1 γ 0 : Lam A s) (X.on ω)) : vl Y = vl X := by
  have k {X Y : Lat G} γ (h : ∀ ω, Y.on ω = mulBy (term 1 γ 0 : Lam A s) (X.on ω)) : vl Y ≤ vl X := by
    have := (isLat (fun _ : Unit => Y) (Model.base G).spot).thick
    simp only [← vol_one (.base G), sum, h, box_mulBy] at this ⊢
    exact Model.vol_map_le _ (isLat ..) (by simpa using (orders (Model.base G).bounded (Model.base G).pos).gate γ) this
  exact (k γ h).antisymm (k γ⁻¹ (by simp [h]))

theorem span_mergeRow (ω : Spot Φ) (Z : Finset s) (a : ℝ) : (ω.order s).span (mergeRow A Z a) =
    box fun _ => mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit := by
  ext y; simp only [mem_span, mem_box, AddSubgroup.mem_sup, mem_mulBy]; constructor
  · rintro ⟨x, h, rfl⟩ _; exact ⟨_, ⟨_, h true, rfl⟩, _, h false, by simp [act_apply, mergeRow]⟩
  · intro h; obtain ⟨_, ⟨x, h, rfl⟩, x', h', e⟩ := h ()
    exact ⟨fun b => if b then x else x', by simp [h, h'], by ext; simp [act_apply, mergeRow, e]⟩

variable (G) in
def merge (Z : Finset s) (a : ℝ) : Lat G :=
  ⟨fun ω => mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit, by
    have u (ω : Spot Φ) {r} (h : r ∈ (ω.order s).O) : mulBy r (ω.order s).unit ≤ (ω.order s).unit := by
      rintro _ ⟨x, hx, rfl⟩; exact Order.smul_mem _ h hx
    refine ⟨by simpa only [span_mergeRow] using Def.span (o := Spot.order (Φ := Φ) s) (f := mergeRow A Z a) (by simp [mergeRow, term_short]),
      fun ω => (eventually_ge_atTop 0).mono fun e h => le_sup_of_le_right (u ω ((orders ω.bounded ω.pos).shift h)), fun ω b e h => ?_⟩
    have := u ω (r := term b 1 e) (Subring.subset_closure ⟨b, 1, 1, e, h, by simp⟩)
    exact (mulBy_sup ..).le.trans (sup_le_sup (by simpa [add_comm] using mulBy_mono (term 1 (swap Z) a : Lam A s) this) this)⟩

@[simp] theorem on_merge (Z : Finset s) (a ω) :
    (merge G Z a).on ω = mulBy (term 1 (swap Z) a : Lam A s) (ω.order s).unit ⊔ (ω.order s).unit := rfl

theorem latticeVolume_merge (Z : Finset s) (a : ℝ) : vl (merge G Z a) = G.vol (mergeRow A Z a) := by
  simp only [← vol_one (.base G), sum, on_merge, ← span_mergeRow]
  exact Measure.vol_span _ ((Spot.open_iff _).2 (full_mergeRow ..))

theorem vl_merge_empty : vl (merge G ∅ 0) = 0 := by
  rw [← vol_one (.base G), show sum _ _ = ((Model.base G).spot.order s).span (1 : Matrix Unit Unit (Lam A s)) by ext; simp [mem_span]]
  exact (Measure.vol_span _ ((Spot.open_iff _).2 full_one)).trans G.isVolume.one

theorem unit_le (Z : Finset s) (a : ℝ) : merge G ∅ 0 ≤ merge G Z a := le_def.2 (by simp)
theorem latticeVolume_merge_nonneg (Z : Finset s) (a : ℝ) : 0 ≤ vl (merge G Z a) := vl_merge_empty.ge.trans (volume_mono₂ (unit_le Z a))

theorem line_anti (ω : Spot Φ) (γ : Gam s) {a b : ℝ} (h : a ≤ b) :
    mulBy (term 1 γ b : Lam A s) (ω.order s).unit ≤ mulBy (term 1 γ a : Lam A s) (ω.order s).unit := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, Order.smul_mem _ ((orders ω.bounded ω.pos).shift (sub_nonneg.2 h)) hx, by simp [smul_smul, shift]⟩

theorem merge_anti (Z : Finset s) : Antitone (merge G Z) := fun _ _ h ω => sup_le_sup_right (line_anti ω _ h) _

variable (G) in
def corner (Z : Finset s) (e : ℝ) : Lat G := tw e (merge G Z (-e))

@[simp] theorem on_corner (Z : Finset s) (e ω) : (corner G Z e).on ω =
    mulBy (term 1 (swap Z) 0 : Lam A s) (ω.order s).unit ⊔ mulBy (term 1 1 e : Lam A s) (ω.order s).unit := by simp [corner, shift]

theorem latticeVolume_corner (Z : Finset s) (e : ℝ) : vl (corner G Z e) = vl (merge G Z e) := latticeVolume_eq_of_gate (swap Z) (by simp [swap_mul, sup_comm])

theorem ex_corner_le (Z : Finset s) (e e' : ℝ) : ex (corner G Z e) (corner G Z e') ≤ vl (merge G Z e) := by
  have m : Antitone (corner G Z) := fun _ _ h => le_def.2 fun ω => by simpa only [on_corner] using sup_le_sup_left (line_anti ω _ h) _
  obtain h | h := le_total e e'
  · simp [ex, m h, latticeVolume_corner, latticeVolume_merge_nonneg]
  · simp [ex_of_le (m h), latticeVolume_merge_nonneg]

theorem tendsto_corner (t : ∀ Z, Tendsto (fun e => vl (merge G Z e)) atTop (𝓝 0)) (Z Z' : Finset s) (a : ℝ) :
    Tendsto (fun e => ex (tw a (corner G Z e)) (corner G Z' e)) atTop (𝓝 (vl (merge G (Z ∆ Z') a))) := by
  have k e : vl (tw a (corner G Z e) ⊔ corner G Z' e) = vl (merge G (Z ∆ Z') a ⊔ merge G Z' (a + e) ⊔ merge G Z' e) :=
    latticeVolume_eq_of_gate (swap Z') fun ω => by simp [swap_mul, symmDiff_comm Z Z']; ac_rfl
  simp only [ex, k, latticeVolume_corner]; rw [← sub_zero (vl (merge G _ a))]
  refine .sub (tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun e => vl (merge G (Z ∆ Z') a) + (vl (merge G Z' (a + e)) + vl (merge G Z' e)))
    tendsto_const_nhds ?_ (fun e => volume_mono₂ (by order)) fun e => ?_) (t Z')
  · simpa using (((t Z').comp (tendsto_atTop_add_const_left _ a tendsto_id)).add (t Z')).const_add (vl (merge G (Z ∆ Z') a))
  · dsimp only
    linarith [vl_merge_empty (G := G), latticeVolume_add_le_of_le_sup_inf (merge G (Z ∆ Z') a) (merge G Z' (a + e)) le_rfl (le_inf (unit_le _ _) (unit_le _ _)),
      latticeVolume_add_le_of_le_sup_inf (merge G (Z ∆ Z') a ⊔ merge G Z' (a + e)) (merge G Z' e) le_rfl (le_inf (le_sup_of_le_left (unit_le _ _)) (unit_le _ _))]

def Maps (γ : Gam s) (X Y : Lat G) : Prop := ∀ ω, mulBy (term 1 γ 0 : Lam A s) (X.on ω) ≤ Y.on ω

variable {γ : Gam s} {X Y X' Y' : Lat G}

theorem Maps.sup (h : Maps γ X Y) (h' : Maps γ X' Y') : Maps γ (X ⊔ X') (Y ⊔ Y') := fun ω => (mulBy_sup ..).le.trans (sup_le_sup (h ω) (h' ω))
theorem Maps.inf (h : Maps γ X Y) (h' : Maps γ X' Y') : Maps γ (X ⊓ X') (Y ⊓ Y') := fun ω => (mulBy_inf ..).trans (inf_le_inf (h ω) (h' ω))
theorem Maps.tw (h : Maps γ X Y) (c : ℝ) : Maps γ (tw c X) (tw c Y) := fun ω => by simpa [shift] using mulBy_mono (shift A s c) (h ω)

theorem Maps.mid (h : Maps γ X X) (h' : Maps γ Y Y) : ∀ n, Maps γ (mid X Y n) (mid X Y n)
  | 0 => h.inf h'
  | n + 1 => (h.mid h' n).sup ((h.tw _).inf (h'.tw _))

theorem maps_corner {Z Z' : Finset s} (h : γ * swap Z = swap Z' * γ) (l : ∃ g g', γ = loc g g') (e : ℝ) : Maps γ (corner G Z e) (corner G Z' e) := by
  intro ω
  obtain ⟨g, g', l⟩ := l
  have u : mulBy (term 1 γ 0 : Lam A s) (ω.order s).unit ≤ (ω.order s).unit := by
    rintro _ ⟨x, hx, rfl⟩; exact Order.smul_mem _ (l ▸ (orders ω.bounded ω.pos).loc g g') hx
  rw [on_corner, on_corner, mulBy_sup]
  exact sup_le_sup (by simpa [h] using mulBy_mono (term 1 (swap Z') 0 : Lam A s) u) (by simpa using mulBy_mono (term 1 1 e : Lam A s) u)

variable (G) in
theorem exists_cube [Fintype s] (t : ∀ Z, Tendsto (fun e => vl (merge G Z e)) atTop (𝓝 0)) :
    ∃ (Q : Finset s → Lim (Lat G)) (M : Lim (Lat G)), (∀ Z Z' a, ex (tw a (Q Z)) (Q Z') = G.vol (mergeRow A (Z ∆ Z') a)) ∧
      IsMid (Q ∅) (Q .univ) M ∧ (∀ g n, Maps (loc g g) (M.1 n) (M.1 n)) ∧
      ∀ g Z Z' n, loc g g * swap Z = swap Z' * loc g g → Maps (loc g g) ((Q Z).1 n) ((Q Z').1 n) := by
  have (n : ℕ) : ∃ e : ℝ, n ≤ e ∧ ∀ Z, (n + 1) * vl (merge G Z e) ≤ 1 / (n + 1) :=
    ((eventually_ge_atTop _).and (eventually_all.2 fun Z => ((t Z).const_mul _).eventually_le_const (by rw [mul_zero]; positivity))).exists
  choose e h1 h2 using this
  have te : Tendsto e 𝒩 atTop := (tendsto_atTop_mono h1 tendsto_natCast_atTop_atTop).mono_left 𝒩_le
  have v1 {f : ℕ → ℝ} (h : Tendsto f 𝒩 (𝓝 0)) : Vanishes fun n _ => f n := h.comp (tendsto_fst.mono_left curry_le_prod)
  have v2 {f : ℕ → ℝ} (h : Tendsto f 𝒩 (𝓝 0)) : Vanishes fun _ m => f m := h.comp (tendsto_snd.mono_left curry_le_prod)
  have c Z : IsCau fun n => corner G Z (e n) := by
    constructor
    refine ((v1 ((t Z).comp te)).add (v2 ((t Z).comp te))).of_le (fun n m => gap_nonneg _ _) fun n m => ?_
    exact add_le_add (ex_corner_le Z _ _) (ex_corner_le Z _ _)
  let Q Z : Lim (Lat G) := ⟨_, c Z⟩
  have f Z : Vanishes fun n m => (n + 1) * ex (corner G Z (e n)) (corner G Z (e m)) := by
    refine (v1 (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le)).of_le (fun n m => ?_) fun n m => ?_
    · exact mul_nonneg (by positivity) (ex_nonneg _ _)
    · exact (mul_le_mul_of_nonneg_left (ex_corner_le Z _ _) (by positivity)).trans (h2 n Z)
  obtain ⟨M, m, hM⟩ := exists_mid (Q ∅) (Q .univ) (f _) (f _)
  refine ⟨Q, M, fun Z Z' a => ?_, m, fun g n => ?_, fun g Z Z' n h => maps_corner h ⟨g, g, rfl⟩ _⟩
  · exact (tendsto_nhds_unique (tendsto_ex (tw a (Q Z)) (Q Z')) ((tendsto_corner t Z Z' a).comp te)).trans (latticeVolume_merge ..)
  · rw [hM]
    exact .mid (maps_corner (by simp) ⟨g, g, rfl⟩ _)
      (maps_corner (Subtype.ext (Equiv.ext fun x => by simp [loc, Cost.swap, swapPerm])) ⟨g, g, rfl⟩ _) n

end Lat
end GaussianFoundations.Cube.Space
end
end

-- Cube/Centre/LocalLength.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Matrix GaussianFoundations.Cost CubeVolumes Space.Order Space.Lat

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι ι' ι'' ι₃ κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] [Fintype ι₃] [Fintype κ] [Fintype κ'] {G : Volumes s Φ v C D}

def Local (m : Matrix ι κ (Lam A s)) : Prop := ∀ i k, m i k ∈ locals A s

variable {m : Matrix ι κ (Lam A s)} {n : Matrix ι' κ (Lam A s)}

theorem Local.shift (h : Local m) (e : ℝ) : Local (shift A s e • m) := fun i k => mul_mem (shift_local e) (h i k)
theorem Local.one [DecidableEq κ] : Local (1 : Matrix κ κ (Lam A s)) := Def.one_mem
theorem Local.rows (h : Local m) (h' : Local n) : Local (fromRows m n) := Sum.rec h h'

theorem Lat.shift_mem {X : Lat G} {ω x} {a b : ℝ} (h : shift A s a • x ∈ X.on ω) (l : a ≤ b) : shift A s b • x ∈ X.on ω := by
  rw [← neg_neg a] at h; rw [← neg_neg b]; exact mem_tw.1 (tw_anti X (neg_le_neg l) ω (mem_tw.2 h))

namespace Model
variable (ω : Model G) {X X' : κ → Lat G} {Y Y' : Lat G}

def len (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) : ℝ :=
  ω.measure.vol ((sum X ω.spot).map (act m) ⊔ sum (fun _ => Y) ω.spot) - ω.measure.vol (sum (fun _ : ι => Y) ω.spot)

def kept (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) := sum X ω.spot ⊓ (sum (fun _ => Y) ω.spot).comap (act m)

@[simp] theorem mem_kept {x} : x ∈ ω.kept m X Y ↔ (∀ k, x k ∈ (X k).on ω.spot) ∧ ∀ i, act m x i ∈ Y.on ω.spot := by simp [kept]

theorem isLat_kept (h : Local m) : (ω.spot.order s).IsLat (ω.kept m X Y) := (isLat ..).pull (isLat ..) (ω.spot.clear h)

theorem len_eq (h : Local m) : ω.len m X Y = ω.measure.vol (sum X ω.spot) - ω.measure.vol (ω.kept m X Y) := by
  unfold len kept; linarith [ω.measure.vol_exact (isLat X _) (isLat (fun _ => Y) _) m (ω.isLat_kept h).thick]

theorem len_nonneg : 0 ≤ ω.len m X Y := sub_nonneg.2 (ω.measure.vol_mono (isLat ..) ((isLat ..).push (isLat ..) m) le_sup_right)

theorem len_mono (h : Local m) (h' : Local n) (l : ω.kept n X Y ≤ ω.kept m X Y) : ω.len m X Y ≤ ω.len n X Y := by
  rw [ω.len_eq h, ω.len_eq h']; exact sub_le_sub_left (ω.measure.vol_mono (ω.isLat_kept h') (ω.isLat_kept h) l) _

theorem len_submod {m' : Matrix ι'' κ (Lam A s)} (h : Local m) (h' : Local m') (hn : Local n) :
    ω.len (fromRows m (fromRows m' n)) X Y + ω.len n X Y ≤ ω.len (fromRows m n) X Y + ω.len (fromRows m' n) X Y := by
  have a := ω.isLat_kept (X := X) (Y := Y) (h.rows hn); have b := ω.isLat_kept (X := X) (Y := Y) (h'.rows hn)
  rw [ω.len_eq (h.rows (h'.rows hn)), ω.len_eq hn, ω.len_eq (h.rows hn), ω.len_eq (h'.rows hn)]
  linarith [ω.measure.vol_modular a b,
    ω.measure.vol_mono (a.sup b) (ω.isLat_kept (X := X) (Y := Y) hn) (sup_le (fun x => by simp +contextual) fun x => by simp +contextual),
    ω.measure.vol_mono (a.inf b) (ω.isLat_kept (X := X) (Y := Y) (h.rows (h'.rows hn))) fun x => by simp +contextual]

theorem len_sub_le {m' : Matrix ι'' κ' (Lam A s)} {n' : Matrix ι₃ κ' (Lam A s)} {X' : κ' → Lat G} (hm : Local m) (hn : Local n)
    (hm' : Local m') (hn' : Local n') {a : Matrix κ κ' (Lam A s)} (ha : Local a) (l : ω.kept m X Y ≤ ω.kept n X Y)
    (h : ∀ x ∈ ω.kept n' X' Y, act a x ∈ ω.kept n X Y ∧ (act a x ∈ ω.kept m X Y → x ∈ ω.kept m' X' Y)) :
    ω.len m' X' Y - ω.len n' X' Y ≤ ω.len m X Y - ω.len n X Y := by
  have p := ω.isLat_kept (X := X') (Y := Y) hn'; have q := ω.isLat_kept (X := X) (Y := Y) hm
  have r := p.pull q (ω.spot.clear ha)
  rw [ω.len_eq hm, ω.len_eq hn, ω.len_eq hm', ω.len_eq hn']
  linarith [ω.measure.vol_exact p q a r.thick, ω.measure.vol_mono r (ω.isLat_kept hm') fun x hx => (h x hx.1).2 hx.2,
    ω.measure.vol_mono (p.push q a) (ω.isLat_kept hn) (sup_le (AddSubgroup.map_le_iff_le_comap.2 fun x hx => (h x hx).1) l)]

theorem len_shift_le [DecidableEq κ] (h : ∀ k, X k ≤ Y) {b : ℝ} (hb : 0 ≤ b) :
    ω.len (shift A s (-b) • (1 : Matrix κ κ (Lam A s))) X Y ≤ Fintype.card κ * b := by
  have l := le_tw Y (neg_nonpos.2 hb)
  refine sub_le_iff_le_add'.2 ((ω.measure.vol_mono ((isLat ..).push (isLat ..) _) (isLat (fun _ => tw (-b) Y) _) ?_).trans ?_)
  · rw [← box_mulBy, ← box_sup]
    exact fun x hx => mem_box.2 fun k => sup_le (tw_mono le_rfl (h k)) l ω.spot (mem_box.1 hx k)
  · rw [vol_sum ω (Y := fun _ => Y) fun _ => l]; simp [mul_add]

theorem convex_len (h : Local m) : ConvexOn ℝ .univ fun b => ω.len (shift A s (-b) • m) X Y := by
  classical
  have k {a b : ℝ} (l : a ≤ b) : ω.kept (shift A s (-b) • m) X Y ≤ ω.kept (shift A s (-a) • m) X Y := fun x => by
    simp only [mem_kept, act_smul, Pi.smul_apply]; exact .imp_right fun h i => shift_mem (h i) (neg_le_neg l)
  refine convex_of_increments (fun a b l => ω.len_mono (h.shift _) (h.shift _) (k l)) fun a b e l he => ?_
  refine ω.len_sub_le (h.shift _) (h.shift _) (h.shift _) (h.shift _) (Local.one.shift (b - a)) (k (by linarith)) fun x => ?_
  simp only [mem_kept, act_smul, act_one, act_central fun x => (shift_comm (A := A) (s := s) (b - a) x).symm, Pi.smul_apply, smul_smul, ← shift_add]
  exact fun h => ⟨⟨fun k => shift_mem (a := 0) (by simpa using h.1 k) (by linarith), fun i => shift_mem (h.2 i) (by linarith)⟩,
    fun g => ⟨h.1, fun i => shift_mem (g.2 i) (by linarith)⟩⟩

theorem abs_len_sub (h : Local m) (X X' : κ → Lat G) (Y Y' : Lat G) :
    |ω.len m X Y - ω.len m X' Y'| ≤ ∑ k, gap (X k) (X' k) + ∑ _ : ι, gap Y Y' := by
  have k (X X' : κ → Lat G) (Y Y' : Lat G) : ω.len m X Y - ω.len m X' Y' ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y := by
    have h1 := ω.measure.vol_mono (ω.isLat_kept (X := X ⊓ X') (Y := Y' ⊓ Y) h) (ω.isLat_kept (X := X) (Y := Y) h) fun x => by simp +contextual
    have h2 := ω.measure.vol_mono ((isLat (X ⊓ X') ω.spot).push (isLat (fun _ => Y' ⊓ Y) _) m) ((isLat X' _).push (isLat (fun _ => Y') _) m)
      (sup_le_sup (AddSubgroup.map_mono fun x => by simp +contextual) fun x => by simp +contextual)
    have h3 := ω.len_eq (X := X ⊓ X') (Y := Y' ⊓ Y) h
    have h4 := vol_sum ω (inf_le_left : X ⊓ X' ≤ X)
    have h5 := vol_sum ω (X := fun _ : ι => Y') (Y := fun _ => Y' ⊓ Y) fun _ => inf_le_left
    rw [ω.len_eq h]; simp only [len, ex_eq, Pi.inf_apply] at *; linarith
  have p (X X' : κ → Lat G) (Y Y' : Lat G) : 0 ≤ ∑ k, ex (X k) (X' k) + ∑ _ : ι, ex Y' Y := add_nonneg (Finset.sum_nonneg fun _ _ => ex_nonneg ..) (Finset.sum_nonneg fun _ _ => ex_nonneg ..)
  simp only [gap, Finset.sum_add_distrib, abs_le]
  constructor <;> linarith [k X X' Y Y', k X' X Y' Y, p X X' Y Y', p X' X Y' Y]

theorem exists_matrix (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) :
    ∃ (μ ν : Type) (_ : Fintype μ) (_ : Fintype ν) (T : Matrix μ ν (Lam A s)) (c : ℝ), Full T ∧ ∀ ω : Model G, ω.len m X Y = ω.fn T - c := by
  obtain ⟨μ, ν, _, _, p, t, -, ht, h⟩ := def_sum X; obtain ⟨μ', ν', _, _, p', t', -, ht', h'⟩ := def_sum fun _ : ι => Y
  have o (ω : Spot Φ) := open_push (h ω).1 (open_rows.2 ⟨(h' ω).2 ▸ (isLat ..).thick, (h' ω).1⟩) m
  refine ⟨_, _, inferInstance, inferInstance, _, G.vol (fromBlocks t 0 0 t') + (base G).measure.vol (sum (fun _ : ι => Y) (base G).spot),
    (base G).spot.open_iff.1 (o _), fun ω => ?_⟩
  rw [len, ω.vol_short (def_sum fun _ : ι => Y) fun _ => (isLat ..).thick, (h _).2, (h' ω.spot).2, cut_push, Measure.vol_cut _ (o _), sub_sub,
    ← ω.short _ (ω.spot.open_iff.1 (open_rows.1 (o _)).2.open) (by simp [ht, ht'])]; rfl

def Len (m : Matrix ι κ (Lam A s)) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ℝ :=
  limUnder 𝒩 fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)

theorem vanishes (ι : Type) [Fintype ι] (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) + ∑ _ : ι, gap (Y.1 n) (Y.1 m) := by
  have k {κ : Type} [Fintype κ] (X : κ → Lim (Lat G)) : Vanishes fun n m => ∑ k, gap ((X k).1 n) ((X k).1 m) := by
    simpa [Vanishes] using tendsto_finsetSum .univ fun k _ => Lim.cauchy (X k)
  exact (k X).add (k fun _ : ι => Y)

theorem tendsto_len (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun n => ω.len m (fun k => (X k).1 n) (Y.1 n)) 𝒩 (𝓝 (ω.Len m X Y)) :=
  (vanishes ι X Y).tendsto fun _ _ => ω.abs_len_sub h ..

theorem uniform (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X' Y', ∀ ω : Model G, |ω.len m X' Y' - ω.Len m X Y| ≤ δ := by
  obtain ⟨n, hn⟩ := ((vanishes ι X Y).small hδ).exists
  exact ⟨fun k => (X k).1 n, Y.1 n, fun ω => le_of_tendsto ((ω.tendsto_len h X Y).const_sub _).abs (hn.mono fun _ l => (ω.abs_len_sub h ..).trans l.le)⟩

theorem convex_Len (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) : ConvexOn ℝ .univ fun b => ω.Len (shift A s (-b) • m) X Y :=
  ⟨convex_univ, fun _ hx _ hy a b ha hb e => le_of_tendsto_of_tendsto' (ω.tendsto_len (h.shift _) X Y)
    (((ω.tendsto_len (h.shift _) X Y).const_smul a).add ((ω.tendsto_len (h.shift _) X Y).const_smul b)) fun _ => (ω.convex_len h).2 hx hy ha hb e⟩

end Model

def eps (k : ℕ) : ℝ := 1 / (k + 1)

theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity
theorem tendsto_eps {b : ℝ} (hb : 0 < b) : Tendsto (fun k => eps k * b) 𝒩 (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨zero_mul b ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left 𝒩_le).mul_const b,
    .of_forall fun k => mul_pos (eps_pos k) hb⟩

namespace Model
variable (hc : Φ.Covers v)

variable (G) in
def place : Option P → ℕ → Model G
  | none, _ => base G
  | some p, k => ⟨v p, eps k, hc.bounded p, eps_pos k, G.volAt p _, G.isVolumeAt p _ (eps_pos k), fun m => G.short m p _ (eps_pos k)⟩

theorem len_defect (k : ℕ) (m : Matrix ι κ (Lam A s)) (X : κ → Lat G) (Y : Lat G) :
    ∑ p, ((base G).len m X Y - (place G hc (some p) k).len m X Y) ≤ 0 := by
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X Y
  simp only [e]; simpa [base, place] using G.le_mean T _ (eps_pos k) f

theorem tendsto_Len (p : Option P) (h : Local m) (X : κ → Lim (Lat G)) (Y : Lim (Lat G)) :
    Tendsto (fun k => (place G hc p k).Len m X Y) 𝒩 (𝓝 ((base G).Len m X Y)) := by
  obtain _ | p := p; · exact tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨X', Y', u⟩ := uniform h X Y (δ := δ / 3) (by positivity)
  obtain ⟨_, _, _, _, T, c, f, e⟩ := exists_matrix m X' Y'
  filter_upwards [Metric.tendsto_nhds.1 ((G.tendsto T p f).comp (tendsto_eps one_pos)) (δ / 3) (by positivity)] with k l
  have h1 := u (base G); have h2 := u (place G hc (some p) k)
  replace l : |(place G hc (some p) k).fn T - (base G).fn T| < δ / 3 := by simpa [place, base, Real.dist_eq] using l
  rw [e, abs_le] at h1 h2; rw [abs_lt] at l; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Model
end GaussianFoundations.Cube.Space
end
end

-- Cube/Centre/ConstantLengths.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Matrix GaussianFoundations.Cost CubeVolumes Space.Lat Model

def 𝒩₂ : Ultrafilter (ℕ × ℕ) := 𝒩.bind fun k => 𝒩.map (k, ·)

theorem tendsto_twice {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ} (h : ∀ k, Tendsto (f k) 𝒩 (𝓝 (g k))) (h' : Tendsto g 𝒩 (𝓝 x)) :
    Tendsto (fun i : ℕ × ℕ => f i.1 i.2) 𝒩₂ (𝓝 x) :=
  tendsto_nhds.2 fun _ o m => (h'.eventually_mem (o.mem_nhds m)).mono fun k m => h k (o.mem_nhds m)

theorem tendsto_slope {φ : ℝ → ℝ} (c : ConvexOn ℝ .univ φ) {r : ℝ} (h : Tendsto (fun k => (φ (eps k) - φ 0) / eps k) 𝒩 (𝓝 r)) :
    Tendsto (fun ε => (φ ε - φ 0) / ε) (𝓝[>] 0) (𝓝 r) := by
  have t := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (c.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp))
  simp only [slope_fun_def_field, sub_zero] at t
  rwa [tendsto_nhds_unique (t.comp (tendsto_eps one_pos)) (b := r) (by simpa [Function.comp_def] using h)] at t

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {G : Volumes s Φ v C D}

def θ : Op A s →+* Lam A s :=
  MonoidAlgebra.mapDomainRingHom A ((MonoidHom.inl _ _).comp (.mk' (fun g => loc g g) fun _ _ => rfl))

@[simp] theorem θ_single (g : Equiv.Perm (s → Bool)) (a : A) : θ (MonoidAlgebra.single g a) = term a (loc g g) 0 := by simp [θ, term]; rfl

def Θ (ε : ℝ) : RealShiftAlgebra (Op A s) →+* Lam A s :=
  AddMonoidAlgebra.liftNCRingHom θ ⟨⟨fun e => shift A s (ε * e.toAdd), by simp⟩, by simp [mul_add, shift_add]⟩ fun _ _ => shift_comm ..

@[simp] theorem Θ_single (ε e : ℝ) (x : Op A s) : Θ ε (AddMonoidAlgebra.single e x) = shift A s (ε * e) * θ x := by
  rw [← shift_comm]; exact AddMonoidAlgebra.liftNC_single _ _ _ _

@[simp] theorem Θ_sh (ε e : ℝ) : Θ ε (sh (Op A s) e) = shift A s (ε * e) := by simp [sh]

theorem sh_induction {p : RealShiftAlgebra (Op A s) → Prop} (x : RealShiftAlgebra (Op A s)) (add : ∀ x y, p x → p y → p (x + y))
    (single : ∀ e g a, p (AddMonoidAlgebra.single e (MonoidAlgebra.single g a))) : p x := by
  have z : p 0 := by simpa using single 0 1 0
  refine AddMonoidAlgebra.induction_linear x z add fun e r => ?_
  exact MonoidAlgebra.induction_linear r (by simpa using z) (fun _ _ => by simpa using add _ _) (single e)

theorem Θ_local (ε : ℝ) (m : Matrix ι κ (RealShiftAlgebra (Op A s))) : Local (m.map (Θ ε)) := fun i k => by
  rw [map_apply]
  exact sh_induction (p := fun x => Θ ε x ∈ locals A s) (m i k) (fun _ _ => by simpa using add_mem) fun e g a => Subring.subset_closure ⟨a, g, g, ε * e, by simp⟩

theorem map_single (ε e : ℝ) (f : Matrix ι κ (Op A s)) : (f.map (AddMonoidAlgebra.single e)).map (Θ ε) = shift A s (ε * e) • f.map θ :=
  Matrix.ext (by simp)

theorem θ_local (f : Matrix ι κ (Op A s)) : Local (f.map θ) := by have := Θ_local 0 (f.map (AddMonoidAlgebra.single 0)); rw [map_single] at this; simpa using this

theorem eventually_order {w : AbsoluteValue K ℝ} (hw : Φ.Bounded w) (x : RealShiftAlgebra (Op A s)) : ∀ᶠ e in atTop, sh _ e * x ∈ order s Φ w := by
  induction x using sh_induction with
  | add x y h h' => filter_upwards [h, h'] with e h h' using mul_add (sh _ e) x y ▸ add_mem h h'
  | single e g a =>
    obtain ⟨b, h⟩ := hw a
    filter_upwards [eventually_ge_atTop (b - e)] with c l using Subring.subset_closure ⟨a, g, c + e, small_mono h (by linarith), by simp [sh]⟩

theorem Lat.Maps.smul_mem {γ : Gam s} {X Y : Lat G} (h : Maps γ X Y) {ω : Spot Φ} {a e} (k : Φ.Small ω.w a (e / ω.ε)) {x} (hx : x ∈ X.on ω) :
    (term a γ e : Lam A s) • x ∈ Y.on ω :=
  h ω ⟨_, X.is.stable ω a e k ⟨x, hx, rfl⟩, by simp [smul_smul]⟩

variable (G) in
structure Centre where
  M : Lim (Lat G)
  maps (g n) : Maps (loc g g) (M.1 n) (M.1 n)
  covers : Φ.Covers v

namespace Centre
variable (c : Centre G) (p : Option P)

abbrev J := {X : Lim (Lat G) // X ≤ c.M}

include c in
theorem bounded : Φ.Bounded (p.elim (zero K) v) := p.rec (bounded_zero Φ) c.covers.bounded

theorem smul_mem (k n : ℕ) {r : RealShiftAlgebra (Op A s)} (h : r ∈ order s Φ (p.elim (zero K) v)) :
    ∀ x ∈ (c.M.1 n).on (place G c.covers p k).spot, Θ (eps k) r • x ∈ (c.M.1 n).on (place G c.covers p k).spot := by
  induction h using Subring.closure_induction with
  | mem r h =>
    obtain ⟨a, g, e, h, rfl⟩ := h
    rw [Θ_single, θ_single, shift_mul_term]; refine fun x => (c.maps g n).smul_mem ?_
    obtain _ | p := p
    · simpa [place, base] using small_zero_mul h (eps_pos k).le
    · simpa [place, (eps_pos k).ne'] using h
  | zero => simp
  | one => simp
  | add _ _ _ _ h h' => exact fun x hx => by simpa [add_smul] using add_mem (h x hx) (h' x hx)
  | neg _ _ h => simpa using h
  | mul _ _ _ _ h h' => exact fun x hx => by simpa [mul_smul] using h _ (h' x hx)

def approx (m : Matrix ι κ (RealShiftAlgebra (Op A s))) (X : κ → c.J) (k n : ℕ) : ℝ :=
  (place G c.covers p k).len (m.map (Θ (eps k))) (fun j => (X j).1.1 n) (c.M.1 n)

theorem approx_left (a : Matrix ι' ι (RealShiftAlgebra (Op A s))) (m : Matrix ι κ (RealShiftAlgebra (Op A s))) (X : κ → c.J)
    (h : ∀ i j, a i j ∈ order s Φ (p.elim (zero K) v)) (k n : ℕ) : c.approx p (a * m) X k n ≤ c.approx p m X k n := by
  refine len_mono _ (Θ_local _ _) (Θ_local _ _) fun x => ?_
  simp only [mem_kept, Matrix.map_mul, act_mul]
  exact .imp_right fun hx i => sum_mem fun j _ => c.smul_mem p k n (h i j) _ (hx j)

def ℓ : ConstFun c.J (RealShiftAlgebra (Op A s)) := fun _ _ _ _ m X =>
  limUnder 𝒩 fun k => (place G c.covers p k).Len (m.map (Θ (eps k))) (fun j => X j) c.M / eps k

theorem tendsto_ℓ (m : Matrix ι κ (RealShiftAlgebra (Op A s))) (X : κ → c.J) :
    Tendsto (fun k => (place G c.covers p k).Len (m.map (Θ (eps k))) (fun j => X j) c.M / eps k) 𝒩 (𝓝 (c.ℓ p m X)) := by
  classical
  obtain ⟨e, h0, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_order (c.bounded p) (m i j))).exists
  refine tendsto_ultra 0 (Fintype.card κ * e) (.of_forall fun k => ?_)
  refine isClosed_Icc.mem_of_tendsto ((tendsto_len _ (Θ_local _ _) ..).div_const _) (.of_forall fun n => ⟨div_nonneg (len_nonneg _) (eps_pos k).le, ?_⟩)
  have := c.approx_left p (sh (Op A s) e • m) (sh (Op A s) (-e) • (1 : Matrix κ κ (RealShiftAlgebra (Op A s)))) X h k n
  have e1 {ι : Type} (e : ℝ) (m : Matrix ι κ (RealShiftAlgebra (Op A s))) : (sh (Op A s) e • m).map (Θ (eps k)) = shift A s (eps k * e) • m.map (Θ (eps k)) :=
    Matrix.ext (by simp)
  have e2 (e : ℝ) (m : Matrix ι κ (Lam A s)) : shift A s e • m * shift A s (-e) • (1 : Matrix κ κ (Lam A s)) = m :=
    Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply, ← shift_comm e (m i _), mul_assoc, ← shift_add, -Matrix.smul_mul]
  rw [approx, approx, Matrix.map_mul, e1, e1, Matrix.map_one _ (map_zero _) (map_one _), mul_neg, e2] at this
  rw [div_le_iff₀ (eps_pos k)]
  exact this.trans ((len_shift_le _ (fun j => (X j).2 n) (mul_nonneg (eps_pos k).le h0)).trans_eq (by ring))

theorem tendsto_approx (m : Matrix ι κ (RealShiftAlgebra (Op A s))) (X : κ → c.J) :
    Tendsto (fun i : ℕ × ℕ => c.approx p m X i.1 i.2 / eps i.1) 𝒩₂ (𝓝 (c.ℓ p m X)) :=
  tendsto_twice (f := fun k n => c.approx p m X k n / eps k) (fun _ => (tendsto_len _ (Θ_local _ _) ..).div_const _) (c.tendsto_ℓ p m X)

theorem defect (m : Matrix ι κ (RealShiftAlgebra (Op A s))) (X : κ → c.J) : ∑ p, (c.ℓ none m X - c.ℓ (some p) m X) ≤ 0 := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun p _ => (c.tendsto_approx none m X).sub (c.tendsto_approx (some p) m X)) fun i => ?_
  simp only [← sub_div, ← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (len_defect c.covers ..) (eps_pos _).le

def ρ : ConstFun c.J (Op A s) := fun _ _ _ _ f X => c.ℓ none (f.map (AddMonoidAlgebra.single (-1))) X

variable (f : Matrix ι κ (Op A s)) (X : κ → c.J)

theorem θ_mem (n : ℕ) (r : Op A s) {x} (h : x ∈ (c.M.1 n).on (base G).spot) : θ r • x ∈ (c.M.1 n).on (base G).spot :=
  MonoidAlgebra.induction_linear r (by simp) (fun _ _ => by simpa [add_smul] using add_mem) fun g a => by
    simpa using (c.maps g n).smul_mem (e := 0) (small_zero a (by simp)) h

theorem Len_zero : (base G).Len (f.map θ) (fun j => X j) c.M = 0 := by
  refine tendsto_nhds_unique (tendsto_len _ (θ_local f) ..) (tendsto_const_nhds.congr fun n => ?_)
  rw [len_eq _ (θ_local f), kept, inf_eq_left.2, sub_self]
  exact fun x hx => mem_box.2 fun i => sum_mem fun j _ => c.θ_mem n _ ((X j).2 n _ (mem_box.1 hx j))

theorem tendsto_ρ : Tendsto (fun b => (base G).Len (shift A s (-b) • f.map θ) (fun j => X j) c.M / b) (𝓝[>] 0) (𝓝 (c.ρ f X)) := by
  have t := c.tendsto_ℓ none (f.map (AddMonoidAlgebra.single (-1))) X
  simp only [map_single] at t
  simpa [Len_zero] using tendsto_slope ((base G).convex_Len (θ_local f) (fun j => X j) c.M) (r := c.ρ f X) (by simpa [Len_zero, place, ρ] using t)

theorem linear {b : ℝ} (hb : 0 ≤ b) : c.ℓ none (f.map (AddMonoidAlgebra.single (-b))) X = b * c.ρ f X := by
  refine tendsto_nhds_unique (c.tendsto_ℓ ..) ?_
  simp only [map_single, place]
  obtain rfl | hb := hb.eq_or_lt; · simp [Len_zero]
  refine (((c.tendsto_ρ f X).comp (tendsto_eps hb)).const_mul b).congr fun k => ?_
  simp only [Function.comp, mul_neg]; field_simp

theorem slope_le {b : ℝ} (hb : 0 < b) :
    c.ℓ p (f.map (AddMonoidAlgebra.single (-b))) X - c.ℓ p (f.map (AddMonoidAlgebra.single 0)) X ≤ b * c.ρ f X := by
  refine ge_of_tendsto ((c.tendsto_ρ f X).const_mul b) (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  have t := (((tendsto_Len c.covers p ((θ_local f).shift (-δ)) (fun j => X j) c.M).sub
    (tendsto_Len c.covers p (θ_local f) (fun j => X j) c.M)).div_const δ).const_mul b
  rw [Len_zero, sub_zero] at t
  refine le_of_tendsto_of_tendsto ((c.tendsto_ℓ ..).sub (c.tendsto_ℓ ..)) t ?_
  filter_upwards [tendsto_eps hb (Ioo_mem_nhdsGT hδ)] with k (hk : 0 < eps k * b ∧ eps k * b < δ)
  have := mul_le_mul_of_nonneg_left (((place G c.covers p k).convex_Len (θ_local f) (fun j => X j) c.M).secant_mono (a := 0)
    trivial trivial trivial hk.1.ne' hδ.ne' hk.2.le) hb.le
  simp only [map_single, mul_neg, mul_zero, neg_zero, shift_zero, one_smul, sub_zero] at this ⊢
  refine le_of_eq_of_le ?_ this; field_simp

theorem ℓ_nonneg (m : Matrix ι κ (RealShiftAlgebra (Op A s))) : 0 ≤ c.ℓ p m X :=
  ge_of_tendsto' (c.tendsto_approx ..) fun _ => div_nonneg (len_nonneg _) (eps_pos _).le

theorem slope_bound {b : ℝ} (hb : 0 < b) :
    |c.ℓ p (f.map (AddMonoidAlgebra.single (-b))) X - b * c.ρ f X| ≤ ∑ q, c.ℓ (some q) (f.map (AddMonoidAlgebra.single 0)) X := by
  obtain _ | p := p
  · rw [c.linear f X hb.le]; simpa using Finset.sum_nonneg fun _ _ => c.ℓ_nonneg ..
  have d := c.defect (f.map (AddMonoidAlgebra.single (-b))) X
  rw [c.linear f X hb.le] at d
  have h1 := Finset.single_le_sum (fun q _ => sub_nonneg.2 (c.slope_le (some q) f X hb)) (Finset.mem_univ p)
  have h2 := Finset.single_le_sum (fun q _ => c.ℓ_nonneg (some q) X (f.map (AddMonoidAlgebra.single 0))) (Finset.mem_univ p)
  simp only [Finset.sum_sub_distrib] at d h1
  rw [abs_le]; constructor <;> linarith [c.slope_le (some p) f X hb, c.ℓ_nonneg (some p) X (f.map (AddMonoidAlgebra.single 0))]

theorem ℓ_one [DecidableEq κ] : c.ℓ p ((1 : Matrix κ κ (Op A s)).map (AddMonoidAlgebra.single 0)) X = 0 := by
  refine le_antisymm (le_of_tendsto' (c.tendsto_approx ..) fun i => div_nonpos_of_nonpos_of_nonneg ?_ (eps_pos _).le) (c.ℓ_nonneg ..)
  rw [approx, map_single]; simpa using len_shift_le (place G c.covers p i.1) (fun j => (X j).2 i.2) le_rfl

theorem isLength : IsLength (order s Φ (p.elim (zero K) v)) c.ρ (c.ℓ p) where
  sh_mem e h := Subring.subset_closure ⟨1, 1, e, small_one h, rfl⟩
  bounded x := (eventually_order (c.bounded p) x).exists
  nonneg m X := c.ℓ_nonneg p X m
  left a m X h := le_of_tendsto_of_tendsto' (c.tendsto_approx ..) (c.tendsto_approx ..) fun _ =>
    div_le_div_of_nonneg_right (c.approx_left p a m X h ..) (eps_pos _).le
  submod m m' n X := by
    refine le_of_tendsto_of_tendsto' ((c.tendsto_approx ..).add (c.tendsto_approx ..)) ((c.tendsto_approx ..).add (c.tendsto_approx ..)) fun i => ?_
    simp only [← add_div, approx, fromRows_map]
    exact div_le_div_of_nonneg_right (len_submod _ (Θ_local _ _) (Θ_local _ _) (Θ_local _ _)) (eps_pos _).le
  right m n a X X' h := by
    refine le_of_tendsto_of_tendsto' ((c.tendsto_approx ..).sub (c.tendsto_approx ..)) ((c.tendsto_approx ..).sub (c.tendsto_approx ..)) fun i => ?_
    simp only [← sub_div]
    refine div_le_div_of_nonneg_right (len_sub_le _ (Θ_local _ _) (Θ_local _ _) (Θ_local _ _) (Θ_local _ _) (Θ_local (eps i.1) a)
      (fun x => by simp +contextual [fromRows_map]) fun x hx => ?_) (eps_pos _).le
    simp only [mem_kept, fromRows_map, Matrix.map_mul, act_mul, act_fromRows] at hx ⊢
    refine ⟨⟨fun k => sum_mem fun k' _ => ?_, hx.2⟩, fun g => ⟨hx.1, g.2⟩⟩
    obtain h | ⟨g, e, l, h⟩ := h k k'; · simp [h]
    rw [map_apply, h, Θ_sh, g]; exact shift_mem (a := 0) (by simpa using hx.1 k') (mul_nonneg (eps_pos _).le l)
  steep {κ} _ _ X b hb := by
    rw [show sh (Op A s) (-b) • (1 : Matrix κ κ (RealShiftAlgebra (Op A s))) = (1 : Matrix κ κ (Op A s)).map (AddMonoidAlgebra.single (-b)) from
      Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, sh]]
    obtain rfl | hb := hb.eq_or_lt
    · rw [neg_zero, ℓ_one, zero_mul]
    have := c.slope_bound p (1 : Matrix κ κ (Op A s)) X hb
    simp only [ℓ_one, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at this; exact this
  slope f X := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (∑ q, c.ℓ (some q) (f.map (AddMonoidAlgebra.single 0)) X)))
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [div_sub' hb.ne', norm_div, Real.norm_of_nonneg hb.le]
    exact div_le_div_of_nonneg_right (c.slope_bound p f X hb) hb.le

def lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v)) c.ρ :=
  ⟨c.ℓ, c.isLength, fun f X _ => c.linear f X, c.defect⟩

end Centre
end GaussianFoundations.Cube.Space
end
end

-- Cube/Height/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub

variable {R J P : Type} [Ring R] [Fintype P] {ι κ : Type} [Fintype ι] [Fintype κ]
  {O : Option P → Subring (RealShiftAlgebra R)} {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit}

variable (R c) in
structure Obj where
  {ι : Type}
  [fin : Fintype ι]
  {Y : L.Sub ι}
  d : IsDefinableSubspace R c Y

instance fgx498_1 : FoundationFieldType (@Obj.fin) := @Obj.fin

instance Obj.setoid : Setoid (Obj R c) where
  r x y := ∃ e : x.ι ≃ y.ι, ∀ v, v ∈ y.Y ↔ (fun i => v (e i)) ∈ x.Y
  iseqv := ⟨fun _ => ⟨.refl _, by simp⟩, fun ⟨e, h⟩ => ⟨e.symm, by simp [h]⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', by simp [h, h']⟩⟩

variable (R c) in
def Sums := Quotient (Obj.setoid (R := R) (c := c))

def IsDefinableSubspace.cls {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) : Sums R c := ⟦⟨d⟩⟧

instance : Add (Sums R c) := ⟨Quotient.map₂ (fun x y => ⟨x.d.prod y.d⟩)
  fun _ _ ⟨e, h⟩ _ _ ⟨e', h'⟩ => ⟨e.sumCongr e', by simp [h, h']⟩⟩

instance : Zero (Sums R c) := ⟨(IsDefinableSubspace.const Empty.elim).cls⟩

instance : AddCommMonoid (Sums R c) :=
  { add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound ⟨.sumAssoc .., by simp [and_assoc]⟩, add_comm := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound ⟨.sumComm .., by simp [and_comm]⟩
    zero_add := by rintro ⟨x⟩; exact Quotient.sound ⟨.emptySum Empty _, by simp⟩, add_zero := by rintro ⟨x⟩; exact Quotient.sound ⟨.sumEmpty _ Empty, by simp⟩
    nsmul := nsmulRec }

theorem const_elim (C : ι → J) (C' : κ → J) :
    (const fun k => c (Sum.elim C C' k)) = (const fun k => c (C k)).prod (const fun k => c (C' k)) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp

namespace Lengths
variable [Ranked L] (Λ : Lengths O (ranks R c)) {Y : L.Sub ι} {Z : L.Sub κ} {t : ℝ}

def Bd (Y : L.Sub ι) (t : ℝ) : Prop := ∀ m, ∑ p, (ell (Λ.ℓ none) c Y m 1 - ell (Λ.ℓ (some p)) c Y m 1) ≤ t

def vol (D : P → ι → ℝ) (Y : L.Sub ι) : ℝ := ∑ p, delta (Λ.ℓ (some p)) c (D p) Y

variable {Λ}

theorem Bd.retract (b : Λ.Bd Z t) (f : Mat κ ι) (g : Mat ι κ) (hf : ∀ x ∈ Z, f.app x ∈ Y)
    (hg : ∀ x ∈ Y, g.app x ∈ Z) (e : ∀ x : ι → R, f.app (g.app x) = x) : Λ.Bd Y t := fun m => by
  classical
  have one : ofMat R f * ofMat R g = 1 := by
    ext i k
    have : act (ofMat R f * ofMat R g) (Pi.single k (1 : R)) i = (Pi.single k 1 : ι → R) i := by simp [e]
    simpa [act_apply, Pi.single_apply, Matrix.one_apply, -act_mul] using this
  have key p := (Λ.isLength p).ell_retract (Y := Y) (Z := Z) (m := m) (n := 1) (k := 1) (ofMat R g)
    (by simpa using hf) (by simpa using hg) one (by simp [rows_ofMat_le]) (by simp [rows_ofMat_le])
  simpa only [key] using b (m.map (lin (ofMat R f)))

theorem Bd.exact (b : Λ.Bd Y t) (d : IsDefinableSubspace R c Y) {f : Matrix κ ι R} {D : P → ι → ℝ} {E : P → κ → ℝ}
    (hf : ∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p)) :
    Λ.Bd ((Y ⊓ kernel f).prod (image f Y)) (t + (Λ.vol D (Y ⊓ kernel f) + Λ.vol E (image f Y) - Λ.vol D Y)) := by
  classical
  refine fun m => ge_of_tendsto (x := 𝓝[>] 0) (f := fun η : ℝ => t + (Λ.vol D (Y ⊓ kernel f) +
    Λ.vol E (image f Y) - Λ.vol D Y) + ∑ _ : P, η) (tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun η hη => ?_)
  refine le_of_tendsto (tendsto_finsetSum _ fun p _ =>
    ((Λ.isLength none).tendsto_graph d f m).sub ((Λ.isLength (some p)).tendsto_graph d f m)) ?_
  filter_upwards [eventually_all.2 fun p => (Λ.isLength (some p)).det_le d (hf p) hη, eventually_ge_atTop 0] with B h B0
  have h1 := b (up B (rows f) ⊔ Rows.map (graphMap f B) m)
  have h2 := Finset.sum_le_sum (s := .univ) fun p _ => h p
  have h3 := Finset.sum_le_sum (s := .univ) fun (_ : P) _ => (Λ.isLength none).le_ell_zero Λ.linear d f B0
  simp only [vol, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢; linarith

variable (Λ)

theorem exists_height : ∃ H : Sums R c →+ ℝ, (∀ a, 0 ≤ H a) ∧
    (∀ (ι : Type) [Fintype ι] (C : ι → J), H (IsDefinableSubspace.const C).cls = 0) ∧
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (Y : L.Sub ι) (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) (D E),
      (∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p)) →
      Λ.vol D Y - H d.cls ≤ (Λ.vol D (Y ⊓ kernel f) - H (d.ker f).cls) + (Λ.vol E (image f Y) - H (d.image f).cls) := by
  have iso (x y : Obj R c) (e : x ≈ y) {t} (b : Λ.Bd y.Y t) : Λ.Bd x.Y t := by
    obtain ⟨e, h⟩ := e; exact b.retract (.pull e) (.pull e.symm) (by simp [h]) (by simp [h]) (by simp)
  let B : Sums R c → ℝ → Prop := Quotient.lift (fun x => Λ.Bd x.Y) fun x y e =>
    funext fun t => propext ⟨iso _ _ (Setoid.symm e), iso _ _ e⟩
  have mono a z t : B (a + z) t → B z t := by
    obtain ⟨x⟩ := a; obtain ⟨y⟩ := z
    exact fun b : Λ.Bd (x.Y.prod y.Y) t => b.retract (Y := y.Y) .snd .inr (by simp) (by simp) (by simp)
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R)
      {D : P → ι → ℝ} {E : P → κ → ℝ} (hf : ∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p))
      z s (b : B (d.cls + z) s) : B ((d.ker f).cls + (d.image f).cls + z)
        (s + (Λ.vol D (Y ⊓ kernel f) + Λ.vol E (image f Y) - Λ.vol D Y)) := by
    rw [add_right_comm]; obtain ⟨z⟩ := z
    have := Bd.exact (Λ := Λ) (Y := Y.prod z.Y) b (d.prod z.d) (f := fromCols f 0) (D := fun p => Sum.elim (D p) 0)
      (E := E) (by simpa using hf)
    rw [show Y.prod z.Y ⊓ _ = (Y ⊓ kernel f).prod z.Y by apply GaussianFoundations.Lin.Sub.ext; intro; simp; tauto,
      show image (fromCols f 0) (Y.prod z.Y) = image f Y from Lin.Sub.ext fun x =>
        ⟨fun ⟨v, h, e⟩ => ⟨_, h.1, by simpa using e⟩, fun ⟨v, h, e⟩ => ⟨Sum.elim v 0, by simpa using h, by simpa using e⟩⟩] at this
    change Λ.Bd (((Y ⊓ kernel f).prod z.Y).prod (image f Y)) _
    convert this using 2
    simp only [vol, (Λ.isLength _).delta_prod d z.d, (Λ.isLength _).delta_prod (d.ker f) z.d, Finset.sum_add_distrib]; ring
  have some {ι κ : Type} [Fintype ι] [Fintype κ] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) :
      ∃ t, ∀ z s, B (d.cls + z) s → B ((d.ker f).cls + (d.image f).cls + z) (s + t) := by
    choose e he using fun x : P × κ × ι => (Λ.isLength (some x.1)).bounded (.single 0 (f x.2.1 x.2.2))
    obtain ⟨E, hE⟩ := Finite.exists_le e
    refine ⟨_, exact d f (D := 0) (E := fun _ _ => E) fun p k i => ?_⟩
    simpa [sh] using mul_mem ((Λ.isLength (some p)).sh_mem _ (sub_nonneg.2 (hE (p, k, i)))) (he (p, k, i))
  obtain ⟨H, pos, zero, rule⟩ := Cube.exists_height B {x | ∃ (ι : Type) (_ : Fintype ι) (C : ι → J), x = (IsDefinableSubspace.const C).cls}
    ⟨_, Empty, inferInstance, Empty.elim, rfl⟩
    (by rintro _ ⟨ι, _, C, rfl⟩ _ ⟨κ, _, C', rfl⟩
        exact ⟨_, inferInstance, Sum.elim C C', Quotient.sound ⟨.refl _, by simp⟩⟩)
    (by rintro ⟨x⟩ t (b : Λ.Bd x.Y t); simpa [ell, ((Λ.isLength _).isGauge _).zero .rfl] using b 1) mono
    (by rintro _ ⟨ι, _, C, rfl⟩
        change Λ.Bd (const fun k => c (C k)) 0
        intro m; obtain ⟨_, _, f, rfl⟩ := m.exists_of
        simpa only [(Λ.isLength _).ell_const, (Λ.isLength _).len_of] using Λ.defect f C)
    (by rintro ⟨@⟨ι, _, Y, φ, rfl⟩⟩
        have d := IsDefinableSubspace.const (R := R) (c := c) φ.C
        obtain ⟨t, ht⟩ := some d φ.g
        obtain ⟨t', ht'⟩ := some (d.ker φ.g) φ.p
        refine ⟨_, ⟨_, inferInstance, φ.C, rfl⟩, t + t', fun z s b => ?_⟩
        have b := ht z s b
        rw [add_comm (d.ker _).cls, add_assoc] at b
        have b := ht' z _ (mono _ _ _ b)
        rw [add_assoc, add_assoc] at b; exact mono _ _ _ b)
  refine ⟨H, pos, fun ι _ C => zero _ ⟨_, _, C, rfl⟩, fun ι κ _ _ Y d f D E hf => ?_⟩
  have := rule _ _ _ (exact d f hf)
  rw [map_add] at this; linarith

end Lengths
end GaussianFoundations.Cube
end
end

-- Cube/Volumes/LatticeSquare.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {A s : Type} [Ring A] [DecidableEq s] {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)}

def gap (r : MatFun (Lam A s)) (Z : Finset s) (a : ℝ) : ℝ := r (mergeRow A Z a) - 1

def Δ (r : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, gap r Z a

theorem IsRank.gap_nonneg (h : IsRank O O' r) (Z a) : 0 ≤ gap r Z a := sub_nonneg.2 (h.one_le_mergeRow Z a)

theorem IsRank.antitone_gap (h : IsRank O O' r) (Z) : Antitone (gap r Z) :=
  fun _ _ l => sub_le_sub_right (h.antitone_mergeRow Z l) 1

theorem IsRank.gap_empty (h : IsRank O O' r) {a : ℝ} (ha : 0 ≤ a) : gap r ∅ a = 0 :=
  le_antisymm ((h.antitone_gap ∅ ha).trans <| sub_nonpos.2 <| h.one ▸ h.le id (fun _ => ()) (by simp [mergeRow]))
    (h.gap_nonneg ..)

theorem IsRank.exists_lattices [Fintype s] (h : IsRank O O' r) :
    ∃ (α : Type) (_ : Lattice α) (_ : BoundedOrder α) (_ : RankLattice α) (X : Finset s → ℝ → α),
      ∀ Z Z' a b, 0 ≤ a → 0 ≤ b → rk (X Z a ⊔ X Z' b) = Real.exp (-b) * (gap r (symmDiff Z' Z) (a - b) + 1) := by
  have mem (γ) {a : ℝ} (ha : 0 ≤ a) : term 1 γ a ∈ O := by
    simpa using mul_mem (h.orders.le (h.orders.shift ha)) (h.orders.gate γ)
  obtain ⟨α, _, _, _, φ, H⟩ := Space.exists_rankLattice (O'.comap O.subtype) (fun _ _ _ _ m => r (m.map O.subtype))
    (fun f m => by rw [Matrix.map_mul]; exact h.left _ _ fun i j => (f i j).2)
    (fun m a ha => by rw [Matrix.map_mul]; exact h.right _ _ ha)
    (fun a x b => by rw [fromBlocks_map, Matrix.map_zero _ (map_zero _)]; exact h.tri ..)
    (fun a b => by simp [fromBlocks_map, h.add]) fun Z : Finset s => ⟨_, mem (Cost.swap Z) le_rfl⟩
  let x (Z : Finset s) (a : ℝ) : O := ⟨_, mem (Cost.swap Z) (abs_nonneg a)⟩
  refine ⟨α, _, _, ‹_›, fun Z a => φ (x Z a), fun Z Z' a b ha hb => ?_⟩
  have ok (Z a) : ∃ j, ∃ c ∈ O'.comap O.subtype, x Z a = ⟨_, mem (Cost.swap j) le_rfl⟩ * c :=
    ⟨Z, ⟨_, mem 1 (abs_nonneg a)⟩, h.orders.shift (abs_nonneg a), Subtype.ext (by simp [x])⟩
  refine Eq.trans (by simp) ((H Bool (fun k => if k then x Z a else x Z' b) (Bool.forall_bool.2 ⟨ok .., ok ..⟩)).trans ?_)
  rw [gap, sub_add_cancel, ← h.smul]
  refine le_antisymm ?_ ?_ <;>
    exact (h.le id id (by simp [x, mergeRow, Matrix.mul_apply, shift, swap_mul, abs_of_nonneg, ha, hb])).trans
      (h.left (.of fun _ _ : Unit => term 1 (Cost.swap Z') 0) _ fun _ _ => h.orders.gate _)

theorem exists_flag {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {X : ℝ → α}
    (anti : AntitoneOn X (Ioi 0)) (h : ∀ a, 0 ≤ a → rk (X a) = Real.exp (-a)) :
    ∃ y : Flag α, ∀ t, y t = if 0 < t then X t else ⊤ := by
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => .ofReal (Real.exp (-x))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (integrableOn_exp_neg_Ioi 0).2
  have val {S} (m : MeasurableSet S) : μ.real S = ∫ x in S ∩ Ioi 0, Real.exp (-x) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop), Measure.real,
      withDensity_apply _ m, Measure.restrict_restrict m]
  have top : 1 ≤ rk (⊤ : α) := by simpa [h] using Flag.rk_le_top (X 0)
  refine ⟨⟨fun t => if 0 < t then X t else ⊤, fun a b l => ?_, (rk (⊤ : α) - 1).toNNReal • .dirac 0 + μ,
    inferInstance, ?_, fun t => ?_, ?_⟩, fun _ => rfl⟩
  · by_cases ha : 0 < a
    · simpa [ha, ha.trans_le l] using anti ha (ha.trans_le l) l
    · simp [ha]
  · rw [measureReal_add_apply, val .univ, univ_inter, integral_exp_neg_Ioi_zero]; simp [top]
  · rw [measureReal_add_apply, val measurableSet_Ici]
    split_ifs with ht
    · rw [inter_eq_left.2 (Ici_subset_Ioi.2 ht), integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]
      simp [h t ht.le, Measure.real, ht]
    · rw [inter_eq_right.2 (Ioi_subset_Ici (not_lt.1 ht)), integral_exp_neg_Ioi_zero]
      simp [top, Measure.real, not_lt.1 ht]
  · rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (Integrable.smul_measure_nnreal (integrable_dirac (by simp))).add_measure ?_
    rw [integrable_withDensity_iff (by fun_prop) (by simp)]
    have := Real.GammaIntegral_convergent (s := 2 + 1) (by norm_num)
    simpa [Real.exp_nonneg, mul_comm, IntegrableOn] using this

theorem IsRank.Δ_symmDiff [Fintype s] (h : IsRank O O' r) (Z Z' : Finset s) :
    Δ r (symmDiff Z Z') ≤ Δ r Z + Δ r Z' := by
  obtain ⟨α, _, _, _, X, H⟩ := h.exists_lattices
  have rank (Z a) (ha : 0 ≤ a) : rk (X Z a) = Real.exp (-a) := by simpa [h.gap_empty] using H Z Z a a ha ha
  have ex (Z Z' a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : exc (X Z a) (X Z' b) = Real.exp (-b) * gap r (symmDiff Z' Z) (a - b) := by
    rw [exc, H _ _ _ _ ha hb, rank _ _ hb]; ring
  choose y hy using fun Z => exists_flag (X := X Z) (fun a ha b hb l => excess_eq_zero₂.1 <| by
    rw [ex _ _ _ _ (le_of_lt hb) (le_of_lt ha)]; simp [h.gap_empty, l]) (rank Z)
  have one (Z Z') {a : ℝ} (ha : 0 < a) :
      ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') = gap r (symmDiff Z' Z) a := by
    rw [← (Flag.integrates_excess_shift ..).eq, ← one_mul (gap ..), ← integral_exp_neg_Ioi_zero, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · simp [hy, ht, add_pos ht ha, ex _ _ _ _ (add_pos ht ha).le ht.le]
    · simp [hy, ht, exc]
  have d (Z Z') : (y Z).d2 (y Z') ^ 2 = 4 * Δ r (symmDiff Z Z') := by
    rw [Flag.d2_sq_eq_integral, (Flag.integral_sq_eq (by fun_prop) (Flag.memLp_sub ..)).2,
      setIntegral_congr_fun (g := fun a => 2 * gap r (symmDiff Z Z') a) measurableSet_Ioi, integral_const_mul, Δ]
    · ring
    intro a ha
    have := one Z' Z ha
    rw [Flag.integral_swap] at this
    simp only [neg_sub, this, one Z Z' ha, symmDiff_comm Z']; ring
  have := Flag.quadrilateral (y ∅) (y Z) (y (symmDiff Z Z')) (y Z')
  simp only [d, ← Finset.bot_eq_empty, bot_symmDiff, symmDiff_bot, symmDiff_symmDiff_cancel_left,
    symmDiff_symmDiff_cancel_right] at this
  linarith

end GaussianFoundations.Cube.CubeVolumes
end
end

-- Cube/Volumes/SwapDisplacement.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {K A A' s s' : Type} [Field K] [Ring A] [Ring A'] [DecidableEq s] [Fintype s] [DecidableEq s'] [Fintype s']
  {O O' : Subring (Lam A s)} {r w : MatFun (Lam A s)} {𝒞 : ComplexityMeasureFamily K} {Φ : Coeffs K A} {Φ' : Coeffs K A'} {j : ℕ}

theorem IsRank.gap_add (h : IsRank O O' r) (Z Z') {a : ℝ} (ha : 0 ≤ a) (b) :
    gap r (symmDiff Z Z') (a + b) ≤ gap r Z a + gap r Z' b := by
  let f : Matrix Unit Unit (Lam A s) := .of fun _ _ => term 1 (Cost.swap Z) 0
  have h1 := h.row_union (mergeRow A Z a) (shift A s a • (f * mergeRow A Z' b)) (shift A s a • f) true false
    (by simp [f, mergeRow]) (by simp [f, mergeRow, Matrix.mul_apply])
  have h2 : r (mergeRow A (symmDiff Z Z') (a + b)) ≤ r (fromCols (mergeRow A Z a) (shift A s a • (f * mergeRow A Z' b))) :=
    h.le id (fun b => if b then .inr true else .inl false) (by simp [f, mergeRow, Matrix.mul_apply, swap_mul])
  rw [h.smul, h.smul] at h1
  grw [h.left f _ fun _ _ => h.orders.gate _, ← show 1 ≤ r f from h.one_le_rank_gate _] at h1
  have := mul_le_of_le_one_left (h.gap_nonneg Z' b) (Real.exp_le_one_iff.2 (neg_nonpos.2 ha))
  unfold gap at *; linarith

theorem zoom_mergeRow (j r) (Z : Finset s) (a) : zoom j r (mergeRow A Z a) = gap r Z (τ j * a) / τ j := by
  simp [zoom_eq (full_mergeRow Z a), gap]

theorem zoom_tail {C} (hC : Tails 𝒞 C) (hr : r ∈ ranks₀ s 𝒞 Φ j) (x) {a} (ha : 0 ≤ a) :
    zoom j r (mergeRow A {x} a) ≤ C * Real.exp (-a) := by
  rw [zoom_mergeRow, div_le_iff₀ (τ_pos j), gap, sub_le_iff_le_add']
  exact (hr.2 _ _ _ _ _).trans (hC.2 Φ j x a ha)

theorem insert_eq_symmDiff {x : s} {Z : Finset s} (h : x ∉ Z) : insert x Z = symmDiff {x} Z := by
  ext; simp [Finset.mem_symmDiff]; grind

variable (𝒞 Φ) in
theorem exists_under (Z : Finset s) : ∃ b, IntegrableOn b (Ioi 0) ∧ ∀ j, ∀ r ∈ ranks₀ s 𝒞 Φ j,
    Under b (fun a => zoom j r (mergeRow A Z a)) ∧ Under b (gap r Z) := by
  obtain ⟨C, hC⟩ := exists_tails 𝒞
  have : ∃ b, IntegrableOn b (Ioi 0) ∧ ∀ j, ∀ r ∈ ranks₀ s 𝒞 Φ j, ∀ a, 0 ≤ a → zoom j r (mergeRow A Z a) ≤ b a := by
    induction Z using Finset.induction with
    | empty =>
      exact ⟨fun _ => 0, by simp, fun j r h a ha => by simp [zoom_mergeRow, h.1.gap_empty (mul_nonneg (τ_pos j).le ha)]⟩
    | insert x Z hx ih =>
      obtain ⟨b, hb, H⟩ := ih
      refine ⟨fun a => C * Real.exp (-(2⁻¹ * a)) + b (2⁻¹ * a), ?_, fun j r h a ha => ?_⟩
      · rw [integrableOn_Ioi_comp_mul_left_iff (fun a => C * Real.exp (-a) + b a) 0 (by norm_num), mul_zero]
        exact ((integrableOn_exp_neg_Ioi 0).const_mul C).add hb
      have t := τ_pos j
      refine le_trans ?_ (add_le_add (zoom_tail hC h x (by positivity)) (H j r h _ (by positivity)))
      simp only [zoom_mergeRow, ← add_div, insert_eq_symmDiff hx]
      gcongr
      convert h.1.gap_add {x} Z (a := τ j * (2⁻¹ * a)) (by positivity) (τ j * (2⁻¹ * a)) using 2; ring
  obtain ⟨b, hb, H⟩ := this
  refine ⟨b, hb, fun j r h => ?_⟩
  have t := τ_pos j
  simp only [zoom_mergeRow] at H ⊢
  exact ⟨⟨fun x y l => div_le_div_of_nonneg_right (h.1.antitone_gap Z (by gcongr)) t.le,
    fun a => div_nonneg (h.1.gap_nonneg ..) t.le, H j r h⟩, h.1.antitone_gap Z, h.1.gap_nonneg Z, fun a ha =>
    (h.1.antitone_gap Z (mul_le_of_le_one_left ha (τ_le j))).trans <|
      (le_div_self (h.1.gap_nonneg ..) t (τ_le j)).trans (H j r h a ha)⟩

theorem integrable_gap (h : r ∈ ranks₀ s 𝒞 Φ j) (Z) : IntegrableOn (gap r Z) (Ioi 0) :=
  (exists_under 𝒞 Φ Z).elim fun _ H => (H.2 j r h).2.integrable H.1

theorem Δ_le_sum (h : r ∈ ranks₀ s 𝒞 Φ j) (Z) : Δ r Z ≤ ∑ x ∈ Z, Δ r {x} := by
  induction Z using Finset.induction with
  | empty => exact (setIntegral_eq_zero_of_forall_eq_zero fun a ha => h.1.gap_empty (le_of_lt ha)).le
  | insert x Z hx ih => grw [Finset.sum_insert hx, insert_eq_symmDiff hx, h.1.Δ_symmDiff, ih]

theorem transfer (h : r ∈ ranks₀ s 𝒞 Φ j) (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) {Z : Finset s} (Z' : Finset s') (j')
    (e : Z.card * 4 ^ j' = Z'.card * 4 ^ j) {x} (hx : x < Δ r Z) : ∃ r' ∈ ranks₀ s' 𝒞 Φ' j', x < Δ r' Z' := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ Z
  obtain ⟨b', hb', H'⟩ := exists_under 𝒞 Φ' Z'
  obtain ⟨t, ht, N, R⟩ := exists_riemann (hb.sup hb') (half_pos (sub_pos.2 hx))
  obtain ⟨r', h', m⟩ := exists_rank₀ 𝒞 Φ' j' (blockDiagonal fun n : Fin N => mergeRow A' Z' (n * t))
  have : r (blockDiagonal fun n : Fin N => mergeRow A Z (n * t)) ≤ r' (blockDiagonal fun n : Fin N => mergeRow A' Z' (n * t)) := by
    rw [m]; refine (h.2 _ _ _ _ _).trans ?_
    apply 𝒞.same <;> assumption
  rw [h.1.sum, h'.1.sum] at this
  have : t * ∑ n : Fin N, gap r Z (n * t) ≤ t * ∑ n : Fin N, gap r' Z' (n * t) := by
    simp only [gap, Finset.sum_sub_distrib]; grw [this]
  have a := abs_lt.1 (R _ ((H j r h).2.mono fun _ _ => le_sup_left))
  have b := abs_lt.1 (R _ ((H' j' r' h').2.mono fun _ _ => le_sup_right))
  exact ⟨r', h', by unfold Δ at *; linarith [a.1, b.2]⟩

def δ (w : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, w (mergeRow A Z a)

theorem δ_zoom (j) (r : MatFun (Lam A s)) (Z) : δ (zoom j r) Z = 4 ^ j * Δ r Z := by
  simp only [δ, zoom_mergeRow, integral_div, integral_comp_mul_left_Ioi (gap r Z) 0 (τ_pos j), mul_zero]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; simp [τ, Δ]; ring

variable (𝒞 Φ) in
def ratios : Set ℝ := {x | ∃ j, ∃ r ∈ ranks₀ Unit 𝒞 Φ j, x = 4 ^ j * Δ r {()}}

theorem bddAbove_ratios : BddAbove (ratios 𝒞 Φ) := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ {()}
  refine ⟨∫ a in Ioi 0, b a, ?_⟩
  rintro _ ⟨j, r, h, rfl⟩
  rw [← δ_zoom]
  exact setIntegral_mono_on ((H j r h).1.integrable hb) hb measurableSet_Ioi fun a ha => (H j r h).1.2.2 a (le_of_lt ha)

theorem Δ_le (h : r ∈ ranks₀ s 𝒞 Φ j) (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) (Z) :
    4 ^ j * Δ r Z ≤ sSup (ratios 𝒞 Φ') * Z.card := by
  grw [Δ_le_sum h]
  rw [Finset.mul_sum, mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => not_lt.1 fun l => ?_
  obtain ⟨r', h', l⟩ := transfer h hU hN {()} j (by simp) ((div_lt_iff₀' (by positivity)).2 l)
  exact (le_csSup bddAbove_ratios ⟨j, r', h', rfl⟩).not_gt ((div_lt_iff₀' (by positivity)).1 l)

variable (𝒞 Φ) in
theorem ratios_pos : 0 < sSup (ratios 𝒞 Φ) := by
  obtain ⟨L, n, γ, l⟩ := 𝒞.lower Φ
  obtain ⟨r, h, e⟩ := exists_rank₀ 𝒞 Φ 0 (.of fun (_ : Unit) i => term 1 (γ i) 0)
  obtain ⟨x, hx⟩ : ∃ x, 1 + 0 < r (mergeRow A {x} 0) := by
    by_contra! H
    obtain ⟨c, hc⟩ := allGates_le A (Fin L)
    have := h.1.le (m := .of fun (_ : Unit) i => term 1 (γ i) 0) (m' := allGates A (Fin L)) id γ fun _ _ => rfl
    linarith [hc h.1 H]
  have : 0 < Δ r {x} := by
    rw [Δ, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall (h.1.gap_nonneg _)) (integrable_gap h _)]
    refine lt_of_lt_of_le (b := volume (Ioo 0 (Real.log (r (mergeRow A {x} 0)))))
      (by simpa using Real.log_pos (by linarith)) (measure_mono fun a ha => ⟨(sub_pos.2 ?_).ne', ha.1⟩)
    refine lt_of_lt_of_le (b := r (shift A (Fin L) a • mergeRow A {x} 0)) ?_ (h.1.le_of_cols <| Bool.forall_bool.2
      ⟨⟨false, _, h.1.orders.shift ha.1.le, by simp [mergeRow]⟩, true, 1, one_mem _, by simp [mergeRow]⟩)
    rw [h.1.smul, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos a), mul_one]
    exact (Real.lt_log_iff_exp_lt (by linarith)).1 ha.2
  exact this.trans_le (by simpa using Δ_le h (Φ' := Φ) rfl rfl {x})

theorem eventually_long (hU : Φ'.U = Φ.U) (hN : Φ'.N = Φ.N) {l : ℕ} (hs : Fintype.card s = 4 ^ l) {x}
    (hx : x < sSup (ratios 𝒞 Φ')) : ∀ᶠ j in atTop, ∃ r ∈ ranks₀ s 𝒞 Φ j, x * 4 ^ l < 4 ^ j * Δ r .univ := by
  obtain ⟨r, h, -⟩ := exists_rank₀ 𝒞 Φ' 0 (mergeRow A' {()} 0)
  obtain ⟨_, ⟨j, r, h, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (s := ratios 𝒞 Φ') ⟨_, 0, r, h, rfl⟩ hx
  filter_upwards [eventually_ge_atTop (j + l)] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨r, h, hx⟩ := transfer h (Φ' := Φ') rfl rfl (.univ : Finset (Fin (4 ^ k))) (j + k) (by simp; ring)
    ((div_lt_iff₀' (by positivity)).2 hx)
  obtain ⟨y, -, hx⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => x / 4 ^ j / 4 ^ k)
    (lt_of_eq_of_lt (by simp; field_simp) (hx.trans_le (Δ_le_sum h _)))
  obtain ⟨r, h, hx⟩ := transfer h hU hN (.univ : Finset s) (j + l + k) (by simp [hs]; ring) hx
  exact ⟨r, h, lt_of_eq_of_lt (by field_simp; ring) (mul_lt_mul_of_pos_left hx (by positivity))⟩

variable (𝒞 Φ) in
theorem δ_continuous (Z : Finset s) : ContinuousOn (δ · Z) (volumes₀ s 𝒞 Φ) ∧
    (∀ w ∈ volumes₀ s 𝒞 Φ, IntegrableOn (fun a => w (mergeRow A Z a)) (Ioi 0)) ∧
    ∀ {w} {r : ℕ → MatFun (Lam A s)}, (∀ j, r j ∈ ranks₀ s 𝒞 Φ j) →
      Tendsto (fun j => zoom j (r j)) (hyperfilter ℕ) (𝓝 w) →
      Tendsto (fun j => 4 ^ j * Δ (r j) Z) (hyperfilter ℕ) (𝓝 (δ w Z)) := by
  obtain ⟨b, hb, H⟩ := exists_under 𝒞 Φ Z
  have c : Continuous fun (w : MatFun (Lam A s)) a => w (mergeRow A Z a) := continuous_pi fun _ => continuous_at _
  have cl := (isClosed_under (b := b)).preimage c
  have co : ContinuousOn (δ · Z) _ := (continuousOn_integral hb).comp c.continuousOn (mapsTo_preimage _ _)
  have sub := closure_minimal (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (fun w ⟨r, hr, l⟩ => cl.mem_of_tendsto l (.of_forall fun j => (H j _ (hr j)).1)) cl
  refine ⟨co.mono sub, fun w hw => Under.integrable (sub hw) hb, fun {w r} hr l => ?_⟩
  exact ((co w (sub (subset_closure ⟨r, hr, l⟩))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun j => (H j _ (hr j)).1⟩)).congr fun j => δ_zoom ..

theorem δ_le (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) (hw : w ∈ volumes₀ s 𝒞 Φ) (Z) :
    δ w Z ≤ sSup (ratios 𝒞 Φ') * Z.card :=
  le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · Z)) (fun _ ⟨_, hr, l⟩ =>
    le_of_tendsto' ((δ_continuous 𝒞 Φ Z).2.2 hr l) fun j => Δ_le (hr j) hU hN Z)
    (δ_continuous 𝒞 Φ Z).1 continuousOn_const hw

theorem δ_symmDiff (hw : w ∈ volumes₀ s 𝒞 Φ) (Z Z') : δ w (symmDiff Z Z') ≤ δ w Z + δ w Z' := by
  have c := δ_continuous (s := s) 𝒞 Φ
  refine le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · (symmDiff Z Z'))) (g := fun w => δ w Z + δ w Z') (fun _ ⟨r, hr, l⟩ => ?_)
    (c _).1 ((c _).1.add (c _).1) hw
  refine le_of_tendsto_of_tendsto' ((c _).2.2 hr l) (((c _).2.2 hr l).add ((c _).2.2 hr l)) fun j => ?_
  grw [(hr j).1.Δ_symmDiff, mul_add]

theorem exists_long (hU : Φ'.U = Φ.U) (hN : Φ'.N = Φ.N) {l : ℕ} (hs : Fintype.card s = 4 ^ l) :
    ∃ w ∈ volumes₀ s 𝒞 Φ, sSup (ratios 𝒞 Φ') * Fintype.card s ≤ δ w .univ := by
  have S := scales₀ s 𝒞 Φ
  obtain ⟨w, hw, -⟩ := S.exists_max (mergeRow A ∅ 0)
  obtain ⟨w, hw, m⟩ := S.isCompact.exists_isMaxOn ⟨w, hw⟩ (δ_continuous 𝒞 Φ .univ).1
  refine ⟨w, hw, ?_⟩
  rw [hs, ← le_div_iff₀ (by positivity)]
  refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_long hU hN hs hx)
  have (j : ℕ) : ∃ r ∈ ranks₀ s 𝒞 Φ j, J ≤ j → x * 4 ^ l < 4 ^ j * Δ r .univ := by
    by_cases h : J ≤ j
    · exact (hJ j h).imp fun _ => .imp_right fun h _ => h
    · exact (exists_rank₀ 𝒞 Φ j (mergeRow A (∅ : Finset s) 0)).imp fun _ => .imp_right fun _ h' => (h h').elim
  choose r hr big using this
  obtain ⟨w', hw', L⟩ := S.exists_limit hr
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (ge_of_tendsto ((δ_continuous 𝒞 Φ .univ).2.2 hr L) ?_) (m hw')
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop J)] with j hj
  simpa using (big j hj).le

theorem volume_tail {C} (hC : Tails 𝒞 C) (hw : w ∈ volumes₀ s 𝒞 Φ) (x) {a} (ha : 0 ≤ a) :
    w (mergeRow A {x} a) ≤ C * Real.exp (-a) :=
  le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := fun w : MatFun (Lam A s) => w (mergeRow A {x} a)) (fun w ⟨_, hr, l⟩ =>
    le_of_tendsto' (((continuous_at _).tendsto w).comp l) fun j => zoom_tail hC (hr j) x ha)
    (continuous_at _).continuousOn continuousOn_const hw

end GaussianFoundations.Cube.CubeVolumes
end
end

-- Cube/Volumes/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix Topology MeasureTheory Set GaussianFoundations.Cost

variable {K A s P : Type} [Field K] [Ring A] [DecidableEq s] [Fintype s] [Fintype P]
  {𝒞 : ComplexityMeasureFamily K} {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {ε : ℝ} {x : MatFun (Lam A s)}

variable (s 𝒞) in
theorem scales (hv : Φ.Covers v) (p) (hε : 0 < ε) : Scales s 𝒞 Φ (v p) ε fun j => τ j * ε :=
  ⟨hv.bounded p, hε, fun j => mul_pos (τ_pos j) hε, fun j a b h => by rwa [mul_div_mul_left _ _ (τ_pos j).ne'],
    fun j => cost_one_le_constant 𝒞 Φ hv j p (mul_pos (τ_pos j) hε)⟩

theorem exists_places (hv : Φ.Covers v) (hε : 0 < ε) (hx : x ∈ volumes₀ s 𝒞 Φ) :
    ∃ w : P → MatFun (Lam A s), (∀ p, w p ∈ volumes s 𝒞 Φ (v p) fun j => τ j * ε) ∧
      ∀ m : Mx (Lam A s), Full m.m → Fintype.card P * x m.m ≤ ∑ p, w p m.m := by
  have S (p) := scales s 𝒞 hv p hε
  obtain ⟨w, hw, h⟩ := minimax (isCompact_univ_pi fun p => (S p).isCompact)
    (convex_pi fun _ _ => convex_volumes _ _ _ _)
    (univ_pi_nonempty_iff.2 fun p => ((S p).exists_max (mergeRow A ∅ 0)).imp fun _ => And.left)
    (fun (m : {m : Mx (Lam A s) // Full m.m}) w => ∑ p, w p m.1.m - Fintype.card P * x m.1.m)
    (fun m => (continuous_finsetSum _ fun p _ => (continuous_at _).comp (continuous_apply p)).sub continuous_const)
    (fun m a b t => by
      change ∑ p, ((1 - t) * a p m.1.m + t * b p m.1.m) - _ = _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
    (fun m n => ⟨⟨⟨fromBlocks m.1.m 0 0 n.1.m⟩, full_add m.2 n.2⟩, fun w hw => by
      simp only [fun p => ((S p).isVolume (hw p trivial)).add _ _ m.2 n.2,
        ((scales₀ s 𝒞 Φ).isVolume hx).add _ _ m.2 n.2, Finset.sum_add_distrib]; ring⟩)
    fun ⟨m, hm⟩ => by
      choose w hw l _ using fun p => (S p).exists_max m.m
      obtain ⟨y, -, l₀, le⟩ := (scales₀ s 𝒞 Φ).exists_max m.m
      refine ⟨w, fun p _ => hw p, sub_nonneg.2 ?_⟩
      grw [le x hx]
      refine le_of_tendsto_of_tendsto' (l₀.const_mul _) (tendsto_finsetSum _ fun p _ => l p) fun j => ?_
      simp only [zoom_eq hm, ← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (τ_pos j).le
      simpa [mul_sub] using 𝒞.product Φ s j v _ (m.m.map (magnusAuxiliaryRingMap (τ j))) hv (mul_pos (τ_pos j) hε)
  exact ⟨w, fun p => hw p trivial, fun m hm => sub_nonneg.1 (h ⟨m, hm⟩)⟩

theorem exists_above {v} (S : Scales s 𝒞 Φ v ε fun j => τ j * ε) (hx : x ∈ volumes s 𝒞 Φ v fun j => τ j * ε) :
    ∃ y ∈ volumes₀ s 𝒞 Φ, ∀ (m : Mx (Lam A s)) (b : m.ι → ℝ), Full m.m → (∀ i, 0 ≤ b i) →
      (∀ i k, m.m i k ∈ sized s Φ v (b i)) → x m.m ≤ y m.m + ε * ∑ i, b i := by
  have S₀ := scales₀ s 𝒞 Φ
  obtain ⟨y, hy, h⟩ := minimax S₀.isCompact (convex_volumes _ _ _ _)
    ((S₀.exists_max (mergeRow A ∅ 0)).imp fun _ => And.left)
    (fun (m : Σ m : Mx (Lam A s), {b : m.ι → ℝ // Full m.m ∧ (∀ i, 0 ≤ b i) ∧ ∀ i k, m.m i k ∈ sized s Φ v (b i)}) y =>
      y m.1.m + ε * ∑ i, m.2.1 i - x m.1.m)
    (fun m => ((continuous_at _).add continuous_const).sub continuous_const)
    (fun m a b t => by simp only [combo_apply]; ring)
    (fun ⟨m, b, hm, b0, hb⟩ ⟨n, c, hn, c0, hc⟩ => ⟨⟨⟨fromBlocks m.m 0 0 n.m⟩, Sum.elim b c, full_add hm hn,
      by simp [b0, c0], by simp [hb, hc]⟩, fun y hy => by
      simp [(S.isVolume hx).add _ _ hm hn, (S₀.isVolume hy).add _ _ hm hn]; ring⟩)
    fun ⟨m, b, hm, b0, hb⟩ => by
      obtain ⟨w, -, l, le⟩ := S.exists_max m.m
      obtain ⟨y, hy, l₀, -⟩ := S₀.exists_max (.of fun i k => shift A s (-(ε * b i)) * m.m i k)
      refine ⟨y, hy, sub_nonneg.2 <| ((le x hx).trans (le_of_tendsto_of_tendsto' l l₀ fun j => ?_)).trans ?_⟩
      · rw [zoom_eq hm, zoom_eq (full_rows hm _)]
        refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (τ_pos j).le
        convert 𝒞.compare Φ s j v _ (m.m.map (magnusAuxiliaryRingMap (τ j))) b S.bounded (S.pos' j) b0
          fun i k => magnification_mem_sized _ (hb i k) using 2
        exact Matrix.ext (by simp [mul_assoc])
      · simp [(S₀.isVolume hy).rows _ _ hm, Finset.mul_sum]
  exact ⟨y, hy, fun m b hm b0 hb => sub_nonneg.1 (h ⟨m, b, hm, b0, hb⟩)⟩

theorem exists_volAt (hv : Φ.Covers v) (hx : x ∈ volumes₀ s 𝒞 Φ)
    (short : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → y p m.m = x m.m)
    (all : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → y p m.m = x m.m)
    {C D} (hC : Tails 𝒞 C) (hD : ∀ Z, δ x Z = D * Z.card) : Nonempty (Volumes s Φ v C D) := by
  classical
  choose! w hw mean using fun ε (hε : 0 < ε) => exists_places hv hε hx
  choose! y hy above using fun ε (hε : 0 < ε) p => exists_above (scales s 𝒞 hv p hε) (hw ε hε p)
  refine ⟨x, fun p ε => w ε p, (scales₀ s 𝒞 Φ).isVolume hx, fun p ε hε => (scales s 𝒞 hv p hε).isVolume (hw ε hε p),
    fun z a => volume_tail hC hx z, hD, fun m ε hε => mean ε hε ⟨m⟩, fun m p ε hε hm hs => ?_, fun m p hm => ?_⟩
  · have le (p) (m : Mx (Lam A s)) (hm : Full m.m) (hs : ∀ i k, m.m i k ∈ shorts A s) : w ε p m.m ≤ y ε p m.m := by
      simpa using above ε hε p m 0 hm (fun _ => le_rfl) fun i k => short_sized (hs i k)
    have := short (y ε) (hy ε hε) fun m hm hs => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le p m hm hs)
    exact eq_of_mean (fun p => (le p ⟨m⟩ hm hs).trans (this p ⟨m⟩ hm hs).le) (mean ε hε ⟨m⟩ hm) p
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have pos : ∀ᶠ ε in (U : Filter ℝ), 0 < ε := hU self_mem_nhdsWithin
  choose z hz l using fun p => (scales₀ s 𝒞 Φ).isCompact.ultrafilter_le_nhds' (U.map (y · p))
    (Ultrafilter.mem_map.2 (pos.mono fun ε hε => hy ε hε p))
  have up (m : Mx (Lam A s)) (hm : Full m.m) (p) :
      ∃ u : ℝ → ℝ, Tendsto u U (𝓝 (z p m.m)) ∧ ∀ ε > 0, w ε p m.m ≤ u ε := by
    obtain ⟨b, b0, hb⟩ := ((eventually_ge_atTop 0).and
      (eventually_all.2 fun i => eventually_all.2 fun k => eventually_sized (hv.bounded p) (m.m i k))).exists
    refine ⟨_, ?_, fun ε hε => above ε hε p m (fun _ => b) hm (fun _ => b0) hb⟩
    have l : Tendsto (y · p) U (𝓝 (z p)) := l p
    simpa using (((continuous_at m.m).tendsto _).comp l).add
      ((tendsto_id.mono_left (hU.trans nhdsWithin_le_nhds)).mul_const (∑ _ : m.ι, b))
  choose u lu le using up
  have eq := all z hz fun m hm => ge_of_tendsto (tendsto_finsetSum _ fun p _ => lu m hm p)
    (pos.mono fun ε hε => (mean ε hε m hm).trans (Finset.sum_le_sum fun p _ => le m hm p ε hε))
  have lu (p) : Tendsto (u ⟨m⟩ hm p) U (𝓝 (x m)) := eq p ⟨m⟩ hm ▸ lu ⟨m⟩ hm p
  have low := (lu p).sub ((tendsto_finsetSum .univ fun p _ => lu p).sub_const (Fintype.card P * x m))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self, sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (lu p) (pos.mono fun ε hε => ?_) (pos.mono (le ⟨m⟩ hm p))
  have := Finset.single_le_sum (fun p _ => sub_nonneg.2 (le ⟨m⟩ hm p ε hε)) (Finset.mem_univ p)
  rw [Finset.sum_sub_distrib] at this
  linarith [mean ε hε ⟨m⟩ hm]

theorem exists_volumes {A' : Type} [Ring A'] {Φ' : Coeffs K A'} (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N)
    (hv : Φ.Covers v) {l : ℕ} (hs : Fintype.card s = 4 ^ l) {C} (hC : Tails 𝒞 C) :
    Nonempty (Volumes s Φ v C (sSup (ratios 𝒞 Φ'))) := by
  have cV := (scales₀ s 𝒞 Φ).isCompact
  obtain ⟨co, int, -⟩ := δ_continuous 𝒞 Φ (.univ : Finset s)
  let V := volumes₀ s 𝒞 Φ ∩ (δ · .univ) ⁻¹' Ici (sSup (ratios 𝒞 Φ') * Fintype.card s)
  have c : IsCompact V := cV.of_isClosed_subset (co.preimage_isClosed_of_isClosed cV.isClosed isClosed_Ici) inter_subset_left
  let I := {m : Mx (Lam A s) // Full m.m ∧ ∀ i k, m.m i k ∈ shorts A s}
  obtain ⟨x₁, h₁, e₁⟩ := exists_extreme P c (exists_long hU.symm hN.symm hs) (fun (m : I) w => w m.1.m)
    fun _ => continuous_at _
  obtain ⟨x, ⟨⟨hx, long⟩, same⟩, e⟩ := exists_extreme P (V := V ∩ ⋂ m : I, {w | w m.1.m = x₁ m.1.m})
    (c.inter_right (isClosed_iInter fun _ => isClosed_eq (continuous_at _) continuous_const))
    ⟨x₁, h₁, mem_iInter.2 fun _ => rfl⟩ (fun (m : {m : Mx (Lam A s) // Full m.m}) w => w m.1.m) fun _ => continuous_at _
  replace same (m : I) : x m.1.m = x₁ m.1.m := mem_iInter.1 same m
  replace long : _ ≤ δ x .univ := long
  have short (y : P → MatFun (Lam A s)) (hy : ∀ p, y p ∈ volumes₀ s 𝒞 Φ)
      (h : ∀ m : I, Fintype.card P * x m.1.m ≤ ∑ p, y p m.1.m) : ∀ p (m : I), y p m.1.m = x₁ m.1.m := by
    refine e₁ y (fun p => ⟨hy p, (eq_of_mean (fun p => δ_le hU hN (hy p) .univ) ?_ p).ge⟩) fun m => same m ▸ h m
    grw [Finset.card_univ, long]
    unfold δ
    rw [← integral_const_mul, ← integral_finsetSum _ fun p _ => int _ (hy p)]
    exact integral_mono ((int x hx).const_mul _) (integrable_finsetSum _ fun p _ => int _ (hy p)) fun a =>
      h ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ => Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
  refine exists_volAt hv hx (fun y hy h p m a b => (short y hy (fun m => h _ m.2.1 m.2.2) p ⟨m, a, b⟩).trans
    (same ⟨m, a, b⟩).symm) (fun y hy h p m hm => e y (fun p => ?_) (fun m => h _ m.2) p ⟨m, hm⟩) hC fun Z => ?_
  · have := short y hy (fun m => h _ m.2.1) p
    refine ⟨⟨hy p, long.trans_eq (congrArg _ (funext fun a => ?_))⟩, mem_iInter.2 this⟩
    let m : I := ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ =>
      Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
    exact (same m).trans (this m).symm
  · have := δ_symmDiff hx Z Zᶜ
    rw [symmDiff_compl_self, Finset.top_eq_univ] at this
    rw [← Z.card_add_card_compl, Nat.cast_add] at long
    linarith [δ_le hU hN hx Z, δ_le hU hN hx Zᶜ]

end CubeVolumes

open CubeVolumes GaussianFoundations.Cost in
theorem hasVolumes {K : Type} [Field K] (𝒞 : ComplexityMeasureFamily K) : HasVolumes K := by
  intro U N
  obtain ⟨C, hC⟩ := exists_tails 𝒞
  by_cases h : ∃ (A : Type) (_ : Ring A) (Φ : Coeffs K A), Φ.U = U ∧ Φ.N = N
  · obtain ⟨A', _, Φ', rfl, rfl⟩ := h
    exact ⟨C, _, ratios_pos 𝒞 Φ', fun A _ Φ s _ _ P _ v hU hN hv ⟨l, hs⟩ => exists_volumes hU hN hv hs hC⟩
  · exact ⟨C, 1, one_pos, fun A _ Φ s _ _ P _ v hU hN => (h ⟨A, _, Φ, hU, hN⟩).elim⟩

end GaussianFoundations.Cube
end
end

-- Cube/InfinitelyManySites/CubeAxes.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open GaussianFoundations.Cost GaussianFoundations.Flag
open scoped symmDiff RealInnerProductSpace

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P]

def corner (Z : Finset s) (x : s) : ℝ := if x ∈ Z then 1 / 2 else -(1 / 2)

theorem corner_compl (Z : Finset s) : corner Zᶜ = -corner Z := by ext x; by_cases h : x ∈ Z <;> simp [corner, h]

theorem corner_induction (I : Set s) {p : (s → ℝ) → Prop} (zero : p 0)
    (step : ∀ ξ, ∀ c > (0 : ℝ), ∀ Z, (∀ a ∈ I, ∀ b ∈ I, (a ∈ Z ↔ b ∈ Z)) → p ξ → p (ξ + c • corner Z))
    (ξ : s → ℝ) (h : ∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) : p ξ := by
  suffices ∀ V : Finset ℝ, p fun x => if ξ x ∈ V then ξ x else 0 by simpa using this (.image ξ .univ)
  intro V
  induction V using Finset.induction with
  | empty => exact zero
  | insert r V m ih =>
    obtain l | rfl | l := lt_trichotomy r 0
    · convert step _ (-r) (by simpa) {x | ξ x ≠ r} (by grind) (step _ (-r) (by simpa) ∅ (by simp) ih) using 1
      ext; simp [corner]; grind
    · convert ih using 1; grind
    · convert step _ r l {x | ξ x = r} (by grind) (step _ r l .univ (by simp) ih) using 1
      ext; simp [corner]; grind

namespace Fibre
variable {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ} (F : Fibre s Φ v C D)

variable (D) in
def vec : (s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ s := (2 * √D) • (WithLp.linearEquiv 2 ℝ (s → ℝ)).symm.toLinearMap

def q (ξ : s → ℝ) : Flag (F.L.Sub Unit) := ofVector (fun Z => vec D (corner Z)) F.y (vec D ξ)

variable (hD : 0 < D)
include hD

theorem inner_vec (ξ η : s → ℝ) : ⟪vec D ξ, vec D η⟫ = 4 * D * ∑ x, ξ x * η x := by
  rw [PiLp.inner_apply, Finset.mul_sum]; congr 1; ext x
  simp [vec]; linear_combination 4 * ξ x * η x * Real.sq_sqrt hD.le

theorem euclid : Euclid (fun Z => vec D (corner Z)) F.y where
  opposite Z := ⟨Zᶜ, by simp [corner_compl], add_eq_zero_iff_ae.2 (F.opposite Z)⟩
  le Z Z' := by
    have e x : corner Z x * corner Z' x = 1 / 4 - if x ∈ Z ∆ Z' then 1 / 2 else 0 := by
      simp only [corner, Finset.mem_symmDiff]; grind
    refine le_of_eq_of_le ?_ (F.pair Z Z')
    simp [inner_vec hD, e]; ring

theorem span : Submodule.span ℝ (Set.range fun Z : Finset s => vec D (corner Z)) = ⊤ := top_unique fun ξ _ => by
  convert corner_induction ∅ (p := fun ξ => vec D ξ ∈ Submodule.span ℝ (Set.range fun Z : Finset s => vec D (corner Z)))
    (by simp) (fun ξ c _ Z _ h => by
      rw [map_add, map_smul]; exact add_mem h (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z, rfl⟩)))
    ((2 * √D)⁻¹ • ξ.ofLp) (by simp)
  ext; simp [vec]; field_simp

theorem pair_q (ξ η) : (F.q ξ).pair (F.q η) = 4 * D * ∑ x, ξ x * η x :=
  ((F.euclid hD).pair_eq (span hD) ..).trans (inner_vec hD ..)

theorem q_add : Additive F.q := fun ξ η => by rw [q, map_add]; exact (F.euclid hD).add (span hD) ..

theorem q_smul {c : ℝ} (h : 0 ≤ c) (ξ) : F.q (c • ξ) = c • F.q ξ := by
  rw [q, map_smul]; exact (F.euclid hD).smul (span hD) h _

theorem q_corner (Z) : F.q (corner Z) = F.y Z := (F.euclid hD).single (span hD) Z

theorem q_mem {p : F.L.Sub Unit → Prop} (l : Flag.IsLat p) (h : ∀ j, p (F.c j)) (ξ t) : F.q ξ t ∈ closure {X | p X} :=
  (F.euclid hD).isIn (span hD) (P := (· ∈ closure {X | p X}))
    ⟨subset_closure l.bot, subset_closure l.top, fun a b => map_mem_closure₂ continuous_inf a b fun _ a _ => l.inf a,
      fun a b => map_mem_closure₂ continuous_sup a b fun _ a _ => l.sup a⟩ isClosed_closure
    (fun Z t => let ⟨j, e⟩ := F.step_mem Z t; subset_closure (e ▸ h j)) _ t

theorem q_maps (I : Set s) (a : A) (g) (σ : s → s)
    (h : ∀ Z : Finset s, (∀ a ∈ I, ∀ b ∈ I, (a ∈ Z ↔ b ∈ Z)) → loc g g * swap Z = swap {x | σ x ∈ Z} * loc g g) :
    ∀ ξ : s → ℝ, (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) →
      ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g a : Op A s) • x ∈ F.q (ξ ∘ σ) t := by
  refine corner_induction I (fun t => ?_) fun ξ c hc Z hZ ih t => ?_
  · rw [Pi.zero_comp, (F.q_add hD).zero, Flag.zero_apply]; split <;> simp
  rw [show (ξ + c • corner Z) ∘ σ = ξ ∘ σ + c • corner {x | σ x ∈ Z} by ext; simp [corner]]
  simp only [F.q_add hD _ _, F.q_smul hD hc.le, F.q_corner hD]
  have e (x : Unit → F.L.M) : act (.of fun _ _ : Unit => (MonoidAlgebra.single g a : Op A s)) x =
    (MonoidAlgebra.single g a : Op A s) • x := by ext; simp [act_apply]
  suffices image (.of fun _ _ => (MonoidAlgebra.single g a : Op A s)) ((F.q ξ + c • F.y Z) t) ≤
    (F.q (ξ ∘ σ) + c • F.y {x | σ x ∈ Z}) t from fun x hx => this ⟨x, hx, e x⟩
  rw [Flag.add_apply (F.q (ξ ∘ σ))]; refine le_glb fun b => ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Lin.Sub.mem_sup.1 (add_le_sup (F.q ξ) (c • F.y Z) (a := b) (b := t - b) (by simp) hx)
  rw [Flag.smul_apply _ hc] at hw ⊢
  exact Lin.Sub.mem_sup.2 ⟨_, ih _ u hu, _, F.equivariant a g _ _ (h Z hZ) _ w hw, by simp [e]⟩

theorem gate_smul_mem {I g} (h : IsGate I g) (a : A) {ξ : s → ℝ} (hξ : ∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) :
    ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g a : Op A s) • x ∈ F.q ξ t := by
  refine F.q_maps hD I a g id (fun Z hZ => ?_) ξ hξ
  have (x y : s → Bool) i : g (fun i => if i ∈ Z then x i else y i) i = if i ∈ Z then g x i else g y i := by
    by_cases m : i ∈ I
    · split <;> exact h.reads _ _ (by grind) i m
    · simp [h.writes _ i m]
  ext <;> simp [loc, swap, swapPerm, Function.Involutive.toPerm, this]

theorem move_q {g : Equiv.Perm (s → Bool)} {σ : s → s} (h : ∀ x, g x = x ∘ σ) (ξ) :
    ∀ t, ∀ x ∈ F.q ξ t, (MonoidAlgebra.single g 1 : Op A s) • x ∈ F.q (ξ ∘ σ) t :=
  F.q_maps hD ∅ 1 g σ (fun Z _ => by ext <;> simp [loc, swap, swapPerm, Function.Involutive.toPerm, h]) ξ (by simp)

theorem tail_edge {Z Z' : Finset s} (h : (Z ∆ Z').card = 1) {t : ℝ} (ht : 0 ≤ t) :
    rk (F.q (corner Z - corner Z') (t + 1)) ≤ C * Real.exp (-t) := by
  have e := F.q_add hD (corner Z') (corner Z - corner Z')
  rw [add_sub_cancel, F.q_corner hD, F.q_corner hD] at e
  generalize F.q (corner Z - corner Z') = w at *
  have i := integrates_meanOn (F.y Z') (w (t + 1))
  have j : Integrates _ _ := ⟨i.1.comp_sub_right 1, (MeasureTheory.integral_sub_right_eq_self _ 1).trans i.2⟩
  refine le_trans (le_trans (by simp) (((j.sub i).add (integrates_meanOn (.const 1) (w (t + 1)))).le
    (integrates_excess_shift (F.y Z) (F.y Z') t) fun u => ?_)) (F.tail Z Z' t h ht)
  have := excess_mono₃ (inf_le_add (F.y Z') w (a := u - 1) (b := t + 1) (c := u + t) (by simp)) (le_refl (F.y Z' u))
  rw [← e, excess_eq_rank_sub_rank_inf₂] at this
  have l := rk_mono (by order : F.y Z' (u - 1) ⊓ w (t + 1) ⊓ F.y Z' u ≤ F.y Z' u ⊓ w (t + 1))
  simp only [Flag.const_apply, sub_nonpos]
  split_ifs <;> simp only [top_inf_eq, bot_inf_eq, rk_bot] <;> linarith

theorem tail_single (x : s) {c t : ℝ} (hc : c ≠ 0) (ht : 0 ≤ t) :
    rk (F.q (Pi.single x c) (|c| * (t + 1))) ≤ C * Real.exp (-t) := by
  obtain ⟨Z, Z', h, e⟩ : ∃ Z Z' : Finset s, (Z ∆ Z').card = 1 ∧ Pi.single x c = |c| • (corner Z - corner Z') := by
    obtain l | l := le_total 0 c
    exacts [⟨{x}, ∅, by simp [symmDiff_def], by ext; simp [corner]; grind⟩,
      ⟨∅, {x}, by simp [symmDiff_def], by ext; simp [corner]; grind⟩]
  rw [e, F.q_smul hD (abs_nonneg c), Flag.smul_apply _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  exact F.tail_edge hD h ht

end Fibre
end GaussianFoundations.Cube
end
end

-- Graphs/OrderRatios.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]

private theorem tail_mem (I : L.Sheaf Unit) (v a) : tail I v a ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

structure Amplifies (R : L.Sheaf Unit → L.Sheaf Unit → Prop) : Prop where
  sorted {I I'} : R I I' → ∀ m k, ∃ K K', R K K' ∧ ∀ v a,
    tail K v a = 1 - binTail (1 - tail I v a) m k ∧ tail K' v a = 1 - binTail (1 - tail I' v a) m k
  mul {I I' J J'} : R I I' → R J J' → ∃ K K', R K K' ∧ ∀ v : L.Place, law K v = law I v ∗ law J v ∧ law K' v = law I' v ∗ law J' v

variable {R : L.Sheaf Unit → L.Sheaf Unit → Prop} {v v' : L.Place} {a b a' b' : ℝ} {I I' J J' K : L.Sheaf Unit}

theorem Amplifies.flip (h : Amplifies R) : Amplifies (flip R) where
  sorted r m k := let ⟨K, K', r, e⟩ := h.sorted r m k; ⟨K', K, r, fun v a => (e v a).symm⟩
  mul r s := let ⟨K, K', r, e⟩ := h.mul r s; ⟨K', K, r, fun v => (e v).symm⟩

def Gap (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (v v' : L.Place) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ I I', R I I' ∧ tail I v a < ε ∧ 1 - ε < tail I' v' b

theorem Amplifies.gap (h : Amplifies R) (r : R I I') (l : tail I v a < tail I' v' b) : Gap R v v' a b := by
  intro ε hε
  obtain ⟨t, h1, h2⟩ := exists_between (sub_lt_sub_left l 1)
  have m1 := tail_mem I v a
  have m2 := tail_mem I' v' b
  have t0 : 0 ≤ t := by linarith [m2.2]
  have l1 := tendsto_binTail_zero (p := 1 - tail I' v' b) (k := fun m => ⌈t * m⌉₊) (by linarith [m2.2]) (by linarith [m2.1]) h1
    (.of_forall fun m => Nat.le_ceil _)
  have l2 := tendsto_binTail_one (p := 1 - tail I v a) (k := fun m => ⌈t * m⌉₊) (by linarith [m1.2]) (by linarith [m1.1]) h2
    (.of_forall fun m => (Nat.ceil_lt_add_one (by positivity)).le)
  obtain ⟨m, e1, e2⟩ := ((l1.eventually_lt_const hε).and (l2.eventually_const_lt (sub_lt_self 1 hε))).exists
  obtain ⟨K, K', r, e⟩ := h.sorted r m ⌈t * m⌉₊
  exact ⟨K, K', r, by rw [(e v a).1]; linarith, by rw [(e v' b).2]; linarith⟩

theorem tail_add_bounds (e : law K v = law I v ∗ law J v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail K v (a + b) ≤ tail I v a + tail J v b ∧ tail I v a * tail J v b ≤ tail K v (a + b) := by
  unfold tail
  rw [e, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi, ENNReal.ofReal_add ha hb]
  constructor
  · refine (measureReal_mono (s₂ := Ioi (ENNReal.ofReal a) ×ˢ univ ∪ univ ×ˢ Ioi (ENNReal.ofReal b)) fun x hx => ?_).trans
      ((measureReal_union_le _ _).trans (by simp))
    by_contra n
    simp only [mem_union, Set.mem_prod, mem_Ioi, mem_univ, and_true, true_and, not_or, not_lt] at n
    exact (add_le_add n.1 n.2).not_gt hx
  · rw [← measureReal_prod_prod]; exact measureReal_mono fun x hx => ENNReal.add_lt_add hx.1 hx.2

theorem Gap.add (h : Amplifies R) (g : Gap R v v' a b) (g' : Gap R v v' a' b') (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    Gap R v v' (a + a') (b + b') := by
  intro ε hε
  obtain ⟨I, I', r, h1, h2⟩ := g _ (half_pos hε)
  obtain ⟨J, J', s, h3, h4⟩ := g' _ (half_pos hε)
  obtain ⟨K, K', r, e⟩ := h.mul r s
  refine ⟨K, K', r, by linarith [(tail_add_bounds (e v).1 ha ha').1], ?_⟩
  nlinarith [(tail_add_bounds (e v').2 hb hb').2, mul_nonneg (sub_nonneg.2 (tail_mem I' v' b).2) (sub_nonneg.2 (tail_mem J' v' b').2)]

theorem Gap.nat_mul (h : Amplifies R) (g : Gap R v v' a b) (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) : Gap R v v' (n * a) (n * b) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using g
  | succ n _ ih => simpa [add_mul] using ih.add h g (by positivity) (by positivity) ha hb

def Concordant (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (v v' : L.Place) : Prop :=
  ∀ ⦃I I' J J'⦄, R I I' → R J J' → ∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → a < a' → 0 ≤ b' → b' < b →
    (tail J v a' - tail I v a) + (tail I' v' b - tail J' v' b') ≤ 1

theorem Concordant.cross (c : Concordant R v v') (h : Amplifies R) (r : R I I') (s : R J J') (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (l : tail I v a < tail I' v' b) (l' : tail J' v' b' < tail J v a') : a' * b ≤ a * b' := by
  by_contra! n
  have pa : 0 < a' := ha'.lt_of_ne (by rintro rfl; nlinarith)
  obtain ⟨j, j', hj, hj', h1, h2⟩ : ∃ j j' : ℕ, 1 ≤ j ∧ 1 ≤ j' ∧ j * a < j' * a' ∧ j' * b' < j * b := by
    obtain ⟨j, hj⟩ := exists_nat_gt (a' * b' / (a' * b - a * b'))
    have j0 : (0 : ℝ) < j := lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hj
    rw [div_lt_iff₀ (by linarith)] at hj
    refine ⟨j, ⌊j * a / a'⌋₊ + 1, by exact_mod_cast j0, by simp, ?_, ?_⟩ <;> push_cast
    · rw [← div_lt_iff₀ pa]; exact Nat.lt_floor_add_one _
    · have := (le_div_iff₀ pa).1 (Nat.floor_le (a := j * a / a') (by positivity))
      refine lt_of_mul_lt_mul_right ?_ ha'
      nlinarith [mul_le_mul_of_nonneg_right this hb']
  obtain ⟨I, I', r, e1, e2⟩ := (h.gap r l).nat_mul h ha hb hj (1 / 4) (by norm_num)
  obtain ⟨J', J, s, e3, e4⟩ := (h.flip.gap s l').nat_mul h.flip hb' ha' hj' (1 / 4) (by norm_num)
  linarith [c r s (by positivity) h1 (by positivity) h2]

def Crosses (I : L.Sheaf Unit) (t : ℝ) (v : L.Place) : Prop := t < tail I v 0 ∧ ∃ n : ℕ, tail I v n < t

theorem Concordant.exists_ratio (c : Concordant R v v') (h : Amplifies R) (s : R J J') {t : ℝ} (x : Crosses J t v) (x' : Crosses J' t v') :
    ∃ c > 0, ∀ I I', R I I' → ∀ b, tail I v (c * b) = tail I' v' b := by
  let S := {c : ℝ | 0 ≤ c ∧ ∃ b > 0, ∃ I I', R I I' ∧ tail I v (c * b) < tail I' v' b}
  have mem {I I' a b} (r : R I I') (ha : 0 ≤ a) (hb : 0 < b) (l : tail I v a < tail I' v' b) : a / b ∈ S :=
    ⟨by positivity, b, hb, I, I', r, by rwa [div_mul_cancel₀ _ hb.ne']⟩
  have ne : S.Nonempty := by
    obtain ⟨b, hb, l⟩ := exists_lt_tail x'.1
    obtain ⟨n, hn⟩ := x.2
    exact ⟨_, mem s n.cast_nonneg hb (hn.trans l)⟩
  have low {J J' a b} (s : R J J') (ha : 0 ≤ a) (hb : 0 ≤ b) (l : tail J' v' b < tail J v a) : a ≤ sInf S * b := by
    have : S ⊆ {c | a ≤ c * b} := fun d ⟨d0, e, e0, I, I', r, k⟩ =>
      le_of_mul_le_mul_right (by linarith [c.cross h r s (by positivity) e0.le ha hb k l]) e0
    exact closure_minimal this (isClosed_le (by fun_prop) (by fun_prop)) (csInf_mem_closure ne ⟨0, fun _ h => h.1⟩)
  have pos : 0 < sInf S := by
    obtain ⟨a, ha, l⟩ := exists_lt_tail x.1
    obtain ⟨n, hn⟩ := x'.2
    exact pos_of_mul_pos_left (ha.trans_le (low s ha.le n.cast_nonneg (hn.trans l))) n.cast_nonneg
  have key I I' (r : R I I') b (hb : 0 ≤ b) : tail I v (sInf S * b) = tail I' v' b := by
    refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨a, ha, l⟩ := exists_lt_tail l
      exact (low r (le_trans (by positivity) ha.le) hb l).not_gt ha
    · obtain ⟨e, he, l⟩ := exists_lt_tail l
      have := (le_div_iff₀ (hb.trans_lt he)).1 (csInf_le (s := S) ⟨0, fun _ h => h.1⟩ (mem r (by positivity) (hb.trans_lt he) l))
      nlinarith
  refine ⟨_, pos, fun I I' r b => (le_total 0 b).elim (key I I' r b) fun hb => ?_⟩
  simpa [tail, ENNReal.ofReal_of_nonpos hb, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pos.le hb)] using key I I' r 0 le_rfl

end GaussianFoundations.Graphs
end
end

-- Galois/CompactGroups/Main.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Filter Topology

instance groupFacts : GroupFacts where
  split p c o s k :=
    have ⟨s, c, e, h⟩ := exists_section p (isProperMap_of_ker p c o s k) s
    ⟨s, c, e, fun t g _ => h t g⟩
  compact p c o s k := ⟨(isProperMap_of_ker p c o s k).isCompact_preimage isCompact_univ⟩

theorem noSmallSubgroups_of_injective {G A : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A)
    (c : Continuous ρ) (i : Function.Injective ρ) : NoSmallSubgroups G := by
  refine ⟨_, c.tendsto' 1 1 ρ.map_one (Metric.closedBall_mem_nhds 1 one_half_pos), fun S h => S.eq_bot_iff_forall.2 fun g m => ?_⟩
  have h {g} (m : g ∈ S) : ‖ρ g - 1‖ ≤ 1 / 2 := mem_closedBall_iff_norm.1 (h m)
  have (n : ℕ) : ‖ρ g - 1‖ ≤ (2 / 3) ^ n := by
    induction n generalizing g with
    | zero => linarith [h m]
    | succ n ih =>
      have := norm_sub_le_of_le (ih _ (S.mul_mem m m)) (norm_mul_le_of_le (h m) (le_refl ‖ρ g - 1‖))
      rw [show ρ (g * g) - 1 - (ρ g - 1) * (ρ g - 1) = (2 : ℝ) • (ρ g - 1) by rw [map_mul, two_smul]; noncomm_ring, norm_smul, Real.norm_two] at this
      rw [pow_succ]; linarith
  exact i (by simpa [sub_eq_zero] using ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) this)

theorem exists_lie (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ (H : Type) (_ : Group H) (_ : MetricSpace H) (_ : IsTopologicalGroup H) (_ : IsIsometricSMul H H) (_ : IsIsometricSMul Hᵐᵒᵖ H)
      (π : G →* H), NoSmallSubgroups H ∧ Continuous π ∧ Function.Surjective π ∧ ∀ g, π g = 1 → g ∈ V := by
  obtain ⟨A, _, ρ, c, u, h⟩ : ∃ (A : Type) (_ : CStarAlgebra A) (ρ : G →* A), Continuous ρ ∧ (∀ g, star (ρ g) = ρ g⁻¹) ∧ ∀ g, ρ g = 1 → g ∈ V :=
    have ⟨d, h⟩ := exists_rep n
    open scoped Matrix.Norms.L2Operator in ⟨Matrix (Fin d) (Fin d) ℂ, inferInstance, h⟩
  let π : G →* unitary A := ρ.codRestrict _ fun g => by simp [Unitary.mem_iff, u, ← map_mul]
  exact ⟨π.range, inferInstance, inferInstance, inferInstance,
    ⟨fun a => .of_dist_eq fun x y => by simp [Subtype.dist_eq, dist_eq_norm, ← mul_sub]⟩,
    ⟨fun a => .of_dist_eq fun x y => by simp [Subtype.dist_eq, dist_eq_norm, ← sub_mul]⟩, π.rangeRestrict,
    noSmallSubgroups_of_injective ((unitary A).subtype.comp π.range.subtype) (continuous_subtype_val.comp continuous_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective), (c.subtype_mk _).subtype_mk _, π.rangeRestrict_surjective, fun g e => h g congr($e.1.1)⟩

end GaussianFoundations.Galois
end
end

-- CompactLieGroups/Defs.lean
section
namespace GaussianFoundations.Lie
variable (G : Type*) [Group G] [TopologicalSpace G]

class IsLie : Prop where
  out : Galois.NoSmallSubgroups G

structure IsSimple : Prop where
  noncomm : ∃ a b : G, a * b ≠ b * a
  normal (N : Subgroup G) : N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

def IsSemisimple [IsTopologicalGroup G] : Prop := Finite (Subgroup.center (Subgroup.connectedComponentOfOne G))

abbrev SpecialOrthogonalThree := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

def IsQuaternionic : Prop := Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree) ∨ Nonempty (G ≃ₜ* SU2)

end GaussianFoundations.Lie
end

-- Cube/InfinitelyManySites/FlagLimits.lean
section
noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open MeasureTheory Filter Topology Set

theorem fourth_le {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {y : Flag α} {B c : ℝ} (pos : 0 < c)
    (h : ∀ t ≥ (0 : ℝ), Flag.tails y (c * (t + 1)) ≤ B * Real.exp (-t)) : Integrable (· ^ 4) y.law ∧
    ∫ x, x ^ 4 ∂y.law ≤ c ^ 4 * rk (⊤ : α) + ∑' k : ℕ, (c * (k + 2)) ^ 4 * (B * Real.exp (-k)) := by
  have hB : 0 ≤ B := by simpa using (Flag.tails_nonneg ..).trans (h 0 le_rfl)
  have s : Summable fun k : ℕ => (c * (k + 2)) ^ 4 * (B * Real.exp (-k)) :=
    (((summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 one_pos)).mul_left (c ^ 4 * B * Real.exp 2)).congr
      fun k => by simp [Real.exp_add, Real.exp_neg]; field_simp
  suffices l : ∫⁻ x, .ofReal (x ^ 4) ∂y.law ≤ .ofReal (c ^ 4 * rk (⊤ : α) + ∑' k : ℕ, (c * (k + 2)) ^ 4 * (B * Real.exp (-k))) by
    have p : 0 ≤ᵐ[y.law] fun x : ℝ => x ^ 4 := .of_forall fun x => by dsimp; positivity
    have := rk_nonneg (⊤ : α)
    exact ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal p).2 (l.trans_lt ENNReal.ofReal_lt_top)⟩,
      (integral_eq_lintegral_of_nonneg_ae p (by fun_prop)).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) l)⟩
  refine (lintegral_mono (g := fun x => .ofReal (c ^ 4) + ∑' k : ℕ,
    (Ici (c * (k + 1)) ∪ (Ici (-(c * (k + 1))))ᶜ).indicator (fun _ => .ofReal ((c * (k + 2)) ^ 4)) x) fun x => ?_).trans ?_
  · have e : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
    have l := (div_le_iff₀' pos).1 (Nat.le_ceil (|x| / c))
    have l' := (lt_div_iff₀' pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := |x| / c) (by positivity)))
    rw [e]; obtain h | h := le_or_gt ⌈|x| / c⌉₊ 1
    · exact le_add_right (by gcongr; exact l.trans (mul_le_of_le_one_right pos.le (mod_cast h)))
    obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' h
    rw [e] at l l'; push_cast at l l'
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum k))
    rw [indicator_of_mem (by simp; grind)]; gcongr
  rw [lintegral_add_left measurable_const, lintegral_tsum fun k => (measurable_const.indicator (by measurability)).aemeasurable,
    ENNReal.ofReal_add (mul_nonneg (by positivity) (rk_nonneg _)) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_) <;> rw [ENNReal.ofReal_mul (by positivity)]
  · rw [lintegral_const, ← y.law_univ, ofReal_measureReal]
  rw [lintegral_indicator_const (by measurability), ← ofReal_measureReal, Flag.tails_eq y.law_univ y.law_Ici (by positivity)]
  gcongr; exact h k (by positivity)

theorem exists_flags {I Ξ : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K] [Complete K]
    {Q : Families L} (Λ : UltraOn 𝒰 Q K) (y : Ξ → ∀ i, Flag ((L i).Sub Unit)) (hQ : ∀ ξ t, Q fun i => y ξ i t)
    (h : ∀ ξ, ∃ B, ∃ c > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ t ≥ (0 : ℝ), Flag.tails (y ξ i) (c * (t + 1)) ≤ B * Real.exp (-t)) :
    ∃ z : Ξ → Flag (K.Sub Unit), (∀ ξ t, Tendsto (fun s => Λ.lim fun i => y ξ i s) (𝓝[<] t) (𝓝 (z ξ t))) ∧
      (∀ ξ η, Tendsto (fun i => (y ξ i).pair (y η i)) 𝒰 (𝓝 ((z ξ).pair (z η)))) ∧
      ∀ ξ, Integrable (fun x => x ^ 4) (z ξ).law := by
  let Γ : Flag.Lim (K.Sub Unit) (𝒰 : Filter I) fun i => (L i).Sub Unit := ⟨fun X a => Q X ∧ Λ.lim X = a, ⟨Q.top, Λ.lim_top⟩,
    fun h h' => ⟨Q.inf h.1 h'.1, by rw [Λ.lim_inf h.1 h'.1, h.2, h'.2]⟩, fun h => h.2 ▸ Λ.tendsto_rk h.1⟩
  choose B c pos h using h
  have four ξ := (h ξ).mono fun i h => fourth_le (pos ξ) h
  simp only [rk_top] at four
  have U ξ : Flag.UnifSq 𝒰 (y ξ) := .of_fourth (four ξ)
  have r ξ t : Γ.Rel (y ξ · t) (Λ.lim (y ξ · t)) := ⟨hQ ξ t, rfl⟩
  have t ξ := Γ.tends_reg (r ξ) (Γ.tame (r ξ) (U ξ))
  exact ⟨_, fun ξ => Flag.tendsto_reg (Γ.tame (r ξ) (U ξ)), fun ξ η => (t ξ).pair (t η) (U ξ) (U η),
    fun ξ => ((t ξ).integral_le (U ξ) (continuous_pow 4) (B := 0) (fun _ => by positivity) tendsto_const_nhds (four ξ)).1⟩

end GaussianFoundations.Cube.InfiniteSiteLimit
end
end

