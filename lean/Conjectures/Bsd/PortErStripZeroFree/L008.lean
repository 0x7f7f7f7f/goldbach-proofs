import Conjectures.Bsd.PortErStripZeroFree.L005

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Flag/MonotoneFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α) {φ ψ : ℝ → ℝ} {P : α → Prop} {c : ℝ}

def ofVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (Y : ℝ → α) (anti : Antitone Y)
    (hX : MemLp X 2 P) (h1 : P.real univ = rk (⊤ : α)) (h : ∀ t, P.real {ω | t ≤ X ω} = rk (Y t)) : Flag α :=
  ⟨Y, anti, P.map X, inferInstance, (map_measureReal_apply_of_aemeasurable hX.aemeasurable .univ).trans h1,
    fun t => (map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici).trans (h t),
    (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).2 hX⟩

theorem law_ofVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (Y : ℝ → α) (anti)
    (hX : MemLp X 2 P) (h1 h) : (ofVar Y anti hX h1 h).law = P.map X :=
  law_eq _ fun t => (map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici).trans (h t)

structure Score (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  closed (t : ℝ) : IsClosed {x | t ≤ φ x}
  growth : ∃ C D, ∀ x, |φ x| ≤ C * |x| + D

namespace Score

theorem of_continuous (m : Monotone φ) (c : Continuous φ) (C D : ℝ) (g : ∀ x, |φ x| ≤ C * |x| + D) : Score φ :=
  ⟨m, fun _ => isClosed_le continuous_const c, C, D, g⟩

theorem of_lipschitz {K} (m : Monotone φ) (h : LipschitzWith K φ) : Score φ := .of_continuous m h.continuous K |φ 0| fun x => by
  have := h.dist_le_mul x 0; simp only [Real.dist_eq, sub_zero] at this; linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]

theorem id : Score fun x => x := .of_lipschitz monotone_id .id
theorem const (c : ℝ) : Score fun _ => c := .of_lipschitz monotone_const (.const c)
theorem add (c : ℝ) : Score (· + c) := .of_continuous (monotone_id.add_const c) (by fun_prop) 1 |c| (by simp [abs_add_le])
theorem mul (h : 0 ≤ c) : Score (c * ·) := .of_continuous (monotone_id.const_mul h) (by fun_prop) |c| 0 (by simp)
protected theorem max (c : ℝ) : Score (max · c) := .of_lipschitz (monotone_id.max monotone_const) (LipschitzWith.id.max_const c)
protected theorem min (c : ℝ) : Score (min · c) := .of_lipschitz (monotone_id.min monotone_const) (LipschitzWith.id.min_const c)

theorem floor : Score fun x => ⌊x⌋ :=
  ⟨Int.cast_mono.comp Int.floor_mono, fun t => by simp only [← Int.ceil_le, Int.le_floor]; exact isClosed_Ici, 1, 1, fun x => by
    have := Int.floor_le x; have := Int.lt_floor_add_one x; grind⟩

theorem cases (h : Score φ) (t : ℝ) : (∀ x, ¬t ≤ φ x) ∨ (∀ x, t ≤ φ x) ∨ ∃ a, ∀ x, t ≤ φ x ↔ a ≤ x := by
  refine or_iff_not_imp_left.2 fun n => or_iff_not_imp_left.2 fun b => ?_
  push Not at n b
  have b : BddBelow {x | t ≤ φ x} := b.imp fun a ha x hx => (h.mono.reflect_lt (ha.trans_le hx)).le
  exact ⟨_, fun x => ⟨fun hx => csInf_le b hx, fun hx => le_trans ((h.closed t).csInf_mem n b) (h.mono hx)⟩⟩

theorem comp (h : Score φ) (h' : Score ψ) : Score fun x => φ (ψ x) := by
  refine ⟨h.mono.comp h'.mono, fun t => ?_, ?_⟩
  · obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [e] <;> simp [h'.closed]
  · obtain ⟨C, D, g⟩ := h.growth; obtain ⟨C', D', g'⟩ := h'.growth
    exact ⟨|C| * C', |C| * D' + D, fun x => by nlinarith [g (ψ x), g' x, abs_nonneg C, le_abs_self C, abs_nonneg (ψ x)]⟩

theorem memLp (h : Score φ) : MemLp φ 2 y.law :=
  let ⟨C, D, g⟩ := h.growth
  ((y.memLp.abs.const_mul C).add (memLp_const D)).mono' h.mono.measurable.aestronglyMeasurable (.of_forall g)

end Score

open Classical in
def on (U : Set ℝ) : α := if U = ∅ then ⊥ else if BddBelow U then y (sInf U) else ⊤

@[simp] theorem on_empty : y.on ∅ = ⊥ := by simp [on]
@[simp] theorem on_univ : y.on univ = ⊤ := by simp [on]
@[simp] theorem on_Ici (a : ℝ) : y.on {x | a ≤ x} = y a := by simp [on, Ici_def, nonempty_Ici.ne_empty, bddBelow_Ici]

theorem on_mono (h : Score φ) (h' : Score ψ) {s t : ℝ} (l : ∀ x, s ≤ φ x → t ≤ ψ x) : y.on {x | s ≤ φ x} ≤ y.on {x | t ≤ ψ x} := by
  obtain e | e | ⟨a, e⟩ := h.cases s <;> obtain e' | e' | ⟨b, e'⟩ := h'.cases t <;> simp only [e, e'] at l ⊢ <;> try (simp; done)
  · simp at l
  · linarith [l (b - 1) trivial]
  · exact (l a le_rfl).elim
  · simpa using y.antitone (l a le_rfl)

def comp (φ : ℝ → ℝ) (h : Score φ) : Flag α :=
  ofVar (fun t => y.on {x | t ≤ φ x}) (fun _ _ l => y.on_mono h h fun _ => l.trans) (h.memLp y) y.law_univ fun t => by
    obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [e, on_Ici] <;> simp [Ici_def]

section
variable (h : Score φ) (h' : Score ψ) {t a : ℝ}

theorem comp_eq_on (t : ℝ) : y.comp φ h t = y.on {x | t ≤ φ x} := rfl
theorem comp_apply (e : ∀ x, t ≤ φ x ↔ a ≤ x) : y.comp φ h t = y a := by simp [comp_eq_on, e]
theorem comp_apply_top (e : ∀ x, t ≤ φ x) : y.comp φ h t = ⊤ := by simp [comp_eq_on, e]
theorem comp_apply_bot (e : ∀ x, φ x < t) : y.comp φ h t = ⊥ := by simp [comp_eq_on, (e _).not_ge]
theorem law_comp : (y.comp φ h).law = y.law.map φ := law_ofVar ..
@[simp] theorem comp_id (h) : y.comp (fun x => x) h = y := ext fun _ => y.comp_apply h fun _ => .rfl
theorem comp_le_comp (l : ∀ x, φ x ≤ ψ x) : y.comp φ h ≤ y.comp ψ h' := fun _ => y.on_mono h h' fun x e => e.trans (l x)

theorem comp_comp : (y.comp ψ h').comp φ h = y.comp (fun x => φ (ψ x)) (h.comp h') := by
  apply Flag.ext; intro t; obtain e | e | ⟨a, e⟩ := h.cases t <;> simp only [comp_eq_on, e, on_Ici] <;> simp

theorem comp_mono {y z : Flag α} (h : Score φ) (l : y ≤ z) : y.comp φ h ≤ z.comp φ h := le_def.2 fun t => by
  obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e, le_def.1 l]

theorem joint_comp : joint (y.comp φ h) (z.comp ψ h') = (joint y z).map fun p => (φ p.1, ψ p.2) :=
  joint_eq_map _ _ (h.mono.measurable.prodMap h'.mono.measurable) fun s t => by
    obtain e | e | ⟨a, e⟩ := h.cases s <;> obtain e' | e' | ⟨b, e'⟩ := h'.cases t <;> simp [comp_eq_on, e, e']

theorem integral_comp (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ x, f x ∂(y.comp φ h).law = ∫ x, f (φ x) ∂y.law := by
  rw [law_comp, integral_map h.mono.measurable.aemeasurable hf.aestronglyMeasurable]

theorem integral_joint_comp (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint (y.comp φ h) (z.comp ψ h') = ∫ p, f (φ p.1, ψ p.2) ∂joint y z := by
  rw [joint_comp]; exact integral_map (h.mono.measurable.prodMap h'.mono.measurable).aemeasurable hf.aestronglyMeasurable

theorem integral_joint_comp_self (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) :
    ∫ p, f p ∂joint (y.comp φ h) (y.comp ψ h') = ∫ x, f (φ x, ψ x) ∂y.law := by
  have := h.mono.measurable; have := h'.mono.measurable
  rw [integral_joint_comp y y h h' f, joint_self, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]

theorem mean_comp : (y.comp φ h).mean = ∫ x, φ x ∂y.law := y.integral_comp h _
theorem norm_comp_sq : ‖y.comp φ h‖ ^ 2 = ∫ x, φ x ^ 2 ∂y.law := by rw [norm_sq, y.integral_comp h _]
theorem pair_comp : pair (y.comp φ h) z = ∫ p, φ p.1 * p.2 ∂joint y z := by
  simpa [pair] using integral_joint_comp y z h .id fun p => p.1 * p.2
theorem d2_comp_sq : d2 (y.comp φ h) y ^ 2 = ∫ x, (φ x - x) ^ 2 ∂y.law := by
  simpa [d2_sq_eq_integral] using integral_joint_comp_self y h .id fun p => (p.1 - p.2) ^ 2

end

def ind (Y : α) : Flag α := by
  refine ofVar (P := volume.restrict (Ioc 0 (rk (⊤ : α)))) (X := (Iic (rk Y)).indicator fun _ => 1)
    (fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then Y else ⊥) (fun s t l => ?_) ((memLp_const 1).indicator measurableSet_Iic.nullMeasurableSet) (by simp) fun t => ?_
  · dsimp only; split_ifs <;> first | (exfalso; linarith) | simp
  · simp only [indicator_apply, mem_Iic]; split_ifs with h h'
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = univ by grind]; simp
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = Iic (rk Y) by grind]; simp [Iic_inter_Ioc_of_le (rk_le_top Y)]
    · rw [show {ω : ℝ | t ≤ if ω ≤ rk Y then 1 else 0} = ∅ by grind]; simp

theorem ind_apply (Y : α) (t : ℝ) : ind Y t = if t ≤ 0 then ⊤ else if t ≤ 1 then Y else ⊥ := rfl

def const (c : ℝ) : Flag α := (ind ⊥).comp _ (.const c)

theorem const_apply (c t : ℝ) : (const c : Flag α) t = if t ≤ c then ⊤ else ⊥ := by split_ifs with h <;> simp [const, comp_eq_on, h]
@[simp] theorem comp_const (h) : y.comp (fun _ => c) h = const c := by apply Flag.ext; intro t; by_cases h : t ≤ c <;> simp [const, comp_eq_on, h]

instance instZero : Zero (Flag α) := ⟨const 0⟩

@[simp] theorem const_zero : (const 0 : Flag α) = 0 := rfl
protected theorem zero_apply (t : ℝ) : (0 : Flag α) t = if t ≤ 0 then ⊤ else ⊥ := const_apply 0 t

def shift (c : ℝ) : Flag α := y.comp _ (.add c)

instance : SMul ℝ (Flag α) := ⟨fun c y => y.comp _ (.mul (le_max_right c 0))⟩

theorem smul_def (c : ℝ) : c • y = y.comp _ (.mul (le_max_right c 0)) := rfl
theorem smul_eq (h : 0 ≤ c) : c • y = y.comp _ (.mul h) := by simp [smul_def, h]
@[simp] theorem shift_apply (c t : ℝ) : y.shift c t = y (t - c) := y.comp_apply _ (by simp)
protected theorem smul_apply (h : 0 < c) (t : ℝ) : (c • y) t = y (t / c) := y.comp_apply _ (by simp [h.le, div_le_iff₀' h])
@[simp] theorem shift_zero : y.shift 0 = y := by apply Flag.ext; intro; simp
@[simp] theorem shift_shift (c d : ℝ) : (y.shift c).shift d = y.shift (c + d) := by apply Flag.ext; intro; simp [sub_sub, add_comm]
@[simp] theorem shift_const (c d : ℝ) : (const c : Flag α).shift d = const (c + d) := by apply Flag.ext; intro; simp [const_apply]
@[simp] protected theorem one_smul : (1 : ℝ) • y = y := by simp [smul_def]
@[simp] protected theorem zero_smul : (0 : ℝ) • y = 0 := by simp [smul_def]
theorem const_comp (h : Score φ) : (const c : Flag α).comp φ h = const (φ c) := by rw [const, comp_comp, comp_const]
@[simp] protected theorem smul_zero (c : ℝ) : c • (0 : Flag α) = 0 := (const_comp _).trans (by simp)
protected theorem smul_smul {d : ℝ} (h : 0 ≤ c) (h' : 0 ≤ d) : c • d • y = (c * d) • y := by
  simp [smul_eq, h, h', mul_nonneg h h', comp_comp, mul_assoc]
theorem smul_shift (h : 0 ≤ c) (d : ℝ) : c • y.shift d = (c • y).shift (c * d) := by simp [smul_eq, h, shift, comp_comp, mul_add]

@[simp] theorem mean_const (c : ℝ) : (const c : Flag α).mean = rk (⊤ : α) * c := by rw [const, mean_comp]; simp
@[simp] theorem mean_zero : (0 : Flag α).mean = 0 := by simpa using mean_const (α := α) 0
@[simp] theorem mean_shift (c : ℝ) : (y.shift c).mean = y.mean + rk (⊤ : α) * c := by
  rw [shift, mean_comp, integral_add y.integrable (by simp)]; simp [mean]
theorem mean_smul (h : 0 ≤ c) : (c • y).mean = c * y.mean := by rw [smul_eq y h, mean_comp, integral_const_mul, mean]

@[simp] theorem pair_const_left (c : ℝ) : pair (const c) y = c * y.mean := by rw [const, pair_comp, integral_const_mul, mean_snd]
@[simp] theorem pair_const_right (c : ℝ) : pair y (const c) = c * y.mean := by simp [pair_comm y]
@[simp] theorem pair_zero_left : pair 0 y = 0 := by simpa using y.pair_const_left 0
@[simp] theorem pair_zero_right : pair y 0 = 0 := by simp [pair_comm y]
@[simp] protected theorem norm_zero : ‖(0 : Flag α)‖ = 0 := by simpa only [pair_self, sq_eq_zero_iff] using pair_zero_left (0 : Flag α)
@[simp] theorem d2_zero : d2 y 0 = ‖y‖ := by simp [d2_eq]
@[simp] protected theorem norm_eq_zero {y : Flag α} : ‖y‖ = 0 ↔ y = 0 := by rw [← d2_zero, d2_eq_zero]

theorem pair_shift_left (c : ℝ) : pair (y.shift c) z = pair y z + c * z.mean := by rw [shift, pair_comp, integral_quad y z 0 1 0 0 c 0]; ring
theorem pair_shift_right (c : ℝ) : pair y (z.shift c) = pair y z + c * y.mean := by simp only [pair_comm y, pair_shift_left]
theorem pair_smul_left (h : 0 ≤ c) : pair (c • y) z = c * pair y z := by rw [smul_eq y h, pair_comp, integral_quad y z 0 c 0 0 0 0]; ring
theorem pair_smul_right (h : 0 ≤ c) : pair y (c • z) = c * pair y z := by simp only [pair_comm y, pair_smul_left _ _ h]

theorem norm_shift_sq (c : ℝ) : ‖y.shift c‖ ^ 2 = ‖y‖ ^ 2 + 2 * c * y.mean + rk (⊤ : α) * c ^ 2 := by
  rw [← pair_self, pair_shift_left, pair_shift_right]; simp; ring
protected theorem norm_smul (h : 0 ≤ c) : ‖c • y‖ = c * ‖y‖ := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg h (by simp)), ← pair_self, pair_smul_left _ _ h, pair_smul_right _ _ h, pair_self]; ring
@[simp] theorem d2_shift (c : ℝ) : d2 (y.shift c) (z.shift c) = d2 y z := by rw [d2, shift, shift, integral_joint_comp _ _ _ _ _]; simp [d2]
theorem d2_smul (h : 0 ≤ c) : d2 (c • y) (c • z) = c * d2 y z := by
  rw [← sq_eq_sq₀ (by simp) (mul_nonneg h (by simp))]
  simp only [mul_pow, d2_sq, pair_smul_left _ _ h, pair_smul_right _ _ h, Flag.norm_smul _ h]; ring

instance : Lattice (Flag α) where
  inf y z := ofVar (fun t => y t ⊓ z t) (y.antitone.inf z.antitone) ((memLp_fst y z).inf (memLp_snd y z)) (by simp) (by simp)
  sup y z := ofVar (fun t => y t ⊔ z t) (y.antitone.sup z.antitone) ((memLp_fst y z).sup (memLp_snd y z)) (by simp) (by simp)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' t := le_inf (h t) (h' t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' t := sup_le (h t) (h' t)

@[simp] protected theorem inf_apply (t : ℝ) : (y ⊓ z) t = y t ⊓ z t := rfl
@[simp] protected theorem sup_apply (t : ℝ) : (y ⊔ z) t = y t ⊔ z t := rfl
theorem law_inf : (y ⊓ z).law = (joint y z).map fun p => min p.1 p.2 := law_ofVar ..
theorem law_sup : (y ⊔ z).law = (joint y z).map fun p => max p.1 p.2 := law_ofVar ..

variable {y z}

theorem In.comp (H : y.In P) (hP : IsLat P) (h : Score φ) : (y.comp φ h).In P := fun t => by
  obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e, H _, hP.bot, hP.top]
theorem In.shift (H : y.In P) (c : ℝ) : (y.shift c).In P := fun t => by simp [H _]
theorem In.smul (H : y.In P) (hP : IsLat P) (c : ℝ) : (c • y).In P := H.comp hP _
theorem In.inf (H : y.In P) (H' : z.In P) (hP : IsLat P) : (y ⊓ z).In P := fun t => hP.inf (H t) (H' t)
theorem In.sup (H : y.In P) (H' : z.In P) (hP : IsLat P) : (y ⊔ z).In P := fun t => hP.sup (H t) (H' t)
theorem IsLat.ind (hP : IsLat P) {Y : α} (h : P Y) : (ind Y).In P := fun t => by rw [ind_apply]; split_ifs; exacts [hP.top, h, hP.bot]
theorem IsLat.const (hP : IsLat P) (c : ℝ) : (const c).In P := (hP.ind hP.bot).comp hP _
theorem IsLat.zero (hP : IsLat P) : (0 : Flag α).In P := hP.const 0

end GaussianFoundations.Flag
end
end

-- Flag/CompleteLattice.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable [CompleteSpace α] {ι : Type*} {P : α → Prop}

theorem exists_tendsto [SemilatticeSup ι] [Nonempty ι] {Y : ι → α} (h : Monotone Y ∨ Antitone Y) : ∃ a, Tendsto Y atTop (𝓝 a) := by
  have c : CauchySeq fun i => rk (Y i) := h.elim
    (fun h => (tendsto_atTop_ciSup (rk_strictMono.monotone.comp h) ⟨_, forall_mem_range.2 fun _ => rk_le_top _⟩).cauchySeq)
    fun h => (tendsto_atTop_ciInf (rk_strictMono.monotone.comp_antitone h) ⟨_, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => (Metric.cauchySeq_iff'.1 c ε hε).imp fun N hN n l => ?_)
  have := abs_lt.1 (Real.dist_eq .. ▸ hN n l)
  obtain h | h := h
  · rw [dist_comm, dist_of_le (h l)]; linarith
  · rw [dist_of_le (h l)]; linarith

open Classical in
theorem exists_tendsto_finset_inf (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.inf Y) atTop (𝓝 a) := exists_tendsto (.inr fun _ _ => Finset.inf_mono)
open Classical in
theorem exists_lub (Y : ι → α) : ∃ a, Tendsto (fun s : Finset ι => s.sup Y) atTop (𝓝 a) := exists_tendsto (.inl fun _ _ => Finset.sup_mono)

def glb (Y : ι → α) : α := (exists_tendsto_finset_inf Y).choose
def lub (Y : ι → α) : α := (exists_lub Y).choose

theorem tendsto_finset_inf_glb (Y : ι → α) : Tendsto (fun s : Finset ι => s.inf Y) atTop (𝓝 (glb Y)) := (exists_tendsto_finset_inf Y).choose_spec
theorem tendsto_lub (Y : ι → α) : Tendsto (fun s : Finset ι => s.sup Y) atTop (𝓝 (lub Y)) := (exists_lub Y).choose_spec

theorem eventually_mem_finset (i : ι) : ∀ᶠ s : Finset ι in atTop, i ∈ s := (eventually_ge_atTop {i}).mono (by simp)

theorem glb_le (Y : ι → α) (i : ι) : glb Y ≤ Y i := le_of_tendsto (tendsto_finset_inf_glb Y) ((eventually_mem_finset i).mono fun _ => Finset.inf_le)
theorem le_lub (Y : ι → α) (i : ι) : Y i ≤ lub Y := ge_of_tendsto (tendsto_lub Y) ((eventually_mem_finset i).mono fun _ => Finset.le_sup)

variable {Y : ι → α} {a : α}

theorem le_glb (h : ∀ i, a ≤ Y i) : a ≤ glb Y := ge_of_tendsto' (tendsto_finset_inf_glb Y) fun _ => Finset.le_inf fun i _ => h i
theorem lub_le (h : ∀ i, Y i ≤ a) : lub Y ≤ a := le_of_tendsto' (tendsto_lub Y) fun _ => Finset.sup_le fun i _ => h i

theorem IsLat.glb (hP : IsLat P) (c : IsClosed {a | P a}) (h : ∀ i, P (Y i)) : P (glb Y) :=
  c.mem_of_tendsto (tendsto_finset_inf_glb Y) (.of_forall fun _ => Finset.inf_induction (p := P) hP.top (fun _ h _ => hP.inf h) fun i _ => h i)
theorem IsLat.lub (hP : IsLat P) (c : IsClosed {a | P a}) (h : ∀ i, P (Y i)) : P (lub Y) :=
  c.mem_of_tendsto (tendsto_lub Y) (.of_forall fun _ => Finset.sup_induction (p := P) hP.bot (fun _ h _ => hP.sup h) fun i _ => h i)

end GaussianFoundations.Flag
end
end

-- Flag/Integrals.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
structure Integrates (g : ℝ → ℝ) (v : ℝ) : Prop where
  integrable : Integrable g
  eq : ∫ t, g t = v

namespace Integrates
variable {f g : ℝ → ℝ} {u v : ℝ}

theorem add (h : Integrates f u) (h' : Integrates g v) : Integrates (fun t => f t + g t) (u + v) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
theorem sub (h : Integrates f u) (h' : Integrates g v) : Integrates (fun t => f t - g t) (u - v) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩
theorem mul (h : Integrates f u) (c : ℝ) : Integrates (fun t => c * f t) (c * u) := ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : ι → ℝ} (h : ∀ i, Integrates (f i) (u i)) :
    Integrates (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, u i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by rw [integral_finsetSum _ fun i _ => (h i).1]; simp only [(h _).2]⟩
theorem congr (h : Integrates f u) (e : ∀ t, f t = g t) (e' : u = v) : Integrates g v := funext e ▸ e' ▸ h
theorem le (h : Integrates f u) (h' : Integrates g v) (l : ∀ t, f t ≤ g t) : u ≤ v := h.2 ▸ h'.2 ▸ integral_mono h.1 h'.1 l
theorem unique (h : Integrates f u) (h' : Integrates g v) (e : ∀ t, f t = g t) : u = v := by rw [← h.2, ← h'.2, funext e]
theorem ae_eq (h : Integrates f u) (h' : Integrates g v) (l : ∀ t, f t ≤ g t) (e : v ≤ u) : ∀ᵐ t, f t = g t :=
  (integral_eq_iff_of_ae_le h.1 h'.1 (.of_forall l)).1 (by rw [h.2, h'.2]; exact (h.le h' l).antisymm e)
theorem zero : Integrates (fun _ => 0) 0 := ⟨by simp, by simp⟩
theorem on {S : Set ℝ} (h : Integrates f u) (m : MeasurableSet S) (e : ∀ t, f t = S.indicator g t) : IntegrableOn g S ∧ ∫ t in S, g t = u :=
  have h := h.congr e rfl
  ⟨(integrable_indicator_iff m).1 h.1, integral_indicator (f := g) m ▸ h.2⟩

end Integrates

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X Z f : Ω → ℝ}

theorem integrates_swap {k : Ω → ℝ → ℝ} (m : Measurable fun p : Ω × ℝ => k p.1 p.2) (mf : Measurable f) (pos : ∀ ω t, 0 ≤ k ω t)
    (h : ∀ ω, Integrates (k ω) (X ω)) (i : Integrable (fun ω => f ω * X ω) P) :
    Integrates (fun t => ∫ ω, f ω * k ω t ∂P) (∫ ω, f ω * X ω ∂P) := by
  have : Integrable (Function.uncurry fun ω t => f ω * k ω t) (P.prod volume) := by
    refine (integrable_prod_iff ((mf.comp measurable_fst).mul m).aestronglyMeasurable).2
      ⟨.of_forall fun ω => (h ω).1.const_mul (f ω), i.norm.congr (.of_forall fun ω => ?_)⟩
    simp [abs_of_nonneg (pos _ _), integral_const_mul, (h ω).2, Integrates.zero.le (h ω) (pos ω)]
  exact ⟨this.integral_prod_right, by rw [← integral_integral_swap this]; simp only [integral_const_mul, (h _).2]⟩

theorem integrates_between (mX : Measurable X) (mZ : Measurable Z) (mf : Measurable f) (i : Integrable (fun ω => f ω * max (X ω - Z ω) 0) P) :
    Integrates (fun t => ∫ ω in {ω | t ≤ X ω ∧ Z ω < t}, f ω ∂P) (∫ ω, f ω * max (X ω - Z ω) 0 ∂P) := by
  refine (integrates_swap (k := fun ω => (Ioc (Z ω) (X ω)).indicator fun _ => 1) ?_ mf (fun _ => indicator_nonneg (by simp))
    (fun ω => ⟨by simp [integrable_indicator_iff], by simp⟩) i).congr (fun t => ?_) rfl
  · simp only [indicator_apply, mem_Ioc]; exact Measurable.ite (by measurability) measurable_const measurable_const
  · rw [← integral_indicator (by measurability)]; simp [indicator_apply, and_comm]

theorem integrates_layers (mX : Measurable X) (mf : Measurable f) (i : Integrable f P) (i' : Integrable (fun ω => f ω * X ω) P) :
    Integrates (fun t => (∫ ω in {ω | t ≤ X ω}, f ω ∂P) - if t ≤ 0 then ∫ ω, f ω ∂P else 0) (∫ ω, f ω * X ω ∂P) := by
  have j {Z : Ω → ℝ} (m : Measurable Z) (h : ∀ ω, |Z ω| ≤ |X ω|) : Integrable (fun ω => f ω * Z ω) P :=
    i'.mono (mf.mul m).aestronglyMeasurable (.of_forall fun ω => by simp only [norm_mul]; gcongr; exact h ω)
  have j1 := j (Z := fun ω => max (X ω - 0) 0) (by fun_prop) (by grind)
  have j2 := j (Z := fun ω => max (0 - X ω) 0) (by fun_prop) (by grind)
  refine ((integrates_between mX measurable_const mf j1).sub (integrates_between measurable_const mX mf j2)).congr (fun t => ?_) ?_
  · split_ifs with h
    · rw [← integral_add_compl (s := {ω | t ≤ X ω}) (by measurability) i]; simp [h, h.not_gt, compl_def]
    · simp [h, not_le.1 h]
  · rw [← integral_sub j1 j2]; simp [← mul_sub]

theorem integral_posPart_sq (mX : Measurable X) (i : MemLp X 2 P) : IntegrableOn (fun a => ∫ ω, max (X ω - a) 0 ∂P) (Ioi 0) ∧
    ∫ a in Ioi 0, ∫ ω, max (X ω - a) 0 ∂P = (∫ ω, max (X ω) 0 ^ 2 ∂P) / 2 := by
  have e (x : ℝ) : (Ioi 0).indicator (fun a => max (x - a) 0) = (Ioc 0 (max x 0)).indicator (max x 0 - ·) := by
    ext a; simp only [indicator_apply]; grind
  refine ((integrates_swap (P := P) (f := fun _ => 1) (X := fun ω => max (X ω) 0 ^ 2 / 2) (k := fun ω => (Ioi 0).indicator fun a => max (X ω - a) 0)
    ?_ measurable_const (fun _ => indicator_nonneg (by simp)) (fun ω => ?_) ((i.pos_part.integrable_sq.div_const 2).const_mul 1)).congr
    (fun _ => rfl) (by simp [integral_div])).on measurableSet_Ioi fun t => ?_
  · simp only [indicator_apply, mem_Ioi]; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  · rw [e]; refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 (Continuous.integrableOn_Ioc (by fun_prop)), ?_⟩
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_comp_sub_left fun x => x]; simp
  · by_cases h : 0 < t <;> simp [h]

theorem integral_sq_eq (mX : Measurable X) (i : MemLp X 2 P) :
    IntegrableOn (fun a => ∫ ω, max (X ω - a) 0 ∂P + ∫ ω, max (-X ω - a) 0 ∂P) (Ioi 0) ∧
    ∫ ω, X ω ^ 2 ∂P = 2 * ∫ a in Ioi 0, (∫ ω, max (X ω - a) 0 ∂P + ∫ ω, max (-X ω - a) 0 ∂P) := by
  have h := integral_posPart_sq mX i
  have h' := integral_posPart_sq (X := fun ω => -X ω) mX.neg i.neg
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1, h.2, h'.2, ← add_div, mul_div_cancel₀ _ two_ne_zero, ← integral_add i.pos_part.integrable_sq i.neg_part.integrable_sq]
  congr 1; ext ω; obtain h | h := le_total (X ω) 0 <;> simp [h]

end

variable (y z : Flag α) {c : ℝ}

theorem integrates_excess₂ : Integrates (fun t => exc (y t) (z t)) (∫ p, max (p.1 - p.2) 0 ∂joint y z) := by
  simpa using integrates_between (P := joint y z) (f := fun _ => 1) measurable_fst measurable_snd measurable_const
    (((memLp_sub y z).integrable one_le_two).pos_part.const_mul 1)

theorem integrates_excess_shift (a : ℝ) : Integrates (fun t => exc (y (t + a)) (z t)) (∫ p, max (p.1 - p.2 - a) 0 ∂joint y z) :=
  (integrates_excess₂ (y.shift (-a)) (z.shift 0)).congr (by simp) (by rw [shift, shift, integral_joint_comp _ _ _ _ _]; congr! 3; ring)

theorem integrates_excess_swap : Integrates (fun t => exc (z t) (y t)) (∫ p, max (-(p.1 - p.2)) 0 ∂joint y z) := by
  simpa [integral_swap y z] using integrates_excess₂ z y

theorem integrates_rk_sub : Integrates (fun t => rk (y t) - rk (z t)) (y.mean - z.mean) := by
  have i := (memLp_sub y z).integrable one_le_two
  refine ((integrates_excess₂ y z).sub (integrates_excess_swap y z)).congr (fun t => by linarith [excess_swap₂ (y t) (z t)]) ?_
  simp only [← integral_sub i.pos_part i.neg_part, max_zero_sub_max_neg_zero_eq_self]
  simp [integral_sub (integrable_fst y z) (integrable_snd y z)]

theorem integrates_abs : Integrates (fun t => dist (y t) (z t)) (∫ p, |p.1 - p.2| ∂joint y z) := by
  have i := (memLp_sub y z).integrable one_le_two
  refine ((integrates_excess₂ y z).add (integrates_excess_swap y z)).congr (fun t => rfl) ?_
  simp only [← integral_add i.pos_part i.neg_part, max_zero_add_max_neg_zero_eq_abs_self]

theorem mean_sup : (y ⊔ z).mean = z.mean + ∫ p, max (p.1 - p.2) 0 ∂joint y z := by
  rw [(integrates_excess₂ y z).unique (integrates_rk_sub (y ⊔ z) z) fun _ => rfl]; ring

theorem integral_joint_const (c : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p ∂joint y (const c) = ∫ x, f (x, c) ∂y.law := by
  simpa using integral_joint_comp_self y .id (.const c) f

theorem integral_above (a : ℝ) : IntegrableOn (fun t => rk (y t)) (Ioi a) ∧ ∫ t in Ioi a, rk (y t) = ∫ x, max (x - a) 0 ∂y.law :=
  ((integrates_excess₂ y (const a)).congr (fun _ => rfl) (integral_joint_const y a _)).on measurableSet_Ioi fun t => by
    by_cases h : t ≤ a <;> simp [const_apply, indicator_apply, h]

theorem integral_below (a : ℝ) : IntegrableOn (fun t => rk (⊤ : α) - rk (y t)) (Iic a) ∧
    ∫ t in Iic a, (rk (⊤ : α) - rk (y t)) = ∫ x, max (a - x) 0 ∂y.law :=
  ((integrates_excess_swap y (const a)).congr (fun _ => rfl) (by rw [integral_joint_const y a _]; simp)).on measurableSet_Iic fun t => by
    by_cases h : t ≤ a <;> simp [const_apply, exc, h]

instance instMetricSpace : MetricSpace (Flag α) where
  dist y z := ∫ p, |p.1 - p.2| ∂joint y z
  dist_self y := (integrates_abs y y).unique .zero (by simp)
  dist_comm y z := (integrates_abs y z).unique (integrates_abs z y) fun _ => dist_comm ..
  dist_triangle x y z := (integrates_abs x z).le ((integrates_abs x y).add (integrates_abs y z)) fun _ => dist_triangle ..
  eq_of_dist_eq_zero {y z} h := eq_of_ae <|
    ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs).1 h).mono (by simp [sub_eq_zero])

theorem dist_def : dist y z = ∫ p, |p.1 - p.2| ∂joint y z := rfl
theorem integrates_dist : Integrates (fun t => dist (y t) (z t)) (dist y z) := integrates_abs y z

theorem dist_eq_inf : dist y z = y.mean + z.mean - 2 * (y ⊓ z).mean := by
  rw [(integrates_dist y z).unique ((integrates_rk_sub y (y ⊓ z)).add (integrates_rk_sub z (y ⊓ z))) (by simp [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, inf_comm])]; ring

protected theorem dist_of_le {y z : Flag α} (h : y ≤ z) : dist y z = z.mean - y.mean := by rw [dist_eq_inf, inf_eq_left.2 h]; ring
theorem le_shift (h : 0 ≤ c) : y ≤ y.shift c := le_def.2 fun t => by rw [shift_apply]; apply y.antitone; linarith

theorem dist_le_of_le_shift {y z : Flag α} (h : 0 ≤ c) (l : y ≤ z.shift c) : dist y z ≤ 2 * c * rk (⊤ : α) + z.mean - y.mean := by
  have := dist_triangle_right y z (z.shift c)
  rw [Flag.dist_of_le l, Flag.dist_of_le (z.le_shift h), mean_shift] at this; linarith

theorem abs_mean_sub_le : |y.mean - z.mean| ≤ dist y z := by
  rw [dist_eq_inf, abs_le]; constructor <;> linarith [mean_mono (inf_le_left : y ⊓ z ≤ y), mean_mono (inf_le_right : y ⊓ z ≤ z)]

theorem dist_sq_le : dist y z ^ 2 ≤ rk (⊤ : α) * d2 y z ^ 2 := sq_le_of_quad fun t => by
  have i := (memLp_sub y z).integrable_sq
  have := integral_mono (((memLp_sub y z).integrable one_le_two).abs.const_mul (2 * t)) (i.add (integrable_const (t ^ 2)))
    fun p => by simpa [add_comm] using two_mul_le_add_sq t |p.1 - p.2|
  simp only [integral_const_mul, integral_add' i (integrable_const _), ← dist_def, ← d2_sq_eq_integral, integral_const, joint_univ, smul_eq_mul] at this
  linarith

theorem dist_comp {φ : ℝ → ℝ} (h : Score φ) : dist (y.comp φ h) y = ∫ x, |φ x - x| ∂y.law := by
  simpa [dist_def] using integral_joint_comp_self y h .id fun p => |p.1 - p.2|
@[simp] theorem dist_shift (c : ℝ) : dist (y.shift c) (z.shift c) = dist y z := by
  rw [dist_def, shift, shift, integral_joint_comp _ _ _ _ _]; simp [dist_def]
protected theorem dist_smul (h : 0 ≤ c) : dist (c • y) (c • z) = c * dist y z := by
  rw [dist_def, smul_eq _ h, smul_eq _ h, integral_joint_comp _ _ _ _ _]; simp [dist_def, ← mul_sub, integral_const_mul, h]

def meanOn (Z : α) : ℝ := ∫ s, (rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0)

theorem integrates_restrict (t : ℝ) :
    Integrates (fun s => rk (y s ⊓ z t) - if s ≤ 0 then rk (z t) else 0) (∫ p in {p | t ≤ p.2}, p.1 ∂joint y z) := by
  refine (integrates_layers (P := (joint y z).restrict {p | t ≤ p.2}) (f := fun _ => 1) measurable_fst measurable_const (integrable_const _)
    ((integrable_fst y z).restrict.const_mul 1)).congr (fun s => ?_) (by simp)
  simp only [integral_const, measureReal_restrict_apply_univ]
  rw [measureReal_restrict_apply (by measurability), ← ofPred_and]; simp

theorem integrates_meanOn (Z : α) : Integrates (fun s => rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0) (y.meanOn Z) :=
  ⟨by simpa [ind_apply, one_pos.not_ge] using (integrates_restrict y (ind Z) 1).1, rfl⟩

theorem integrates_mean : Integrates (fun s => rk (y s) - if s ≤ 0 then rk (⊤ : α) else 0) y.mean := by
  simpa [Flag.zero_apply, apply_ite rk] using integrates_rk_sub y 0

theorem meanOn_step (t : ℝ) : y.meanOn (z t) = ∫ p in {p | t ≤ p.2}, p.1 ∂joint y z := (integrates_restrict y z t).2
@[simp] theorem meanOn_top : y.meanOn ⊤ = y.mean := (y.integrates_meanOn ⊤).unique y.integrates_mean (by simp)
@[simp] theorem meanOn_bot : y.meanOn ⊥ = 0 := by simp [meanOn]

theorem integrates_pair : Integrates (fun t => y.meanOn (z t) - if t ≤ 0 then y.mean else 0) (pair y z) := by
  simpa [meanOn_step, pair] using integrates_layers measurable_snd measurable_fst (integrable_fst y z) (integrable_mul y z)

@[simp] theorem pair_ind (Z : α) : pair y (ind Z) = y.meanOn Z := by
  simpa using ((integrates_pair y (ind Z)).on (S := Ioc 0 1) (g := fun _ => y.meanOn Z) measurableSet_Ioc fun t => by
    simp only [ind_apply, apply_ite y.meanOn, meanOn_top, meanOn_bot, indicator_apply]; grind).2.symm

@[simp] theorem meanOn_ind (Y Z : α) : (ind Y).meanOn Z = rk (Y ⊓ Z) := by
  simpa using ((integrates_meanOn (ind Y) Z).on (S := Ioc 0 1) (g := fun _ => rk (Y ⊓ Z)) measurableSet_Ioc fun t => by
    by_cases h : t ≤ 0 <;> by_cases h' : t ≤ 1 <;> simp [ind_apply, indicator_apply, h, h']).2.symm

@[simp] theorem mean_ind (Y : α) : (ind Y).mean = rk Y := by simpa using meanOn_ind Y ⊤
@[simp] theorem meanOn_const (c : ℝ) (Z : α) : (const c).meanOn Z = c * rk Z := by rw [← pair_ind, pair_const_left, mean_ind]
@[simp] theorem meanOn_zero (Z : α) : meanOn 0 Z = 0 := by simpa using meanOn_const 0 Z

theorem integrates_covOn (Z : α) :
    Integrates (fun s => rk (⊤ : α) * rk (y s ⊓ Z) - rk (y s) * rk Z) (rk (⊤ : α) * y.meanOn Z - y.mean * rk Z) :=
  (((y.integrates_meanOn Z).mul (rk (⊤ : α))).sub (y.integrates_mean.mul (rk Z))).congr (fun t => by split_ifs <;> ring) (by ring)

theorem integrates_cov : Integrates (fun t => rk (⊤ : α) * y.meanOn (z t) - y.mean * rk (z t)) (rk (⊤ : α) * pair y z - y.mean * z.mean) :=
  (((integrates_pair y z).mul (rk (⊤ : α))).sub (z.integrates_mean.mul y.mean)).congr (fun t => by split_ifs <;> ring) rfl

theorem hoeffding : ∫ t, ∫ s, (rk (⊤ : α) * rk (y s ⊓ z t) - rk (y s) * rk (z t)) = rk (⊤ : α) * pair y z - y.mean * z.mean := by
  simp only [(y.integrates_covOn _).2, (integrates_cov y z).2]

end GaussianFoundations.Flag
end
end

-- Flag/Map.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α) (f : Map α β)

namespace Map

@[simp] theorem coe_mk (f : α → β) (a b c d) : ⇑(Map.mk f a b c d) = f := rfl
theorem mono {a b : α} (h : a ≤ b) : f a ≤ f b := f.mono' h
@[simp] theorem bot : f ⊥ = ⊥ := f.bot'
@[simp] theorem top : f ⊤ = ⊤ := f.top'
theorem inf_le (a b : α) : f (a ⊓ b) ≤ f a ⊓ f b := f.mono'.map_inf_le a b
theorem le_sup (a b : α) : f a ⊔ f b ≤ f (a ⊔ b) := f.mono'.le_map_sup a b

theorem bound : ∃ C : NNReal, ∀ a b, a ≤ b → rk (f b) - rk (f a) ≤ C * (rk b - rk a) :=
  let ⟨C, h⟩ := f.bound'
  ⟨C.toNNReal, fun a b l => (h a b l).trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (sub_nonneg.2 (rk_mono l)))⟩

theorem continuous : Continuous f :=
  let ⟨C, h⟩ := f.bound
  LipschitzWith.continuous <| .of_dist_le_mul (K := C) fun a b => by
    simp only [dist_eq_rk]; linarith [h _ _ (inf_le_sup : a ⊓ b ≤ a ⊔ b), rk_mono (f.inf_le a b), rk_mono (f.le_sup a b)]

def ofScale (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (c : ℝ) (h : ∀ a, rk (f a) = c * rk a) : Map α β :=
  ⟨f, mono, by simpa using h ⊥, top, c, fun a b _ => by simp [h, mul_sub]⟩

def ofRk (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (h : ∀ a, rk (f a) = rk a) : Map α β := ofScale f mono top 1 (by simp [h])

protected def id : Map α α := ofRk id monotone_id rfl fun _ => rfl

def comp {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) (f : Map α β) : Map α γ :=
  ⟨fun a => g (f a), g.mono'.comp f.mono', by simp, by simp, let ⟨C, h⟩ := g.bound; let ⟨D, h'⟩ := f.bound
    ⟨C * D, fun a b l => (h _ _ (f.mono l)).trans (by rw [mul_assoc]; gcongr; exact h' a b l)⟩⟩

@[simp] theorem coe_ofScale (f : α → β) (a b c d) : ⇑(ofScale f a b c d) = f := rfl
@[simp] theorem coe_ofRk (f : α → β) (a b c) : ⇑(ofRk f a b c) = f := rfl
@[simp] theorem id_apply (a : α) : Map.id a = a := rfl
@[simp] theorem comp_apply {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) (a : α) : g.comp f a = g (f a) := rfl

end Map

theorem exists_law_map : ∃ (C : NNReal) (ν : Measure ℝ), ν ≤ C • y.law ∧ IsLaw (fun t => f (y t)) ν := by
  obtain ⟨C, h⟩ := f.bound
  obtain ⟨ν, l, e⟩ := exists_tail_le (C • y.law) (F := fun t => rk (f (y t))) (fun s t l => by dsimp only; exact rk_mono (f.mono (y.antitone l)))
    (fun s t l => by simpa [mul_sub] using h _ _ (y.antitone l)) (by simp) (fun t => by simpa using h ⊥ (y t) bot_le)
  have := isFiniteMeasure_of_le _ l
  refine ⟨C, ν, l, this, tendsto_nhds_unique (tail_atBot ν) ?_, e, (y.memLp.smul_measure (c := C) (by simp)).mono_measure l⟩
  simpa [e] using tendsto_rk ((f.continuous.tendsto _).comp y.tendsto_atBot)

def map : Flag β :=
  ⟨fun t => f (y t), f.mono'.comp_antitone y.antitone, let ⟨_, ν, _, h⟩ := exists_law_map y f; ⟨ν, h⟩⟩

@[simp] theorem map_apply (t : ℝ) : y.map f t = f (y t) := rfl
@[simp] theorem map_id : y.map .id = y := rfl
theorem map_map {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] (g : Map β γ) : (y.map f).map g = y.map (g.comp f) := rfl
theorem map_mono {y z : Flag α} (h : y ≤ z) : y.map f ≤ z.map f := fun t => f.mono (h t)

theorem law_map_le : ∃ C : NNReal, (y.map f).law ≤ C • y.law :=
  let ⟨C, _, l, h⟩ := exists_law_map y f
  have := h.finite
  ⟨C, (y.map f).law_eq h.tail ▸ l⟩

variable {y} in
theorem integrable_map {g : ℝ → ℝ} (h : Integrable g y.law) : Integrable g (y.map f).law :=
  let ⟨_, l⟩ := y.law_map_le f
  h.smul_measure_nnreal.mono_measure l

variable {y} in
theorem LawSupportedIn.map {S : Set ℝ} (h : y.LawSupportedIn S) : (y.map f).LawSupportedIn S :=
  let ⟨C, l⟩ := y.law_map_le f
  ae_mono l (Measure.ae_smul_measure h C)

@[simp] theorem map_comp {φ : ℝ → ℝ} (h : Score φ) : (y.comp φ h).map f = (y.map f).comp φ h := by
  apply Flag.ext; intro t; obtain e | e | ⟨a, e⟩ := h.cases t <;> simp [comp_eq_on, e]
@[simp] theorem map_shift (c : ℝ) : (y.shift c).map f = (y.map f).shift c := map_comp ..
@[simp] protected theorem map_smul (c : ℝ) : (c • y).map f = c • y.map f := map_comp ..
@[simp] theorem map_ind (Y : α) : (ind Y).map f = ind (f Y) := by apply Flag.ext; intro; simp [ind_apply, apply_ite f]
@[simp] theorem map_const (c : ℝ) : (const c).map f = const c := by apply Flag.ext; intro; simp [const_apply, apply_ite f]
@[simp] protected theorem map_zero : map 0 f = 0 := map_const f 0

section
variable {ι : Type*} {β : ι → Type*} [∀ i, Lattice (β i)] [∀ i, BoundedOrder (β i)] [∀ i, RankLattice (β i)]

structure Grades (s : Finset ι) (w : ι → ℝ) (f : ∀ i, Map α (β i)) : Prop where
  nonneg (i) : 0 ≤ w i
  rk_eq (a) : ∑ i ∈ s, w i * rk (f i a) = rk a

namespace Grades
variable {s : Finset ι} {w : ι → ℝ} {f : ∀ i, Map α (β i)} (h : Grades s w f) (y z : Flag α)
include h

theorem law : ∑ i ∈ s, (w i).toNNReal • (y.map (f i)).law = y.law := .symm <| y.law_eq fun t => by
  rw [← h.rk_eq, Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => by finiteness]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Measure.real]; simp [h.nonneg]

theorem integral {g : ℝ → ℝ} (i : Integrable g y.law) : ∑ i ∈ s, w i * ∫ x, g x ∂(y.map (f i)).law = ∫ x, g x ∂y.law := by
  rw [← h.law y, integral_finsetSum_measure fun _ _ => (integrable_map _ i).smul_measure_nnreal]; simp [NNReal.smul_def, h.nonneg]

theorem mean : ∑ i ∈ s, w i * (y.map (f i)).mean = y.mean := h.integral y y.integrable
theorem norm_sq : ∑ i ∈ s, w i * ‖y.map (f i)‖ ^ 2 = ‖y‖ ^ 2 := by simpa only [Flag.norm_sq] using h.integral y y.integrable_sq

theorem rk_inf_le (a b : α) : rk (a ⊓ b) ≤ ∑ i ∈ s, w i * rk (f i a ⊓ f i b) := by
  rw [← h.rk_eq]; gcongr with i; exacts [h.nonneg i, rk_mono ((f i).inf_le a b)]

theorem integrates_meanOn (Z : α) : Integrates (fun t => ∑ i ∈ s, w i * rk (f i (y t) ⊓ f i Z) - rk (y t ⊓ Z))
    (∑ i ∈ s, w i * (y.map (f i)).meanOn (f i Z) - y.meanOn Z) :=
  ((Integrates.sum s fun i => ((y.map (f i)).integrates_meanOn (f i Z)).mul (w i)).sub (y.integrates_meanOn Z)).congr
    (fun t => by split_ifs <;> simp [mul_sub, h.rk_eq]) rfl

theorem integrates_pair : Integrates (fun t => ∑ i ∈ s, w i * (y.map (f i)).meanOn (f i (z t)) - y.meanOn (z t))
    (∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) - pair y z) :=
  ((Integrates.sum s fun i => ((y.map (f i)).integrates_pair (z.map (f i))).mul (w i)).sub (y.integrates_pair z)).congr
    (fun t => by split_ifs <;> simp [mul_sub, h.mean]) rfl

theorem meanOn_le (Z : α) : y.meanOn Z ≤ ∑ i ∈ s, w i * (y.map (f i)).meanOn (f i Z) :=
  sub_nonneg.1 (Integrates.zero.le (h.integrates_meanOn y Z) fun _ => sub_nonneg.2 (h.rk_inf_le ..))

theorem pair_le : pair y z ≤ ∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) :=
  sub_nonneg.1 (Integrates.zero.le (h.integrates_pair y z) fun _ => sub_nonneg.2 (h.meanOn_le ..))

theorem pair_eq (e : ∀ a b, ∑ i ∈ s, w i * rk (f i (y a) ⊓ f i (z b)) = rk (y a ⊓ z b)) :
    ∑ i ∈ s, w i * pair (y.map (f i)) (z.map (f i)) = pair y z :=
  sub_eq_zero.1 ((h.integrates_pair y z).unique .zero fun _ => (h.integrates_meanOn y _).unique .zero (by simp [e]))

theorem d2_sq_le : ∑ i ∈ s, w i * d2 (y.map (f i)) (z.map (f i)) ^ 2 ≤ d2 y z ^ 2 := by
  simp only [d2_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.norm_sq, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  linarith [h.pair_le y z]

theorem dist_le : ∑ i ∈ s, w i * dist (y.map (f i)) (z.map (f i)) ≤ dist y z :=
  (Integrates.sum s fun i => (integrates_dist _ _).mul (w i)).le (integrates_dist y z) fun t => by
    simp only [dist_eq_rk, ← h.rk_eq, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub (rk_mono ((f i).le_sup ..)) (rk_mono ((f i).inf_le ..))) (h.nonneg i)

end Grades
end

structure Map.Scales (c : ℝ) : Prop where
  pos : 0 < c
  rk_eq (a) : rk (f a) = c * rk a

structure Map.IsSpec : Prop where
  rk_eq (a) : rk (f a) = rk a

structure Map.IsEmb : Prop extends f.IsSpec where
  inf (a b) : f (a ⊓ b) = f a ⊓ f b

namespace Map.Scales
variable {f} {c : ℝ} (h : f.Scales c) (y z : Flag α)
include h

theorem grades : Grades {()} (fun _ => c⁻¹) fun _ => f := ⟨fun _ => inv_nonneg.2 h.pos.le, by simp [h.rk_eq, h.pos.ne']⟩
theorem law : (y.map f).law = c.toNNReal • y.law := law_eq _ (by simp [h.rk_eq, h.pos.le])
theorem integral (g : ℝ → ℝ) : ∫ x, g x ∂(y.map f).law = c * ∫ x, g x ∂y.law := by simp [h.law, NNReal.smul_def, h.pos.le]
theorem mean : (y.map f).mean = c * y.mean := h.integral y _
theorem norm_sq : ‖y.map f‖ ^ 2 = c * ‖y‖ ^ 2 := by simp only [Flag.norm_sq, h.integral]
theorem pair_le : c * pair y z ≤ pair (y.map f) (z.map f) := by simpa [le_inv_mul_iff₀ h.pos] using h.grades.pair_le y z
theorem d2_sq_le : d2 (y.map f) (z.map f) ^ 2 ≤ c * d2 y z ^ 2 := by simpa [inv_mul_le_iff₀ h.pos] using h.grades.d2_sq_le y z
theorem dist_le : dist (y.map f) (z.map f) ≤ c * dist y z := by simpa [inv_mul_le_iff₀ h.pos] using h.grades.dist_le y z

theorem sup {a b : α} (e : f (a ⊓ b) = f a ⊓ f b) : f (a ⊔ b) = f a ⊔ f b := .symm <| eq_of_le_of_rk_le (f.le_sup a b) <| by
  have := rk_sup_add_inf (f a) (f b)
  simp only [← e, h.rk_eq] at this ⊢; linarith [congrArg (c * ·) (rk_sup_add_inf a b)]

variable {y z} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t))
include e

theorem joint_eq : joint (y.map f) (z.map f) = c.toNNReal • joint y z :=
  Flag.joint_eq _ _ fun s t => by rw [measureReal_nnreal_smul_apply, joint_quadrant]; simp [← e, h.rk_eq, h.pos.le]
theorem pair_eq : pair (y.map f) (z.map f) = c * pair y z := by simp [pair, h.joint_eq e, NNReal.smul_def, h.pos.le]
theorem d2_sq_eq : d2 (y.map f) (z.map f) ^ 2 = c * d2 y z ^ 2 := by simp only [d2_sq, h.pair_eq e, h.norm_sq]; ring
theorem dist_eq : dist (y.map f) (z.map f) = c * dist y z := by simp [dist_def, h.joint_eq e, NNReal.smul_def, h.pos.le]

end Map.Scales

namespace Map.IsSpec
variable {f} (h : f.IsSpec) (y z : Flag α)
include h

theorem scales : f.Scales 1 := ⟨one_pos, by simp [h.rk_eq]⟩
theorem law : (y.map f).law = y.law := by simp [h.scales.law]
theorem mean : (y.map f).mean = y.mean := by simp [h.scales.mean]
theorem norm : ‖y.map f‖ = ‖y‖ := by simpa using h.scales.norm_sq y
theorem pair_le : pair y z ≤ pair (y.map f) (z.map f) := by simpa using h.scales.pair_le y z
theorem d2_le : d2 (y.map f) (z.map f) ≤ d2 y z := le_of_sq_le_sq (by simpa using h.scales.d2_sq_le y z) (by simp)
theorem dist_le : dist (y.map f) (z.map f) ≤ dist y z := by simpa using h.scales.dist_le y z

variable {y z} (e : ∀ s t, f (y s ⊓ z t) = f (y s) ⊓ f (z t))
include e

theorem joint_eq : joint (y.map f) (z.map f) = joint y z := by simp [h.scales.joint_eq e]
theorem pair_eq : pair (y.map f) (z.map f) = pair y z := by simp only [pair, h.joint_eq e]
theorem d2_eq : d2 (y.map f) (z.map f) = d2 y z := by simp only [d2, h.joint_eq e]
theorem dist_eq : dist (y.map f) (z.map f) = dist y z := by simp only [dist_def, h.joint_eq e]

end Map.IsSpec

namespace Map.IsEmb
variable {f} (h : f.IsEmb) (y z : Flag α)
include h

theorem sup (a b : α) : f (a ⊔ b) = f a ⊔ f b := h.scales.sup (h.inf a b)
theorem joint : joint (y.map f) (z.map f) = joint y z := h.joint_eq fun _ _ => h.inf ..
theorem pair : pair (y.map f) (z.map f) = pair y z := h.pair_eq fun _ _ => h.inf ..
theorem d2 : d2 (y.map f) (z.map f) = d2 y z := h.d2_eq fun _ _ => h.inf ..
theorem dist : dist (y.map f) (z.map f) = dist y z := h.dist_eq fun _ _ => h.inf ..
theorem meanOn (Z : α) : (y.map f).meanOn (f Z) = y.meanOn Z := by simpa using h.pair y (ind Z)
theorem map_inj {y z : Flag α} : y.map f = z.map f ↔ y = z := by simp only [← d2_eq_zero, h.d2]

end Map.IsEmb

end GaussianFoundations.Flag
end
end

-- Flag/Sum.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (y z : Flag α)

theorem joint_finsetInf (c : ℝ) (A : Finset ℚ) :
    (joint y z).real {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2} = rk (A.inf fun a => y a ⊔ z (c - a)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A lt ih =>
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp only [insert_empty_eq, Finset.mem_singleton, forall_eq, joint_or, Finset.inf_singleton]
  obtain ⟨m, hm, le⟩ := A.exists_max_image ((↑) : ℚ → ℝ) n
  have l : (m : ℝ) ≤ a := by exact_mod_cast (lt m hm).le
  have h := measureReal_union_add_inter' (μ := joint y z) (s := {p | a ≤ p.1 ∨ c - a ≤ p.2}) (t := {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2}) (by measurability)
  have e : {p : ℝ × ℝ | a ≤ p.1 ∨ c - a ≤ p.2} ∪ {p | ∀ a ∈ A, a ≤ p.1 ∨ c - a ≤ p.2} = {p : ℝ × ℝ | m ≤ p.1 ∨ c - a ≤ p.2} := Set.ext fun p =>
    ⟨fun h => h.elim (.imp_left l.trans) fun h => (h m hm).imp_right fun _ => by linarith,
      fun h => h.elim (fun h => .inr fun b hb => .inl ((le b hb).trans h)) fun h => .inl (.inr h)⟩
  have e' : y a ⊔ z (c - a) ⊔ (A.inf fun a => y a ⊔ z (c - a)) = y m ⊔ z (c - a) :=
    le_antisymm (sup_le (by gcongr ?_ ⊔ _; exact y.antitone l) ((Finset.inf_le hm).trans (sup_le_sup_left (z.antitone (by linarith)) _)))
      (sup_le (le_sup_of_le_right (Finset.le_inf fun b hb => le_sup_of_le_left (y.antitone (le b hb)))) (le_sup_of_le_left le_sup_right))
  rw [e, ih, joint_or, joint_or, ← e'] at h
  simp only [Finset.forall_mem_insert, ofPred_and, Finset.inf_insert]
  linarith [rk_sup_add_inf (y a ⊔ z (c - a)) (A.inf fun a => y a ⊔ z (c - a))]

theorem joint_finsetSup (c : ℝ) (A : Finset ℚ) :
    (joint y z).real {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} = rk (A.sup fun a => y a ⊓ z (c - a)) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A lt ih =>
  obtain rfl | n := A.eq_empty_or_nonempty
  · simp only [insert_empty_eq, Finset.mem_singleton, exists_eq_left, joint_and, Finset.sup_singleton]
  obtain ⟨m, hm, le⟩ := A.exists_max_image ((↑) : ℚ → ℝ) n
  have l : (m : ℝ) ≤ a := by exact_mod_cast (lt m hm).le
  have h := measureReal_union_add_inter' (μ := joint y z) (s := {p | a ≤ p.1 ∧ c - a ≤ p.2}) (t := {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2}) (by measurability)
  have e : {p : ℝ × ℝ | a ≤ p.1 ∧ c - a ≤ p.2} ∩ {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} = {p : ℝ × ℝ | a ≤ p.1 ∧ c - m ≤ p.2} := Set.ext fun p =>
    ⟨fun ⟨h, b, hb, h'⟩ => ⟨h.1, by linarith [le b hb]⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, m, hm, l.trans h.1, h.2⟩⟩
  have e' : y a ⊓ z (c - a) ⊓ (A.sup fun a => y a ⊓ z (c - a)) = y a ⊓ z (c - m) :=
    le_antisymm (inf_le_inf inf_le_left (Finset.sup_le fun b hb => inf_le_of_right_le (z.antitone (by linarith [le b hb]))))
      (le_inf (inf_le_inf_left _ (z.antitone (by linarith))) (Finset.le_sup_of_le hm (inf_le_inf_right _ (y.antitone l))))
  rw [e, ih, joint_and, joint_and, ← e'] at h
  simp only [Finset.exists_mem_insert, ofPred_or, Finset.sup_insert]
  linarith [rk_sup_add_inf (y a ⊓ z (c - a)) (A.sup fun a => y a ⊓ z (c - a))]

variable [CompleteSpace α] {x w y' z' : Flag α} {c : ℝ}

theorem joint_real_le_add_eq_rk_glb (c : ℝ) : (joint y z).real {p | c ≤ p.1 + p.2} = rk (glb fun a : ℚ => y a ⊔ z (c - a)) := by
  refine tendsto_nhds_unique ?_ (tendsto_rk (tendsto_finset_inf_glb _))
  simp only [← joint_finsetInf]
  refine tendsto_real _ (fun _ => by measurability) fun p => ?_
  obtain h | h := le_or_gt c (p.1 + p.2)
  · exact .of_forall fun _ => iff_of_true (fun a _ => by grind) h
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (lt_sub_iff_add_lt.2 h)
  exact (eventually_mem_finset a).mono fun A ha => iff_of_false (fun h => by have := h a ha; grind) h.not_ge

instance instAdd : Add (Flag α) := ⟨fun y z => ofVar (fun c => glb fun a : ℚ => y a ⊔ z (c - a))
  (fun _ _ l => le_glb fun a => (glb_le _ a).trans (by exact sup_le_sup le_rfl (z.antitone (sub_le_sub_right l _)))) (memLp_add y z) (by simp) (joint_real_le_add_eq_rk_glb y z)⟩

protected theorem add_apply (c : ℝ) : (y + z) c = glb fun a : ℚ => y a ⊔ z (c - a) := rfl

theorem law_add : (y + z).law = (joint y z).map fun p => p.1 + p.2 := law_ofVar ..
theorem rk_add (c : ℝ) : rk ((y + z) c) = (joint y z).real {p | c ≤ p.1 + p.2} := (joint_real_le_add_eq_rk_glb y z c).symm

theorem inf_le_add {a b c : ℝ} (h : c ≤ a + b) : y a ⊓ z b ≤ (y + z) c := le_glb fun q => (le_total (q : ℝ) a).elim
  (fun l => le_sup_of_le_left (inf_le_of_left_le (y.antitone l))) fun l => le_sup_of_le_right (inf_le_of_right_le (z.antitone (by linarith)))

theorem add_le_sup {a b c : ℝ} (h : a + b ≤ c) : (y + z) c ≤ y a ⊔ z b :=
  ge_of_tendsto ((y.tendsto_lt a).sup_nhds tendsto_const_nhds) <| eventually_nhdsWithin_of_forall fun s hs =>
    let ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hs)
    (glb_le _ q).trans (sup_le_sup (y.antitone h1.le) (z.antitone (by linarith)))

variable {y z} in
theorem le_add_iff : w ≤ y + z ↔ ∀ a b, w (a + b) ≤ y a ⊔ z b :=
  ⟨fun h _ _ => (h _).trans (add_le_sup y z le_rfl), fun h c => le_glb fun a => by simpa using h a (c - a)⟩

variable {y z} in
theorem add_le_iff : y + z ≤ w ↔ ∀ a b, y a ⊓ z b ≤ w (a + b) := by
  refine ⟨fun h _ _ => (inf_le_add y z le_rfl).trans (h _), fun h t => inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)⟩
  refine ge_of_tendsto (tendsto_rk (((y + z) ⊓ w).tendsto_lt t)) (eventually_nhdsWithin_of_forall fun c (hc : c < t) => ?_)
  have := tendsto_real (l := atTop) (joint y z) (S := fun A : Finset ℚ => {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} ∩ {p | t ≤ p.1 + p.2})
    (T := {p | t ≤ p.1 + p.2}) (fun _ => by measurability) fun p => by
      by_cases h : t ≤ p.1 + p.2
      · obtain ⟨a, h1, h2⟩ := exists_rat_btwn (show c - p.2 < p.1 by linarith)
        exact (eventually_mem_finset a).mono fun A ha => and_iff_right ⟨a, ha, h2.le, by linarith⟩
      · simp [h]
  refine (rk_add y z t).trans_le (le_of_tendsto' this fun A => (measureReal_mono inter_subset_left).trans ?_)
  rw [joint_finsetSup]
  exact rk_mono (Finset.sup_le fun a _ => le_inf (inf_le_add y z (by simp)) (by simpa using h a (c - a)))

theorem integral_law_add (f : ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ x, f x ∂(y + z).law = ∫ p, f (p.1 + p.2) ∂joint y z := by
  rw [law_add, integral_map (by fun_prop) hf.aestronglyMeasurable]

@[simp] theorem mean_add : (y + z).mean = y.mean + z.mean := by rw [mean, integral_law_add y z _, integral_quad y z 0 0 0 1 1 0]; ring
protected theorem norm_add_sq : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2 := by
  rw [norm_sq, integral_law_add y z _, integral_quad y z 1 2 1 0 0 0]; ring
protected theorem norm_add_le : ‖y + z‖ ≤ ‖y‖ + ‖z‖ :=
  le_of_sq_le_sq (by rw [Flag.norm_add_sq]; linarith [pair_le y z]) (add_nonneg (by simp) (by simp))

variable {y z} in
theorem add_eq (h : ∀ a b, y a ⊓ z b ≤ w (a + b)) (m : w.mean ≤ y.mean + z.mean) : y + z = w :=
  eq_of_le_of_mean_le (add_le_iff.2 h) (by simpa)

instance : AddCommMagma (Flag α) :=
  { add_comm y z := add_eq (fun a b => inf_comm (y a) _ ▸ inf_le_add z y (add_comm ..).le) (by simp [add_comm]) }

instance : AddLeftMono (Flag α) := ⟨fun y _ z h => add_le_iff.2 fun _ b => (inf_le_inf_left _ (h b)).trans (inf_le_add y z le_rfl)⟩
instance : AddRightMono (Flag α) := ⟨fun y _ _ h => by simp only [Function.swap, add_comm _ y]; gcongr⟩

@[simp] theorem add_const (c : ℝ) : y + const c = y.shift c := add_eq (fun a b => by
  rw [const_apply, shift_apply]; split_ifs; exacts [inf_le_of_left_le (y.antitone (by linarith)), by simp]) (by simp)

instance : AddZeroClass (Flag α) :=
  { add_zero y := by simpa using y.add_const 0
    zero_add y := by simpa [add_comm y] using y.add_const 0 }

theorem shift_add (c : ℝ) : y.shift c + z = (y + z).shift c := add_eq (fun a b => by simp only [shift_apply]; exact inf_le_add y z (by linarith)) (by simp; linarith)
theorem add_shift (c : ℝ) : y + z.shift c = (y + z).shift c := by simp only [add_comm y, shift_add]

protected theorem smul_add (h : 0 ≤ c) : c • (y + z) = c • y + c • z := by
  obtain rfl | l := h.eq_or_lt
  · simp
  exact .symm <| add_eq (fun a b => by simp only [Flag.smul_apply _ l]; exact inf_le_add y z (add_div ..).le) (by simp [mean_smul, h, mul_add])

theorem comp_add_comp {φ ψ χ : ℝ → ℝ} (h : Score φ) (h' : Score ψ) (h'' : Score χ) (e : ∀ x, χ x = φ x + ψ x) :
    y.comp φ h + y.comp ψ h' = y.comp χ h'' := by
  refine add_eq (fun a b => ?_) ?_
  · obtain l | l := ((isUpperSet_Ici a).preimage h.mono).total ((isUpperSet_Ici b).preimage h'.mono)
    · exact inf_le_of_left_le (y.on_mono h h'' fun x hx => e x ▸ add_le_add hx (l hx))
    · exact inf_le_of_right_le (y.on_mono h' h'' fun x hx => e x ▸ add_le_add (l hx) hx)
  · simp only [mean_comp, e, integral_add ((h.memLp y).integrable one_le_two) ((h'.memLp y).integrable one_le_two), le_rfl]

protected theorem add_smul {d : ℝ} (h : 0 ≤ c) (h' : 0 ≤ d) : (c + d) • y = c • y + d • y :=
  (y.comp_add_comp _ _ _ (by simp [h, h', add_nonneg, add_mul])).symm

theorem add_self : y + y = (2 : ℝ) • y := by simpa [one_add_one_eq_two] using (y.add_smul zero_le_one zero_le_one).symm

theorem dist_add_le (y y' z : Flag α) : dist (y + z) (y' + z) ≤ dist y y' := by
  have := mean_mono (show y ⊓ y' + z ≤ (y + z) ⊓ (y' + z) from le_inf (by gcongr; simp) (by gcongr; simp))
  simp only [dist_eq_inf, mean_add] at this ⊢; linarith

variable {y z} in
theorem In.add {P : α → Prop} (h : y.In P) (h' : z.In P) (hP : IsLat P) (c : IsClosed {a | P a}) : (y + z).In P :=
  fun _ => hP.glb c fun _ => hP.sup (h _) (h' _)

section
variable [CompleteSpace β] {y z} {f : Map α β}

theorem le_map_add (h : ∀ a b, f (y a ⊓ z b) = f (y a) ⊓ f (z b)) : y.map f + z.map f ≤ (y + z).map f := add_le_iff.2 fun a b => (h a b).ge.trans (f.mono (inf_le_add y z le_rfl))

theorem map_add_le (h : ∀ a b, f (y a ⊔ z b) = f (y a) ⊔ f (z b)) : (y + z).map f ≤ y.map f + z.map f :=
  le_add_iff.2 fun a b => (f.mono (add_le_sup y z le_rfl)).trans (h a b).le

theorem Map.Scales.map_add (h : f.Scales c) (e : ∀ a b, f (y a ⊓ z b) = f (y a) ⊓ f (z b)) : (y + z).map f = y.map f + z.map f :=
  (eq_of_le_of_mean_le (le_map_add e) (by simp [h.mean, mul_add])).symm

theorem Map.IsEmb.map_add (h : f.IsEmb) (y z : Flag α) : (y + z).map f = y.map f + z.map f := h.scales.map_add fun _ _ => h.inf ..

end

variable {y z}

theorem add_eq_zero_iff_ae : y + z = 0 ↔ ∀ᵐ p ∂joint y z, p.1 + p.2 = 0 := by
  rw [← Flag.norm_eq_zero, ← sq_eq_zero_iff, norm_sq, integral_law_add y z _,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (memLp_add y z).integrable_sq]
  simp [EventuallyEq]

theorem add_eq_zero_iff_pair : y + z = 0 ↔ ‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2 ≤ 0 := by simp [← Flag.norm_add_sq]

theorem add_nonpos_iff : y + z ≤ 0 ↔ ∀ a b, 0 < a + b → y a ⊓ z b = ⊥ := add_le_iff.trans (forall₂_congr fun a b => by rw [Flag.zero_apply, ← not_le]; split_ifs <;> simp only [*] <;> simp)

theorem add_nonneg_iff : 0 ≤ y + z ↔ ∀ a b, a + b < 0 → y a ⊔ z b = ⊤ := by
  refine ⟨fun h a b l => by simpa [Flag.zero_apply, l.le] using le_add_iff.1 h a b, fun h => le_of_lt_steps fun s t l => ?_⟩
  rw [Flag.zero_apply]; split_ifs
  exacts [le_glb fun a => (h _ _ (by linarith)).ge, bot_le]

theorem add_eq_zero_iff_steps : y + z = 0 ↔ (∀ a b, 0 < a + b → y a ⊓ z b = ⊥) ∧ ∀ a b, a + b < 0 → y a ⊔ z b = ⊤ := by
  rw [le_antisymm_iff, add_nonpos_iff, add_nonneg_iff]

theorem law_opposite (h : y + z = 0) : z.law = y.law.map fun x => -x := by
  rw [← joint_snd y z, ← joint_fst y z, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_congr ((add_eq_zero_iff_ae.1 h).mono fun _ => eq_neg_of_add_eq_zero_right)

theorem integral_opposite (h : y + z = 0) (f : ℝ → ℝ) : ∫ x, f x ∂z.law = ∫ x, f (-x) ∂y.law := by
  rw [law_opposite h]; exact integral_map_equiv (.neg ℝ) f
theorem mean_opposite (h : y + z = 0) : z.mean = -y.mean := (integral_opposite h _).trans (integral_neg fun x : ℝ => x)
theorem norm_opposite (h : y + z = 0) : ‖z‖ = ‖y‖ := congrArg Real.sqrt (by simp [integral_opposite h])
theorem pair_opposite (h : y + z = 0) : pair y z = -‖y‖ ^ 2 := by
  have := y.norm_add_sq z; rw [h, Flag.norm_zero, norm_opposite h] at this; linarith

end GaussianFoundations.Flag
end
end

-- Flag/Subquotient.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
structure Between (A B : α) where
  val : α
  ge : A ⊓ B ≤ val
  le : val ≤ B

namespace Between
variable {A B : α}

theorem ext {X Y : Between A B} (h : X.val = Y.val) : X = Y := by
  cases X; cases Y; simp_all

instance : PartialOrder (Between A B) := .lift val fun _ _ => Between.ext

instance : Lattice (Between A B) where
  inf X Y := ⟨X.1 ⊓ Y.1, le_inf X.ge Y.ge, inf_le_of_left_le X.le⟩
  sup X Y := ⟨X.1 ⊔ Y.1, le_sup_of_le_left X.ge, sup_le X.le Y.le⟩
  inf_le_left _ _ := inf_le_left (α := α)
  inf_le_right _ _ := inf_le_right (α := α)
  le_inf _ _ _ := le_inf (α := α)
  le_sup_left _ _ := le_sup_left (α := α)
  le_sup_right _ _ := le_sup_right (α := α)
  sup_le _ _ _ := sup_le (α := α)

instance : BoundedOrder (Between A B) where
  bot := ⟨A ⊓ B, le_rfl, inf_le_right⟩
  top := ⟨B, inf_le_right, le_rfl⟩
  bot_le := ge
  le_top := le

theorem le_def {X Y : Between A B} : X ≤ Y ↔ X.1 ≤ Y.1 := .rfl
@[simp] theorem val_inf (X Y : Between A B) : (X ⊓ Y).1 = X.1 ⊓ Y.1 := rfl
@[simp] theorem val_sup (X Y : Between A B) : (X ⊔ Y).1 = X.1 ⊔ Y.1 := rfl
@[simp] theorem val_bot : (⊥ : Between A B).1 = A ⊓ B := rfl
@[simp] theorem val_top : (⊤ : Between A B).1 = B := rfl

instance : RankLattice (Between A B) where
  rk X := rk X.1 - rk (A ⊓ B)
  rk_bot := by simp
  rk_sup_add_inf X Y := by simp only [val_inf, val_sup]; linarith [rk_sup_add_inf X.1 Y.1]
  rk_strictMono X Y h := sub_lt_sub_right (rk_strictMono (α := α) h) _

theorem rk_def (X : Between A B) : rk X = rk X.1 - rk (A ⊓ B) := rfl
theorem isometry : Isometry (val : Between A B → α) := .of_dist_eq fun X Y => by simp [dist_eq_rk, rk_def]

instance instCompleteSpace [CompleteSpace α] : CompleteSpace (Between A B) := isometry.isUniformInducing.completeSpace <| IsClosed.isComplete <| by
  convert isClosed_Icc (a := A ⊓ B) (b := B)
  exact Set.ext fun X => ⟨fun ⟨Y, e⟩ => e ▸ ⟨Y.ge, Y.le⟩, fun h => ⟨⟨X, h.1, h.2⟩, rfl⟩⟩

end Between

theorem rk_induced (A B X : α) : rk (X ⊓ B ⊔ A ⊓ B) - rk (A ⊓ B) = rk (X ⊓ B) - rk (X ⊓ (A ⊓ B)) := by
  rw [← exc, excess_eq_rank_sub_rank_inf₂]; congr 2; order

def Map.ofQuot (f : α → β) (mono : Monotone f) (top : f ⊤ = ⊤) (A B : α) {w : ℝ} (pos : 0 < w)
    (h : ∀ X, w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)) : Map α β :=
  ⟨f, mono, by simpa [pos.ne'] using h ⊥, top, w⁻¹, fun a b l => by
    have := rectangle l (le_top (a := B)); simp only [inf_top_eq] at this
    rw [le_inv_mul_iff₀ pos]; linarith [h a, h b, rk_mono (inf_le_inf_right A l)]⟩

@[simp] theorem Map.coe_ofQuot (f : α → β) (a b A B) {w : ℝ} (c : 0 < w) (d) : ⇑(Map.ofQuot f a b A B c d) = f := rfl

def induce (A B : α) : Map α (Between A B) :=
  .ofQuot (fun X => ⟨X ⊓ B ⊔ A ⊓ B, le_sup_right, by simp⟩) (fun X Y h => sup_le_sup_right (inf_le_inf_right B h) _) (by apply Between.ext; simp)
    (A ⊓ B) B one_pos fun X => (one_mul _).trans (rk_induced A B X)

@[simp] theorem val_induce (A B X : α) : (induce A B X).1 = X ⊓ B ⊔ A ⊓ B := rfl
theorem rk_induce {A B : α} (h : A ≤ B) (X : α) : rk (induce A B X) = rk (X ⊓ B) - rk (X ⊓ A) :=
  (rk_induced A B X).trans (by rw [inf_eq_left.2 h])
theorem induce_bot_inf (B X Y : α) : induce ⊥ B (X ⊓ Y) = induce ⊥ B X ⊓ induce ⊥ B Y := by apply Between.ext; simp; order

structure Map.IsQuot (f : Map α β) (A B : α) (w : ℝ) : Prop where
  le : A ≤ B
  pos : 0 < w
  rk_eq (X) : w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)
  sup (X Y) : X ≤ B → Y ≤ B → f (X ⊔ Y) = f X ⊔ f Y

theorem isQuot_induce {A B : α} (h : A ≤ B) : (induce A B).IsQuot A B 1 :=
  ⟨h, one_pos, by simp [rk_induce h], fun X Y a b => by apply Between.ext; simp [a, b]; order⟩

theorem mean_map_eq {f : Map α β} {A B : α} {w : ℝ} (h : ∀ X, w * rk (f X) = rk (X ⊓ B) - rk (X ⊓ A)) (y : Flag α) :
    w * (y.map f).mean = y.meanOn B - y.meanOn A :=
  ((y.map f).integrates_mean.mul w).unique ((y.integrates_meanOn B).sub (y.integrates_meanOn A)) fun t => by
    have := h ⊤; simp only [f.top, top_inf_eq] at this
    rw [map_apply]; split_ifs <;> linarith [h (y t)]

theorem mean_induce {A B : α} (h : A ≤ B) (y : Flag α) : (y.map (induce A B)).mean = y.meanOn B - y.meanOn A := by
  simpa using mean_map_eq (isQuot_induce h).rk_eq y

theorem grades_chain {W : ℕ → α} (h : Monotone W) {n : ℕ} (bot : W 0 = ⊥) (top : W n = ⊤) :
    Grades (Finset.range n) (fun _ => 1) fun i => induce (W i) (W (i + 1)) :=
  ⟨fun _ => zero_le_one, fun X => by
    simp only [one_mul, rk_induce (h (Nat.le_succ _))]; rw [Finset.sum_range_sub fun i => rk (X ⊓ W i)]; simp [bot, top]⟩

variable [CompleteSpace α] (y y' z z' : Flag α)

theorem le_meanOn_add (Z : α) : y.meanOn Z + y'.meanOn Z ≤ (y + y').meanOn Z := by
  simpa [mean_induce] using mean_mono (le_map_add (y := y) (z := y') fun _ _ => induce_bot_inf Z ..)

variable {y z} in
theorem Map.IsQuot.map_add [CompleteSpace β] {f : Map α β} {A B : α} {w : ℝ} (h : f.IsQuot A B w)
    (a : (y + z).meanOn A = y.meanOn A + z.meanOn A) (b : (y + z).meanOn B = y.meanOn B + z.meanOn B) : (y + z).map f = y.map f + z.map f := by
  have e X : f (X ⊓ B) = f X := eq_of_le_of_rk_le (f.mono inf_le_left) (le_of_mul_le_mul_left (by simp [h.rk_eq, inf_assoc, h.le]) h.pos)
  let g : Map (Between ⊥ B) β := ⟨fun X => f X.1, fun _ _ l => f.mono l, by simp, by simpa using e ⊤,
    f.bound'.imp fun C hC X Y l => by simp only [Between.rk_def, sub_sub_sub_cancel_right]; exact hC _ _ l⟩
  have e' (y : Flag α) : (y.map (induce ⊥ B)).map g = y.map f := ext fun t => show f (y t ⊓ B ⊔ ⊥ ⊓ B) = _ by simp [e]
  have s := eq_of_le_of_mean_le (le_map_add (y := y) (z := z) fun _ _ => induce_bot_inf B ..) (by simp [mean_induce, b])
  have l := map_add_le (y := y.map (induce ⊥ B)) (z := z.map (induce ⊥ B)) (f := g) fun _ _ => h.sup _ _ (Between.le _) (Between.le _)
  rw [s, e', e', e'] at l
  refine eq_of_le_of_mean_le l (le_of_mul_le_mul_left ?_ h.pos)
  simp only [mean_add, mul_add, mean_map_eq h.rk_eq]; linarith

theorem integrates_pair_add : Integrates (fun t => (y + y').meanOn (z t) - (y.meanOn (z t) + y'.meanOn (z t)))
    (pair (y + y') z - (pair y z + pair y' z)) :=
  ((integrates_pair (y + y') z).sub ((integrates_pair y z).add (integrates_pair y' z))).congr (fun t => by rw [mean_add]; split_ifs <;> ring) rfl

theorem le_pair_add_left : pair y z + pair y' z ≤ pair (y + y') z :=
  sub_nonneg.1 (Integrates.zero.le (integrates_pair_add y y' z) fun _ => sub_nonneg.2 (le_meanOn_add ..))

theorem le_pair_add_right : pair y z + pair y z' ≤ pair y (z + z') := by simpa only [pair_comm y] using le_pair_add_left z z' y

theorem quadrilateral_add (a b c d : Flag α) :
    d2 (a + c) (b + d) ^ 2 ≤ d2 a b ^ 2 + d2 b c ^ 2 + d2 c d ^ 2 + d2 d a ^ 2 - d2 a c ^ 2 - d2 b d ^ 2 := by
  simp only [d2_sq, Flag.norm_add_sq]
  linarith [le_pair_add_left a c (b + d), le_pair_add_right a b d, le_pair_add_right c b d, pair_comm b c, pair_comm a d]

theorem pair_add_self : pair (y + z) y = ‖y‖ ^ 2 + pair y z := by
  linarith [le_pair_add_right (y + z) y z, le_pair_add_left y z y, le_pair_add_left y z z, pair_comm y z, y.norm_add_sq z,
    pair_self y, pair_self z, pair_self (y + z)]

@[simp] theorem d2_add_self : d2 (y + z) y = ‖z‖ := by
  rw [← sq_eq_sq₀ (by simp) (by simp), d2_sq, pair_add_self, Flag.norm_add_sq]; ring

theorem d2_add_le : d2 (y + z) (y' + z) ≤ d2 y y' := by
  refine le_of_sq_le_sq ?_ (by simp)
  simp only [d2_sq, Flag.norm_add_sq]
  linarith [le_pair_add_left y z (y' + z), le_pair_add_right y y' z, le_pair_add_right z y' z, pair_comm z y', pair_self z]

variable {y y' z}

theorem pair_add_pair_nonpos (h : y + y' = 0) (z : Flag α) : pair y z + pair y' z ≤ 0 := by simpa [h] using le_pair_add_left y y' z
theorem meanOn_add_meanOn_nonpos (h : y + y' = 0) (Z : α) : y.meanOn Z + y'.meanOn Z ≤ 0 := by simpa [h] using le_meanOn_add y y' Z

end GaussianFoundations.Flag
end
end

-- Flag/Steps.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {Y Z : ℝ → α}

def tails (Y : ℝ → α) (t : ℝ) : ℝ := rk (Y t) + (rk (⊤ : α) - rk (Y (-t)))

theorem tails_nonneg (Y : ℝ → α) (t : ℝ) : 0 ≤ tails Y t := add_nonneg (by simp) (sub_nonneg.2 (rk_le_top _))

theorem tails_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (u : μ.real univ = rk (⊤ : α)) (h : ∀ t, μ.real (Ici t) = rk (Y t)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Ici t ∪ (Ici (-t))ᶜ) = tails Y t := by
  rw [measureReal_union (disjoint_compl_right_iff_subset.2 (by simpa)) (by measurability), measureReal_compl measurableSet_Ici, u, h, h, tails]

structure Tame (Y : ℝ → α) : Prop where
  anti : Antitone Y
  summable : Summable fun k : ℕ => k * tails Y k

theorem sum_tails_le (y : Flag α) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), k * tails y k ≤ ‖y‖ ^ 2 := by
  let g (k : ℕ) := (Ici (k : ℝ) ∪ (Ici (-k : ℝ))ᶜ).indicator fun _ => (k : ℝ)
  have i k : Integrable (g k) y.law := (integrable_const _).indicator (by measurability)
  have l x : ∑ k ∈ Finset.range (n + 1), g k x ≤ n ^ 2 ∧ ∑ k ∈ Finset.range (n + 1), g k x ≤ x ^ 2 := by
    induction n with
    | zero => simp [g, sq_nonneg]
    | succ n ih =>
      have := n.cast_nonneg (α := ℝ)
      rw [Finset.sum_range_succ, show g (n + 1) x = _ from indicator_apply ..]; push_cast; split_ifs with h
      · obtain h | h := h <;> simp only [mem_compl_iff, mem_Ici, not_le] at h <;> constructor <;> nlinarith
      · constructor <;> nlinarith
  refine le_trans (le_of_eq ?_) ((integral_mono (integrable_finsetSum _ fun k _ => i k) y.integrable_sq fun x => (l x).2).trans y.norm_sq.ge)
  rw [integral_finsetSum _ fun k _ => i k]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_indicator_const _ (by measurability), tails_eq y.law_univ y.law_Ici (by simp), mul_comm]; rfl

namespace Tame

theorem of_le (anti : Antitone Y) {g : ℕ → ℝ} (s : Summable fun k : ℕ => k * g k) (h : ∀ᶠ k : ℕ in atTop, tails Y k ≤ g k) : Tame Y :=
  ⟨anti, s.of_norm_bounded_eventually_nat (h.mono fun k h => by rw [Real.norm_of_nonneg (mul_nonneg (by simp) (tails_nonneg ..))]; gcongr)⟩

theorem of_bounded (anti : Antitone Y) {a b : ℝ} (ha : Y a = ⊤) (hb : Y b = ⊥) : Tame Y := by
  refine of_le (g := 0) anti (by simp) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (-a) b)).mono fun k h => ?_)
  rw [max_le_iff, neg_le] at h
  simp [tails, top_unique (ha ▸ anti h.1), bot_unique (hb ▸ anti h.2)]

theorem of_exp (anti : Antitone Y) {C c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in atTop, tails Y t ≤ C * Real.exp (-c * t)) : Tame Y :=
  of_le anti (((Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left C).congr fun _ => by ring) (tendsto_natCast_atTop_atTop.eventually h)

theorem of_sub (anti : Antitone Y) {φ : ℕ → ℝ} (pos : ∀ k, 0 ≤ φ k) (s : Summable φ) (h : ∀ k : ℕ, tails Y (k + 1) ≤ φ k - φ (k + 1)) : Tame Y := by
  refine ⟨anti, (summable_nat_add_iff 1).1 (summable_of_sum_range_le (fun _ => mul_nonneg (by positivity) (tails_nonneg ..)) fun n =>
    le_trans ?_ (s.sum_le_tsum (.range n) fun k _ => pos k))⟩
  refine le_trans ?_ (sub_le_self _ (mul_nonneg n.cast_nonneg (pos n)))
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ]; push_cast at *; nlinarith [h n, n.cast_nonneg (α := ℝ)]

theorem exists_law (h : Tame Y) (left : ∀ t, Tendsto (fun s => rk (Y s)) (𝓝[<] t) (𝓝 (rk (Y t)))) : ∃ μ, IsLaw Y μ := by
  have s : Summable fun k : ℕ => tails Y k := h.summable.of_norm_bounded_eventually_nat <| (eventually_ge_atTop 1).mono fun k l => by
    rw [Real.norm_of_nonneg (tails_nonneg ..)]; exact le_mul_of_one_le_left (tails_nonneg ..) (by simpa)
  have z : Tendsto (tails Y) atTop (𝓝 0) := (tendsto_iff_tendsto_subseq_of_antitone (fun a b l => add_le_add (rk_mono (h.anti l)) (sub_le_sub_left (rk_mono (h.anti (neg_le_neg l))) _)) tendsto_natCast_atTop_atTop).2 s.tendsto_atTop_zero
  have bot : Tendsto (fun t => rk (Y t)) atBot (𝓝 (rk (⊤ : α))) := by
    simpa using (squeeze_zero (fun t => sub_nonneg.2 (rk_le_top (Y t))) (by simp [tails]) (z.comp tendsto_neg_atBot_atTop)).const_sub (rk (⊤ : α))
  obtain ⟨μ, _, e⟩ := exists_tail (F := fun t => rk (Y t)) (fun a b l => rk_mono (h.anti l)) (fun t => continuousWithinAt_Iio_iff_Iic.1 (left t))
    (squeeze_zero (by simp) (by simp [tails, rk_le_top]) z) bot
  have u := tendsto_nhds_unique (tail_atBot μ) (by simpa only [e] using bot)
  refine ⟨μ, ‹_›, u, e, (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).2 ?_⟩⟩
  let g (k : ℕ) := (Ici (k : ℝ) ∪ (Ici (-k : ℝ))ᶜ).indicator fun _ => ENNReal.ofReal (2 * k + 1)
  have l (x : ℝ) (n : ℕ) (h : n ≤ ⌈|x|⌉₊) : ENNReal.ofReal (n ^ 2) = ∑ k ∈ .range n, g k x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Nat.lt_ceil.1 h
      rw [Finset.sum_range_succ, ← ih (by omega), show g n x = _ from indicator_of_mem (by simp; grind) _, ← ENNReal.ofReal_add (by simp) (by positivity)]
      push_cast; ring_nf
  refine (lintegral_mono (g := fun x => ∑' k, g k x) fun x => le_trans ?_ ((l x _ le_rfl).trans_le (ENNReal.sum_le_tsum _))).trans_lt ?_
  · rw [← sq_abs]; gcongr; exact Nat.le_ceil _
  rw [lintegral_tsum fun k => (measurable_const.indicator (by measurability)).aemeasurable]
  refine lt_of_eq_of_lt (tsum_congr fun k => ?_) ((h.summable.mul_left 2).add s).tsum_ofReal_lt_top
  rw [lintegral_indicator_const (by measurability), ← ofReal_measureReal, tails_eq u e (by simp), ← ENNReal.ofReal_mul (by positivity)]; ring_nf

end Tame

def ofSteps (Y : ℝ → α) (h : Tame Y) (left : ∀ t, Tendsto (fun s => rk (Y s)) (𝓝[<] t) (𝓝 (rk (Y t)))) : Flag α := ⟨Y, h.anti, h.exists_law left⟩

@[simp] theorem coe_ofSteps (h left) : ⇑(ofSteps Y h left) = Y := rfl

def Near (Y Z : ℝ → α) : Prop := ∀ ⦃s t⦄, s < t → Y t ≤ Z s ∧ Z t ≤ Y s

theorem Near.ae (h : Near Y Z) (anti : Antitone Y) : ∀ᵐ t, Y t = Z t := by
  filter_upwards [(rk_strictMono.monotone.comp_antitone anti).countable_not_continuousAt.ae_notMem volume] with t c
  have c : ContinuousAt (rk ∘ Y) t := not_not.1 c
  have := (c.tendsto.comp ((continuous_sub_left t).tendsto' 0 t (by simp))).sub (c.tendsto.comp ((continuous_const_add t).tendsto' 0 t (by simp)))
  rw [sub_self] at this
  refine dist_le_zero.1 (ge_of_tendsto (this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun d (p : 0 < d) => ?_))
  have a := sub_lt_self t p; have b := lt_add_of_pos_right t p
  exact (dist_eq_rk ..).trans_le (sub_le_sub (rk_mono (sup_le (anti a.le) (h a).2)) (rk_mono (le_inf (anti b.le) (h b).1)))

theorem Near.le {y : Flag α} (h : Near y Z) (t : ℝ) : Z t ≤ y t := ge_of_tendsto (y.tendsto_lt t) (eventually_nhdsWithin_of_forall fun _ l => (h l).2)
theorem Near.eq {y z : Flag α} (h : Near y Z) (h' : Near z Z) : y = z := ext_ae (EventuallyEq.trans (h.ae y.antitone) (.symm (h'.ae z.antitone)))
theorem Near.isIn {y : Flag α} (h : Near y Z) {P : α → Prop} (c : IsClosed {a | P a}) (H : ∀ t, P (Z t)) : y.In P :=
  y.in_of_ae c ((h.ae y.antitone).mono fun t e => e ▸ H t)

variable [CompleteSpace α]

theorem exists_leftLim (h : Monotone Y ∨ Antitone Y) (t : ℝ) : ∃ a, Tendsto Y (𝓝[<] t) (𝓝 a) :=
  (exists_tendsto (Y := fun s : Iio t => Y s) (h.imp (fun h _ _ l => h l) fun h _ _ l => h l)).imp fun _ => (tendsto_comp_coe_Iio_atTop).1

theorem tendsto_leftLim (h : Antitone Y) (t : ℝ) : Tendsto Y (𝓝[<] t) (𝓝 (Y.leftLim t)) := tendsto_leftLim_of_tendsto (exists_leftLim (.inr h) t)

theorem tendsto_rightLim (h : Antitone Y) (t : ℝ) : Tendsto Y (𝓝[>] t) (𝓝 (Y.rightLim t)) := tendsto_rightLim_of_tendsto <|
  (exists_leftLim (Y := fun s => Y (-s)) (.inl fun _ _ l => h (neg_le_neg l)) (-t)).imp fun _ l => (l.comp tendsto_neg_nhdsGT).congr (by simp)

theorem near_leftLim (h : Antitone Y) : Near Y.leftLim Y := fun s t l =>
  ⟨le_of_tendsto (tendsto_leftLim h t) (mem_of_superset (Ioo_mem_nhdsLT l) fun _ m => h m.1.le),
    ge_of_tendsto (tendsto_leftLim h s) (eventually_nhdsWithin_of_forall fun _ m => h (lt_trans m l).le)⟩

theorem near_rightLim (h : Antitone Y) : Near Y Y.rightLim := fun s t l =>
  ⟨ge_of_tendsto (tendsto_rightLim h s) (mem_of_superset (Ioo_mem_nhdsGT l) fun _ m => h m.2.le),
    le_of_tendsto (tendsto_rightLim h t) (eventually_nhdsWithin_of_forall fun _ m => h (l.trans m).le)⟩

theorem antitone_leftLim (h : Antitone Y) : Antitone Y.leftLim := antitone_iff_forall_lt.2 fun _ _ l =>
  let ⟨_, a, b⟩ := exists_between l
  (near_leftLim h b).1.trans (near_leftLim h a).2

def reg (Y : ℝ → α) (h : Tame Y) : Flag α := by
  refine ofSteps Y.leftLim ⟨antitone_leftLim h.anti, ?_⟩ fun t =>
    tendsto_rk ((continuousWithinAt_leftLim_Iic (tendsto_leftLim h.anti t)).mono Iio_subset_Iic_self)
  refine (summable_nat_add_iff 1).1 ((h.summable.mul_left 2).of_norm_bounded_eventually_nat ((eventually_ge_atTop 1).mono fun k l => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tails_nonneg ..)), ← mul_assoc]
  refine mul_le_mul (by norm_cast; omega) ?_ (tails_nonneg ..) (by positivity)
  exact add_le_add (rk_mono (near_leftLim h.anti (by simp)).1) (sub_le_sub_left (rk_mono (near_leftLim h.anti (by simp)).2) _)

theorem near_reg (h : Tame Y) : Near (reg Y h) Y := near_leftLim h.anti
theorem le_reg (h : Tame Y) (t : ℝ) : Y t ≤ reg Y h t := (near_reg h).le t
theorem reg_le (h : Tame Y) {s t : ℝ} (l : s < t) : reg Y h t ≤ Y s := (near_reg h l).1
theorem reg_ae (h : Tame Y) : ∀ᵐ t, reg Y h t = Y t := (near_reg h).ae (antitone _)
theorem tendsto_reg (h : Tame Y) (t : ℝ) : Tendsto Y (𝓝[<] t) (𝓝 (reg Y h t)) := tendsto_leftLim h.anti t

end GaussianFoundations.Flag
end
end

-- Flag/TriangleInequality.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable (α) in
def Compl := UniformSpace.Completion α

namespace Compl
open UniformSpace

theorem uniform {f : α → α → α} (h : ∀ a b c d, dist (f a b) (f c d) ≤ dist a c + dist b d) : UniformContinuous₂ f :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (h ..).trans <| by
    rw [Prod.dist_eq]; push_cast; linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]).uniformContinuous

def join : Completion α → Completion α → Completion α := Completion.map₂ (· ⊔ ·)
def meet : Completion α → Completion α → Completion α := Completion.map₂ (· ⊓ ·)
def rank : Completion α → ℝ := Completion.extension rk

@[simp] theorem join_coe (a b : α) : join (a : Completion α) b = ↑(a ⊔ b) := Completion.map₂_coe_coe _ _ _ (uniform dist_sup_sup)
@[simp] theorem meet_coe (a b : α) : meet (a : Completion α) b = ↑(a ⊓ b) := Completion.map₂_coe_coe _ _ _ (uniform dist_inf_inf)
@[simp] theorem rank_coe (a : α) : rank (a : Completion α) = rk a := Completion.extension_coe lipschitz_rk.uniformContinuous a

variable {T : Type*} [TopologicalSpace T] {f g : T → Completion α}

theorem continuous_join (h : Continuous f) (h' : Continuous g) : Continuous fun t => join (f t) (g t) := Completion.continuous_map₂ h h'
theorem continuous_meet (h : Continuous f) (h' : Continuous g) : Continuous fun t => meet (f t) (g t) := Completion.continuous_map₂ h h'
theorem continuous_rank : Continuous (rank (α := α)) := Completion.continuous_extension

theorem laws (a b c : Completion α) : join a b = join b a ∧ join (join a b) c = join a (join b c) ∧ meet a b = meet b a ∧
    meet (meet a b) c = meet a (meet b c) ∧ join a (meet a b) = a ∧ meet a (join a b) = a := by
  induction a, b, c using Completion.induction_on₃ with
  | hp =>
    have cj := @continuous_join (α := α) (T := Completion α × Completion α × Completion α)
    have cm := @continuous_meet (α := α) (T := Completion α × Completion α × Completion α)
    (repeat' apply IsClosed.and) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b c => simp only [join_coe, meet_coe, Completion.coe_inj]; and_intros <;> order

theorem ranks (a b : Completion α) : rank (join a b) + rank (meet a b) = rank a + rank b ∧ dist a b = rank (join a b) - rank (meet a b) ∧
    join ↑(⊥ : α) a = a ∧ join a ↑(⊤ : α) = ↑(⊤ : α) := by
  induction a, b using Completion.induction_on₂ with
  | hp =>
    have cj := @continuous_join (α := α) (T := Completion α × Completion α)
    have cm := @continuous_meet (α := α) (T := Completion α × Completion α)
    have cr := continuous_rank (α := α)
    (repeat' apply IsClosed.and) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => simp [rk_sup_add_inf, dist_eq_rk]

instance : Lattice (Compl α) := @Lattice.mk' (Completion α) ⟨join⟩ ⟨meet⟩ (fun a b => (laws a b a).1) (fun a b c => (laws a b c).2.1)
  (fun a b => (laws a b a).2.2.1) (fun a b c => (laws a b c).2.2.2.1) (fun a b => (laws a b a).2.2.2.2.1) fun a b => (laws a b a).2.2.2.2.2

instance : BoundedOrder (Compl α) where
  bot := ((⊥ : α) : Completion α)
  top := ((⊤ : α) : Completion α)
  bot_le a := (ranks a a).2.2.1
  le_top a := (ranks a a).2.2.2

instance : RankLattice (Compl α) where
  rk := rank
  rk_bot := (rank_coe _).trans rk_bot
  rk_sup_add_inf a b := (ranks a b).1
  rk_strictMono a b h := by
    have : 0 < rank (a ⊔ b : Compl α) - rank (a ⊓ b : Compl α) := ((dist_pos (γ := Completion α)).2 h.ne).trans_eq (ranks a b).2.1
    rwa [sup_eq_right.2 h.le, inf_eq_left.2 h.le, sub_pos] at this

instance instCompleteSpace : CompleteSpace (Compl α) :=
  IsometryEquiv.completeSpace (α := Compl α) (β := Completion α) ⟨.refl _, .of_dist_eq fun a b => (ranks a b).2.1.trans (dist_eq_rk a b).symm⟩

def emb : Map α (Compl α) := .ofRk (fun a => (a : Completion α)) (fun a b h => (join_coe a b).trans (by rw [sup_eq_right.2 h])) rfl rank_coe
theorem isEmb : (emb (α := α)).IsEmb := ⟨⟨rank_coe⟩, fun a b => (meet_coe a b).symm⟩

end Compl

variable (x y z : Flag α)

theorem gram_nonneg {a b c : ℝ} (h : a * b ≤ 0) :
    0 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 + 2 * (a * b * pair x y + a * c * pair x z + b * c * pair y z) := by
  have key (x y z : Flag α) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      0 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 + 2 * (a * b * pair x y - a * c * pair x z - b * c * pair y z) := by
    have h1 := le_pair_add_left (a • x.map Compl.emb) (b • y.map Compl.emb) (c • z.map Compl.emb)
    have h2 := sq_nonneg (d2 (a • x.map Compl.emb + b • y.map Compl.emb) (c • z.map Compl.emb))
    simp only [d2_sq, Flag.norm_add_sq, pair_smul_left, pair_smul_right, Flag.norm_smul, ha, hb, hc, Compl.isEmb.pair, Compl.isEmb.norm] at h1 h2
    linarith
  have n {t : ℝ} (h : t ≤ 0) : 0 ≤ -t := neg_nonneg.2 h
  have k1 := @key x z y; have k2 := @key y z x
  simp only [pair_comm z, pair_comm y x] at k1 k2
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := mul_nonpos_iff.1 h <;> obtain hc | hc := le_total 0 c
  · linarith [k1 ha hc (n hb)]
  · linarith [k2 (n hb) (n hc) ha]
  · linarith [k2 hb hc (n ha)]
  · linarith [k1 (n ha) (n hc) hb]

theorem abs_pair_sub_le : |pair x z - pair y z| ≤ d2 x y * ‖z‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
  rw [mul_pow, mul_comm, d2_sq]
  exact sq_le_of_quad fun t => by linarith [gram_nonneg x y z (a := -1) (b := 1) (c := t) (by simp)]

theorem d2_triangle : d2 x z ≤ d2 x y + d2 y z := by
  have : pair x y + pair y z - pair x z - ‖y‖ ^ 2 ≤ d2 x y * d2 y z := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by simp) (by simp))
    rw [mul_pow, d2_sq, d2_sq]
    refine sq_le_of_quad fun t => ?_
    obtain h | h := le_total 0 t
    · linarith [gram_nonneg x y z (a := -t) (b := 1 + t) (c := -1) (by nlinarith)]
    · have := gram_nonneg x z y (a := -t) (b := -1) (c := 1 + t) (by simpa)
      rw [pair_comm z] at this; linarith
  refine le_of_sq_le_sq ?_ (add_nonneg (by simp) (by simp))
  rw [add_sq]; simp only [d2_sq]; linarith

theorem abs_d2_sub_le : |d2 x z - d2 y z| ≤ d2 x y := by
  rw [abs_le]; constructor <;> linarith [d2_triangle x y z, d2_triangle y x z, d2_comm x y]

theorem quadrilateral (a b c d : Flag α) : d2 a c ^ 2 + d2 b d ^ 2 ≤ d2 a b ^ 2 + d2 b c ^ 2 + d2 c d ^ 2 + d2 d a ^ 2 := by
  have := (sq_nonneg _).trans (quadrilateral_add (a.map Compl.emb) (b.map Compl.emb) (c.map Compl.emb) (d.map Compl.emb))
  simp only [Compl.isEmb.d2] at this; linarith

@[simp] theorem norm_ind (Y : α) : ‖ind Y‖ = √(rk Y) := by rw [← Real.sqrt_sq (ind Y).norm_nonneg, ← pair_self, pair_ind]; simp
@[simp] theorem d2_ind (Y Z : α) : d2 (ind Y) (ind Z) = √(dist Y Z) := by
  rw [d2_eq]; congr 1; simp [dist_eq_rk]; linarith [rk_sup_add_inf Y Z]

theorem abs_meanOn_le (Z : α) : |y.meanOn Z| ≤ ‖y‖ * √(rk Z) := by simpa using abs_pair_le y (ind Z)
theorem abs_meanOn_sub_le (Y Z : α) : |y.meanOn Y - y.meanOn Z| ≤ √(dist Y Z) * ‖y‖ := by
  simpa [pair_comm _ y] using abs_pair_sub_le (ind Y) (ind Z) y

theorem continuous_meanOn : Continuous y.meanOn := continuous_iff_continuousAt.2 fun Z =>
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (y.abs_meanOn_sub_le · Z) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))

end GaussianFoundations.Flag
end
end

-- Flag/EuclideanFlags.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
open scoped RealInnerProductSpace
variable [CompleteSpace α] {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Additive {G : Type*} [Add G] (q : G → Flag α) : Prop := ∀ ξ η, q (ξ + η) = q ξ + q η

namespace Additive
variable {G : Type*} [AddCommGroup G] {q : G → Flag α} (h : Additive q) (ξ η ζ : G)
include h

theorem zero : q 0 = 0 := by
  have := (q 0).norm_add_sq (q 0); rw [← h, add_zero, pair_self] at this
  exact Flag.norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))

theorem add_neg : q ξ + q (-ξ) = 0 := by rw [← h, add_neg_cancel, h.zero]

theorem pair_neg : pair (q ξ) (q (-η)) = -pair (q ξ) (q η) := by
  have N ξ η : ‖q (ξ + η)‖ ^ 2 = ‖q ξ‖ ^ 2 + 2 * pair (q ξ) (q η) + ‖q η‖ ^ 2 := by rw [h, Flag.norm_add_sq]
  have L ξ η : pair (q ξ) (q η) + pair (q ξ) (q (-η)) ≤ 0 := by simpa only [pair_comm (q ξ)] using pair_add_pair_nonpos (h.add_neg η) (q ξ)
  have a := N (ξ + η) (ξ + -η); have b := N (ξ + η) (-(ξ + -η)); have c := N ξ (-η)
  rw [show ξ + η + (ξ + -η) = ξ + ξ by abel] at a; rw [show ξ + η + -(ξ + -η) = η + η by abel] at b
  rw [norm_opposite (h.add_neg _)] at b c
  linarith [N ξ η, N ξ ξ, N η η, L ξ η, L (ξ + η) (ξ + -η), pair_self (q ξ), pair_self (q η)]

theorem pair_add : pair (q ξ) (q (η + ζ)) = pair (q ξ) (q η) + pair (q ξ) (q ζ) := by
  have a := le_pair_add_right (q ξ) (q η) (q ζ); have b := le_pair_add_right (q ξ) (q (-η)) (q (-ζ))
  rw [← h] at a b; simp only [← neg_add, h.pair_neg] at b; linarith

end Additive

structure Euclid (v : ι → E) (y : ι → Flag α) : Prop where
  opposite (i) : ∃ j, v j = -v i ∧ y i + y j = 0
  le (i j) : ⟪v i, v j⟫ ≤ pair (y i) (y j)

structure Fits (v : ι → E) (y : ι → Flag α) (ξ : E) (w : Flag α) : Prop where
  norm : ‖w‖ ^ 2 ≤ ‖ξ‖ ^ 2
  le (i) : ⟪ξ, v i⟫ ≤ pair w (y i)

open Classical in
def ofVector (v : ι → E) (y : ι → Flag α) (ξ : E) : Flag α := if h : ∃ w, Fits v y ξ w then h.choose else 0

namespace Euclid
variable {v : ι → E} {y : ι → Flag α} (h : Euclid v y) {ξ η : E} {w z : Flag α} {c : ℝ}
include h

theorem pair_single (f : Fits v y ξ w) (i) : pair w (y i) = ⟪ξ, v i⟫ := by
  obtain ⟨j, e, o⟩ := h.opposite i
  have a := le_pair_add_right w (y i) (y j); have b := f.le j
  rw [o, pair_zero_right] at a; rw [e, inner_neg_right] at b; linarith [f.le i]

theorem fits_step (f : Fits v y ξ w) (hc : 0 ≤ c) (i) : Fits v y (ξ + c • v i) (w + c • y i) := by
  constructor
  · obtain ⟨j, e, o⟩ := h.opposite i
    have := h.le i j; rw [e, pair_opposite o, inner_neg_right, real_inner_self_eq_norm_sq] at this
    rw [Flag.norm_add_sq, norm_add_sq_real, pair_smul_right _ _ hc, h.pair_single f, Flag.norm_smul _ hc, norm_smul_of_nonneg hc, inner_smul_right]
    nlinarith [f.norm, sq_nonneg c]
  · refine fun j => le_trans ?_ (le_pair_add_left ..)
    rw [inner_add_left, real_inner_smul_left, pair_smul_left _ _ hc]; gcongr; exacts [f.le j, h.le i j]

omit h in
theorem span_induction {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) {p : E → Prop} (zero : p 0)
    (step : ∀ ξ, ∀ c ≥ (0 : ℝ), ∀ i ∈ S, p ξ → p (ξ + c • v i)) (m : ξ ∈ Submodule.span ℝ (v '' S)) : p ξ := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 m
  suffices ∀ s : Finset ι, (∀ i ∈ s, i ∈ S) → p (∑ i ∈ s, l i • v i) from this _ hl
  intro s; induction s using Finset.cons_induction with
  | empty => exact fun _ => zero
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons, Finset.sum_cons, add_comm]; rintro ⟨hi, hs⟩
    obtain c | c := le_total 0 (l i)
    · exact step _ _ c i hi (ih hs)
    obtain ⟨j, hj, e⟩ := symm i hi
    simpa [e] using step _ _ (neg_nonneg.2 c) j hj (ih hs)

variable (span : Submodule.span ℝ (range v) = ⊤)
include span

theorem exists_fits (f : Fits v y ξ w) (η : E) : ∃ w', Fits v y (ξ + η) w' ∧ ∀ ζ z, Fits v y ζ z → pair z w + ⟪ζ, η⟫ ≤ pair z w' := by
  refine span_induction (v := v) (S := univ) (p := fun η => ∃ w', Fits v y (ξ + η) w' ∧ ∀ ζ z, Fits v y ζ z → pair z w + ⟪ζ, η⟫ ≤ pair z w')
    (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) ⟨w, by simpa, by simp⟩ ?_ (by simp [span])
  rintro η c hc i - ⟨w', f', l⟩
  refine ⟨_, add_assoc ξ .. ▸ h.fits_step f' hc i, fun ζ z g => le_trans ?_ (le_pair_add_right ..)⟩
  rw [inner_add_right, inner_smul_right, pair_smul_right _ _ hc, h.pair_single g]; linarith [l ζ z g]

theorem pair_fits (f : Fits v y ξ w) (g : Fits v y η z) : pair w z = ⟪ξ, η⟫ := by
  apply le_antisymm
  · obtain ⟨z', g', l⟩ := h.exists_fits span g (-η)
    obtain rfl : z' = 0 := by simpa using g'.norm
    simpa using l _ _ f
  obtain ⟨z', g', l⟩ := h.exists_fits span (ξ := 0) (w := 0) ⟨by simp, by simp⟩ η
  simp only [zero_add, pair_zero_right] at g' l
  obtain rfl : z = z' := eq_of_le_pair (by linarith [g.norm, g'.norm, l _ _ g, real_inner_self_eq_norm_sq η])
  exact l _ _ f

theorem fits (ξ : E) : Fits v y ξ (ofVector v y ξ) := by
  obtain ⟨w, f, -⟩ := h.exists_fits span (ξ := 0) (w := 0) ⟨by simp, by simp⟩ ξ
  have e : ∃ w, Fits v y ξ w := ⟨w, by simpa using f⟩
  simpa [ofVector, e] using e.choose_spec

theorem pair_eq (ξ η : E) : pair (ofVector v y ξ) (ofVector v y η) = ⟪ξ, η⟫ := h.pair_fits span (h.fits span ξ) (h.fits span η)
theorem norm (ξ : E) : ‖ofVector v y ξ‖ = ‖ξ‖ := by simpa using h.pair_eq span ξ ξ
theorem d2_eq (ξ η : E) : d2 (ofVector v y ξ) (ofVector v y η) = ‖ξ - η‖ := by
  simp [Flag.d2_eq, h.norm span, h.pair_eq span, ← norm_sub_sq_real]

theorem eq (f : Fits v y ξ w) : ofVector v y ξ = w :=
  eq_of_le_pair (by rw [h.pair_fits span (h.fits span ξ) f, h.norm span, real_inner_self_eq_norm_sq]; linarith [f.norm])

theorem single (i) : ofVector v y (v i) = y i :=
  h.eq span (by simpa using h.fits_step (ξ := 0) (w := 0) ⟨by simp, by simp⟩ zero_le_one i)

theorem add : Additive (ofVector v y) := fun ξ η => h.eq span
  ⟨by simp only [Flag.norm_add_sq, h.norm span, h.pair_eq span, norm_add_sq_real, le_rfl],
    fun i => le_trans (by simp only [h.pair_single (h.fits span _), inner_add_left, le_rfl]) (le_pair_add_left ..)⟩

theorem smul (hc : 0 ≤ c) (ξ : E) : ofVector v y (c • ξ) = c • ofVector v y ξ := h.eq span
  ⟨by rw [Flag.norm_smul _ hc, h.norm span, norm_smul_of_nonneg hc],
    fun i => by rw [pair_smul_left _ _ hc, h.pair_single (h.fits span _), real_inner_smul_left]⟩

theorem induction {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) {p : Flag α → Prop} (zero : p 0)
    (step : ∀ w, ∀ c ≥ (0 : ℝ), ∀ i ∈ S, p w → p (w + c • y i)) (m : ξ ∈ Submodule.span ℝ (v '' S)) : p (ofVector v y ξ) :=
  span_induction (p := fun ξ => p (ofVector v y ξ)) symm ((h.add span).zero ▸ zero)
    (fun ξ c hc i hi l => by rw [h.add span, h.smul span hc, h.single span]; exact step _ c hc i hi l) m

theorem induction' {p : Flag α → Prop} (zero : p 0) (step : ∀ w, ∀ c ≥ (0 : ℝ), ∀ i, p w → p (w + c • y i)) (ξ : E) : p (ofVector v y ξ) :=
  h.induction span (S := univ) (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) zero (fun w c hc i _ => step w c hc i) (by simp [span])

theorem mean (m : ∀ i, (y i).mean = 0) (ξ : E) : (ofVector v y ξ).mean = 0 :=
  h.induction' span (p := fun w => w.mean = 0) mean_zero (fun w c hc i e => by simp [e, mean_smul _ hc, m]) ξ

theorem isIn {P : α → Prop} (hP : IsLat P) (cl : IsClosed {a | P a}) (m : ∀ i, (y i).In P) (ξ : E) : (ofVector v y ξ).In P :=
  h.induction' span (p := fun w => w.In P) hP.zero (fun _ c _ i e => e.add ((m i).smul hP c) hP cl) ξ

theorem map_eq_self {f : Map α α} (hf : f.IsEmb) {S : Set ι} (symm : ∀ i ∈ S, ∃ j ∈ S, v j = -v i) (fix : ∀ i ∈ S, (y i).map f = y i)
    (m : ξ ∈ Submodule.span ℝ (v '' S)) : (ofVector v y ξ).map f = ofVector v y ξ :=
  h.induction span (p := fun w => w.map f = w) symm (by simp) (fun w c _ i hi e => by simp [hf.map_add, e, fix i hi]) m

theorem map_eq {f : Map α α} (hf : f.IsEmb) (T : E →ₗ[ℝ] E) (e : ∀ i, (y i).map f = ofVector v y (T (v i))) (ξ : E) :
    (ofVector v y ξ).map f = ofVector v y (T ξ) :=
  span_induction (v := v) (S := univ) (p := fun ξ => (ofVector v y ξ).map f = ofVector v y (T ξ))
    (fun i _ => (h.opposite i).imp fun _ e => ⟨trivial, e.1⟩) (by simp [(h.add span).zero])
    (fun ξ c hc i _ l => by simp [h.add span _ _, h.smul span hc, h.single span, hf.map_add, l, e]) (by simp [span])

end Euclid

end GaussianFoundations.Flag
end
end

-- Flag/Opposite.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {y y' z : Flag α}

theorem joint_eq_prod (h : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : joint y z = y.law.prod z.law :=
  joint_eq y z fun s t => by rw [measureReal_prod_prod, h, law_Ici, law_Ici]

theorem pair_eq_mul (h : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : pair y z = y.mean * z.mean := by
  rw [pair, joint_eq_prod h]; exact integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x

variable [CompleteSpace α]

def above (y : Flag α) (a : ℝ) : α := Function.rightLim y a

theorem tendsto_above (y : Flag α) (a : ℝ) : Tendsto y (𝓝[>] a) (𝓝 (y.above a)) := tendsto_rightLim y.antitone a
theorem above_le (y : Flag α) (a : ℝ) : y.above a ≤ y a :=
  le_of_tendsto (y.tendsto_above a) (eventually_nhdsWithin_of_forall fun _ l => y.antitone (le_of_lt l))
theorem le_above (y : Flag α) {a b : ℝ} (h : a < b) : y b ≤ y.above a := (near_rightLim y.antitone h).1
theorem above_ae (y : Flag α) : ∀ᵐ t, y t = y.above t := (near_rightLim y.antitone).ae y.antitone
theorem above_mem_closure (y : Flag α) (a : ℝ) : y.above a ∈ closure (range y) := mem_closure_of_tendsto (y.tendsto_above a) (by simp)
theorem In.above {P : α → Prop} (h : y.In P) (c : IsClosed {a | P a}) (a : ℝ) : P (y.above a) := c.mem_of_tendsto (y.tendsto_above a) (.of_forall h)

theorem isCompl_above (h : y + y' = 0) (a : ℝ) : IsCompl (y a) (y'.above (-a)) := by
  obtain ⟨i, s⟩ := add_eq_zero_iff_steps.1 h
  refine .of_le (le_of_tendsto (tendsto_const_nhds.inf_nhds (y'.tendsto_above _)) (eventually_nhdsWithin_of_forall fun b (l : -a < b) => ?_))
    (ge_of_tendsto ((y.tendsto_lt a).sup_nhds tendsto_const_nhds) (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_))
  · exact (i a b (by linarith)).le
  · exact (s b (-(a + b) / 2) (by linarith)).ge.trans (sup_le_sup_left (y'.le_above (by linarith)) _)

theorem split_of_meanOn (h : y + y' = 0) {Z : α} (e : 0 ≤ y.meanOn Z + y'.meanOn Z) (a : ℝ) : Z = Z ⊓ y a ⊔ Z ⊓ y'.above (-a) := by
  have r a : rk (Z ⊓ y a ⊔ Z ⊓ y'.above (-a)) = rk (y a ⊓ Z) + rk (y'.above (-a) ⊓ Z) := by
    rw [← rk_sup_add_inf, (((isCompl_above h a).disjoint.inf_left Z).inf_right Z).eq_bot]; simp [inf_comm]
  have i := y'.integrates_meanOn Z
  have i := (y.integrates_meanOn Z).add ⟨i.1.comp_neg, (integral_neg_eq_self (fun s => rk (y' s ⊓ Z) - if s ≤ 0 then rk Z else 0) _).trans i.2⟩
  have g : (fun s => (rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0) + (rk (y' (-s) ⊓ Z) - if -s ≤ 0 then rk Z else 0)) =ᵐ[volume]
      fun s => rk (Z ⊓ y s ⊔ Z ⊓ y'.above (-s)) - rk Z := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae y'.above_ae, volume.ae_ne (0 : ℝ)] with s e n
    rw [r, e]; grind
  have d := (integral_eq_iff_of_ae_le (i.1.congr g) (integrable_zero ..) (.of_forall fun _ => sub_nonpos.2 (rk_mono (by simp)))).1
    (le_antisymm (integral_mono (i.1.congr g) (integrable_zero ..) fun _ => sub_nonpos.2 (rk_mono (by simp)))
      (by rw [← integral_congr_ae g, i.2]; simpa))
  refine (eq_of_le_of_rk_le (by simp) ?_).symm
  refine ge_of_tendsto (tendsto_rk ((tendsto_const_nhds.inf_nhds (y.tendsto_lt a)).sup_nhds tendsto_const_nhds))
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)
  obtain ⟨s, e, h1, h2⟩ := (Measure.dense_of_ae d).exists_between l
  refine (sub_eq_zero.1 e).ge.trans ?_
  apply rk_mono; gcongr _ ⊓ ?_ ⊔ _ ⊓ ?_
  exacts [y.antitone h1.le, (y'.above_le _).trans (y'.le_above (neg_lt_neg h2))]

theorem meanOn_add_of_pair (e : pair (y + y') z ≤ pair y z + pair y' z) (t : ℝ) : (y + y').meanOn (z t) = y.meanOn (z t) + y'.meanOn (z t) :=
  z.in_of_ae (P := fun Z => (y + y').meanOn Z = y.meanOn Z + y'.meanOn Z) (isClosed_eq (y + y').continuous_meanOn (y.continuous_meanOn.add y'.continuous_meanOn))
    ((Integrates.zero.ae_eq (integrates_pair_add y y' z) (fun _ => sub_nonneg.2 (le_meanOn_add ..)) (by simpa)).mono fun _ e => sub_eq_zero.1 e.symm) t

theorem split_of_pair (h : y + y' = 0) (e : 0 ≤ pair y z + pair y' z) (a b : ℝ) : z b = z b ⊓ y a ⊔ z b ⊓ y'.above (-a) :=
  split_of_meanOn h (by rw [← meanOn_add_of_pair (by simpa [h])]; simp [h]) a

theorem additive_of_pair {G : Type*} [Add G] {q : G → Flag α} (h : ∀ ξ η ζ, pair (q ξ) (q (η + ζ)) = pair (q ξ) (q η) + pair (q ξ) (q ζ)) :
    Additive q := fun ξ η => eq_of_le_pair <| by
  rw [Flag.norm_add_sq]; simp only [← pair_self]
  linarith [le_pair_add_right (q (ξ + η)) (q ξ) (q η), h (ξ + η) ξ η, h ξ ξ η, h η ξ η, pair_comm (q ξ) (q η), pair_comm (q ξ) (q (ξ + η)),
    pair_comm (q η) (q (ξ + η))]

theorem linear_of_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {q : E → Flag α} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : ∀ ξ η, pair (q ξ) (q η) = B ξ η) :
    Additive q ∧ ∀ c ≥ (0 : ℝ), ∀ ξ, q (c • ξ) = c • q ξ :=
  ⟨additive_of_pair fun _ _ _ => by simp only [h, map_add], fun c hc ξ => eq_of_le_pair <| by
    simp only [← pair_self, pair_smul_left _ _ hc, pair_smul_right _ _ hc, h, map_smul, LinearMap.smul_apply, smul_eq_mul, two_mul, le_rfl]⟩

end GaussianFoundations.Flag
end
end

-- Flag/Limit.lean
section
noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {ι : Type*} {l : Filter ι}

def quadrant (s t : ℝ) : ℝ × ℝ → ℝ := (Ici s ×ˢ Ici t).indicator 1

theorem exists_steps {D : Set ℝ} (d : Dense D) {f : ℝ × ℝ → ℝ} (c : Continuous f) {K} (k : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∃ g ∈ Submodule.span ℝ (image2 quadrant D D), ∀ p, |f p - g p| ≤ ε + Kᶜ.indicator (|f ·|) p := by
  set V := Submodule.span ℝ (image2 quadrant D D)
  have q {s t} (a : s ∈ D) (b : t ∈ D) : quadrant s t ∈ V := Submodule.subset_span ⟨s, a, t, b, rfl⟩
  have mul {f g} (a : f ∈ V) (b : g ∈ V) : f * g ∈ V := by
    refine (show V * V ≤ V from ?_) (Submodule.mul_mem_mul a b)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, a, t, b, rfl⟩, _, ⟨s', a', t', b', rfl⟩, rfl⟩
    simpa only [quadrant, ← inter_indicator_one, prod_inter_prod, Ici_inter_Ici, SetLike.mem_coe] using q (max_rec' (· ∈ D) a a') (max_rec' (· ∈ D) b b')
  suffices ∃ e ∈ V, ∃ g ∈ V, ∀ p, e p = 1 ∧ |f p - g p| ≤ ε ∨ e p = 0 ∧ g p = 0 ∧ p ∉ K by
    obtain ⟨e, -, g, m, h⟩ := this
    exact ⟨g, m, fun p => (h p).elim (fun h => le_add_of_le_of_nonneg h.2 (indicator_nonneg (by simp) _)) fun h => by simp [h, pos.le]⟩
  refine k.induction_on (p := fun K => ∃ e ∈ V, ∃ g ∈ V, ∀ p, e p = 1 ∧ |f p - g p| ≤ ε ∨ e p = 0 ∧ g p = 0 ∧ p ∉ K)
    ⟨0, V.zero_mem, 0, V.zero_mem, by simp⟩ (fun A B l ⟨e, a, g, b, h⟩ => ⟨e, a, g, b, fun p => (h p).imp_right fun h => ⟨h.1, h.2.1, mt (l ·) h.2.2⟩⟩)
    (fun A B ⟨e, a, g, b, h⟩ ⟨e', a', g', b', h'⟩ => ?_) fun x _ => ?_
  · refine ⟨e + e' - e * e', sub_mem (add_mem a a') (mul a a'), g + g' - e * g', sub_mem (add_mem b b') (mul a b'), fun p => ?_⟩
    obtain h | h := h p <;> obtain h' | h' := h' p <;> simp [h, h']
  obtain ⟨δ, p, h⟩ := Metric.continuous_iff.1 c x ε pos
  obtain ⟨s, hs, s1, s2⟩ := d.exists_between (sub_lt_self x.1 p); obtain ⟨s', hs', s3, s4⟩ := d.exists_between (lt_add_of_pos_right x.1 p)
  obtain ⟨t, ht, t1, t2⟩ := d.exists_between (sub_lt_self x.2 p); obtain ⟨t', ht', t3, t4⟩ := d.exists_between (lt_add_of_pos_right x.2 p)
  have m : (Ico s s' ×ˢ Ico t t').indicator 1 ∈ V := by
    convert sub_mem (add_mem (q hs ht) (q hs' ht')) (add_mem (q hs' ht) (q hs ht')) using 1
    have := s2.trans s3; have := t2.trans t3
    ext p; simp only [quadrant, Pi.add_apply, Pi.sub_apply, indicator_apply, mem_prod, mem_Ico, mem_Ici, Pi.one_apply]; clear q mul h; grind (splits := 20)
  refine ⟨Ico s s' ×ˢ Ico t t', nhdsWithin_le_nhds (prod_mem_nhds (Ico_mem_nhds s2 s3) (Ico_mem_nhds t2 t3)), _, m, _, V.smul_mem (f x) m, fun p => ?_⟩
  by_cases i : p ∈ Ico s s' ×ˢ Ico t t'
  · refine .inl ⟨indicator_of_mem i _, ?_⟩
    have := h p (by obtain ⟨⟨_, _⟩, _, _⟩ := i; simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]; and_intros <;> linarith)
    simpa [indicator_of_mem i, Real.dist_eq] using this.le
  · exact .inr ⟨indicator_of_notMem i _, by simp [indicator_of_notMem i], i⟩

theorem tendsto_integral_plane {μ : ι → Measure (ℝ × ℝ)} {ν : Measure (ℝ × ℝ)} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] {D : Set ℝ}
    (d : Dense D) (u : Tendsto (fun i => (μ i).real univ) l (𝓝 (ν.real univ)))
    (h : ∀ s ∈ D, ∀ t ∈ D, Tendsto (fun i => (μ i).real (Ici s ×ˢ Ici t)) l (𝓝 (ν.real (Ici s ×ˢ Ici t))))
    {f : ℝ × ℝ → ℝ} (c : Continuous f) (iμ : ∀ i, Integrable f (μ i)) (iν : Integrable f ν)
    (tight : ∀ ε > 0, ∃ K, IsCompact K ∧ ∫ p in Kᶜ, |f p| ∂ν ≤ ε ∧ ∀ᶠ i in l, ∫ p in Kᶜ, |f p| ∂μ i ≤ ε) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂ν)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (2 * ν.real univ + 4)
  obtain ⟨K, k, tν, tμ⟩ := tight δ p
  obtain ⟨g, m, e⟩ := exists_steps d c k p
  have G : (∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ], Integrable g μ) ∧ Tendsto (fun i => ∫ p, g p ∂μ i) l (𝓝 (∫ p, g p ∂ν)) := by
    clear e; induction m using Submodule.span_induction with
    | mem g m =>
      obtain ⟨s, a, t, b, rfl⟩ := m
      have m : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
      exact ⟨fun _ _ => (integrable_const 1).indicator m, by simpa only [quadrant, integral_indicator_one m] using h s a t b⟩
    | zero => simp [tendsto_const_nhds]
    | add f g _ _ a b => exact ⟨fun μ _ => (a.1 μ).add (b.1 μ), by simpa only [integral_add' (a.1 (μ _)) (b.1 _), integral_add' (a.1 ν) (b.1 ν)] using a.2.add b.2⟩
    | smul c f _ a => exact ⟨fun μ _ => (a.1 μ).smul c, by simpa [integral_const_mul] using a.2.const_mul c⟩
  have near (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (i : Integrable f μ) : |∫ p, f p ∂μ - ∫ p, g p ∂μ| ≤ μ.real univ * δ + ∫ p in Kᶜ, |f p| ∂μ := by
    have j := i.abs.indicator k.measurableSet.compl
    rw [← integral_sub i (G.1 μ), ← integral_indicator k.measurableSet.compl, ← smul_eq_mul, ← integral_const, ← integral_add (integrable_const _) j]
    exact norm_integral_le_of_norm_le (f := fun p => f p - g p) ((integrable_const _).add j) (.of_forall e)
  filter_upwards [tμ, Metric.tendsto_nhds.1 G.2 δ p, u.eventually_le_const (lt_add_one _)] with i a b c
  have n := near ν iν; have n' := near _ (iμ i)
  rw [abs_le] at n n'; rw [Real.dist_eq, abs_lt] at b ⊢; constructor <;> nlinarith

def sqTail (y : Flag α) (R : ℝ) : ℝ := ∫ x, max (x ^ 2 - R) 0 ∂y.law

section
variable (y z : Flag α) (R : ℝ) {f : ℝ × ℝ → ℝ} {C : ℝ}

theorem integrable_sqTail : Integrable (fun x => max (x ^ 2 - R) 0) y.law := (y.integrable_sq.sub (integrable_const R)).pos_part
theorem antitone_sqTail : Antitone y.sqTail := fun _ _ l => integral_mono (y.integrable_sqTail _) (y.integrable_sqTail _) fun _ => by dsimp only; gcongr

theorem tendsto_sqTail : Tendsto y.sqTail atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := y.law)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun R l => ?_)
    y.integrable_sq (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop (x ^ 2)).mono (by simp)))
  exact .of_forall fun x => by simp [abs_of_nonneg, l, sq_nonneg]

theorem norm_sq_le_sqTail : ‖y‖ ^ 2 ≤ y.sqTail R + rk (⊤ : α) * R := by
  simpa [integral_sub y.integrable_sq, norm_sq, sqTail] using
    integral_mono (y.integrable_sq.sub (integrable_const R)) (y.integrable_sqTail R) fun _ => le_max_left ..

theorem integral_le_sqTail (pos : ∀ p, 0 ≤ f p) (h : ∀ p, f p ≤ C * (max (p.1 ^ 2 - R) 0 + max (p.2 ^ 2 - R) 0)) :
    ∫ p, f p ∂joint y z ≤ C * (y.sqTail R + z.sqTail R) := by
  have a := ((memLp_fst y z).integrable_sq.sub' (integrable_const R)).pos_part
  have b := ((memLp_snd y z).integrable_sq.sub' (integrable_const R)).pos_part
  rw [sqTail, sqTail, ← integral_fst y z _, ← integral_snd y z _, ← integral_add a b, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall pos) ((a.add b).const_mul C) (.of_forall h)

theorem integrable_joint (c : Continuous f) (h : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) : Integrable f (joint y z) :=
  ((((memLp_fst y z).integrable_sq.add (memLp_snd y z).integrable_sq).add (integrable_const 1)).const_mul C).mono' (by fun_prop) (.of_forall h)

theorem integral_outside (r : 1 ≤ R) (h : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) :
    ∫ p in (Metric.closedBall 0 (2 * R))ᶜ, |f p| ∂joint y z ≤ 4 * C * (y.sqTail R + z.sqTail R) := by
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  rw [← integral_indicator measurableSet_closedBall.compl]
  refine integral_le_sqTail y z R (indicator_nonneg (by simp)) fun p => indicator_apply_le' (fun m => (h p).trans ?_) fun _ => by positivity
  rw [mul_comm 4, mul_assoc]; gcongr C * ?_
  have a := le_max_left (p.1 ^ 2 - R) 0; have b := le_max_left (p.2 ^ 2 - R) 0
  have m : 2 * R < |p.1| ∨ 2 * R < |p.2| := by simpa [Prod.norm_def, imp_iff_not_or] using m
  obtain m | m := m <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]

end

variable {γ : ι → Type*} [∀ i, Lattice (γ i)] [∀ i, BoundedOrder (γ i)] [∀ i, RankLattice (γ i)] {x y z : ∀ i, Flag (γ i)}

def UnifSq (l : Filter ι) (y : ∀ i, Flag (γ i)) : Prop := ∀ ε > 0, ∃ R, ∀ᶠ i in l, (y i).sqTail R ≤ ε

namespace UnifSq

theorem eventually (h : UnifSq l y) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ R in atTop, ∀ᶠ i in l, (y i).sqTail R ≤ ε :=
  eventually_atTop.2 ((h ε pos).imp fun _ h _ l => h.mono fun _ => (antitone_sqTail _ l).trans)

theorem of_growth {g : ℝ → ℝ} (grow : ∀ δ > 0, ∃ R, ∀ x, max (x ^ 2 - R) 0 ≤ δ * g x) {C : ℝ}
    (h : ∀ᶠ i in l, Integrable g (y i).law ∧ ∫ x, g x ∂(y i).law ≤ C) : UnifSq l y := fun ε pos =>
  let ⟨δ, p, lt⟩ := exists_pos_mul_lt pos C
  (grow δ p).imp fun R e => h.mono fun i h => (integral_mono (integrable_sqTail _ R) (h.1.const_mul δ) e).trans (by rw [integral_const_mul]; nlinarith)

theorem of_fourth {C : ℝ} (h : ∀ᶠ i in l, Integrable (· ^ 4) (y i).law ∧ ∫ x, x ^ 4 ∂(y i).law ≤ C) : UnifSq l y :=
  of_growth (fun δ p => ⟨δ⁻¹, fun x => max_le (by field_simp; nlinarith [sq_nonneg (δ * x ^ 2 - 1)]) (by positivity)⟩) h

variable [∀ i, CompleteSpace (γ i)]

theorem add (h : UnifSq l y) (h' : UnifSq l z) : UnifSq l fun i => y i + z i := fun ε pos => by
  obtain ⟨R, a, b⟩ := ((h.eventually (ε := ε / 4) (by positivity)).and (h'.eventually (ε := ε / 4) (by positivity))).exists
  refine ⟨4 * R, (a.and b).mono fun i h => ?_⟩
  rw [sqTail, integral_law_add _ _ _]
  refine (integral_le_sqTail (C := 2) _ _ R (by simp) fun p => max_le ?_ (by positivity)).trans (by linarith)
  linarith [le_max_left (p.1 ^ 2 - R) 0, le_max_left (p.2 ^ 2 - R) 0, sq_nonneg (p.1 - p.2)]

theorem opposite (h : UnifSq l y) (o : ∀ᶠ i in l, y i + z i = 0) : UnifSq l z := fun ε pos =>
  (h ε pos).imp fun R h => (h.and o).mono fun i h => by simpa [sqTail, integral_opposite h.2] using h.1

end UnifSq

variable (l γ β) in
structure Lim where
  Rel : (∀ i, γ i) → β → Prop
  top : Rel (fun _ => ⊤) ⊤
  inf {X Y a b} : Rel X a → Rel Y b → Rel (fun i => X i ⊓ Y i) (a ⊓ b)
  tendsto {X a} : Rel X a → Tendsto (fun i => rk (X i)) l (𝓝 (rk a))

def Lim.Tends (Λ : Lim β l γ) (y : ∀ i, Flag (γ i)) (w : Flag β) : Prop := ∃ Y, (∀ t, Λ.Rel (y · t) (Y t)) ∧ Near w Y

namespace Lim
variable {Λ : Lim β l γ} {u v w : Flag β}

theorem le [l.NeBot] {X Y a b} (h : Λ.Rel X a) (h' : Λ.Rel Y b) (e : ∀ᶠ i in l, X i ≤ Y i) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_tendsto_of_tendsto (Λ.tendsto h) (Λ.tendsto (Λ.inf h h')) (e.mono fun i e => by simp [e])))

theorem tame [l.NeBot] {Y : ℝ → β} (h : ∀ t, Λ.Rel (y · t) (Y t)) (U : UnifSq l y) : Tame Y := by
  obtain ⟨R, b⟩ := U 1 one_pos
  have pos (k : ℕ) : 0 ≤ k * tails Y k := mul_nonneg (by simp) (tails_nonneg ..)
  refine ⟨fun s t e => le (h t) (h s) (.of_forall fun i => (y i).antitone e), summable_of_sum_range_le (c := 1 + rk (⊤ : β) * R) pos fun n => ?_⟩
  refine (le_add_of_nonneg_right (pos n)).trans ((Finset.sum_range_succ _ n).ge.trans ?_)
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun (k : ℕ) _ => ((Λ.tendsto (h k)).add ((Λ.tendsto Λ.top).sub (Λ.tendsto (h (-k))))).const_mul _)
    (((Λ.tendsto Λ.top).mul_const R).const_add 1) (b.mono fun i b => (sum_tails_le (y i) n).trans (by linarith [norm_sq_le_sqTail (y i) R]))

theorem tends_reg [CompleteSpace β] {Y : ℝ → β} (h : ∀ t, Λ.Rel (y · t) (Y t)) (t : Tame Y) : Λ.Tends y (reg Y t) := ⟨Y, h, near_reg t⟩

namespace Tends
variable (h : Λ.Tends y v) (h' : Λ.Tends z w) (U : UnifSq l y) (U' : UnifSq l z)
include h U

section
include h' U'

theorem integral_joint {f : ℝ × ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ p, |f p| ≤ C * (p.1 ^ 2 + p.2 ^ 2 + 1)) :
    Tendsto (fun i => ∫ p, f p ∂joint (y i) (z i)) l (𝓝 (∫ p, f p ∂joint v w)) := by
  obtain ⟨Y, r, n⟩ := h; obtain ⟨Z, r', n'⟩ := h'
  refine tendsto_integral_plane (Measure.dense_of_ae ((n.ae v.antitone).and (n'.ae w.antitone))) (by simpa using Λ.tendsto Λ.top)
    (fun s a t b => ?_) c (fun _ => integrable_joint _ _ c g) (integrable_joint _ _ c g) fun ε pos => ?_
  · simpa only [joint_quadrant, a.1, b.2] using Λ.tendsto (Λ.inf (r s) (r' t))
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (8 * C)
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  obtain ⟨R, r, ⟨a, b⟩, c, d⟩ := ((eventually_ge_atTop 1).and (((U.eventually p).and (U'.eventually p)).and
    ((v.tendsto_sqTail.eventually_le_const p).and (w.tendsto_sqTail.eventually_le_const p)))).exists
  exact ⟨_, isCompact_closedBall 0 (2 * R), (integral_outside v w R r g).trans (by nlinarith),
    (a.and b).mono fun i h => (integral_outside _ _ R r g).trans (by nlinarith)⟩

theorem pair : Tendsto (fun i => pair (y i) (z i)) l (𝓝 (pair v w)) :=
  h.integral_joint h' U U' (by fun_prop) 1 fun p => abs_le.2 ⟨by nlinarith [sq_nonneg (p.1 + p.2)], by nlinarith [sq_nonneg (p.1 - p.2)]⟩

theorem dist : Tendsto (fun i => dist (y i) (z i)) l (𝓝 (dist v w)) := h.integral_joint h' U U' (by fun_prop) 1 fun p => by
  rw [abs_abs]; nlinarith [abs_sub p.1 p.2, sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - 1), sq_nonneg (|p.2| - 1)]

theorem add [l.NeBot] [∀ i, CompleteSpace (γ i)] [CompleteSpace β] (H : Λ.Tends x u) (e : ∀ᶠ i in l, x i = y i + z i) : u = v + w := by
  have V : UnifSq l x := fun ε pos => (U.add U' ε pos).imp fun R h => (h.and e).mono fun i h => h.2 ▸ h.1
  have := le_of_tendsto_of_tendsto (((H.pair H V V).add (h.pair h U U)).add (h'.pair h' U' U'))
    ((((H.pair h V U).add (H.pair h' V U')).sub (h.pair h' U U')).const_mul 2) <| e.mono fun i e => by
      simp only [e, pair_self, Flag.norm_add_sq, pair_add_self]; rw [add_comm (y i), pair_add_self, pair_comm]; linarith
  simp only [pair_self] at this
  exact eq_of_le_pair (by rw [Flag.norm_add_sq]; linarith [le_pair_add_right u v w])

end

theorem integral {f : ℝ → ℝ} (c : Continuous f) (C : ℝ) (g : ∀ x, |f x| ≤ C * (x ^ 2 + 1)) :
    Tendsto (fun i => ∫ x, f x ∂(y i).law) l (𝓝 (∫ x, f x ∂v.law)) := by
  have : 0 ≤ C := by simpa using (abs_nonneg _).trans (g 0)
  simpa only [integral_fst _ _ f] using h.integral_joint h U U (f := fun p => f p.1) (by fun_prop) C fun p => by nlinarith [g p.1, sq_nonneg p.2]

theorem mean : Tendsto (fun i => (y i).mean) l (𝓝 v.mean) := h.integral U (by fun_prop) 1 fun x => by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
theorem norm : Tendsto (fun i => ‖y i‖) l (𝓝 ‖v‖) := by simpa using (h.pair h U U).sqrt

theorem integral_le [l.NeBot] {g : ℝ → ℝ} (c : Continuous g) {B : ℝ} (b : ∀ x, B ≤ g x) {m : ι → ℝ} {M : ℝ} (t : Tendsto m l (𝓝 M))
    (e : ∀ᶠ i in l, Integrable g (y i).law ∧ ∫ x, g x ∂(y i).law ≤ m i) : Integrable g v.law ∧ ∫ x, g x ∂v.law ≤ M := by
  have bd (n : ℝ) x : |min (g x) n| ≤ |B| + |n| := by have := b x; grind
  have int (n : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun x => min (g x) n) μ := .of_bound (by fun_prop) _ (.of_forall (bd n))
  have le (n : ℕ) : ∫ x, min (g x) n ∂v.law ≤ M := le_of_tendsto_of_tendsto
    (h.integral U (by fun_prop) _ fun x => (bd n x).trans (le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg]))) t
    (e.mono fun i e => (integral_mono (int n _) e.1 fun _ => min_le_left ..).trans e.2)
  have mono x : Monotone fun n : ℕ => min (g x) n := monotone_const.min Nat.mono_cast
  have lim x : Tendsto (fun n : ℕ => min (g x) n) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (g x)).mono (by simp))
  have i : Integrable g v.law := integrable_of_tendsto (.of_forall lim) (fun n => (int n _).1) <|
    ne_top_of_le_ne_top (b := .ofReal (M + rk (⊤ : β) * (2 * |B|))) (by simp) <| liminf_le_of_frequently_le' <| .of_forall fun n => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (int n _)]
      refine ENNReal.ofReal_le_ofReal ((integral_mono (int n _).abs ((int n _).add (integrable_const (2 * |B|))) fun x => ?_).trans ?_)
      · have := le_min ((neg_abs_le B).trans (b x)) ((neg_nonpos.2 (abs_nonneg B)).trans n.cast_nonneg)
        simp only [Pi.add_apply, abs_le]; constructor <;> linarith [abs_nonneg B]
      · rw [integral_add' (int n v.law) (integrable_const _)]; simpa using le n
  exact ⟨i, le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => int n _) i (.of_forall mono) (.of_forall lim)) le⟩

end Tends
end Lim

end GaussianFoundations.Flag
end
end

-- Ultralimits/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K]

structure UltraOn (𝒰 : Ultrafilter I) (P : Families L) (K : Lin) [Ranked K] where
  lim : ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → K.Sub ι
  surjective {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, P X ∧ lim X = Y
  lim_inf {ι : Type} [Finite ι] {X Y : ∀ i, (L i).Sub ι} : P X → P Y → lim (fun i => X i ⊓ Y i) = lim X ⊓ lim Y
  lim_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : ∀ i, (L i).Sub ι} : P X → lim (fun i => (X i).map f) = (lim X).map f
  lim_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : ∀ i, (L i).Sub κ} : P X → lim (fun i => (X i).comap f) = (lim X).comap f
  tendsto_rk {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} : P X → Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (lim X)))

abbrev Ultra (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] (K : Lin) [Ranked K] := UltraOn 𝒰 (⊤ : Families L) K

namespace UltraOn
variable {P : Families L} (Λ : UltraOn 𝒰 P K) {X Y : ∀ i, (L i).Sub ι}
@[simp] alias fgx131_1 := lim_inf
@[simp] alias fgx131_2 := lim_map
@[simp] alias fgx131_3 := lim_comap

@[simp] theorem lim_top : Λ.lim (fun _ => ⊤) = (⊤ : K.Sub ι) := (Λ.lim_comap (0 : Mat ι ι) P.top).trans (by apply GaussianFoundations.Lin.Sub.ext; intro; simp)
@[simp] theorem lim_bot : Λ.lim (fun _ => ⊥) = (⊥ : K.Sub ι) := rk_eq_zero.1 (tendsto_nhds_unique (Λ.tendsto_rk P.bot) (by simp))

@[simp] theorem lim_prod {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : Λ.lim (fun i => (X i).prod (Y i)) = (Λ.lim X).prod (Λ.lim Y) := by
  simp [prod, P.comap, h, h']

@[simp] theorem lim_sup (h : P X) (h' : P Y) : Λ.lim (fun i => X i ⊔ Y i) = Λ.lim X ⊔ Λ.lim Y := by
  simp [Lin.Sub.sup_eq_map, P.prod, h, h']

@[simp] theorem lim_finsetInf {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) :
    Λ.lim (fun i => s.inf (X i)) = s.inf fun a => Λ.lim (X · a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp [h.1, P.finsetInf h.2, ih h.2]

@[simp] theorem lim_finsetSup {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) :
    Λ.lim (fun i => s.sup (X i)) = s.sup fun a => Λ.lim (X · a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.forall_mem_cons] at h; simp [h.1, P.finsetSup h.2, ih h.2]

@[simp] theorem lim_inter {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : Λ.lim (fun i => inter (X i)) = inter fun a => Λ.lim (X · a) :=
  Λ.lim_finsetInf fun a _ => h a

@[simp] theorem lim_reindex (e : ι ≃ κ) (h : P X) : Λ.lim (fun i => (X i).reindex e) = (Λ.lim X).reindex e := Λ.lim_comap _ h

@[simp] theorem lim_pi {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : Λ.lim (fun i => .pi (X i)) = .pi fun a => Λ.lim (X · a) := by
  simp [Lin.Sub.pi, P.comap, h]

@[simp] theorem lim_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ i a, (L i).Sub (ι a)} (h : ∀ a, P (X · a)) :
    Λ.lim (fun i => sigma (X i)) = sigma fun a => Λ.lim (X · a) := by simp [sigma, P.comap, h]

@[simp] theorem lim_left (h : P X) : Λ.lim (fun i => (X i).left κ) = (Λ.lim X).left κ := by simp [left, P.comap, h]
@[simp] theorem lim_right (h : P X) : Λ.lim (fun i => (X i).right κ) = (Λ.lim X).right κ := Λ.lim_pi fun _ => h
@[simp] theorem lim_pow {Q : ∀ i, (L i).Sub Unit} (h : P Q) : Λ.lim (fun i => (Q i).pow κ) = (Λ.lim Q).pow κ := by simp [pow, P.comap, h]

@[simp] theorem lim_tens {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : Λ.lim (fun i => (X i).tens (Y i)) = (Λ.lim X).tens (Λ.lim Y) := by
  simp [tens, P.left, P.right, h, h']

theorem tendsto_excess₂ (h : P X) (h' : P Y) : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) := by
  rw [exc, ← Λ.lim_sup h h']; exact (Λ.tendsto_rk (P.sup h h')).sub (Λ.tendsto_rk h')

theorem tendsto_dist (h : P X) (h' : P Y) : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist (Λ.lim X) (Λ.lim Y))) :=
  (Λ.tendsto_excess₂ h h').add (Λ.tendsto_excess₂ h' h)

theorem lim_le_iff (h : P X) (h' : P Y) : Λ.lim X ≤ Λ.lim Y ↔ Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0) :=
  excess_eq_zero₂.symm.trans ⟨(· ▸ Λ.tendsto_excess₂ h h'), tendsto_nhds_unique (Λ.tendsto_excess₂ h h')⟩

theorem lim_eq_iff (h : P X) (h' : P Y) : Λ.lim X = Λ.lim Y ↔ Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨(· ▸ Λ.tendsto_dist h h'), tendsto_nhds_unique (Λ.tendsto_dist h h')⟩

theorem lim_mono (h : P X) (h' : P Y) (l : ∀ᶠ i in 𝒰, X i ≤ Y i) : Λ.lim X ≤ Λ.lim Y :=
  (Λ.lim_le_iff h h').2 (tendsto_nhds_of_eventually_eq (by simpa using l))

theorem lim_congr (h : P X) (h' : P Y) (l : ∀ᶠ i in 𝒰, X i = Y i) : Λ.lim X = Λ.lim Y :=
  (Λ.lim_eq_iff h h').2 (tendsto_nhds_of_eventually_eq (by simpa using l))

def limHom {J : Lin} (φ : ∀ i, Hom J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Hom J K :=
  .mk' (fun X => Λ.lim fun i => φ i X) (by simp [h]) (by simp [h]) (by simp [h])

def limEmb {J : Lin} [Ranked J] (φ : ∀ i, Emb J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Emb J K :=
  ⟨Λ.limHom (fun i => (φ i).toHom) h, fun X => tendsto_nhds_unique (Λ.tendsto_rk (h X)) (by simp)⟩

@[simp] theorem limHom_apply {J : Lin} (φ : ∀ i, Hom J (L i)) (h) (X : J.Sub ι) : Λ.limHom φ @h X = Λ.lim fun i => φ i X := rfl
@[simp] theorem limEmb_apply {J : Lin} [Ranked J] (φ : ∀ i, Emb J (L i)) (h) (X : J.Sub ι) : Λ.limEmb φ @h X = Λ.lim fun i => φ i X := rfl

end UltraOn

namespace Ultra
variable (Λ : Ultra 𝒰 L K) (X Y : ∀ i, (L i).Sub ι)

theorem surjective (Y : K.Sub ι) : ∃ X, Λ.lim X = Y := by simpa using UltraOn.surjective Λ Y
theorem tendsto_rk : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (Λ.lim X))) := UltraOn.tendsto_rk Λ trivial
theorem tendsto_excess₂ : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (Λ.lim X) (Λ.lim Y))) := UltraOn.tendsto_excess₂ Λ trivial trivial
theorem tendsto_dist : Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 (dist (Λ.lim X) (Λ.lim Y))) := UltraOn.tendsto_dist Λ trivial trivial

variable {X Y}

theorem lim_le_iff : Λ.lim X ≤ Λ.lim Y ↔ Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_le_iff Λ trivial trivial
theorem lim_eq_iff : Λ.lim X = Λ.lim Y ↔ Tendsto (fun i => dist (X i) (Y i)) 𝒰 (𝓝 0) := UltraOn.lim_eq_iff Λ trivial trivial
theorem lim_mono (l : ∀ᶠ i in 𝒰, X i ≤ Y i) : Λ.lim X ≤ Λ.lim Y := UltraOn.lim_mono Λ trivial trivial l
theorem lim_congr (l : ∀ᶠ i in 𝒰, X i = Y i) : Λ.lim X = Λ.lim Y := UltraOn.lim_congr Λ trivial trivial l

def diag {L : Lin} [Ranked L] (Λ : Ultra 𝒰 (fun _ => L) K) : Emb L K := Λ.limEmb (fun _ => .id L) fun _ => trivial

theorem diag_apply {L : Lin} [Ranked L] (Λ : Ultra 𝒰 (fun _ => L) K) (X : L.Sub ι) : Λ.diag X = Λ.lim fun _ => X := rfl

end Ultra
end GaussianFoundations
end
end

-- Sheaves/Reduction/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' : Lin} {ι κ α : Type} [Finite ι] [Finite κ]

structure PosDiv [Ranked L] [Degrees L] (V : L.Div) : Prop where
  nonneg : 0 ≤ V
  pos : 0 < ddeg V

theorem PosDiv.smul [Ranked L] [Degrees L] {V : L.Div} (h : PosDiv V) {t : ℝ} (p : 0 < t) : PosDiv (t • V) :=
  ⟨fun x => mul_nonneg p.le (h.nonneg x), by simpa using mul_pos p h.pos⟩

def Reduction.spanned [Ranked L'] (φ : Lax L L') (P : Class L) : Class L' :=
  sInf {Q | Q.Closed ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q (φ X)}

class Reductions (L : Lin) [World L] where
  lin : L.Div → Lin
  [ranked (V) : Ranked (lin V)]
  complete (V) : Complete (lin V)
  red (V) : Spec L (lin V)
  rk_map_red {ι κ : Type} [Finite ι] [Finite κ] {V} (h : PosDiv V) (f : Mat ι κ) (X : L.Sub ι) :
    rk ((red V X).map f) = lenAt V f X / ddeg V
  rk_map_red_of_not {ι κ : Type} [Finite ι] [Finite κ] {V} (h : ¬PosDiv V) (f : Mat ι κ) (X : L.Sub ι) :
    rk ((red V X).map f) = rk (X.map f)
  rk_tens_red {ι κ : Type} [Finite ι] [Finite κ] {V S} {Z : (lin V).Sub ι} {Y : L.Sub κ} :
    Reduction.spanned (red V).toLax (On S) Z → On Sᶜ Y → rk (Z.tens (red V Y)) = rk Z * rk Y

export Reductions (red rk_map_red rk_map_red_of_not rk_tens_red)

variable [World L] [Reductions L] {V : L.Div}

abbrev Red (V : L.Div) : Lin := Reductions.lin V

instance : Ranked (Red V) := Reductions.ranked V
instance : Complete (Red V) := Reductions.complete V

abbrev RedOn (V : L.Div) (S : Set Site) : Class (Red V) := Reduction.spanned (red V).toLax (On S)

theorem On.redOn {S : Set Site} {X : L.Sub ι} (h : On S X) : RedOn V S (red V X) := fun _ m => m.2 h
theorem RedOn.closed (S : Set Site) : (RedOn V S).Closed := by
  rw [RedOn, Reduction.spanned, sInf_eq_iInf']; exact Class.closed_iInf fun Q => Q.2.1

section
variable (h : PosDiv V) (X Y Z : L.Sub ι)
include h

theorem distAt_eq : distAt V X Y = dist (red V X) (red V Y) := by
  rw [distAt, mul_div_assoc, ← rk_map_red h, Lax.map_prod, ← Lin.Sub.sup_eq_map, rk_sup_eq_dist]; simp; ring

theorem distAt_nonneg : 0 ≤ distAt V X Y := by simp [distAt_eq h]
theorem distAt_self : distAt V X X = 0 := by simp [distAt_eq h]
theorem distAt_comm : distAt V X Y = distAt V Y X := by simp [distAt_eq h, dist_comm]
theorem distAt_triangle : distAt V X Z ≤ distAt V X Y + distAt V Y Z := by simp [distAt_eq h, dist_triangle]
theorem distAt_le_dist : distAt V X Y ≤ dist X Y := distAt_eq h X Y ▸ (red V).dist_le X Y

theorem abs_distAt_sub_le (X' Y' : L.Sub ι) : |distAt V X Y - distAt V X' Y'| ≤ dist X X' + dist Y Y' := by
  rw [distAt_eq h, distAt_eq h]; exact (dist_dist_dist_le ..).trans (add_le_add ((red V).dist_le ..) ((red V).dist_le ..))

theorem distAt_reindex (e : ι ≃ κ) : distAt V (X.reindex e) (Y.reindex e) = distAt V X Y := by simp [distAt_eq h]
theorem distAt_prod (X' Y' : L.Sub κ) : distAt V (X.prod X') (Y.prod Y') = distAt V X Y + distAt V X' Y' := by simp [distAt_eq h]
theorem distAt_pi [Fintype α] (X Y : α → L.Sub ι) : distAt V (pi X) (pi Y) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_eq h]
theorem distAt_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (X Y : ∀ a, L.Sub (ι a)) :
    distAt V (sigma X) (sigma Y) = ∑ a, distAt V (X a) (Y a) := by simp [distAt_eq h]
theorem distAt_left : distAt V (X.left κ) (Y.left κ) = Nat.card κ * distAt V X Y := by simp [distAt_eq h]
theorem distAt_right : distAt V (X.right κ) (Y.right κ) = Nat.card κ * distAt V X Y := by simp [distAt_eq h]
theorem distAt_pow (Q Q' : L.Sub Unit) : distAt V (Q.pow κ) (Q'.pow κ) = Nat.card κ * distAt V Q Q' := by simp [distAt_eq h]

end
end GaussianFoundations
end
end

