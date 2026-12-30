import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscreteOpenBridgeUpper
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkCylinderLower

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset MeasureTheory Function

section OpenBridgeMain

/-! ## Section 1: Monotone Class Theorem & Cylinder-to-Measurable Measure Comparison -/

private def IsMonotoneClass {α : Type*} (C : Set (Set α)) : Prop :=
  (∀ f : ℕ → Set α, Monotone f → (∀ n, f n ∈ C) → (⋃ n, f n) ∈ C) ∧
  (∀ f : ℕ → Set α, Antitone f → (∀ n, f n ∈ C) → (⋂ n, f n) ∈ C)

private lemma monotone_class_of_algebra {α : Type*} (Alg M_cls : Set (Set α))
    (huniv : Set.univ ∈ Alg)
    (hdiff : ∀ A ∈ Alg, ∀ B ∈ Alg, A \ B ∈ Alg)
    (hunion : ∀ A ∈ Alg, ∀ B ∈ Alg, A ∪ B ∈ Alg)
    (hsub : Alg ⊆ M_cls)
    (hmc : IsMonotoneClass M_cls) :
    ∀ S : Set α, MeasurableSet[MeasurableSpace.generateFrom Alg] S → S ∈ M_cls := by
  let M₀ : Set (Set α) := {S | ∀ C, Alg ⊆ C → IsMonotoneClass C → S ∈ C}
  have hAlg_M₀ : Alg ⊆ M₀ := fun _ hS _ hAC _ => hAC hS
  have hM₀_M : M₀ ⊆ M_cls := fun _ hS => hS M_cls hsub hmc
  have hM₀_mc : IsMonotoneClass M₀ := by
    refine ⟨fun f hf hfn C hAC hC => hC.1 f hf (fun n => hfn n C hAC hC),
            fun f hf hfn C hAC hC => hC.2 f hf (fun n => hfn n C hAC hC)⟩
  let K : Set α → Set (Set α) := fun E => {F | F ∈ M₀ ∧ E \ F ∈ M₀ ∧ F \ E ∈ M₀ ∧ E ∪ F ∈ M₀}
  have hK_mc : ∀ E : Set α, IsMonotoneClass (K E) := fun E => by
    constructor
    · intro f hf hfn
      refine ⟨hM₀_mc.1 f hf (fun n => (hfn n).1), ?_, ?_, ?_⟩
      · have heq : E \ (⋃ n, f n) = ⋂ n, (E \ f n) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_iInter, not_exists]
          exact ⟨fun ⟨hx, hn⟩ i => ⟨hx, hn i⟩, fun h => ⟨(h 0).1, fun i => (h i).2⟩⟩
        rw [heq]
        exact hM₀_mc.2 (fun n => E \ f n) (fun a b hab => Set.sdiff_subset_sdiff_right (hf hab))
          (fun n => (hfn n).2.1)
      · have heq : (⋃ n, f n) \ E = ⋃ n, (f n \ E) := by ext x; simp
        rw [heq]
        exact hM₀_mc.1 (fun n => f n \ E) (fun a b hab => Set.sdiff_subset_sdiff_left (hf hab))
          (fun n => (hfn n).2.2.1)
      · have heq : E ∪ (⋃ n, f n) = ⋃ n, (E ∪ f n) := by
          ext x; simp only [Set.mem_union, Set.mem_iUnion]
          exact ⟨fun h => h.elim (fun hx => ⟨0, Or.inl hx⟩) (fun ⟨i, hi⟩ => ⟨i, Or.inr hi⟩),
            fun ⟨i, h⟩ => h.elim Or.inl (fun hi => Or.inr ⟨i, hi⟩)⟩
        rw [heq]
        exact hM₀_mc.1 (fun n => E ∪ f n) (fun a b hab => Set.union_subset_union_right E (hf hab))
          (fun n => (hfn n).2.2.2)
    · intro f hf hfn
      refine ⟨hM₀_mc.2 f hf (fun n => (hfn n).1), ?_, ?_, ?_⟩
      · have heq : E \ (⋂ n, f n) = ⋃ n, (E \ f n) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_forall]
          exact ⟨fun ⟨hx, ⟨n, hn⟩⟩ => ⟨n, hx, hn⟩, fun ⟨n, hx, hn⟩ => ⟨hx, ⟨n, hn⟩⟩⟩
        rw [heq]
        exact hM₀_mc.1 (fun n => E \ f n) (fun a b hab => Set.sdiff_subset_sdiff_right (hf hab))
          (fun n => (hfn n).2.1)
      · have heq : (⋂ n, f n) \ E = ⋂ n, (f n \ E) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ n => ⟨h1 n, h2⟩, fun h => ⟨fun n => (h n).1, (h 0).2⟩⟩
        rw [heq]
        exact hM₀_mc.2 (fun n => f n \ E) (fun a b hab => Set.sdiff_subset_sdiff_left (hf hab))
          (fun n => (hfn n).2.2.1)
      · have heq : E ∪ (⋂ n, f n) = ⋂ n, (E ∪ f n) := by
          ext x; simp only [Set.mem_union, Set.mem_iInter]
          exact ⟨fun h n => h.elim Or.inl (fun h2 => Or.inr (h2 n)),
            fun h => Classical.byCases Or.inl fun hn => Or.inr fun n => (h n).resolve_left hn⟩
        rw [heq]
        exact hM₀_mc.2 (fun n => E ∪ f n) (fun a b hab => Set.union_subset_union_right E (hf hab))
          (fun n => (hfn n).2.2.2)
  have hAlg_K : ∀ E ∈ Alg, M₀ ⊆ K E := fun E hE F hF =>
    hF (K E) (fun G hG => ⟨hAlg_M₀ hG, hAlg_M₀ (hdiff E hE G hG), hAlg_M₀ (hdiff G hG E hE),
      hAlg_M₀ (hunion E hE G hG)⟩) (hK_mc E)
  have hM₀_K : ∀ E ∈ M₀, M₀ ⊆ K E := fun E hE F hF => by
    have hsubK : Alg ⊆ K E := fun G hG => by
      have hEK := hAlg_K G hG hE
      exact ⟨hAlg_M₀ hG, hEK.2.2.1, hEK.2.1, by rw [Set.union_comm]; exact hEK.2.2.2⟩
    exact hF (K E) hsubK (hK_mc E)
  have huniv_M₀ : Set.univ ∈ M₀ := hAlg_M₀ huniv
  have hempty_M₀ : (∅ : Set α) ∈ M₀ := by
    have h := (hM₀_K Set.univ huniv_M₀ huniv_M₀).2.1
    simpa using h
  have hcompl_M₀ : ∀ S ∈ M₀, Sᶜ ∈ M₀ := fun S hS => by
    have h := (hM₀_K Set.univ huniv_M₀ hS).2.1
    simpa [Set.compl_eq_univ_sdiff] using h
  have hunion_M₀ : ∀ S ∈ M₀, ∀ T ∈ M₀, S ∪ T ∈ M₀ := fun S hS T hT =>
    (hM₀_K S hS hT).2.2.2
  have hiUnion_M₀ : ∀ f : ℕ → Set α, (∀ n, f n ∈ M₀) → (⋃ n, f n) ∈ M₀ := fun f hfn => by
    let g : ℕ → Set α := fun n => ⋃ k ≤ n, f k
    have hg_mem : ∀ n, g n ∈ M₀ := fun n => by
      induction n with
      | zero =>
        have heq : g 0 = f 0 := by ext x; simp [g]
        rw [heq]; exact hfn 0
      | succ n ih =>
        have heq : g (n + 1) = g n ∪ f (n + 1) := by
          ext x; simp only [g, Set.mem_iUnion, Set.mem_union]
          exact ⟨fun ⟨k, hk, hxk⟩ => (Nat.le_succ_iff.mp hk).elim (fun h => Or.inl ⟨k, h, hxk⟩) (fun h => Or.inr (by subst h; exact hxk)),
            fun h => h.elim (fun ⟨k, hk, hxk⟩ => ⟨k, Nat.le_succ_of_le hk, hxk⟩) (fun hx => ⟨n + 1, le_rfl, hx⟩)⟩
        rw [heq]; exact hunion_M₀ _ ih _ (hfn (n + 1))
    have hg_mono : Monotone g := fun a b hab x hx => by
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hka, hxk⟩
      exact Set.mem_iUnion₂.mpr ⟨k, hka.trans hab, hxk⟩
    have hgu : (⋃ n, g n) = ⋃ n, f n := by
      ext x; simp only [g, Set.mem_iUnion]
      exact ⟨fun ⟨_, k, _, hxk⟩ => ⟨k, hxk⟩, fun ⟨k, hxk⟩ => ⟨k, k, le_rfl, hxk⟩⟩
    rw [← hgu]; exact hM₀_mc.1 g hg_mono hg_mem
  let ms : MeasurableSpace α :=
    { MeasurableSet' := fun S => S ∈ M₀
      measurableSet_empty := hempty_M₀
      measurableSet_compl := hcompl_M₀
      measurableSet_iUnion := hiUnion_M₀ }
  have hle : MeasurableSpace.generateFrom Alg ≤ ms :=
    MeasurableSpace.generateFrom_le fun S hS => hAlg_M₀ hS
  intro S hS
  exact hM₀_M (hle S hS)

private def CylAlg (d : ℕ) : Set (Set (ℕ × (ℚ → Lat d))) :=
  {S | ∃ (F : Finset ℚ) (P : ℕ → (F → Lat d) → Prop),
    S = {p : ℕ × (ℚ → Lat d) | P p.1 (fun u : F => p.2 u.1)}}

private lemma measurableSet_basic_cyl {d : ℕ} (j : ℕ) (F : Finset ℚ) (z : ℚ → Lat d) :
    MeasurableSet ({j} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) := by
  have h2 : MeasurableSet {f : ℚ → Lat d | ∀ u ∈ F, f u = z u} := by
    have hrew : {f : ℚ → Lat d | ∀ u ∈ F, f u = z u} =
        ⋂ u ∈ F, (fun f : ℚ → Lat d => f u) ⁻¹' {z u} := by
      ext f; simp
    rw [hrew]
    exact MeasurableSet.biInter (Finset.countable_toSet F) fun u _ =>
      measurable_pi_apply u (MeasurableSet.singleton (z u))
  exact (MeasurableSet.singleton j).prod h2

/-- If two finite measures on `ℕ × (ℚ → Lat d)` satisfy `γ(cyl) ≤ μ_m(cyl)` on all basic
finite-coordinate cylinders, then `γ B ≤ μ_m B` for EVERY measurable set `B`. -/
theorem measure_le_of_cylinder_le {d : ℕ}
    (γ μ_m : Measure (ℕ × (ℚ → Lat d))) [IsFiniteMeasure γ] [IsFiniteMeasure μ_m]
    (hcyl : ∀ (j : ℕ) (F : Finset ℚ) (z : ℚ → Lat d),
      γ ({j} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) ≤
      μ_m ({j} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u})) :
    ∀ B : Set (ℕ × (ℚ → Lat d)), MeasurableSet B → γ B ≤ μ_m B := by
  have huniv : Set.univ ∈ CylAlg d := ⟨∅, fun _ _ => True, by ext p; simp⟩
  have hdiff : ∀ A ∈ CylAlg d, ∀ B ∈ CylAlg d, A \ B ∈ CylAlg d := by
    rintro A ⟨F₁, P₁, rfl⟩ B ⟨F₂, P₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun k w =>
      P₁ k (fun u => w ⟨u.1, Finset.mem_union_left F₂ u.2⟩) ∧
      ¬ P₂ k (fun u => w ⟨u.1, Finset.mem_union_right F₁ u.2⟩), ?_⟩
    ext p; simp
  have hunion : ∀ A ∈ CylAlg d, ∀ B ∈ CylAlg d, A ∪ B ∈ CylAlg d := by
    rintro A ⟨F₁, P₁, rfl⟩ B ⟨F₂, P₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun k w =>
      P₁ k (fun u => w ⟨u.1, Finset.mem_union_left F₂ u.2⟩) ∨
      P₂ k (fun u => w ⟨u.1, Finset.mem_union_right F₁ u.2⟩), ?_⟩
    ext p; simp
  have hAlg_meas_le : ∀ S ∈ CylAlg d, MeasurableSet S ∧ γ S ≤ μ_m S := by
    rintro S ⟨F, P, rfl⟩
    let I := {q : ℕ × (F → Lat d) // P q.1 q.2}
    let zOf : I → ℚ → Lat d := fun q u => if h : u ∈ F then q.1.2 ⟨u, h⟩ else 0
    let Cell : I → Set (ℕ × (ℚ → Lat d)) := fun q =>
      {q.1.1} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = zOf q u}
    have hU : {p : ℕ × (ℚ → Lat d) | P p.1 (fun u : F => p.2 u.1)} = ⋃ q : I, Cell q := by
      ext ⟨k, f⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Cell, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro hP
        refine ⟨⟨(k, fun u : F => f u.1), hP⟩, rfl, fun u hu => ?_⟩
        simp [zOf, hu]
      · rintro ⟨⟨⟨k', w⟩, hP⟩, rfl, hf⟩
        have hw : (fun u : F => f u.1) = w := funext fun u => by simpa [zOf, u.2] using hf u.1 u.2
        rwa [hw]
    have hdisj : Pairwise (Function.onFun Disjoint Cell) := fun q₁ q₂ hne => by
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨k, f⟩ ⟨hk1, hf1⟩ ⟨hk2, hf2⟩
      apply hne; apply Subtype.ext; apply Prod.ext
      · exact hk1.symm.trans hk2
      · funext u
        have e1 := hf1 u.1 u.2; have e2 := hf2 u.1 u.2
        simp only [zOf, u.2, ↓reduceDIte] at e1 e2
        exact e1.symm.trans e2
    have hmCell : ∀ q : I, MeasurableSet (Cell q) := fun q => measurableSet_basic_cyl q.1.1 F (zOf q)
    rw [hU]
    refine ⟨MeasurableSet.iUnion hmCell, ?_⟩
    rw [measure_iUnion hdisj hmCell, measure_iUnion hdisj hmCell]
    exact tsum_le_tsum fun q => hcyl q.1.1 F (zOf q)
  have hgen_ge : (inferInstance : MeasurableSpace (ℕ × (ℚ → Lat d))) ≤
      MeasurableSpace.generateFrom (CylAlg d) := by
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro U _
      exact MeasurableSpace.measurableSet_generateFrom ⟨∅, fun k _ => k ∈ U, by ext p; simp⟩
    · rw [MeasurableSpace.comap_le_iff_le_map]
      change MeasurableSpace.pi ≤ _
      refine iSup_le fun u => ?_
      rw [MeasurableSpace.comap_le_iff_le_map]
      intro V _
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{u}, fun _ w => w ⟨u, Finset.mem_singleton_self u⟩ ∈ V, by ext p; simp⟩
  let M_cls : Set (Set (ℕ × (ℚ → Lat d))) := {B | MeasurableSet B ∧ γ B ≤ μ_m B}
  have hmc : IsMonotoneClass M_cls := by
    constructor
    · intro f hf hfn
      refine ⟨MeasurableSet.iUnion fun n => (hfn n).1, ?_⟩
      rw [hf.measure_iUnion, hf.measure_iUnion]
      exact iSup_mono fun n => (hfn n).2
    · intro f hf hfn
      refine ⟨MeasurableSet.iInter fun n => (hfn n).1, ?_⟩
      rw [hf.measure_iInter (fun n => (hfn n).1.nullMeasurableSet) ⟨0, measure_ne_top γ _⟩,
        hf.measure_iInter (fun n => (hfn n).1.nullMeasurableSet) ⟨0, measure_ne_top μ_m _⟩]
      exact iInf_mono fun n => (hfn n).2
  intro B hB
  exact (monotone_class_of_algebra (CylAlg d) M_cls huniv hdiff hunion hAlg_meas_le hmc B (hgen_ge B hB)).2

/-! ## Section 2: Infinite-Volume Upper Transfer (`L → ∞`, `q ↓ 0`, `M → ∞`) -/

private lemma ae_π_eq_πInf {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hπ_spec : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
          ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) :
    μ {ω | π β ω ≠ πInf bells β hβ hd hRange ω} = 0 := by
  let Badπ := {ω : Ω | ¬ (∀ x y, π β ω x = y ↔
    (∃ a : ℝ, a ≤ β ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
      ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ β → u ≤ a))}
  have hsub : {ω | π β ω ≠ πInf bells β hβ hd hRange ω} ⊆ (GoodInf bells β)ᶜ ∪ Badπ := by
    intro ω hne
    by_cases hG : ω ∈ GoodInf bells β
    · right; intro hspec; apply hne
      apply Equiv.ext; intro x
      have hiff1 := hspec x (πInf bells β hβ hd hRange ω x)
      have hiff2 := (πInf_iff_endsAt_of_GoodInf hβ hd hRange hG x (πInf bells β hβ hd hRange ω x)).mp rfl
      rcases hiff2 with ⟨a, hpath, hquiet⟩
      have ha_le : a ≤ β := by
        have hgen : ∀ p : ℝ × Lat d, Relation.ReflTransGen (frozenStep bells ω) (0, x) p → p.1 ≤ β := by
          intro p hp
          induction hp with
          | refl => exact hβ.le
          | tail _ hstep _ =>
            rcases hstep with ⟨_, _, e, he, _⟩
            exact (hRange e ω _ he).2
        exact hgen (a, _) hpath
      exact hiff1.mpr ⟨a, ha_le, hpath, fun e hte u hu _ => hquiet e hte u hu⟩
    · exact Or.inl hG
  have hnull : μ ((GoodInf bells β)ᶜ ∪ Badπ) = 0 := by
    have h1 := measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois
    have h2 := hπ_spec β hβ.le le_rfl
    have hle := (measure_union_le (μ := μ) (GoodInf bells β)ᶜ Badπ)
    rw [h1, h2, add_zero] at hle
    exact le_antisymm hle zero_le
  exact measure_mono_null hsub hnull

private lemma measure_μPin_exists_le_zero (d : ℕ) :
    μPin d {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0} = 0 := by
  have hrew : {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0} = ⋃ z : Lat d, {u : Lat d → ℝ | u z ≤ 0} := by
    ext u; simp
  rw [hrew, measure_iUnion_null_iff]
  intro z
  have hset : {u : Lat d → ℝ | u z ≤ 0} =
      Set.pi (({z} : Finset (Lat d)) : Set (Lat d)) (fun _ => Set.Iic (0 : ℝ)) := by
    ext u; simp
  have hpi := @Measure.infinitePi_pi (Lat d) (fun _ => ℝ) (fun _ => inferInstance)
    (fun _ => μUnif01) (fun _ => isProbabilityMeasure_μUnif01)
    ({z} : Finset (Lat d)) (fun _ => Set.Iic (0 : ℝ)) (fun _ _ => measurableSet_Iic)
  rw [hset, μPin, hpi, Finset.prod_singleton, μUnif01, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2 _; linarith
  rw [hinter, measure_empty]

private lemma inf_open_bridge_upper_bounds {d : ℕ} (hd3 : 3 ≤ d) {m : ℕ} {β C_up : ℝ} (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hπ_spec : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0, x) (a, y) ∧
          ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T : Finset (Lat d)) (_hTcard : T.card ≤ m)
    (hDisc : ∀ q : ℝ, 0 < q → q < 1 →
      ∃ L₀ : ℕ, 10 < L₀ ∧
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          (∀ x ∈ T, emb (red L x) = x) →
          ∃ K₀ : ℕ, 300 ≤ K₀ ∧
            ∀ (K : ℕ), 0 < K → K₀ ≤ K →
              let pE : ℝ := 1 - Real.exp (-β / (K : ℝ))
              (∀ x ∈ T, ∀ y ∈ T,
                (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
                  (if torusHitsPair d L K (by omega) ω (T.image (red L)) (red L x) (red L y)
                    then (1 : ℝ) else 0)) ≤
                  (∑ j ∈ Finset.Icc 1 (2 * WindowSmoothing.cut d β), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
                    C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β) ∧
              (∀ x ∈ T, ∀ y ∈ T, x ≠ y → T = {x, y} →
                (∑ ω : Cfg d L K,
                  if (∀ z ∈ T.image (red L), z ∈ torusHits d L K (by omega) ω (T.image (red L)))
                    then cfgMass d L K pE q ω else 0) ≤
                  C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β)) :
    (∀ x ∈ T, ∀ y ∈ T,
      (μ {ω | ∃ j : ℕ, 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
          ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T}).toReal ≤
        (∑ j ∈ Finset.Icc 1 (2 * WindowSmoothing.cut d β), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
          C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → T = {x, y} →
      (μ {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T}).toReal ≤
        C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β) := by
  have hd : 0 < d := by omega
  have _ : IsProbabilityMeasure (μPin d) := isProbabilityMeasure_μPin d
  have _ : IsProbabilityMeasure (μProd (d := d) μ) := isProbabilityMeasure_μProd μ
  set R_T : ℕ := T.sup (fun z => Finset.univ.sup (fun i : Fin d => (z i).natAbs))
  have hL_emb : ∀ (L : ℕ) [NeZero L], 2 * (R_T + 2) ≤ L → ∀ z ∈ T, emb (red L z) = z := by
    intro L _ hL z hz
    refine emb_red_of_natAbs_lt fun i => ?_
    have h1 : (z i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (z j).natAbs) :=
      Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d => (z j).natAbs) ≤ R_T :=
      Finset.le_sup (f := fun w => Finset.univ.sup (fun j : Fin d => (w j).natAbs)) hz
    omega
  have hae_π := ae_π_eq_πInf hd hβ μ bells hRange hMeas hPois π hπ_spec
  let πI := πInf bells β hβ hd hRange
  have hpin_null : μProd (d := d) μ (Set.univ ×ˢ {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0}) = 0 := by
    rw [μProd, Measure.prod_prod, measure_μPin_exists_le_zero d, mul_zero]
  constructor
  · intro x hxT y hyT
    set B : ℝ := (∑ j ∈ Finset.Icc 1 (2 * WindowSmoothing.cut d β), TothGreen.kernel ((j : ℝ) * β) (y - x)) +
      C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β
    -- Step 1: Bound `M`-truncated event for every `M : ℕ`:
    let HitM : ℕ → Set Ω := fun M =>
      {ω | ∃ i < M, ((πI ω : Lat d → Lat d)^[i + 1]) x = y ∧
        ∀ j < i, ((πI ω : Lat d → Lat d)^[j + 1]) x ∉ T}
    have hHitM_le : ∀ M : ℕ, (μ (HitM M)).toReal ≤ B := fun M => by
      let PinM : ℝ → Set (Ω × (Lat d → ℝ)) := fun q =>
        {ω' | ∃ i < M, ((πI ω'.1 : Lat d → Lat d)^[i + 1]) x = y ∧
          (∀ j < i, ((πI ω'.1 : Lat d → Lat d)^[j + 1]) x ∉ T) ∧
          (∀ j ≤ i, q < uPin (((πI ω'.1 : Lat d → Lat d)^[j + 1]) x) ω')}
      have hPin_le : ∀ q : ℝ, 0 < q → q < 1 → (μProd (d := d) μ (PinM q)).toReal ≤ B := fun q hq0 hq1 => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨L₀_d, hL0d, hDisc_L⟩ := hDisc q hq0 hq1
        obtain ⟨L₀_c, hConv⟩ := local_path_convergence hβ hd μ bells hRange hMeas hPois T M hε
        set L : ℕ := max L₀_d (max L₀_c (2 * (R_T + 2)))
        have hL2 : 2 ≤ L := by dsimp only [L]; omega
        let _ : NeZero L := ⟨by omega⟩
        have hTemb := hL_emb L ((le_max_right _ _).trans (le_max_right _ _))
        obtain ⟨K₀, _, hDisc_K⟩ := hDisc_L L (le_max_left _ _) hTemb
        have hTor_le := continuous_torus_pair_hit_le_of_discrete hβ hd hL2 T hTemb hxT hyT μ bells
          hRange hMeas hPois hq0 hq1 (K₀ := K₀) (B := B)
          (fun K hK hKpos => (hDisc_K K hKpos hK).1 x hxT y hyT)
        let BadConv : Set (Ω × (Lat d → ℝ)) :=
          {ω' | ∃ z ∈ T, ∃ i < M, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) z ≠
            ((πI ω'.1 : Lat d → Lat d)^[i + 1]) z}
        have hBad_lt : (μProd (d := d) μ BadConv).toReal < ε :=
          hConv L ((le_max_left _ _).trans (le_max_right _ _))
        have hsub : PinM q ⊆ {ω' | latHitsPair (fTor bells β hd L) T x y q ω'} ∪ BadConv := by
          intro ω' hω'
          by_cases hbc : ω' ∈ BadConv
          · exact Or.inr hbc
          · left
            rcases hω' with ⟨i, hiM, hiEq, hiAv, hiPin⟩
            have heq_step : ∀ j < M, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) x =
                ((πI ω'.1 : Lat d → Lat d)^[j + 1]) x := fun j hj => by
              by_contra hne; exact hbc ⟨x, hxT, j, hj, hne⟩
            refine ⟨i, (heq_step i hiM).trans hiEq,
              fun j hj => by rw [heq_step j (lt_trans hj hiM)]; exact hiAv j hj,
              fun j hj => by rw [heq_step j (lt_of_le_of_lt hj hiM)]; exact hiPin j hj⟩
        have h1 : μProd (d := d) μ (PinM q) ≤
            μProd (d := d) μ {ω' | latHitsPair (fTor bells β hd L) T x y q ω'} +
            μProd (d := d) μ BadConv :=
          (measure_mono hsub).trans (measure_union_le _ _)
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
        linarith
      -- Let `q_k = 1 / (k + 2) ↓ 0`:
      let U : ℕ → Set (Ω × (Lat d → ℝ)) := fun k => PinM (1 / ((k : ℝ) + 2))
      have hU_mono : Monotone U := fun a b hab ω' ⟨i, hiM, h1, h2, h3⟩ =>
        ⟨i, hiM, h1, h2, fun j hj => lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity)
            (by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith))
          (h3 j hj)⟩
      have hsub_U : HitM M ×ˢ Set.univ ⊆ (⋃ k : ℕ, U k) ∪ (Set.univ ×ˢ {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0}) := by
        rintro ⟨ω, u⟩ ⟨⟨i, hiM, h1, h2⟩, _⟩
        by_cases hpos : ∀ z : Lat d, 0 < u z
        · left
          let S_vals : Finset ℝ := (Finset.range (i + 1)).image (fun j => u (((πI ω : Lat d → Lat d)^[j + 1]) x))
          have hSne : S_vals.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ i), rfl⟩⟩
          set m_val := S_vals.min' hSne
          have hm_pos : 0 < m_val := by
            rcases Finset.mem_image.mp (Finset.min'_mem S_vals hSne) with ⟨j, _, hjEq⟩
            dsimp only [m_val]; rw [← hjEq]; exact hpos _
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / m_val)
          refine Set.mem_iUnion.mpr ⟨k, i, hiM, h1, h2, fun j hj => ?_⟩
          have hle_m : m_val ≤ u (((πI ω : Lat d → Lat d)^[j + 1]) x) :=
            Finset.min'_le S_vals _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
          have hlt_m : 1 / ((k : ℝ) + 2) < m_val := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' : 1 < (k : ℝ) * m_val := by have := (div_lt_iff₀ hm_pos).mp hk; linarith
            nlinarith only [h1', hm_pos]
          exact lt_of_lt_of_le hlt_m hle_m
        · right; push Not at hpos; exact ⟨trivial, hpos⟩
      have hprod_eq : (μ (HitM M)).toReal = (μProd (d := d) μ (HitM M ×ˢ Set.univ)).toReal := by
        simp [μProd, Measure.prod_prod, measure_univ]
      have hU_le : (μProd (d := d) μ (⋃ k : ℕ, U k)).toReal ≤ B := by
        rw [hU_mono.measure_iUnion]
        have hle_enn : (⨆ k : ℕ, μProd (d := d) μ (U k)) ≤ ENNReal.ofReal B := by
          refine iSup_le fun k => ?_
          have h1 := hPin_le (1 / ((k : ℝ) + 2)) (by positivity)
            (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
          exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal h1)
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
          (ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (hPin_le (1 / 2) (by norm_num) (by norm_num))))
      have hmeas_le : μProd (d := d) μ (HitM M ×ˢ Set.univ) ≤ μProd (d := d) μ (⋃ k : ℕ, U k) := by
        have h1 : μProd (d := d) μ (HitM M ×ˢ Set.univ) ≤
            μProd (d := d) μ (⋃ k : ℕ, U k) + μProd (d := d) μ (Set.univ ×ˢ {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0}) :=
          (measure_mono hsub_U).trans (measure_union_le _ _)
        rwa [hpin_null, add_zero] at h1
      rw [hprod_eq]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le).trans hU_le
    -- Step 2: `M → ∞` and `πInf → π β`:
    have hHitM_mono : Monotone HitM := fun a b hab ω ⟨i, hi, h1, h2⟩ => ⟨i, lt_of_lt_of_le hi hab, h1, h2⟩
    have hU_eq : (⋃ M : ℕ, HitM M) =
        {ω | ∃ j : ℕ, 0 < j ∧ ((πI ω : Lat d → Lat d)^[j]) x = y ∧
          ∀ k : ℕ, 0 < k → k < j → ((πI ω : Lat d → Lat d)^[k]) x ∉ T} := by
      ext ω; simp only [Set.mem_iUnion, HitM, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, i, _, h1, h2⟩
        refine ⟨i + 1, Nat.zero_lt_succ i, h1, fun k hk0 hki => ?_⟩
        rw [show k = (k - 1) + 1 by omega]; exact h2 (k - 1) (by omega)
      · rintro ⟨j, hj0, h1, h2⟩
        refine ⟨j, j - 1, by omega, ?_, fun k hk => ?_⟩
        · rw [show j - 1 + 1 = j by omega]; exact h1
        · exact h2 (k + 1) (Nat.zero_lt_succ k) (by omega)
    have hInf_le : (μ {ω | ∃ j : ℕ, 0 < j ∧ ((πI ω : Lat d → Lat d)^[j]) x = y ∧
          ∀ k : ℕ, 0 < k → k < j → ((πI ω : Lat d → Lat d)^[k]) x ∉ T}).toReal ≤ B := by
      rw [← hU_eq, hHitM_mono.measure_iUnion]
      have hle_enn : (⨆ M : ℕ, μ (HitM M)) ≤ ENNReal.ofReal B :=
        iSup_le fun M => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (hHitM_le M))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (hHitM_le 0)))
    have hsub_ae : {ω | ∃ j : ℕ, 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
          ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} ⊆
        {ω | ∃ j : ℕ, 0 < j ∧ ((πI ω : Lat d → Lat d)^[j]) x = y ∧
          ∀ k : ℕ, 0 < k → k < j → ((πI ω : Lat d → Lat d)^[k]) x ∉ T} ∪
        {ω | π β ω ≠ πI ω} := by
      intro ω hω; by_cases heq : π β ω = πI ω
      · left; rw [Set.mem_ofPred_eq] at hω ⊢; rwa [← heq]
      · exact Or.inr heq
    have h1 : μ {ω | ∃ j : ℕ, 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
          ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} ≤
        μ {ω | ∃ j : ℕ, 0 < j ∧ ((πI ω : Lat d → Lat d)^[j]) x = y ∧
          ∀ k : ℕ, 0 < k → k < j → ((πI ω : Lat d → Lat d)^[k]) x ∉ T} := by
      have h : μ {ω | ∃ j : ℕ, 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
            ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} ≤
          μ {ω | ∃ j : ℕ, 0 < j ∧ ((πI ω : Lat d → Lat d)^[j]) x = y ∧
            ∀ k : ℕ, 0 < k → k < j → ((πI ω : Lat d → Lat d)^[k]) x ∉ T} + μ {ω | π β ω ≠ πI ω} :=
        (measure_mono hsub_ae).trans (measure_union_le _ _)
      rwa [hae_π, add_zero] at h
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans hInf_le
  · intro x hxT y hyT hxy hT_pair
    set B : ℝ := C_up * β ^ (-((d : ℝ) / 2)) * WindowSmoothing.scale d β
    let AllM : ℕ → Set Ω := fun M =>
      {ω | ∀ z ∈ T, ∃ i < M, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T}
    have hAllM_le : ∀ M : ℕ, (μ (AllM M)).toReal ≤ B := fun M => by
      let PinM : ℝ → Set (Ω × (Lat d → ℝ)) := fun q =>
        {ω' | ∀ z ∈ T, ∃ i < M, ((πI ω'.1 : Lat d → Lat d)^[i + 1]) z ∈ T ∧
          ∀ j ≤ i, q < uPin (((πI ω'.1 : Lat d → Lat d)^[j + 1]) z) ω'}
      have hPin_le : ∀ q : ℝ, 0 < q → q < 1 → (μProd (d := d) μ (PinM q)).toReal ≤ B := fun q hq0 hq1 => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨L₀_d, hL0d, hDisc_L⟩ := hDisc q hq0 hq1
        obtain ⟨L₀_c, hConv⟩ := local_path_convergence hβ hd μ bells hRange hMeas hPois T M hε
        set L : ℕ := max L₀_d (max L₀_c (2 * (R_T + 2)))
        have hL2 : 2 ≤ L := by dsimp only [L]; omega
        let _ : NeZero L := ⟨by omega⟩
        have hTemb := hL_emb L ((le_max_right _ _).trans (le_max_right _ _))
        obtain ⟨K₀, _, hDisc_K⟩ := hDisc_L L (le_max_left _ _) hTemb
        have hTor_le := continuous_torus_all_hits_le_of_discrete hβ hd hL2 T hTemb μ bells
          hRange hMeas hPois hq0 hq1 (K₀ := K₀) (B := B)
          (fun K hK hKpos => (hDisc_K K hKpos hK).2 x hxT y hyT hxy hT_pair)
        let BadConv : Set (Ω × (Lat d → ℝ)) :=
          {ω' | ∃ z ∈ T, ∃ i < M, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[i + 1]) z ≠
            ((πI ω'.1 : Lat d → Lat d)^[i + 1]) z}
        have hBad_lt : (μProd (d := d) μ BadConv).toReal < ε :=
          hConv L ((le_max_left _ _).trans (le_max_right _ _))
        have hsub : PinM q ⊆ {ω' | ∀ z ∈ T, z ∈ latHits (fTor bells β hd L) T q ω'} ∪ BadConv := by
          intro ω' hω'
          by_cases hbc : ω' ∈ BadConv
          · exact Or.inr hbc
          · left; intro z hzT
            rcases hω' z hzT with ⟨i, hiM, hiT, hiPin⟩
            have heq_step : ∀ j < M, ((fTor bells β hd L ω'.1 : Lat d → Lat d)^[j + 1]) z =
                ((πI ω'.1 : Lat d → Lat d)^[j + 1]) z := fun j hj => by
              by_contra hne; exact hbc ⟨z, hzT, j, hj, hne⟩
            refine Finset.mem_filter.mpr ⟨hzT, i, by rw [heq_step i hiM]; exact hiT,
              fun j hj => by rw [heq_step j (lt_of_le_of_lt hj hiM)]; exact hiPin j hj⟩
        have h1 : μProd (d := d) μ (PinM q) ≤
            μProd (d := d) μ {ω' | ∀ z ∈ T, z ∈ latHits (fTor bells β hd L) T q ω'} +
            μProd (d := d) μ BadConv :=
          (measure_mono hsub).trans (measure_union_le _ _)
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
        linarith
      let U : ℕ → Set (Ω × (Lat d → ℝ)) := fun k => PinM (1 / ((k : ℝ) + 2))
      have hU_mono : Monotone U := fun a b hab ω' hω' z hzT => by
        rcases hω' z hzT with ⟨i, hiM, h1, h2⟩
        exact ⟨i, hiM, h1, fun j hj => lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity)
            (by have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith))
          (h2 j hj)⟩
      have hsub_U : AllM M ×ˢ Set.univ ⊆ (⋃ k : ℕ, U k) ∪ (Set.univ ×ˢ {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0}) := by
        rintro ⟨ω, u⟩ ⟨hall, _⟩
        by_cases hpos : ∀ w : Lat d, 0 < u w
        · left
          let S_vals : Finset ℝ := T.biUnion fun z =>
            (Finset.range M).image (fun j => u (((πI ω : Lat d → Lat d)^[j + 1]) z))
          by_cases hM0 : M = 0
          · refine Set.mem_iUnion.mpr ⟨0, fun z hzT => ?_⟩
            rcases hall z hzT with ⟨i, hi, _⟩; omega
          · have hSne : S_vals.Nonempty := ⟨_, Finset.mem_biUnion.mpr ⟨x, hxT,
              Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩⟩
            set m_val := S_vals.min' hSne
            have hm_pos : 0 < m_val := by
              rcases Finset.mem_biUnion.mp (Finset.min'_mem S_vals hSne) with ⟨z, _, hzImg⟩
              rcases Finset.mem_image.mp hzImg with ⟨j, _, hjEq⟩
              dsimp only [m_val]; rw [← hjEq]; exact hpos _
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / m_val)
            refine Set.mem_iUnion.mpr ⟨k, fun z hzT => ?_⟩
            rcases hall z hzT with ⟨i, hiM, hiT⟩
            refine ⟨i, hiM, hiT, fun j hj => ?_⟩
            have hle_m : m_val ≤ u (((πI ω : Lat d → Lat d)^[j + 1]) z) :=
              Finset.min'_le S_vals _ (Finset.mem_biUnion.mpr ⟨z, hzT,
                Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (lt_of_le_of_lt hj hiM), rfl⟩⟩)
            have hlt_m : 1 / ((k : ℝ) + 2) < m_val := by
              rw [div_lt_iff₀ (by positivity)]
              have h1' : 1 < (k : ℝ) * m_val := by have := (div_lt_iff₀ hm_pos).mp hk; linarith
              nlinarith only [h1', hm_pos]
            exact lt_of_lt_of_le hlt_m hle_m
        · right; push Not at hpos; exact ⟨trivial, hpos⟩
      have hprod_eq : (μ (AllM M)).toReal = (μProd (d := d) μ (AllM M ×ˢ Set.univ)).toReal := by
        simp [μProd, Measure.prod_prod, measure_univ]
      have hU_le : (μProd (d := d) μ (⋃ k : ℕ, U k)).toReal ≤ B := by
        rw [hU_mono.measure_iUnion]
        have hle_enn : (⨆ k : ℕ, μProd (d := d) μ (U k)) ≤ ENNReal.ofReal B :=
          iSup_le fun k => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
            (ENNReal.ofReal_le_ofReal (hPin_le (1 / ((k : ℝ) + 2)) (by positivity)
              (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
          (ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (hPin_le (1 / 2) (by norm_num) (by norm_num))))
      have hmeas_le : μProd (d := d) μ (AllM M ×ˢ Set.univ) ≤ μProd (d := d) μ (⋃ k : ℕ, U k) := by
        have h1 : μProd (d := d) μ (AllM M ×ˢ Set.univ) ≤
            μProd (d := d) μ (⋃ k : ℕ, U k) + μProd (d := d) μ (Set.univ ×ˢ {u : Lat d → ℝ | ∃ z : Lat d, u z ≤ 0}) :=
          (measure_mono hsub_U).trans (measure_union_le _ _)
        rwa [hpin_null, add_zero] at h1
      rw [hprod_eq]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le).trans hU_le
    have hAllM_mono : Monotone AllM := fun a b hab ω h z hz => by
      rcases h z hz with ⟨i, hi, hT⟩; exact ⟨i, lt_of_lt_of_le hi hab, hT⟩
    have hU_eq : (⋃ M : ℕ, AllM M) = {ω | ∀ z ∈ T, ∃ i : ℕ, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T} := by
      ext ω; simp only [Set.mem_iUnion, AllM, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, hM⟩ z hz; rcases hM z hz with ⟨i, _, hiT⟩; exact ⟨i, hiT⟩
      · intro hall
        refine ⟨T.sup (fun z => if h : z ∈ T then Classical.choose (hall z h) + 1 else 0), fun z hz => ?_⟩
        refine ⟨Classical.choose (hall z hz), ?_, Classical.choose_spec (hall z hz)⟩
        have hle := Finset.le_sup (f := fun z => if h : z ∈ T then Classical.choose (hall z h) + 1 else 0) hz
        simp only [eq_true hz, dite_true] at hle; omega
    have hInf_le : (μ {ω | ∀ z ∈ T, ∃ i : ℕ, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T}).toReal ≤ B := by
      rw [← hU_eq, hAllM_mono.measure_iUnion]
      have hle_enn : (⨆ M : ℕ, μ (AllM M)) ≤ ENNReal.ofReal B :=
        iSup_le fun M => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (hAllM_le M))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
        (ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (hAllM_le 0)))
    have hsub_ae : {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T} ⊆
        {ω | ∀ z ∈ T, ∃ i : ℕ, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T} ∪ {ω | π β ω ≠ πI ω} := by
      intro ω hω; by_cases heq : π β ω = πI ω
      · left; rw [Set.mem_ofPred_eq] at hω ⊢; rwa [← heq]
      · exact Or.inr heq
    have h1 : μ {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T} ≤
        μ {ω | ∀ z ∈ T, ∃ i : ℕ, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T} := by
      have h : μ {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T} ≤
          μ {ω | ∀ z ∈ T, ∃ i : ℕ, ((πI ω : Lat d → Lat d)^[i + 1]) z ∈ T} + μ {ω | π β ω ≠ πI ω} :=
        (measure_mono hsub_ae).trans (measure_union_le _ _)
      rwa [hae_π, add_zero] at h
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans hInf_le

/-! ## Section 3: Path-Space Measures & Main Open-Bridge Common Law Theorem -/

private lemma measurable_recX {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (π : ℝ → Ω → Equiv.Perm (Lat d)) (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) (x : Lat d) (j : ℕ) :
    Measurable (fun ω : Ω => recX π β ω x j) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun u => ?_)
  intro S _
  let t := min (j : ℝ) (max 0 (u : ℝ))
  let tF := (t - (⌊t⌋₊ : ℝ)) * β
  have hpre : (fun ω => π tF ω (Nat.iterate (π β ω : Lat d → Lat d) ⌊t⌋₊ x)) ⁻¹' S =
      ⋃ y : {y : Lat d // y ∈ S}, ⋃ z : Lat d,
        {ω | Nat.iterate (π β ω : Lat d → Lat d) ⌊t⌋₊ x = z} ∩ {ω | π tF ω z = y.1} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hS; exact ⟨⟨_, hS⟩, _, rfl, rfl⟩
    · rintro ⟨⟨y, hyS⟩, z, hz, hy⟩; rw [hz, hy]; exact hyS
  rw [hpre]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun z =>
    (measurableSet_iterate_apply_eq (π β) (fun a b => hπ_meas β a (MeasurableSet.singleton b)) ⌊t⌋₊ x z).inter
      (hπ_meas tF z (MeasurableSet.singleton y.1))

private lemma measurable_recY {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (N : RwDir d → ℝ → Ξ → ℕ) (hMeas_N : ∀ e t, Measurable (N e t))
    (β : ℝ) (x : Lat d) (j : ℕ) :
    Measurable (fun ξ : Ξ => recY N β ξ x j) :=
  measurable_const.prodMk (measurable_pi_iff.mpr fun u =>
    measurable_rwPos hMeas_N x (min (j : ℝ) (max 0 (u : ℝ)) * β))

private lemma measurableSet_hit {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (π : ℝ → Ω → Equiv.Perm (Lat d)) (hπ_meas : ∀ t x, Measurable (fun ω => π t ω x))
    (β : ℝ) (T : Finset (Lat d)) (x y : Lat d) (j : ℕ) :
    MeasurableSet {ω | 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
      ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} := by
  have hm_it : ∀ r z, MeasurableSet {ω | Nat.iterate (π β ω : Lat d → Lat d) r x = z} := fun r z =>
    measurableSet_iterate_apply_eq (π β) (fun a b => hπ_meas β a (MeasurableSet.singleton b)) r x z
  have hrew : {ω | 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
        ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} =
      ({ω | 0 < j} ∩ {ω | Nat.iterate (π β ω : Lat d → Lat d) j x = y}) ∩
      (⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < j, (⋃ z : T, {ω | Nat.iterate (π β ω : Lat d → Lat d) k x = z.1})ᶜ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun k hk0 hkj ⟨z, hz⟩ => h3 k hk0 hkj (hz.symm ▸ z.2)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun k hk0 hkj hmem => h3 k hk0 hkj ⟨⟨_, hmem⟩, rfl⟩⟩
  rw [hrew]
  exact ((MeasurableSet.const (0 < j)).inter (hm_it j y)).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (MeasurableSet.iUnion fun z : T => hm_it k z.1).compl)

/-- **Main Open-Bridge Common Law Theorem** matching the exact frozen statement of `proof.lean`! -/
theorem open_bridge_common_law :
    ∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →
      let s := (d : ℝ) / 2
      let err := if d = 3 then β ^ (-(1 : ℝ) / 4) else
        if d = 4 then β⁻¹ * Real.log (2 * β) else β ^ (1 - s)
      let X := (Fin d → ℤ)
      let E := X × Fin d
      let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
      let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (bells : E → Ω → Finset ℝ),
      let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
        ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
      (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
      (∀ e s t, Measurable (count e s t)) →
      (∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
        (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
        (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
          ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
      let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
        ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
      let step := fun (ω : Ω) (p r : ℝ × X) =>
        p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
          ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))
      ∀ π : ℝ → Ω → Equiv.Perm X,
      (∀ t x, Measurable (fun ω => π t ω x)) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β →
        μ {ω | ¬ (∀ x y, π t ω x = y ↔
          (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0, x) (a, y) ∧
            ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
      let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
      let hit := fun ω (T : Finset X) x y (j : ℕ) =>
        0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
      let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x
      let Dir := Fin d × Bool
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (N : Dir → ℝ → Ξ → ℕ),
      (∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
      (∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
      (∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
        (∀ i, 0 ≤ a i ∧ a i < b i) →
        (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
        (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
          ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
      let rw := fun (x : X) ξ t i => x i + (N (i, true) t ξ : ℤ) - N (i, false) t ξ
      let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i : ℝ) + 1) * β) = y}).toReal
      let A := ℕ × (ℚ → X)
      let recX_f := fun (ω : Ω) (x : X) (j : ℕ) => (j, fun u : ℚ =>
        let t := min (j : ℝ) (max 0 (u : ℝ))
        π ((t - (⌊t⌋₊ : ℝ)) * β) ω (orbit ω ⌊t⌋₊ x))
      let recY_f := fun (ξ : Ξ) (x : X) (j : ℕ) => (j, fun u : ℚ =>
        rw x ξ (min (j : ℝ) (max 0 (u : ℝ)) * β))
      let realM := fun (T : Finset X) x y (infOnly : Bool) (B : Set A) =>
        (μ {ω | (infOnly = true → free ω x) ∧
          ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B}).toReal
      let refM := fun (x y : X) (B : Set A) => ∑' i : ℕ,
        (ν {ξ | rw x ξ (((i : ℝ) + 1) * β) = y ∧ recY_f ξ x (i + 1) ∈ B}).toReal
      ∀ (T : Finset X), T.card ≤ m → ∀ x ∈ T, ∀ y ∈ T, ∀ B : Set A, MeasurableSet B →
        |realM T x y false B - refM x y B| ≤ C * β ^ (-s) * err ∧
        (x ≠ y → T = {x, y} → |realM T x y true B - refM x y B| ≤ C * β ^ (-s) * err) := by
  intro d hd3 m
  have hd : 0 < d := by omega
  obtain ⟨C_up, b_up, hCup_pos, hbup_gt1, hDisc_all⟩ := discrete_open_bridge_bounds d hd3 m
  obtain ⟨C_ref, b_ref, hCref_pos, hbref_gt1, hRef_all⟩ := ref_bridge_excess_le d hd3 m
  refine ⟨2 * C_up + C_ref, max b_up b_ref, by positivity, lt_of_lt_of_le hbup_gt1 (le_max_left _ _),
    fun β hβ => ?_⟩
  intro s err X E tip touches Ω _ μ _ bells count hRange hMeas_bells hPois_bells quiet step
    π hπ_meas hπ_spec orbit hit free Dir Ξ _ ν _ N _ hMeas_N hZero_N hMono_N hPois_N
    rw G A recX_f recY_f realM refM T hTcard x hxT y hyT B hB
  have hβ_up : b_up ≤ β := (le_max_left _ _).trans hβ
  have hβ_ref : b_ref ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hbup_gt1 hβ_up)
  have herr_eq : err = WindowSmoothing.scale d β := rfl
  set n : ℕ := WindowSmoothing.cut d β
  have ⟨hInfPair, hInfBoth⟩ := inf_open_bridge_upper_bounds hd3 hβ_pos μ bells hRange hMeas_bells hPois_bells
    π hπ_spec T hTcard (fun q hq0 hq1 => hDisc_all β hβ_up q hq0 hq1 T hTcard)
  have ⟨hSumm_ref, hRef_excess⟩ := hRef_all β hβ_ref Ξ ν N hMeas_N hZero_N hMono_N hPois_N T hTcard x y
  -- Build finite measures `μ_real`, `ν_ref`, `γ` on `A = ℕ × (ℚ → Lat d)`:
  let μ_real : Measure (ℕ × (ℚ → Lat d)) :=
    Measure.sum fun i : ℕ =>
      (μ.restrict {ω | hit ω T x y (i + 1)}).map (fun ω => recX π β ω x (i + 1))
  let ν_ref : Measure (ℕ × (ℚ → Lat d)) :=
    Measure.sum fun i : ℕ =>
      (ν.restrict {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).map (fun ξ => recY N β ξ x (i + 1))
  let γ : Measure (ℕ × (ℚ → Lat d)) :=
    Measure.sum fun j : {j : ℕ // j ∈ Finset.Icc 1 (2 * n)} =>
      (ν.restrict (GoodBridge N T x y β j.1)).map (fun ξ => recY N β ξ x j.1)
  have hhit_disj : Pairwise (Function.onFun Disjoint fun i : ℕ => {ω | hit ω T x y (i + 1)}) := fun i₁ i₂ hne => by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2.2 (i₁ + 1) (Nat.zero_lt_succ _) (by omega) (h1.2.1 ▸ hyT)
    · exact h1.2.2 (i₂ + 1) (Nat.zero_lt_succ _) (by omega) (h2.2.1 ▸ hyT)
  have hμ_real_apply : ∀ S : Set (ℕ × (ℚ → Lat d)), MeasurableSet S →
      μ_real S = μ {ω | ∃ j, hit ω T x y j ∧ recX π β ω x j ∈ S} := fun S hS => by
    dsimp only [μ_real]
    rw [Measure.sum_apply _ hS]
    have heach : ∀ i : ℕ,
        ((μ.restrict {ω | hit ω T x y (i + 1)}).map (fun ω => recX π β ω x (i + 1))) S =
        μ {ω | hit ω T x y (i + 1) ∧ recX π β ω x (i + 1) ∈ S} := fun i => by
      rw [Measure.map_apply (measurable_recX π hπ_meas β x (i + 1)) hS,
        Measure.restrict_apply (measurable_recX π hπ_meas β x (i + 1) hS)]
      congr 1; ext ω; simp [and_comm]
    simp_rw [heach]
    have hdisjS : Pairwise (Function.onFun Disjoint fun i : ℕ => {ω | hit ω T x y (i + 1) ∧ recX π β ω x (i + 1) ∈ S}) :=
      fun i₁ i₂ hne => (hhit_disj hne).mono (fun _ h => h.1) (fun _ h => h.1)
    have hmS : ∀ i : ℕ, MeasurableSet {ω | hit ω T x y (i + 1) ∧ recX π β ω x (i + 1) ∈ S} := fun i =>
      (measurableSet_hit π hπ_meas β T x y (i + 1)).inter (measurable_recX π hπ_meas β x (i + 1) hS)
    rw [← measure_iUnion hdisjS hmS]
    congr 1; ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i + 1, h1, h2⟩
    · rintro ⟨j, h1, h2⟩; refine ⟨j - 1, ?_, ?_⟩
      · have hj := h1.1; rw [show j - 1 + 1 = j by omega]; exact h1
      · have hj := h1.1; rw [show j - 1 + 1 = j by omega]; exact h2
  have hμ_fin : IsFiniteMeasure μ_real := ⟨by
    rw [hμ_real_apply Set.univ MeasurableSet.univ]
    exact measure_lt_top μ _⟩
  have hν_ref_apply : ∀ S : Set (ℕ × (ℚ → Lat d)), MeasurableSet S →
      ν_ref S = ∑' i : ℕ, ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y ∧ recY N β ξ x (i + 1) ∈ S} := fun S hS => by
    dsimp only [ν_ref]
    rw [Measure.sum_apply _ hS]
    refine tsum_congr fun i => ?_
    rw [Measure.map_apply (measurable_recY N hMeas_N β x (i + 1)) hS,
      Measure.restrict_apply (measurable_recY N hMeas_N β x (i + 1) hS)]
    congr 1; ext ξ; simp [and_comm]
  have hν_univ_ne_top : ν_ref Set.univ ≠ ⊤ := by
    rw [hν_ref_apply Set.univ MeasurableSet.univ]
    have heq : (∑' i : ℕ, ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y ∧ recY N β ξ x (i + 1) ∈ Set.univ}) =
        ENNReal.ofReal (∑' i : ℕ, (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hSumm_ref]
      refine tsum_congr fun i => ?_
      simp only [Set.mem_univ, and_true]
      exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  have hν_fin : IsFiniteMeasure ν_ref := ⟨lt_top_iff_ne_top.mpr hν_univ_ne_top⟩
  have hγ_apply : ∀ S : Set (ℕ × (ℚ → Lat d)), MeasurableSet S →
      γ S = ∑ j ∈ Finset.Icc 1 (2 * n), ν (GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ S}) := fun S hS => by
    dsimp only [γ]
    rw [Measure.sum_apply _ hS, tsum_fintype]
    have heach : ∀ j : {j : ℕ // j ∈ Finset.Icc 1 (2 * n)},
        ((ν.restrict (GoodBridge N T x y β j.1)).map (fun ξ => recY N β ξ x j.1)) S =
        ν (GoodBridge N T x y β j.1 ∩ {ξ | recY N β ξ x j.1 ∈ S}) := fun j => by
      rw [Measure.map_apply (measurable_recY N hMeas_N β x j.1) hS,
        Measure.restrict_apply (measurable_recY N hMeas_N β x j.1 hS)]
      congr 1; ext ξ; simp [and_comm]
    simp_rw [heach]
    exact Finset.sum_coe_sort (Finset.Icc 1 (2 * n))
      (fun j => ν (GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ S}))
  have hγ_fin : IsFiniteMeasure γ := ⟨by
    rw [hγ_apply Set.univ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top ν _⟩
  -- Cylinder comparisons `γ(cyl) ≤ μ_real(cyl)` and `γ(cyl) ≤ ν_ref(cyl)`:
  have hγ_le_μ_cyl : ∀ (k : ℕ) (F : Finset ℚ) (z : ℚ → Lat d),
      γ ({k} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) ≤
      μ_real ({k} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) := fun k F z => by
    let C := ({k} : Set ℕ) ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}
    have hmC : MeasurableSet C := measurableSet_basic_cyl k F z
    rw [hγ_apply C hmC, hμ_real_apply C hmC]
    by_cases hk : k ∈ Finset.Icc 1 (2 * n)
    · rw [Finset.sum_eq_single k]
      · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hLHS : GoodBridge N T x y β k ∩ {ξ | recY N β ξ x k ∈ C} =
            GoodBridge N T x y β k ∩ {ξ | ∀ u ∈ F, (recY N β ξ x k).2 u = z u} := by
          ext ξ; simp [C, recY]
        have hRHS : {ω | ∃ j, hit ω T x y j ∧ recX π β ω x j ∈ C} =
            {ω | hit ω T x y k ∧ ∀ u ∈ F, (recX π β ω x k).2 u = z u} := by
          ext ω; simp only [C, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, rfl, hf⟩; exact ⟨hj, hf⟩
          · rintro ⟨hk_h, hf⟩; exact ⟨k, hk_h, rfl, hf⟩
        rw [hLHS, hRHS]
        have hreal_le := gamma_cyl_le_real_cyl hd hβ_pos μ bells hRange hMeas_bells hPois_bells
          π hπ_spec ν N hMeas_N hZero_N hMono_N hPois_N T x y k hk1 F z
        exact (ENNReal.toReal_le_toReal (measure_ne_top ν _) (measure_ne_top μ _)).mp hreal_le
      · intro j _ hjne
        have hemp : GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C} = ∅ := by
          ext ξ; simp only [C, recY, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hjk, _⟩; exact hjne hjk
        rw [hemp, measure_empty]
      · intro h; exact absurd hk h
    · have h0 : (∑ j ∈ Finset.Icc 1 (2 * n), ν (GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C})) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjne : j ≠ k := fun h => hk (h ▸ hj)
        have hemp : GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C} = ∅ := by
          ext ξ; simp only [C, recY, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hjk, _⟩; exact hjne hjk
        rw [hemp, measure_empty]
      rw [h0]; exact zero_le
  have hγ_le_ν_cyl : ∀ (k : ℕ) (F : Finset ℚ) (z : ℚ → Lat d),
      γ ({k} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) ≤
      ν_ref ({k} ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}) := fun k F z => by
    let C := ({k} : Set ℕ) ×ˢ {f : ℚ → Lat d | ∀ u ∈ F, f u = z u}
    have hmC : MeasurableSet C := measurableSet_basic_cyl k F z
    rw [hγ_apply C hmC, hν_ref_apply C hmC]
    by_cases hk : k ∈ Finset.Icc 1 (2 * n)
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Finset.sum_eq_single k]
      · have hle_term := le_tsum (fun i : ℕ =>
            ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y ∧ recY N β ξ x (i + 1) ∈ C}) (k - 1)
        refine le_trans ?_ hle_term
        refine measure_mono fun ξ ⟨hgb, hC⟩ => ?_
        have hk_eq : k - 1 + 1 = k := by omega
        have hk_r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq
        rw [hk_eq, hk_r]
        exact ⟨hgb.1, hC⟩
      · intro j _ hjne
        have hemp : GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C} = ∅ := by
          ext ξ; simp only [C, recY, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hjk, _⟩; exact hjne hjk
        rw [hemp, measure_empty]
      · intro h; exact absurd hk h
    · have h0 : (∑ j ∈ Finset.Icc 1 (2 * n), ν (GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C})) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjne : j ≠ k := fun h => hk (h ▸ hj)
        have hemp : GoodBridge N T x y β j ∩ {ξ | recY N β ξ x j ∈ C} = ∅ := by
          ext ξ; simp only [C, recY, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hjk, _⟩; exact hjne hjk
        rw [hemp, measure_empty]
      rw [h0]; exact zero_le
  -- Apply Monotone Class comparison to `B` and `Bᶜ`:
  have hγ_le_μ : ∀ S : Set (ℕ × (ℚ → Lat d)), MeasurableSet S → γ S ≤ μ_real S :=
    measure_le_of_cylinder_le γ μ_real hγ_le_μ_cyl
  have hγ_le_ν : ∀ S : Set (ℕ × (ℚ → Lat d)), MeasurableSet S → γ S ≤ ν_ref S :=
    measure_le_of_cylinder_le γ ν_ref hγ_le_ν_cyl
  -- Relate `(μ_real B).toReal`, `(ν_ref B).toReal`, and total masses:
  have hrealM_eq : realM T x y false B = (μ_real B).toReal := by
    rw [hμ_real_apply B hB]; dsimp only [realM]; congr 2; ext ω; simp [recX_f, recX, orbit]
  have hrefM_eq : refM x y B = (ν_ref B).toReal := by
    rw [hν_ref_apply B hB]
    have hne : (∑' i : ℕ, ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y ∧ recY N β ξ x (i + 1) ∈ B}) ≠ ⊤ :=
      ne_top_of_le_ne_top hν_univ_ne_top (by
        rw [hν_ref_apply Set.univ MeasurableSet.univ]
        exact tsum_le_tsum fun i => measure_mono fun ξ h => ⟨h.1, trivial⟩)
    rw [ENNReal.tsum_toReal_eq (fun i => measure_ne_top ν _)]
    · rfl
  have hν_univ_val : (ν_ref Set.univ).toReal =
      ∑' i : ℕ, (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal := by
    rw [hν_ref_apply Set.univ MeasurableSet.univ, ENNReal.tsum_toReal_eq (fun i => measure_ne_top ν _)]
    exact tsum_congr fun i => by simp
  have hγ_univ_val : (γ Set.univ).toReal =
      ∑ j ∈ Finset.Icc 1 (2 * n), (ν (GoodBridge N T x y β j)).toReal := by
    rw [hγ_apply Set.univ MeasurableSet.univ, ENNReal.toReal_sum fun _ _ => measure_ne_top ν _]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hμ_univ_le : (μ_real Set.univ).toReal ≤ (ν_ref Set.univ).toReal + C_up * β ^ (-s) * err := by
    rw [hμ_real_apply Set.univ MeasurableSet.univ]
    have heq_u : {ω | ∃ j, hit ω T x y j ∧ recX π β ω x j ∈ Set.univ} =
        {ω | ∃ j, 0 < j ∧ Nat.iterate (π β ω : Lat d → Lat d) j x = y ∧
          ∀ k : ℕ, 0 < k → k < j → Nat.iterate (π β ω : Lat d → Lat d) k x ∉ T} := by
      ext ω; simp [hit, orbit]
    rw [heq_u]
    have h1 := hInfPair x hxT y hyT
    have hsum_le_ν : (∑ j ∈ Finset.Icc 1 (2 * n), TothGreen.kernel ((j : ℝ) * β) (y - x)) ≤
        (ν_ref Set.univ).toReal := by
      rw [hν_univ_val]
      have hbij : (∑ j ∈ Finset.Icc 1 (2 * n), TothGreen.kernel ((j : ℝ) * β) (y - x)) =
          ∑ i ∈ Finset.range (2 * n), (ν {ξ | rwPos N x ξ (((i : ℝ) + 1) * β) = y}).toReal := by
        refine Finset.sum_bij (fun j _ => j - 1)
          (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
          (fun j₁ h₁ j₂ h₂ h => by rw [Finset.mem_Icc] at h₁ h₂; omega)
          (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega), by omega⟩)
          (fun j hj => ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
        rw [hcast, rw_prob_eq_kernel ν N hMeas_N hZero_N hMono_N hPois_N x y (by positivity)]
      rw [hbij]
      exact hSumm_ref.sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg)
    rw [herr_eq]
    have hs_eq : -((d : ℝ) / 2) = -s := rfl
    rw [hs_eq] at h1
    linarith
  -- 3-line TV master identity!
  have hTV_false : |realM T x y false B - refM x y B| ≤ (C_up + C_ref) * β ^ (-s) * err := by
    rw [hrealM_eq, hrefM_eq]
    have hγB_le_μB : (γ B).toReal ≤ (μ_real B).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ_real B) (hγ_le_μ B hB)
    have hγB_le_νB : (γ B).toReal ≤ (ν_ref B).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν_ref B) (hγ_le_ν B hB)
    have hγBc_le_μBc : (γ Bᶜ).toReal ≤ (μ_real Bᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ_real Bᶜ) (hγ_le_μ Bᶜ hB.compl)
    have hγBc_le_νBc : (γ Bᶜ).toReal ≤ (ν_ref Bᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν_ref Bᶜ) (hγ_le_ν Bᶜ hB.compl)
    have hμ_add : (μ_real B).toReal + (μ_real Bᶜ).toReal = (μ_real Set.univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hB]
    have hν_add : (ν_ref B).toReal + (ν_ref Bᶜ).toReal = (ν_ref Set.univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hB]
    have hγ_add : (γ B).toReal + (γ Bᶜ).toReal = (γ Set.univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hB]
    have hν_sub_γ : (ν_ref Set.univ).toReal - (γ Set.univ).toReal ≤ C_ref * β ^ (-s) * err := by
      rw [hν_univ_val, hγ_univ_val]; exact hRef_excess
    have hCup_nn : 0 ≤ C_up * β ^ (-s) * err := by
      have : 0 ≤ C_ref * β ^ (-s) * err := by
        have hle := ENNReal.toReal_mono (measure_ne_top ν_ref Set.univ) (hγ_le_ν Set.univ MeasurableSet.univ)
        linarith
      have herr_nn : 0 ≤ β ^ (-s) * err := by
        have : 0 ≤ C_ref * (β ^ (-s) * err) := by linarith
        exact nonneg_of_mul_nonneg_right this hCref_pos
      nlinarith only [hCup_pos, herr_nn]
    rw [abs_le]; constructor <;> linarith
  refine ⟨hTV_false.trans (by
    have herr_nn : 0 ≤ β ^ (-s) * err := by
      have hle := ENNReal.toReal_mono (measure_ne_top ν_ref Set.univ) (hγ_le_ν Set.univ MeasurableSet.univ)
      have h1 : 0 ≤ C_ref * (β ^ (-s) * err) := by
        have h2 : (ν_ref Set.univ).toReal - (γ Set.univ).toReal ≤ C_ref * β ^ (-s) * err := by
          rw [hν_univ_val, hγ_univ_val]; exact hRef_excess
        linarith
      exact nonneg_of_mul_nonneg_right h1 hCref_pos
    nlinarith only [hCup_pos, herr_nn]), ?_⟩
  intro hxy hT_pair
  -- For `infOnly = true`, `0 ≤ realM false B - realM true B ≤ P(∀ z ∈ {x, y}, ∃ i, orbit(i+1) z ∈ {x, y})`:
  have hsub_tr : {ω | (true = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} ⊆
      {ω | (false = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} :=
    fun _ ⟨_, h2⟩ => ⟨fun h => absurd h Bool.false_ne_true, h2⟩
  have hdiff_sub : {ω | (false = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} ⊆
      {ω | (true = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} ∪
      {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T} := by
    intro ω ⟨_, j, hj, hBω⟩
    by_cases hfr : free ω x
    · exact Or.inl ⟨fun _ => hfr, j, hj, hBω⟩
    · right
      have hnf : ∃ k : ℕ, 0 < k ∧ orbit ω k x = x := by
        by_contra hall; push Not at hall; exact hfr hall
      rcases hnf with ⟨k, hk0, hkx⟩
      intro w hwT
      rw [hT_pair] at hwT
      rcases Finset.mem_insert.mp hwT with hwx | hyw
      · rw [hwx]
        refine ⟨j - 1, ?_⟩
        have hjpos : 0 < j := hj.1
        change orbit ω (j - 1 + 1) x ∈ T
        rw [show j - 1 + 1 = j by omega, hj.2.1]
        exact hyT
      · have hweq : w = y := Finset.mem_singleton.mp hyw
        rw [hweq]
        have hmk : orbit ω ((j + 1) * k) x = x := by
          have hind : ∀ r : ℕ, orbit ω (r * k) x = x := fun r => by
            induction r with
            | zero => simp [orbit]
            | succ r ih =>
              dsimp only [orbit] at ih hkx ⊢
              rw [Nat.succ_mul, Function.iterate_add_apply, hkx, ih]
          exact hind (j + 1)
        have hgt : j < (j + 1) * k := by nlinarith only [hk0]
        refine ⟨(j + 1) * k - j - 1, ?_⟩
        have heq_step : (j + 1) * k - j - 1 + 1 = (j + 1) * k - j := by omega
        change orbit ω ((j + 1) * k - j - 1 + 1) y ∈ T
        rw [heq_step]
        have horb_y : orbit ω ((j + 1) * k - j) y = x := by
          dsimp only [orbit]
          rw [← hj.2.1, ← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
          exact hmk
        rw [horb_y]; exact hxT
  have htr_le : realM T x y true B ≤ realM T x y false B :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_tr)
  have hfl_le : realM T x y false B ≤ realM T x y true B + C_up * β ^ (-s) * err := by
    have h1 : μ {ω | (false = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} ≤
        μ {ω | (true = true → free ω x) ∧ ∃ j, hit ω T x y j ∧ recX_f ω x j ∈ B} +
        μ {ω | ∀ z ∈ T, ∃ i : ℕ, Nat.iterate (π β ω : Lat d → Lat d) (i + 1) z ∈ T} :=
      (measure_mono hdiff_sub).trans (measure_union_le _ _)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    have h3 := hInfBoth x hxT y hyT hxy hT_pair
    rw [herr_eq]
    have hs_eq : -((d : ℝ) / 2) = -s := rfl
    rw [hs_eq] at h3
    dsimp only [realM]; linarith
  have htri := abs_sub_le (realM T x y true B) (realM T x y false B) (refM x y B)
  have hdiff_abs : |realM T x y true B - realM T x y false B| ≤ C_up * β ^ (-s) * err := by
    rw [abs_le]; constructor <;> linarith
  linarith

end OpenBridgeMain

end TothCapstone

end
