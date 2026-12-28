import Mathlib

section
section
namespace TP
open MeasureTheory

private theorem ex {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Ω → ι → Prop} (hp : ∀ i, MeasurableSet {ω | P ω i}) :
    MeasurableSet {ω | ∃ i, P ω i} := by
  rw [show {ω | ∃ i, P ω i} = ⋃ i, {ω | P ω i} by ext; simp]
  exact MeasurableSet.iUnion hp

private theorem allNat {Ω : Type} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hp : ∀ i, MeasurableSet {ω | P ω i}) : MeasurableSet {ω | ∀ i, P ω i} := by
  rw [show {ω | ∀ i, P ω i} = ⋂ i, {ω | P ω i} by ext; simp]
  exact MeasurableSet.iInter hp

open scoped Classical in
theorem meas : (∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (T : Finset X) (p : Ω → Equiv.Perm X) (f : ℕ → Ω → Equiv.Perm X) (u : X → Ω → ℝ),
let path := fun (g : Ω → Equiv.Perm X) (ω : Ω) (x : X) (i : ℕ) =>
  Nat.iterate (g ω : X → X) (i+1) x
let seen := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) (n : ℕ) =>
  T.filter (fun x => ∃ i < n, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let hits := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) =>
  T.filter (fun x => ∃ i : ℕ, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let actual := fun ω => T.filter (fun x => ∃ i : ℕ, path p ω x i ∈ T)
let prob := fun s : Set Ω => (μ s).toReal
let moment := fun h : Ω → Finset X => MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (h ω).card)
let family := fun g => g = p ∨ ∃ L, g = f L
(∀ x, Measurable (u x) ∧ μ {ω | u x ω ≤ 0} = 0) →
(∀ g, family g → ∀ x y i, MeasurableSet {ω | path g ω x i = y}) →
(∀ g, family g → ∀ x ∈ T, ∀ n : ℕ, ∀ v : Fin n → X, Function.Injective v →
  ∀ q : ℝ, 0 < q → q < 1 →
  prob {ω | (∀ i : Fin n, path g ω x i.val = v i) ∧ ∀ i, q < u (v i) ω} =
    prob {ω | ∀ i : Fin n, path g ω x i.val = v i} * (1-q) ^ n) →
(∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  prob {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i} < ε) →
(∀ q : ℝ, 0 < q → q < 1 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  moment (hits (f L) q) ≤ (9 / 8 : ℝ) ^ T.card) →
∀ g, family g → ∀ q:ℝ,
 Integrable (fun ω => (2:ℝ) ^ (hits g q ω).card) μ ∧
 (∀ n, Integrable (fun ω => (2:ℝ) ^ (seen g q ω n).card) μ) ∧
 Integrable (fun ω => (2:ℝ) ^ (actual ω).card) μ) := by
  classical
  intro X Ω _ _ μ _ T p f u path seen hits actual prob moment family hu hm _ _ _ g hg q
  have hi (P : Ω → X → Prop) (hp : ∀ x, MeasurableSet {ω | P ω x}) :
      Integrable (fun ω => (2:ℝ) ^ (T.filter (P ω)).card) μ := by
    have he : Measurable (fun ω => (2:ℝ) ^ (T.filter (P ω)).card) := by
      have eq : (fun ω => (2:ℝ) ^ (T.filter (P ω)).card) =
          (fun ω => ∏ x ∈ T, if P ω x then (2:ℝ) else 1) := by
        funext ω
        rw [← Finset.prod_filter]
        simp
      rw [eq]
      exact Finset.measurable_fun_prod _ fun x _ =>
        Measurable.ite (hp x) measurable_const measurable_const
    apply (integrable_const ((2:ℝ)^T.card)).mono' he.aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ) ^ (T.filter (P ω)).card)]
      exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
  have hT (k) (hk : family k) (x : X) (i : ℕ) :
      MeasurableSet {ω | path k ω x i ∈ T} := by
    rw [show {ω | path k ω x i ∈ T} =
      ⋃ y : T, {ω | path k ω x i = (y:X)} by ext; simp]
    exact MeasurableSet.iUnion fun y => hm k hk x y i
  have hq (x : X) (i : ℕ) :
      MeasurableSet {ω | q < u (path g ω x i) ω} := by
    rw [show {ω | q < u (path g ω x i) ω} =
      ⋃ y, ({ω | path g ω x i = y} ∩ {ω | q < u y ω}) by ext; simp]
    exact MeasurableSet.iUnion fun y => (hm g hg x y i).inter
      (measurableSet_lt measurable_const (hu y).1)
  have hj (x : X) (i : ℕ) :
      MeasurableSet {ω | ∀ j ≤ i, q < u (path g ω x j) ω} := by
    apply allNat
    intro j
    by_cases hj : j ≤ i
    · simpa only [hj,true_implies] using hq x j
    simp [hj]
  constructor
  · unfold hits
    apply hi
    intro x
    apply ex
    exact fun i => (hT g hg x i).inter (hj x i)
  constructor
  · intro n
    unfold seen
    convert hi (fun ω x => ∃ i < n, path g ω x i ∈ T ∧
      ∀ j ≤ i, q < u (path g ω x j) ω) ?_ using 1
    · funext ω
      congr 2
      ext x; simp
    intro x
    apply ex
    intro i
    by_cases h : i < n
    · simp only [h,true_and]
      exact (hT g hg x i).inter (hj x i)
    simp [h]
  unfold actual
  apply hi
  intro x
  apply ex
  exact hT p (Or.inl rfl) x
end TP
end

section
namespace TP
open MeasureTheory

open scoped Classical in
theorem bound : (∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (T : Finset X) (p : Ω → Equiv.Perm X) (f : ℕ → Ω → Equiv.Perm X) (u : X → Ω → ℝ),
let path := fun (g : Ω → Equiv.Perm X) (ω : Ω) (x : X) (i : ℕ) =>
  Nat.iterate (g ω : X → X) (i+1) x
let seen := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) (n : ℕ) =>
  T.filter (fun x => ∃ i < n, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let hits := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) =>
  T.filter (fun x => ∃ i : ℕ, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let actual := fun ω => T.filter (fun x => ∃ i : ℕ, path p ω x i ∈ T)
let prob := fun s : Set Ω => (μ s).toReal
let moment := fun h : Ω → Finset X => MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (h ω).card)
let family := fun g => g = p ∨ ∃ L, g = f L
(∀ x, Measurable (u x) ∧ μ {ω | u x ω ≤ 0} = 0) →
(∀ g, family g → ∀ x y i, MeasurableSet {ω | path g ω x i = y}) →
(∀ g, family g → ∀ x ∈ T, ∀ n : ℕ, ∀ v : Fin n → X, Function.Injective v →
  ∀ q : ℝ, 0 < q → q < 1 →
  prob {ω | (∀ i : Fin n, path g ω x i.val = v i) ∧ ∀ i, q < u (v i) ω} =
    prob {ω | ∀ i : Fin n, path g ω x i.val = v i} * (1-q) ^ n) →
(∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  prob {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i} < ε) →
(∀ q : ℝ, 0 < q → q < 1 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  moment (hits (f L) q) ≤ (9 / 8 : ℝ) ^ T.card) →
(∀ g, family g → ∀ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
  prob {ω | hits g q ω ≠ seen g q ω n} ≤ T.card * (1-q) ^ n)) := by
  classical
  intro X Ω _ _ μ _ T p f u path seen hits actual prob moment family _ hmeas hprob _ _
    g hg q hq hq' n
  let I := {v : Fin n → X // Function.Injective v}
  let A := fun (x : X) (v : I) => {ω | ∀ i : Fin n, path g ω x i.val = v.val i}
  let B := fun (x : X) (v : I) => {ω | ω ∈ A x v ∧ ∀ i, q < u (v.val i) ω}
  let E := fun x => ⋃ v : I, B x v
  have hsub : {ω | hits g q ω ≠ seen g q ω n} ⊆ ⋃ x ∈ T, E x := by
    intro ω hω
    by_contra hbad
    apply hω
    ext x
    constructor
    · intro hx
      obtain ⟨hx,m,hm,hu⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨hx,?_⟩
      by_cases hm' : m < n
      · exact ⟨m,hm',hm,hu⟩
      by_contra hnot
      let v := fun i : Fin n => path g ω x i.val
      have hne (i j : Fin n) (hij : i < j) : v i ≠ v j := by
        intro he
        have hlt := Fin.lt_def.mp hij
        have hr : path g ω x (j.val-i.val-1) = x := by
          apply (g ω).injective.iterate (i.val+1)
          unfold path
          rw [← Function.iterate_add_apply,
            show i.val+1+(j.val-i.val-1+1) = j.val+1 by omega]
          exact he.symm
        apply hnot
        exact ⟨j.val-i.val-1,by omega,hr.symm ▸ hx,fun _ h => hu _ (by omega)⟩
      have hvi : Function.Injective v := by
        intro i j he
        rcases lt_trichotomy i j with h|h|h
        · exact (hne i j h he).elim
        · exact h
        · exact (hne j i h he.symm).elim
      apply hbad
      exact Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion.mpr
        ⟨⟨v,hvi⟩,fun _ => rfl,fun i => hu i.val (by omega)⟩⟩
    · intro hx
      obtain ⟨hx,i,_,hi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,i,hi⟩
  have hpos : 0 ≤ (1-q)^n := pow_nonneg (by linarith) _
  have hE (x : X) (hx : x ∈ T) : μ.real (E x) ≤ (1-q)^n := by
    have ha (v : I) : MeasurableSet (A x v) := by
      unfold A
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun i => hmeas g hg x (v.val i) i.val)
    have hd : Pairwise (fun v v' : I => Disjoint (A x v) (A x v')) := by
      intro v v' h
      exact Set.disjoint_left.mpr fun ω hv hv' => h
        (Subtype.ext (funext fun i => (hv i).symm.trans (hv' i)))
    have hb (v : I) : μ (B x v) = μ (A x v) * ENNReal.ofReal ((1-q)^n) := by
      have hp : (μ (B x v)).toReal = (μ (A x v)).toReal * (1-q)^n :=
        hprob g hg x hx n v.val v.property q hq hq'
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B x v)),hp,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have he : μ (E x) ≤ ENNReal.ofReal ((1-q)^n) := by
      refine (measure_iUnion_le (B x)).trans ?_
      simp only [hb,ENNReal.tsum_mul_right,← measure_iUnion hd ha]
      exact mul_le_of_le_one_left (by simp) (prob_le_one)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal hpos).le
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le T E).trans ?_)
  simpa using (Finset.sum_le_sum hE)

end TP
end

section
namespace TP
open MeasureTheory
open Filter
open scoped Topology

open scoped Classical in
theorem limitH : (∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (T : Finset X) (p : Ω → Equiv.Perm X) (f : ℕ → Ω → Equiv.Perm X) (u : X → Ω → ℝ),
let path := fun (g : Ω → Equiv.Perm X) (ω : Ω) (x : X) (i : ℕ) =>
  Nat.iterate (g ω : X → X) (i+1) x
let seen := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) (n : ℕ) =>
  T.filter (fun x => ∃ i < n, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let hits := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) =>
  T.filter (fun x => ∃ i : ℕ, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let actual := fun ω => T.filter (fun x => ∃ i : ℕ, path p ω x i ∈ T)
let prob := fun s : Set Ω => (μ s).toReal
let moment := fun h : Ω → Finset X => MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (h ω).card)
let family := fun g => g = p ∨ ∃ L, g = f L
(∀ x, Measurable (u x) ∧ μ {ω | u x ω ≤ 0} = 0) →
(∀ g, family g → ∀ x y i, MeasurableSet {ω | path g ω x i = y}) →
(∀ g, family g → ∀ x ∈ T, ∀ n : ℕ, ∀ v : Fin n → X, Function.Injective v →
  ∀ q : ℝ, 0 < q → q < 1 →
  prob {ω | (∀ i : Fin n, path g ω x i.val = v i) ∧ ∀ i, q < u (v i) ω} =
    prob {ω | ∀ i : Fin n, path g ω x i.val = v i} * (1-q) ^ n) →
(∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  prob {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i} < ε) →
(∀ q : ℝ, 0 < q → q < 1 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  moment (hits (f L) q) ≤ (9 / 8 : ℝ) ^ T.card) →
(∀ q : ℝ, 0 < q → q < 1 → moment (hits p q) ≤ (9 / 8 : ℝ) ^ T.card) →
moment actual ≤ (9 / 8 : ℝ) ^ T.card) := by

  classical
  intro X Ω _ _ μ _ T p f u path seen hits actual prob moment family hu hp hv hf hL hb
  have hmeas := TP.meas X Ω μ T p f u hu hp hv hf hL p (Or.inl rfl)
  have hpos : ∀ᵐ ω ∂μ, ∀ x, 0 < u x ω := by
    refine ae_all_iff.mpr fun x => ?_
    rw [ae_iff]
    simpa only [not_lt] using (hu x).2
  have heq (ω) (hω:∀ x,0 < u x ω) : ∀ᶠ q in 𝓝[>] (0:ℝ), hits p q ω = actual ω := by
    have hs : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ x∈actual ω, x ∈ hits p q ω := by
      refine (eventually_all_finset _).mpr fun x hx => ?_
      obtain ⟨hxT,i,hi⟩ := Finset.mem_filter.mp hx
      have he : ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range (i+1), q < u (path p ω x j) ω :=
        (eventually_all_finset _).mpr fun j _ => (gt_mem_nhds (hω _)).filter_mono nhdsWithin_le_nhds
      filter_upwards [he] with q hq
      exact Finset.mem_filter.mpr ⟨hxT,i,hi,fun j hj => hq j (Finset.mem_range.mpr (by omega))⟩
    filter_upwards [hs] with q hq
    refine Finset.Subset.antisymm ?_ (fun _ hx => hq _ hx)
    intro x hx
    obtain ⟨hxT,i,hi,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxT,i,hi⟩
  have hlim : Tendsto (fun q => moment (hits p q)) (𝓝[>] (0:ℝ)) (𝓝 (moment actual)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun q ω => (2:ℝ)^(hits p q ω).card) (f:=fun ω => (2:ℝ)^(actual ω).card)
      (fun _ => (2:ℝ)^T.card) (Eventually.of_forall fun q => (hmeas q).1.aestronglyMeasurable)
      (Eventually.of_forall fun q => Eventually.of_forall fun ω => ?_) (integrable_const _) ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
    · filter_upwards [hpos] with ω hω
      exact tendsto_const_nhds.congr' ((heq ω hω).mono fun q hq => by simp only [hq])
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with q hq hq'
  exact hb q hq hq'

end TP
end

section
open MeasureTheory Filter
set_option maxHeartbeats 900000 in

open scoped Classical in
private theorem hct5p0 : (∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (T : Finset X) (p : Ω → Equiv.Perm X) (f : ℕ → Ω → Equiv.Perm X) (u : X → Ω → ℝ),
let path := fun (g : Ω → Equiv.Perm X) (ω : Ω) (x : X) (i : ℕ) =>
  Nat.iterate (g ω : X → X) (i+1) x
let seen := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) (n : ℕ) =>
  T.filter (fun x => ∃ i < n, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let hits := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) =>
  T.filter (fun x => ∃ i : ℕ, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let actual := fun ω => T.filter (fun x => ∃ i : ℕ, path p ω x i ∈ T)
let prob := fun s : Set Ω => (μ s).toReal
let moment := fun h : Ω → Finset X => MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (h ω).card)
let family := fun g => g = p ∨ ∃ L, g = f L
(∀ x, Measurable (u x) ∧ μ {ω | u x ω ≤ 0} = 0) →
(∀ g, family g → ∀ x y i, MeasurableSet {ω | path g ω x i = y}) →
(∀ g, family g → ∀ x ∈ T, ∀ n : ℕ, ∀ v : Fin n → X, Function.Injective v →
  ∀ q : ℝ, 0 < q → q < 1 →
  prob {ω | (∀ i : Fin n, path g ω x i.val = v i) ∧ ∀ i, q < u (v i) ω} =
    prob {ω | ∀ i : Fin n, path g ω x i.val = v i} * (1-q) ^ n) →
(∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  prob {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i} < ε) →
(∀ q : ℝ, 0 < q → q < 1 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  moment (hits (f L) q) ≤ (9 / 8 : ℝ) ^ T.card) →
(∀ g, family g → ∀ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
  prob {ω | hits g q ω ≠ seen g q ω n} ≤ T.card * (1-q) ^ n) ∧
(∀ q : ℝ, 0 < q → q < 1 → moment (hits p q) ≤ (9 / 8 : ℝ) ^ T.card) ∧
moment actual ≤ (9 / 8 : ℝ) ^ T.card) := by
  classical
  intro X Ω _ _ μ _ T p f u path seen hits actual prob moment family hu hm hi hL hb
  have he := TP.bound X Ω μ T p f u hu hm hi hL hb
  have hme := TP.meas X Ω μ T p f u hu hm hi hL hb
  suffices hp : ∀ q:ℝ,0<q → q<1 → moment (hits p q) ≤ (9 / 8 : ℝ) ^ T.card from
    ⟨he,hp,TP.limitH X Ω μ T p f u hu hm hi hL hb hp⟩
  intro q hq hq'
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := (2:ℝ)^T.card
  have hM : 0<M := by unfold M;positivity
  let δ := ε/(2*M)
  have hδ : 0<δ := by unfold δ;positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1-q by linarith)
    (by linarith : 1-q<1)).const_mul (T.card:ℝ)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨L₀,h₀⟩ := hL n δ hδ
  obtain ⟨L₁,h₁⟩ := hb q hq hq'
  let L := max L₀ L₁
  let A := {ω | hits p q ω ≠ seen p q ω n}
  let B := {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i}
  let S := toMeasurable μ (A∪B)
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hA : μ.real A ≤ δ := (he p (Or.inl rfl) q hq hq' n).trans hn.le
  have hB : μ.real B ≤ δ := (h₀ L (le_max_left _ _)).le
  have hpS : μ.real S*M ≤ ε := by
    have h : μ.real S ≤ δ+δ := by
      unfold S Measure.real; rw [measure_toMeasurable]
      exact (measureReal_union_le A B).trans (add_le_add hA hB)
    refine (mul_le_mul_of_nonneg_right h hM.le).trans_eq ?_
    unfold δ
    field_simp
    <;> ring
  have diff (ω) : (2:ℝ)^(hits p q ω).card ≤
      (2:ℝ)^(hits (f L) q ω).card + S.indicator (fun _ => M) ω := by
    by_cases hω:ω∈S
    · rw [Set.indicator_of_mem hω]
      exact le_add_of_nonneg_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _))
    rw [Set.indicator_of_notMem hω,add_zero]
    have hnm : ω ∉ A∪B := fun hw => hω (subset_toMeasurable _ _ hw)
    have hx : hits p q ω = seen p q ω n := by
      by_contra h
      exact hnm (Or.inl h)
    rw [hx]
    apply pow_le_pow_right₀ (by norm_num)
    apply Finset.card_le_card
    intro x h
    obtain ⟨hxT,i,hin,hx',hU⟩ := Finset.mem_filter.mp h
    have heq (j:ℕ) (hj : j ≤ i) : path (f L) ω x j = path p ω x j := by
      by_contra hne
      exact hnm (Or.inr ⟨x,hxT,j,hj.trans_lt hin,hne⟩)
    refine Finset.mem_filter.mpr ⟨hxT,i,?_,fun j hj => ?_⟩
    · rwa [heq i le_rfl]
    · rw [heq j hj]
      exact hU j hj
  have hi₁ := (hme p (Or.inl rfl) q).1
  have hi₂ := (hme (f L) (Or.inr ⟨L,rfl⟩) q).1
  have hs' : Integrable (S.indicator (fun _ => M)) μ := (integrable_const _).indicator hs
  have hstep := integral_mono hi₁ (hi₂.add hs') diff
  simp only [Pi.add_apply] at hstep
  rw [integral_add hi₂ hs',integral_indicator_const M hs,smul_eq_mul] at hstep
  exact hstep.trans (add_le_add (h₁ L (le_max_right _ _)) hpS)
end
end

theorem Conjectures.EdgePublic.TothJointSoftPinLimit : (by
  classical
  exact (∀ (X Ω : Type) [Countable X] [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (T : Finset X) (p : Ω → Equiv.Perm X) (f : ℕ → Ω → Equiv.Perm X) (u : X → Ω → ℝ),
let path := fun (g : Ω → Equiv.Perm X) (ω : Ω) (x : X) (i : ℕ) =>
  Nat.iterate (g ω : X → X) (i+1) x
let seen := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) (n : ℕ) =>
  T.filter (fun x => ∃ i < n, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let hits := fun (g : Ω → Equiv.Perm X) (q : ℝ) (ω : Ω) =>
  T.filter (fun x => ∃ i : ℕ, path g ω x i ∈ T ∧ ∀ j ≤ i, q < u (path g ω x j) ω)
let actual := fun ω => T.filter (fun x => ∃ i : ℕ, path p ω x i ∈ T)
let prob := fun s : Set Ω => (μ s).toReal
let moment := fun h : Ω → Finset X => MeasureTheory.integral μ (fun ω => (2 : ℝ) ^ (h ω).card)
let family := fun g => g = p ∨ ∃ L, g = f L
(∀ x, Measurable (u x) ∧ μ {ω | u x ω ≤ 0} = 0) →
(∀ g, family g → ∀ x y i, MeasurableSet {ω | path g ω x i = y}) →
(∀ g, family g → ∀ x ∈ T, ∀ n : ℕ, ∀ v : Fin n → X, Function.Injective v →
  ∀ q : ℝ, 0 < q → q < 1 →
  prob {ω | (∀ i : Fin n, path g ω x i.val = v i) ∧ ∀ i, q < u (v i) ω} =
    prob {ω | ∀ i : Fin n, path g ω x i.val = v i} * (1-q) ^ n) →
(∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  prob {ω | ∃ x ∈ T, ∃ i < n, path (f L) ω x i ≠ path p ω x i} < ε) →
(∀ q : ℝ, 0 < q → q < 1 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
  moment (hits (f L) q) ≤ (9 / 8 : ℝ) ^ T.card) →
(∀ g, family g → ∀ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
  prob {ω | hits g q ω ≠ seen g q ω n} ≤ T.card * (1-q) ^ n) ∧
(∀ q : ℝ, 0 < q → q < 1 → moment (hits p q) ≤ (9 / 8 : ℝ) ^ T.card) ∧
moment actual ≤ (9 / 8 : ℝ) ^ T.card)) := by
  exact hct5p0
