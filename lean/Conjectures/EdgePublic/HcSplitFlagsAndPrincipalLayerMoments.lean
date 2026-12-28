import Mathlib

namespace Moment114

theorem partTwo : ∀ (r a : ℕ) (q c W D : ℝ) (M : ℕ),
      0 < r → 0 < a → 1 < q → 0 < c → 0 < W → 0 < D → 0 < M →
    ∀ (p m : (Fin r → ℕ) → ℝ) (_ν : ℕ → ℝ),
      (∀ x, 0 ≤ p x ∧ 0 ≤ m x) → HasSum p 1 → HasSum m 1 →
      let tail := fun (f : (Fin r → ℕ) → ℝ) n => ∑' x, if n ≤ x then f x else 0
      (∀ n, 0 < tail p n ∧ tail p n ≤ tail m n ∧ tail m n ≤ M*tail p n ∧
        |Real.log (tail m n) - Real.log (tail p n)| ≤ Real.log M) →
      let Y := fun x : Fin r → ℕ => ∑ i, x i
      let tor := fun (f : (Fin r → ℕ) → ℝ) (s : ℝ) x => f x*q^(s*(Y x:ℝ))
      let order := fun (f : ℝ → ℝ) (b : ℝ) =>
        ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ < b ∧
        ∀ h : ℝ, 0 < h → h < δ → f (b-h)*h^a ≤ C ∧ 1 ≤ C*f (b-h)*h^a
      (∀ s : ℝ, Summable (tor p s) ↔ s < c) →
      order (fun s => ∑' x, tor p s x) c →
      (∀ s : ℝ, Summable (tor m s) ↔ s < c) ∧
      order (fun s => ∑' x, tor m s x) c := by
  classical
  intro r a q c W D M hr ha hq hc hW hD hM p m ν hnon hp hm tail htail Y tor order hpcrit hpord
  have hq0 := lt_trans zero_lt_one hq
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have cmp (s : ℝ) (hs : 0 ≤ s) :
      (Summable (tor m s) ↔ Summable (tor p s)) ∧
      (Summable (tor p s) → (∑' x, tor p s x) ≤ ∑' x, tor m s x ∧
        (∑' x, tor m s x) ≤ M * ∑' x, tor p s x) := by
    let R := q ^ s
    have hR : 1 ≤ R := Real.one_le_rpow hq.le hs
    let Δ := fun n : ℕ => if n = 0 then (1:ℝ) else R^n - R^(n-1)
    have hΔ (n : ℕ) : 0 ≤ Δ n := by
      unfold Δ
      split
      · exact zero_le_one
      · exact sub_nonneg.mpr (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    have htele (k : ℕ) : ∑ n ∈ Finset.range (k+1), Δ n = R^k := by
      induction k with
      | zero => simp [Δ]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        simp [Δ]
    let S := fun x : Fin r → ℕ => Fintype.piFinset (fun i => Finset.range (x i+1))
    have hS (n x : Fin r → ℕ) : n ∈ S x ↔ n ≤ x := by
      simp only [S,Fintype.mem_piFinset, Finset.mem_range_succ_iff, Pi.le_def]
    let d := fun n : Fin r → ℕ => ∏ i, Δ (n i)
    have hd (n) : 0 ≤ d n := Finset.prod_nonneg fun i _ => hΔ (n i)
    have hsum (x) : ∑ n ∈ S x, d n = q^(s*(Y x:ℝ)) := by
      rw [Real.rpow_mul_natCast hq0.le]
      change (∑ n ∈ S x, d n) = R^(∑ i, x i)
      rw [← Finset.prod_pow_eq_pow_sum]
      simp_rw [← htele]
      exact (Finset.prod_univ_sum (κ := fun _ : Fin r => ℕ)
        (fun i => Finset.range (x i+1)) (fun _ => Δ)).symm
    let L := fun (f : (Fin r → ℕ) → ℝ) n => d n * tail f n
    have htrans (f : (Fin r → ℕ) → ℝ) (hf : ∀ x, 0 ≤ f x) (hfs : Summable f) :
        (Summable (tor f s) ↔ Summable (L f)) ∧
        (Summable (tor f s) → (∑' x, tor f s x) = ∑' n, L f n) := by
      let H := fun (x n : Fin r → ℕ) => d n * (if n ≤ x then f x else 0)
      have hH (x n) : 0 ≤ H x n :=
        mul_nonneg (hd n) (by split <;> simp [hf])
      have hz (x n) (hn : n ∉ S x) : H x n = 0 := by
        simp [H, mt (hS n x).mpr hn]
      have hx (x) : (∑' n, H x n) = tor f s x := by
        rw [tsum_eq_sum (hz x)]
        change _ = f x * q^(s*(Y x:ℝ))
        rw [← hsum, mul_comm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n hn => by simp [H, (hS n x).mp hn]
      have hn (n) : (∑' x, H x n) = L f n := by
        dsimp only [H,L,tail]
        rw [tsum_mul_left]
      have htx : Summable (Function.uncurry H) ↔ Summable (tor f s) := by
        rw [summable_prod_of_nonneg (f := Function.uncurry H) (fun p => hH p.1 p.2)]
        simp only [Function.uncurry_apply_pair,hx]
        exact and_iff_right (fun x => summable_of_ne_finset_zero (hz x))
      have htn : Summable (fun p : (Fin r → ℕ) × (Fin r → ℕ) => H p.2 p.1) ↔ Summable (L f) := by
        rw [summable_prod_of_nonneg (fun p => hH p.2 p.1)]
        simp only [hn]
        apply and_iff_right
        intro n
        apply Summable.mul_left
        exact Summable.of_nonneg_of_le (fun x => by split <;> simp [hf])
          (fun x => by split <;> simp [hf]) hfs
      constructor
      · exact htx.symm.trans (Iff.trans ⟨fun h => h.prod_symm, fun h => h.prod_symm⟩ htn)
      · intro h
        have hh := Summable.tsum_comm (f := H) (htx.mpr h)
        simpa only [hx,hn] using hh.symm
    obtain ⟨hps,hpe⟩ := htrans p (fun x => (hnon x).1) hp.summable
    obtain ⟨hms,hme⟩ := htrans m (fun x => (hnon x).2) hm.summable
    have hp0 (n) : 0 ≤ L p n := mul_nonneg (hd n) (htail n).1.le
    have hpm (n) : L p n ≤ L m n :=
      mul_le_mul_of_nonneg_left (htail n).2.1 (hd n)
    have hmp (n) : L m n ≤ (M:ℝ) * L p n := by
      dsimp only [L]
      rw [mul_left_comm (M:ℝ)]
      exact mul_le_mul_of_nonneg_left (htail n).2.2.1 (hd n)
    have he : Summable (L m) ↔ Summable (L p) :=
      ⟨fun h => h.of_nonneg_of_le hp0 hpm,
        fun h => (h.mul_left (M:ℝ)).of_nonneg_of_le (fun n => (hp0 n).trans (hpm n)) hmp⟩
    refine ⟨hms.trans (he.trans hps.symm), ?_⟩
    intro h
    have hp' := hps.mp h
    have hm' := he.mpr hp'
    rw [hpe h, hme (hms.mpr hm')]
    exact ⟨hp'.tsum_le_tsum hpm hm', by
      rw [← tsum_mul_left]
      exact hm'.tsum_le_tsum hmp (hp'.mul_left (M:ℝ))⟩
  constructor
  · intro s
    by_cases hs : 0 ≤ s
    · exact (cmp s hs).1.trans (hpcrit s)
    have hs' := lt_of_not_ge hs
    refine iff_of_true ?_ (hs'.trans hc)
    apply Summable.of_nonneg_of_le _ _ hm.summable
    · intro x
      exact mul_nonneg (hnon x).2 (Real.rpow_nonneg hq0.le _)
    · intro x
      exact mul_le_of_le_one_right (hnon x).2 (Real.rpow_le_one_of_one_le_of_nonpos hq.le
        (mul_nonpos_of_nonpos_of_nonneg hs'.le (Nat.cast_nonneg _)))
  · obtain ⟨C, δ, hC, hδ, hδc, hbound⟩ := hpord
    have hC0 := lt_of_lt_of_le zero_lt_one hC
    refine ⟨(M:ℝ)*C, δ, one_le_mul_of_one_le_of_one_le hM1 hC, hδ, hδc, ?_⟩
    intro h hh hhδ
    have hsc : c-h < c := sub_lt_self _ hh
    obtain ⟨lo,hi⟩ := (cmp (c-h) (sub_nonneg.mpr (hhδ.trans hδc).le)).2
      ((hpcrit _).mpr hsc)
    obtain ⟨hu,hl⟩ := hbound h hh hhδ
    constructor
    · have he := mul_le_mul_of_nonneg_right hi (pow_nonneg hh.le a)
      rw [mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    · refine hl.trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hh.le a)
      exact mul_le_mul (le_mul_of_one_le_left hC0.le hM1) lo
        (tsum_nonneg fun x => mul_nonneg (hnon x).1 (Real.rpow_nonneg hq0.le _)) (by positivity)

end Moment114

namespace Moment114
open MeasureTheory

theorem countImages {Z G : Type} [MeasurableSpace G]
    (image : Z → G) (pieces : ℕ → Set Z) (S : Set G)
    (μ : Measure G) (W : ℝ) (hW : 0 < W)
    (hcard : ∀ g ∈ S, (Nat.card {z // image z = g} : ℝ) = W)
    (hun : ∀ z, image z ∈ S ↔ ∃! i, z ∈ pieces i)
    (hsub : ∀ i z, z ∈ pieces i → image z ∈ S)
    (hinj : ∀ i, Set.InjOn image (pieces i))
    (hmeas : ∀ i, MeasurableSet (image '' pieces i)) :
    (∑' i, μ (image '' pieces i)) = ENNReal.ofReal W * μ S := by
  classical
  let H (i : ℕ) := image '' pieces i
  have hfinite (g : G) (hg : g ∈ S) :
      Nonempty {z // image z = g} ∧ Finite {z // image z = g} := by
    have h := hcard g hg
    rw [← h] at hW
    exact Nat.card_pos_iff.mp (by exact_mod_cast hW)
  have heq : S = ⋃ i, H i := by
    ext g
    constructor
    · intro hg
      obtain ⟨z, rfl⟩ := (hfinite g hg).1.some
      obtain ⟨i, hi, _⟩ := (hun z).mp hg
      exact Set.mem_iUnion.mpr ⟨i, z, hi, rfl⟩
    · intro hg
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hg
      exact hsub i z hz
  have hS : MeasurableSet S := heq.symm ▸ MeasurableSet.iUnion hmeas
  let f (i : ℕ) := (H i).indicator (fun _ => (1 : ENNReal))
  have hcount (g : G) : (∑' i, f i g) = S.indicator (fun _ => ENNReal.ofReal W) g := by
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg]
      let A := {i : ℕ | g ∈ H i}
      let Zg := {z // image z = g}
      let : Fintype Zg := @Fintype.ofFinite Zg (hfinite g hg).2
      have hidx (z : Zg) : ∃! i, z.val ∈ pieces i :=
        (hun z.val).mp (by rw [z.property]; exact hg)
      let p (z : Zg) : A := ⟨(hidx z).choose, z.val, (hidx z).choose_spec.1, z.property⟩
      have hbij : Function.Bijective p := by
        constructor
        · intro z w h
          apply Subtype.ext
          have hz : z.val ∈ pieces (p z).val := (hidx z).choose_spec.1
          have hw : w.val ∈ pieces (p w).val := (hidx w).choose_spec.1
          rw [h] at hz
          exact hinj _ hz hw (z.property.trans w.property.symm)
        · intro i
          obtain ⟨z, hz, he⟩ := i.property
          let w : Zg := ⟨z, he⟩
          exact ⟨w, Subtype.ext ((hidx w).choose_spec.2 i.val hz).symm⟩
      calc
        _ = ∑' i, A.indicator (fun _ => (1 : ENNReal)) i := by
          apply tsum_congr
          intro i
          by_cases hi : g ∈ H i
          · exact (Set.indicator_of_mem hi _).trans (Set.indicator_of_mem (show i ∈ A from hi) (fun _ => (1 : ENNReal))).symm
          · exact (Set.indicator_of_notMem hi _).trans
              (Set.indicator_of_notMem (show i ∉ A from hi) _).symm
        _ = ∑' _i : A, (1 : ENNReal) := (tsum_subtype A (fun _ => (1 : ENNReal))).symm
        _ = ∑' _z : Zg, (1 : ENNReal) := ((Equiv.ofBijective p hbij).tsum_eq
          (fun _ => (1 : ENNReal))).symm
        _ = ENNReal.ofReal W := by
          rw [← hcard g hg, tsum_fintype]
          change _ = ENNReal.ofReal (Nat.card Zg : ℝ)
          rw [Nat.card_eq_fintype_card]
          simp
    · rw [Set.indicator_of_notMem hg]
      have hzero (i) : f i g = 0 := by
        have hni : g ∉ H i := fun h => hg (heq.symm ▸ Set.mem_iUnion.mpr ⟨i, h⟩)
        exact Set.indicator_of_notMem hni _
      simp_rw [hzero, tsum_zero]
  have hfm (i) : AEMeasurable (f i) μ := (measurable_const.indicator (hmeas i)).aemeasurable
  calc
    _ = ∑' i, ∫⁻ g, f i g ∂μ := by
      apply tsum_congr
      intro i
      exact (show (∫⁻ g, f i g ∂μ) = μ (H i) by
        unfold f
        rw [lintegral_indicator_const (show MeasurableSet (H i) from hmeas i), one_mul]).symm
    _ = ∫⁻ g, ∑' i, f i g ∂μ := (lintegral_tsum hfm).symm
    _ = _ := by simp_rw [hcount]; exact lintegral_indicator_const hS _

theorem partOne : ∀ (G R : Type) [Group G] [Group R] (ρ : G →* R) (r:ℕ) (q W:ℝ),
  1 < q → 0 < W → ∀ (ν:ℕ → ℝ),
  let Y := fun x : Fin r → ℕ => ∑ i, x i
  ∀ (A B:Type) (depth : A → Fin r → ℕ) [MeasurableSpace G] [MeasurableSpace (A × B)]
        (prod : MeasureTheory.Measure (A × B)) (vol : MeasureTheory.Measure G)
        (level : G → ℕ) (piece : ℕ → Set (A × B)),
      ∀ (image : A × B → G),
      (∀ z, level (image z) = Y (depth z.1)) →
      (∀ g ∈ Set.range image, (Nat.card {z // image z = g} : ℝ) = W) →
      (∀ n, 0 ≤ ν n ∧
        vol {g | g ∈ Set.range image ∧ ρ g = 1 ∧ level g = n} = ENNReal.ofReal (ν n)) →
      (∀ z, ∃! i, z ∈ piece i) →
      (∀ i, MeasurableSet (piece i) ∧ Set.InjOn image (piece i)) →
      (∀ x, MeasurableSet {z : A × B | ρ (image z) = 1 ∧ depth z.1 = x}) →
      (∀ i n (E : Set (A × B)), E ⊆ piece i → MeasurableSet E →
        (∀ z ∈ E, Y (depth z.1) = n) →
        MeasurableSet (image '' E) ∧ vol (image '' E) = prod E / ENNReal.ofReal (q^n)) →
      (∀ n : ℕ, HasSum (fun x => if Y x = n then
        (prod {z | ρ (image z) = 1 ∧ depth z.1 = x}).toReal / q^n else 0) (W*ν n)) := by
  classical
  intro G R _ _ ρ r q W hq hW ν Y A B depth _ _ prod vol level piece
    image hlevel hcard hvol hpart hpiece hdepth hscale n
  let S := {g | g ∈ Set.range image ∧ ρ g = 1 ∧ level g = n}
  let E := {z : A × B | ρ (image z) = 1 ∧ Y (depth z.1) = n}
  let D (x : Fin r → ℕ) :=
    if Y x = n then {z : A × B | ρ (image z) = 1 ∧ depth z.1 = x} else ∅
  have hD (x) : MeasurableSet (D x) := by
    unfold D
    split
    · exact hdepth x
    · exact MeasurableSet.empty
  have hDE : E = ⋃ x, D x := by
    ext z
    constructor
    · intro hz
      refine Set.mem_iUnion.mpr ⟨depth z.1, ?_⟩
      rw [show D (depth z.1) = _ from ite_eq_left hz.2]
      exact ⟨hz.1, rfl⟩
    · intro hz
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
      unfold D at hx
      split at hx
      · next hy => exact ⟨hx.1, hx.2.symm ▸ hy⟩
      · contradiction
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro x y hne
    apply Set.disjoint_left.mpr
    intro z hx hy
    unfold D at hx hy
    split at hx <;> split at hy <;> try contradiction
    exact hne (hx.2.symm.trans hy.2)
  have hE : MeasurableSet E := hDE.symm ▸ MeasurableSet.iUnion hD
  have hiff (z : A × B) : image z ∈ S ↔ z ∈ E := by
    change image z ∈ Set.range image ∧ ρ (image z) = 1 ∧ level (image z) = n ↔ _
    rw [hlevel]
    exact and_iff_right (Set.mem_range_self z)
  let F (i : ℕ) := piece i ∩ E
  have hun (z) : image z ∈ S ↔ ∃! i, z ∈ F i := by
    rw [hiff]
    constructor
    · intro hz
      obtain ⟨i, hi, hu⟩ := hpart z
      exact ⟨i, ⟨hi, hz⟩, fun j hj => hu j hj.1⟩
    · rintro ⟨i, hi, _⟩
      exact hi.2
  have him (i) : MeasurableSet (image '' F i) ∧
      vol (image '' F i) = prod (F i) / ENNReal.ofReal (q^n) :=
    hscale i n (F i) Set.inter_subset_left ((hpiece i).1.inter hE)
      (fun _ hz => hz.2.2)
  have hsum := countImages image F S vol W hW (fun g hg => hcard g hg.1) hun
    (fun _ z hz => (hiff z).mpr hz.2) (fun i => (hpiece i).2.mono Set.inter_subset_left)
    (fun i => (him i).1)
  have hpartE : E = ⋃ i, F i := by
    ext z
    exact ⟨fun hz => Set.mem_iUnion.mpr ((hun z).mp ((hiff z).mpr hz)).exists,
      fun hz => (Set.mem_iUnion.mp hz).choose_spec.2⟩
  have hdisF : Pairwise (Function.onFun Disjoint F) := by
    intro i j hne
    exact Set.disjoint_left.mpr fun z hi hj => hne ((hpart z).unique hi.1 hj.1)
  let w (x) := prod (D x) / ENNReal.ofReal (q^n)
  have hmass : (∑' x, w x) = ENNReal.ofReal W * ENNReal.ofReal (ν n) := by
    calc
      _ = prod E / ENNReal.ofReal (q^n) := by
        rw [hDE, measure_iUnion hdis hD]
        simp only [w, div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ = ∑' i, vol (image '' F i) := by
        rw [hpartE, measure_iUnion hdisF (fun i => (hpiece i).1.inter hE)]
        simp_rw [fun i => (him i).2, div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ = _ := hsum.trans (congrArg (ENNReal.ofReal W * ·) (hvol n).2)
  have htop : (∑' x, w x) ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal := ENNReal.hasSum_toReal htop
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top htop), hmass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hW.le, ENNReal.toReal_ofReal (hvol n).1] at hreal
  have hq0 : 0 ≤ q^n := pow_nonneg (by linarith) n
  refine hreal.congr_fun ?_
  intro x
  by_cases hx : Y x = n <;> simp [w, D, hx, ENNReal.toReal_div, ENNReal.toReal_ofReal hq0]

end Moment114

namespace Moment114

theorem partThree :
∀ (r a : ℕ) (q c W D : ℝ) (M : ℕ),
      0 < r → 0 < a → 1 < q → 0 < c → 0 < W → 0 < D → 0 < M →
    ∀ (p m : (Fin r → ℕ) → ℝ) (ν : ℕ → ℝ),
      (∀ x, 0 ≤ p x ∧ 0 ≤ m x) → HasSum p 1 → HasSum m 1 →
      let Y := fun x : Fin r → ℕ => ∑ i, x i
      let prob := fun n => ∑' x, if Y x = n then m x else 0
      let tor := fun (f : (Fin r → ℕ) → ℝ) (s : ℝ) x => f x*q^(s*(Y x:ℝ))
      let flag := fun (u : ℝ) (n : ℕ) => ν n*(W*q^n)^u
      let order := fun (f : ℝ → ℝ) (b : ℝ) =>
        ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ < b ∧
        ∀ h : ℝ, 0 < h → h < δ → f (b-h)*h^a ≤ C ∧ 1 ≤ C*f (b-h)*h^a
      (∀ n, W*ν n = D*prob n/q^n) →
      (∀ s : ℝ, Summable (tor m s) ↔ s < c) →
      order (fun s => ∑' x, tor m s x) c →
      (∀ u : ℝ, 0 < u →
        (Summable (flag u) ↔ u < 1+c) ∧
        (∀ z : ℝ, HasSum (tor m (u-1)) z ↔ HasSum (flag u) (D*W^(u-1)*z))) ∧
      ¬Summable (flag (1+c)) ∧ order (fun u => ∑' n, flag u n) (1+c) := by
  classical
  intro r a q c W D M _ _ hq hc hW hD _ p m ν hnon _ hm Y prob tor flag order hν ht ho
  have hq0 : 0 < q := zero_lt_one.trans hq
  let S := fun n : ℕ => Y ⁻¹' {n}
  have hS (x : Fin r → ℕ) : ∃! n, x ∈ S n :=
    ⟨Y x, rfl, fun n hn => (show Y x = n from hn).symm⟩
  have hprob (n : ℕ) : (∑' x : S n, m x.val) = prob n := by
    rw [tsum_subtype (S n) m]
    apply tsum_congr
    intro x
    by_cases hx : Y x = n
    · rw [Set.indicator_of_mem (show x ∈ S n from hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (show x ∉ S n from hx), ite_eq_right hx]
  have hpos (s : ℝ) : 0 ≤ tor m s := fun x =>
    mul_nonneg (hnon x).2 (Real.rpow_nonneg hq0.le _)
  let L := fun s : ℝ => D * W ^ s
  have hL (s : ℝ) : 0 < L s := mul_pos hD (Real.rpow_pos_of_pos hW s)
  let R := fun s n => ∑' x : S n, tor m s x.val
  have hrows (s : ℝ) (n : ℕ) :
      (fun x : S n => tor m s x.val) = (fun x : S n => m x.val * q^(s*(n:ℝ))) := by
    funext x
    change m x.val * q ^ (s * (Y x.val : ℝ)) = _
    rw [show Y x.val = n from x.property]
  have hsum (s : ℝ) : Summable (R s) ↔ Summable (tor m s) := by
    rw [summable_partition (hpos s) hS]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    intro n
    rw [hrows s n]
    exact (hm.summable.subtype (fun x => x ∈ S n)).mul_right _
  have hflag (u : ℝ) : flag u = fun n => L (u-1) * R (u-1) n := by
    funext n
    have hn : ν n = D * prob n / q^n / W :=
      (eq_div_iff hW.ne').mpr (by rw [mul_comm, hν])
    have hqn : 0 < q ^ n := pow_pos hq0 n
    unfold flag R L
    rw [hrows (u-1) n, tsum_mul_right, hprob n, hn, Real.mul_rpow hW.le hqn.le,
      mul_comm (u-1) (n:ℝ), Real.rpow_natCast_mul hq0.le, Real.rpow_sub_one hW.ne',
      Real.rpow_sub_one hqn.ne']
    ring
  have hiff (u : ℝ) : Summable (flag u) ↔ Summable (tor m (u-1)) := by
    rw [hflag, summable_mul_left_iff (hL _).ne']
    exact hsum _
  have hforward (u z : ℝ) (h : HasSum (tor m (u-1)) z) :
      HasSum (flag u) (L (u-1)*z) := by
    rw [hflag]
    exact (h.tsum_fiberwise Y).mul_left _
  have hcrit (u : ℝ) : Summable (flag u) ↔ u < 1 + c := by
    rw [hiff, ht]
    constructor <;> intro h <;> linarith
  refine ⟨fun u _ => ⟨hcrit u, ?_⟩, (mt (hcrit _).mp (lt_irrefl _)), ?_⟩
  · intro z
    refine ⟨hforward u z, fun hz => ?_⟩
    have ht' := ((hiff u).mp hz.summable).hasSum
    have hz' : (∑' x, tor m (u-1) x) = z :=
      mul_left_cancel₀ (hL (u-1)).ne' ((hforward _ _ ht').unique hz)
    rwa [hz'] at ht'
  obtain ⟨C, δ, hC, hδ, hδc, hest⟩ := ho
  have hLc : Continuous L := continuous_const.mul (Real.continuous_const_rpow hW.ne')
  have hLi : Continuous (fun s => (L s)⁻¹) := hLc.inv₀ (fun s => (hL s).ne')
  have hcomp : IsCompact (Set.Icc (0 : ℝ) c) := isCompact_Icc
  obtain ⟨P, hP⟩ := hcomp.bddAbove_image hLc.continuousOn
  obtain ⟨Q, hQ⟩ := hcomp.bddAbove_image hLi.continuousOn
  let B := max 1 (max P Q)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B*C, δ, one_le_mul_of_one_le_of_one_le hB hC, hδ, by linarith, ?_⟩
  intro h h0 hlt
  let s := c-h
  have hs : s ∈ Set.Icc (0 : ℝ) c := ⟨sub_nonneg.mpr (hlt.trans hδc).le, sub_le_self _ h0.le⟩
  have hup : L s ≤ B := (show L s ≤ P from hP ⟨s, hs, rfl⟩).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hlow : (L s)⁻¹ ≤ B := (show (L s)⁻¹ ≤ Q from hQ ⟨s, hs, rfl⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have htor : Summable (tor m ((1+c-h)-1)) := (ht _).mpr (by linarith)
  have heq : (∑' n, flag (1+c-h) n) = L s * ∑' x, tor m s x := by
    have he := (hforward (1+c-h) _ htor.hasSum).tsum_eq
    rwa [show (1+c-h)-1 = s by unfold s; ring] at he
  let A := ∑' x, tor m s x
  have hA : 0 ≤ A := tsum_nonneg (fun x => hpos s x)
  have h1 : A*h^a ≤ C := (hest h h0 hlt).1
  have h2 : 1 ≤ C*A*h^a := (hest h h0 hlt).2
  change (∑' n, flag (1+c-h) n)*h^a ≤ B*C ∧ 1 ≤ B*C*(∑' n, flag (1+c-h) n)*h^a
  rw [heq]
  constructor
  · rw [mul_assoc]
    exact mul_le_mul hup h1 (mul_nonneg hA (pow_nonneg h0.le _)) (zero_le_one.trans hB)
  · have hprod : 1 ≤ B * L s := by
      rw [← inv_mul_cancel₀ (hL s).ne']
      exact mul_le_mul_of_nonneg_right hlow (hL s).le
    calc
      1 ≤ B * L s * (C * A * h^a) := one_le_mul_of_one_le_of_one_le hprod h2
      _ = B * C * (L s * A) * h^a := by ring

end Moment114

namespace Moment114

theorem partZero : ∀ (G R S X Y U V I : Type) [Group G] [Group R] [Group S] [MulAction G X]
      [MulAction S Y] (ρ : G →* R) (σ : G →* S) (π : X → Y) (o : X)
      (T N : Subgroup G) (w : I → G) (u : U → G) (v : V → S) (red : U → V),
      (∀ g x, π (g • x) = σ g • π x) →
      Function.Surjective red → (∀ b, σ (u b) = v (red b)) →
      (∀ y, ∃ i b, (σ (w i)*v b) • π o = y) →
      (∀ x, π x = π o → ∃ b : G, σ b = 1 ∧ b • o = x) →
      (∀ t ∈ T, ∀ n ∈ N, ρ t = ρ n → ρ t = 1) →
      ((∃ s : X → G, ∀ x, s x • o = x) ∧
      ∀ g : G, ∀ t ∈ T, ∀ n ∈ N,
        (ρ (g * (t*n) * g⁻¹) = 1 ↔ ρ t = 1 ∧ ρ n = 1)) := by
  classical
  intro G R S X Y U V I _ _ _ _ _ ρ σ π o T N w u v red hπ hred hu hY hx htn
  constructor
  · suffices hp : ∀ x : X, ∃ g : G, g • o = x by
      choose s hs using hp
      exact ⟨s,hs⟩
    intro x
    obtain ⟨i,b,h⟩ := hY (π x)
    obtain ⟨a,ha⟩ := hred b
    let g := w i * u a
    have hg : π (g⁻¹ • x) = π o := by
      rw [hπ, map_inv, ← h]
      have hgσ : σ g = σ (w i)*v b := by rw [show g = w i * u a from rfl,map_mul,hu,ha]
      rw [hgσ, inv_smul_smul]
    obtain ⟨c,_,hc⟩ := hx _ hg
    exact ⟨g*c, by rw [mul_smul,hc,smul_inv_smul]⟩
  intro g t ht n hn
  rw [map_mul, map_mul, map_inv, map_mul, mul_eq_one_iff_eq_inv, inv_inv,
    show ρ g * (ρ t * ρ n) = ρ g ↔ ρ t * ρ n = 1 by simp]
  constructor
  · intro h
    have h1 := htn t ht (n⁻¹) (N.inv_mem hn) (by rw [map_inv]; exact mul_eq_one_iff_eq_inv.mp h)
    exact ⟨h1,by simpa [h1] using h⟩
  · rintro ⟨h1,h2⟩
    simp [h1,h2]

theorem tails {p m : ℝ} {M : ℕ} (hM : 0 < M)
    (A:Type) [CommGroup A] [Fintype A] (B L:Subgroup A)
    (hA:Nat.card A = M * Nat.card B)
    (hp:p = (Nat.card L:ℝ) / Nat.card A)
    (hm:m = (Nat.card (B ⊓ L:Subgroup A):ℝ) / Nat.card B) :
    0 < p ∧ p ≤ m ∧ m ≤ M*p ∧ |Real.log m - Real.log p| ≤ Real.log M := by
  let H := B ⊓ L
  have hB : 0 < (Nat.card B:ℝ) := by exact_mod_cast (Nat.card_pos (α:=B))
  have hL : 0 < (Nat.card L:ℝ) := by exact_mod_cast (Nat.card_pos (α:=L))
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hindex : B.index = M := Nat.eq_of_mul_eq_mul_right Nat.card_pos (B.index_mul_card.trans hA)
  have hl : (Nat.card L:ℝ) ≤ M*(Nat.card H:ℝ) := by
    have hr : B.relIndex L ≤ B.index := Nat.le_of_dvd B.index_pos (B.relIndex_dvd_index_of_normal L)
    have hu : Nat.card L ≤ M * Nat.card H := by
      rw [← B.relIndex_mul_card L,← hindex]
      exact Nat.mul_le_mul_right _ hr
    exact_mod_cast hu
  have hu : (Nat.card H:ℝ) ≤ Nat.card L := by
    exact_mod_cast Subgroup.card_le_of_le (show H ≤ L from inf_le_right)
  have hp' : p=(Nat.card L:ℝ)/(M* (Nat.card B:ℝ)) := by rw [hp,hA,Nat.cast_mul]
  have hpos : 0 < p := hp'.symm ▸ (by positivity : 0 < (Nat.card L:ℝ)/(M* (Nat.card B:ℝ)))
  have hmul : (M:ℝ)*p = (Nat.card L:ℝ)/Nat.card B := by rw [hp']; field_simp
  have hpml : p ≤ m := by
    rw [hp',hm,div_le_div_iff₀ (by positivity) hB]
    simpa only [mul_assoc,mul_left_comm,mul_comm,H] using mul_le_mul_of_nonneg_right hl hB.le
  have hpmu : m ≤ M*p := by
    rw [hm,hmul]
    exact div_le_div_of_nonneg_right hu hB.le
  refine ⟨hpos,hpml,hpmu,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hpml))]
  have ht := Real.log_le_log (hpos.trans_le hpml) hpmu
  rw [Real.log_mul hM'.ne' hpos.ne'] at ht
  linarith

end Moment114

open Moment114

theorem Conjectures.EdgePublic.HcSplitFlagsAndPrincipalLayerMoments : (by
  classical
  exact (∀ (G R S X Y U V I : Type) [Group G] [Group R] [Group S] [MulAction G X]
      [MulAction S Y] (ρ : G →* R) (σ : G →* S) (π : X → Y) (o : X)
      (T N : Subgroup G) (w : I → G) (u : U → G) (v : V → S) (red : U → V),
      (∀ g x, π (g • x) = σ g • π x) →
      Function.Surjective red → (∀ b, σ (u b) = v (red b)) →
      (∀ y, ∃ i b, (σ (w i)*v b) • π o = y) →
      (∀ x, π x = π o → ∃ b : G, σ b = 1 ∧ b • o = x) →
      (∀ t ∈ T, ∀ n ∈ N, ρ t = ρ n → ρ t = 1) →
      ((∃ s : X → G, ∀ x, s x • o = x) ∧
      ∀ g : G, ∀ t ∈ T, ∀ n ∈ N,
        (ρ (g * (t*n) * g⁻¹) = 1 ↔ ρ t = 1 ∧ ρ n = 1)) ∧
    ∀ (r a : ℕ) (q c W D : ℝ) (M : ℕ),
      0 < r → 0 < a → 1 < q → 0 < c → 0 < W → 0 < D → 0 < M →
    ∀ (p m : (Fin r → ℕ) → ℝ) (ν : ℕ → ℝ),
      (∀ x, 0 ≤ p x ∧ 0 ≤ m x) → HasSum p 1 → HasSum m 1 →
      let tail := fun (f : (Fin r → ℕ) → ℝ) n => ∑' x, if n ≤ x then f x else 0
      (∀ n, ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A) (B L : Subgroup A),
        Nat.card A = M * Nat.card B ∧
        tail p n = (Nat.card L : ℝ) / Nat.card A ∧
        tail m n = (Nat.card (B ⊓ L : Subgroup A) : ℝ) / Nat.card B) →
      let Y := fun x : Fin r → ℕ => ∑ i, x i
      let prob := fun n => ∑' x, if Y x = n then m x else 0
      ∀ (A B : Type) (s : B → X) (rep : X → G) (t : A → G) (b : B → G)
        (depth : A → Fin r → ℕ) (mass : Set A → ℝ) (base : Set B → ℝ)
        [MeasurableSpace G] [MeasurableSpace (A × B)]
        (prod : MeasureTheory.Measure (A × B)) (vol : MeasureTheory.Measure G)
        (level : G → ℕ) (piece : ℕ → Set (A × B)),
      (∀ x, rep x • o = x) → (∀ i, t i ∈ T) → (∀ j, b j ∈ N) →
      (∀ x, mass {i | ρ (t i) = 1 ∧ depth i = x} = m x) →
      base {j | ρ (b j) = 1} = D →
      (∀ x, prod {z | (ρ (t z.1) = 1 ∧ depth z.1 = x) ∧ ρ (b z.2) = 1} =
        ENNReal.ofReal (mass {i | ρ (t i) = 1 ∧ depth i = x} * base {j | ρ (b j) = 1})) →
      let image := fun z : A × B =>
        rep (s z.2) * (t z.1*b z.2) * (rep (s z.2))⁻¹
      (∀ z, level (image z) = Y (depth z.1)) →
      (∀ g ∈ Set.range image, (Nat.card {z // image z = g} : ℝ) = W) →
      (∀ n, 0 ≤ ν n ∧
        vol {g | g ∈ Set.range image ∧ ρ g = 1 ∧ level g = n} = ENNReal.ofReal (ν n)) →
      (∀ z, ∃! i, z ∈ piece i) →
      (∀ i, MeasurableSet (piece i) ∧ Set.InjOn image (piece i)) →
      (∀ x, MeasurableSet {z : A × B | ρ (image z) = 1 ∧ depth z.1 = x}) →
      (∀ i n (E : Set (A × B)), E ⊆ piece i → MeasurableSet E →
        (∀ z ∈ E, Y (depth z.1) = n) →
        MeasurableSet (image '' E) ∧ vol (image '' E) = prod E / ENNReal.ofReal (q^n)) →
      let tor := fun (f : (Fin r → ℕ) → ℝ) (s : ℝ) x => f x*q^(s*(Y x:ℝ))
      let flag := fun (u : ℝ) (n : ℕ) => ν n*(W*q^n)^u
      let order := fun (f : ℝ → ℝ) (b : ℝ) =>
        ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ < b ∧
        ∀ h : ℝ, 0 < h → h < δ → f (b-h)*h^a ≤ C ∧ 1 ≤ C*f (b-h)*h^a
      (∀ s : ℝ, Summable (tor p s) ↔ s < c) →
      order (fun s => ∑' x, tor p s x) c →
      (∀ n : ℕ, HasSum (fun x => if Y x = n then
        (prod {z | ρ (image z) = 1 ∧ depth z.1 = x}).toReal / q^n else 0) (W*ν n)) ∧
      (∀ n, W*ν n = D*prob n/q^n) ∧
      (∀ n, 0 < tail p n ∧ tail p n ≤ tail m n ∧ tail m n ≤ M*tail p n ∧
        |Real.log (tail m n) - Real.log (tail p n)| ≤ Real.log M) ∧
      (∀ s : ℝ, Summable (tor m s) ↔ s < c) ∧
      order (fun s => ∑' x, tor m s x) c ∧
      (∀ u : ℝ, 0 < u →
        (Summable (flag u) ↔ u < 1+c) ∧
        (∀ z : ℝ, HasSum (tor m (u-1)) z ↔ HasSum (flag u) (D*W^(u-1)*z))) ∧
      ¬Summable (flag (1+c)) ∧ order (fun u => ∑' n, flag u n) (1+c))) := by
  classical
  intro G R S X Y U V I _ _ _ _ _ ρ σ π o T N w u v red hπ hred hu hY hx htn
  have hz := partZero G R S X Y U V I ρ σ π o T N w u v red hπ hred hu hY hx htn
  refine ⟨hz,?_⟩
  intro r a q c W D M hr ha hq hc hW hD hM p m ν hpm hp hm tail hgrp Y' prob
    A B s rep t b depth mass base _ _ prod vol level piece _ ht hb hmass hbase hprod image
    hlevel hpre hvol hone hpiece hmeas hlocal tor flag order hsm hord
  have hmom := partOne G R ρ r q W hq hW ν A B depth prod vol level piece image
    hlevel hpre hvol hone hpiece hmeas hlocal
  have hstep (x) : (prod {z | ρ (image z) = 1 ∧ depth z.1 = x}).toReal = D*m x := by
    have hset : {z | ρ (image z) = 1 ∧ depth z.1 = x} =
        {z : A × B | (ρ (t z.1) = 1 ∧ depth z.1 = x) ∧ ρ (b z.2) = 1} := by
      ext z
      simp only [image,Set.mem_ofPred_eq,hz.2 _ _ (ht z.1) _ (hb z.2)]
      tauto
    rw [hset,hprod,hmass,hbase,ENNReal.toReal_ofReal (mul_nonneg (hpm x).2 hD.le),mul_comm]
  have hprob (n) : W*ν n = D*prob n/q^n := by
    rw [← (hmom n).tsum_eq]
    change _ = D * (∑' x, if Y' x = n then m x else 0) / q^n
    rw [← tsum_mul_left,← tsum_div_const]
    apply tsum_congr
    intro x
    rw [hstep]
    change (if Y' x = n then _ else (0:ℝ)) = _
    split <;> simp
  have htail : ∀ n, 0 < tail p n ∧ tail p n ≤ tail m n ∧ tail m n ≤ M*tail p n ∧
        |Real.log (tail m n) - Real.log (tail p n)| ≤ Real.log M := by
    intro n
    obtain ⟨K,hkg,hkf,U',L,hk,hp',hm'⟩ := hgrp n
    exact tails hM K U' L hk hp' hm'
  obtain ⟨hsm',hord'⟩ := partTwo r a q c W D M hr ha hq hc hW hD hM p m ν hpm hp hm htail hsm hord
  exact ⟨hmom,hprob,htail,hsm',hord',
    partThree r a q c W D M hr ha hq hc hW hD hM p m ν hpm hp hm hprob hsm' hord'⟩
