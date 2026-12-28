import Mathlib

namespace Simple111

theorem partOne : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] (N : Subgroup G) (S : Subgroup N) (P K : Set G)
      (C : Set N) (U : ℕ → Subgroup N),
      IsClosed (N:Set G) → IsCompact (S:Set N) → IsCompact P → IsCompact K → IsCompact C →
      Monotone U → (∀ i, IsOpen (U i:Set N) ∧ IsCompact (U i:Set N)) →
      (∀ y, ∃ i, y ∈ U i) →
      ∃ i, S ≤ U i ∧ C ⊆ U i ∧ ∀ p ∈ P, ∀ y:N, p*y.val ∈ K → y ∈ U i) := by
  intro G _ _ _ _ N S P K C U hN hS hP hK hC hu ho hcov
  let L := (fun x : G × G => x.1⁻¹ * x.2) '' (P ×ˢ K)
  have hL : IsCompact L := (hP.prod hK).image (continuous_fst.inv.mul continuous_snd)
  let D := (Subtype.val : N → G) ⁻¹' L
  have hD : IsCompact D := hN.isClosedEmbedding_subtypeVal.isCompact_preimage hL
  have hc := hS.union (hC.union hD)
  obtain ⟨i, hi⟩ := hc.elim_directed_cover (fun i => (U i : Set N)) (fun i => (ho i).1)
    (fun y _ => Set.mem_iUnion.mpr (hcov y)) (fun i j =>
      ⟨max i j, hu (le_max_left _ _), hu (le_max_right _ _)⟩)
  refine ⟨i, fun y hy => hi (Or.inl hy), fun y hy => hi (Or.inr (Or.inl hy)), ?_⟩
  intro p hp y hy
  exact hi (Or.inr (Or.inr ⟨(p,p*y.val), ⟨hp,hy⟩, inv_mul_cancel_left p y.val⟩))

theorem partFour : (∀ (G : Type) [Group G] (I A M B : Subgroup G) (t : G),
      (∀ a ∈ A, ∀ m ∈ M, ∀ b ∈ B, a*m*b ∈ I) →
      (∀ a ∈ A, t⁻¹*a*t ∈ A) → (∀ m ∈ M, t*m=m*t) → (∀ b ∈ B, t*b*t⁻¹ ∈ B) →
      ∀ a ∈ A, ∀ m ∈ M, ∀ b ∈ B, let h := a*m*(t*b*t⁻¹)
        h ∈ I ∧ t⁻¹*h*t ∈ I) := by
  intro G _ I A M B t hI hA hM hB a ha m hm b hb h
  refine ⟨hI a ha m hm _ (hB b hb), ?_⟩
  have he : t⁻¹*h*t = (t⁻¹*a*t)*m*b := by
    unfold h
    calc
      _ = t⁻¹*a*(m*t)*b := by group
      _ = _ := by rw [← hM m hm]; group
  rw [he]
  exact hI _ (hA a ha) m hm b hb

theorem partSix : (∀ (r m : ℕ) (q C c V : ℝ) (b : Fin m → Fin r → ℕ),
      let Q := ∑ i, ∑ j, b i j
      1 < q → 0 ≤ C → 0 < c → 0 < V →
      ∃ A : ℝ, 0<A ∧ ∀ (n : ℕ) (l : Fin r → ℝ) (idx : ℕ) (vol : ℝ),
        (∀ j, 0 ≤ l j ∧ l j ≤ (n:ℝ)+C) →
        let s := ∑ i, ∑ j, (b i j:ℝ)*l j
        c*q^(-s) ≤ vol → (idx:ℝ)*vol=V →
        s ≤ Q*((n:ℝ)+C) ∧ (idx:ℝ) ≤ (V/c)*q^s ∧ (idx:ℝ) ≤ A*q^((Q:ℝ)*n)) := by
  intro r m q C c V b Q hq hC hc hV
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  refine ⟨V / c * q ^ ((Q:ℝ)*C), by positivity, ?_⟩
  intro n l idx vol hl s hv he
  have hs : s ≤ (Q:ℝ)*((n:ℝ)+C) := by
    unfold Q s
    simp only [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hl j).2 (Nat.cast_nonneg _)
  have hidx : (idx:ℝ) ≤ V/c*q^s := by
    have h1 : (idx:ℝ)*(c*q^(-s)) ≤ V := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans_eq he
    have h2 : 0 < q^s := by positivity
    rw [Real.rpow_neg hq0.le, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h2] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact h1
  refine ⟨hs,hidx,hidx.trans ?_⟩
  rw [mul_assoc, ← Real.rpow_add hq0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  exact hs.trans_eq (by ring)

theorem partEight : ∀ (X Λ : Type) (r d Q A : ℕ) (q : ℝ)
      (lab : Λ → Fin d → ℤ) (l : Λ → Fin r → ℝ),
      1<q → Function.Injective lab →
      ∀ (C D : ℕ) (M : ℝ), 0<M →
      ∃ B : ℝ, 0<B ∧ ∀ (n : ℕ) (S : Finset Λ) (v : Λ → X → ℂ)
        (x : X) (close : ℕ → X → Set X),
        let near := fun a => ∀ j, l a j ≤ (n:ℝ)+C
        (∀ a, near a → ∀ i, |lab a i| ≤ ((A*(n+1)+D:ℕ):ℤ)) →
        (∀ a ∈ S, ¬ near a → ∀ y ∈ insert x (close (A*(n+1)+D) x), v a y=0) →
        (∀ a ∈ S, near a → ‖v a x‖ ≤ M*q^((Q:ℝ)*n) ∧
          ∀ y ∈ close (A*(n+1)+D) x, v a y=v a x) →
        ∃ T : Finset Λ, (∀ a, (a ∈ T ↔ a ∈ S ∧ near a)) ∧
          (T.card:ℝ) ≤ B*(1+(n:ℝ))^d ∧ (∑ a ∈ S, v a x)=(∑ a ∈ T, v a x) ∧
          ‖∑ a ∈ S, v a x‖ ≤ B*(1+(n:ℝ))^d*q^((Q:ℝ)*n) ∧
          ∀ y ∈ close (A*(n+1)+D) x, (∑ a ∈ S, v a y)=(∑ a ∈ S, v a x) := by
  classical
  intro X Λ r d Q A q lab l hq hinj C D M hM
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let L := 2*((A:ℝ)+D)+1
  have hL : 0 < L := by unfold L; positivity
  let B := L^d * max 1 M
  have hmax : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro n S v x close near hl hv hw
  let T := S.filter near
  have hmem (a : Λ) : a ∈ T ↔ a ∈ S ∧ near a := Finset.mem_filter
  let R := A*(n+1)+D
  let I := Finset.Icc (-(R:ℤ)) (R:ℤ)
  have hi : I.card = 2*R+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hbox : T.image lab ⊆ Fintype.piFinset (fun _ : Fin d => I) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr
      (abs_le.mp (hl a ((hmem a).mp ha).2 i))
  have hcard : T.card ≤ (2*R+1)^d := by
    have hh := Finset.card_le_card hbox
    rw [Finset.card_image_of_injective T hinj, Fintype.card_piFinset_const, hi] at hh
    exact hh
  have hbase : 2*(R:ℝ)+1 ≤ L*(1+(n:ℝ)) := by
    unfold L R
    push_cast
    nlinarith [show 0 ≤ (D:ℝ)*n by positivity]
  have hcount : (T.card:ℝ) ≤ L^d*(1+(n:ℝ))^d := by
    have hh : (T.card:ℝ) ≤ (2*(R:ℝ)+1)^d := by exact_mod_cast hcard
    rw [← mul_pow]
    exact hh.trans (pow_le_pow_left₀ (by positivity) hbase d)
  have hsum : (∑ a ∈ S, v a x) = ∑ a ∈ T, v a x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha ht
    exact hv a ha (fun hn => ht ((hmem a).mpr ⟨ha,hn⟩)) x (Set.mem_insert _ _)
  refine ⟨T,hmem,hcount.trans ?_,hsum,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_max_left 1 M)) (by positivity)
  · rw [hsum]
    calc
      _ ≤ ∑ a ∈ T, ‖v a x‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ T, M*q^((Q:ℝ)*n) := Finset.sum_le_sum fun a ha =>
        (hw a ((hmem a).mp ha).1 ((hmem a).mp ha).2).1
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        let u := q^((Q:ℝ)*n)
        have hu : 0 < u := by unfold u; positivity
        refine (mul_le_mul hcount (mul_le_mul_of_nonneg_right (le_max_right 1 M) hu.le)
          (by positivity : 0 ≤ M * u) (by positivity)).trans ?_
        unfold B u
        exact le_of_eq (by ring)
  · intro y hy
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hn : near a
    · exact (hw a ha hn).2 y hy
    · rw [hv a ha hn y (Set.mem_insert_of_mem _ hy), hv a ha hn x (Set.mem_insert _ _)]

end Simple111

namespace Simple111
open MeasureTheory

theorem doubleMass {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (I : Subgroup G) (J : Subgroup I) [Finite (I ⧸ J)] (s : G) (L : Subgroup G)
    (hL : IsOpen (L : Set G)) (hJ : ∀ x : I, x ∈ J ↔ s⁻¹*x.val*s ∈ L) :
    μ (Set.image2 (fun a b:G => a*s*b) (I:Set G) L) =
      (J.index : ENNReal) * μ (L : Set G) := by
  classical
  let : Fintype (I ⧸ J) := Fintype.ofFinite _
  let r (q : I ⧸ J) : I := q.out
  have hr (q : I ⧸ J) : (r q : I ⧸ J) = q := QuotientGroup.out_eq' q
  let C (q : I ⧸ J) := (fun x : G => ((r q).val * s)⁻¹*x) ⁻¹' (L : Set G)
  have hC (q) : MeasurableSet (C q) := (hL.preimage (by fun_prop)).measurableSet
  have hm (q) : μ (C q) = μ (L : Set G) := measure_preimage_mul μ _ _
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro q q' hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    apply hne
    rw [← hr q, ← hr q']
    apply QuotientGroup.eq.mpr
    apply (hJ _).mpr
    change s⁻¹ * ((r q).val⁻¹ * (r q').val) * s ∈ L
    have h : (((r q).val * s)⁻¹*x) * (((r q').val * s)⁻¹*x)⁻¹ ∈ L :=
      L.mul_mem hx (L.inv_mem hx')
    convert h using 1
    group
  have hcover : Set.image2 (fun a b:G => a*s*b) (I:Set G) L = ⋃ q, C q := by
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      let i : I := ⟨a,ha⟩
      let q : I ⧸ J := i
      have hmem : (r q)⁻¹ * i ∈ J := QuotientGroup.eq.mp (hr q)
      have hmul : s⁻¹ * ((r q).val⁻¹*a) * s ∈ L := (hJ _).mp hmem
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      change ((r q).val*s)⁻¹*(a*s*b) ∈ L
      simpa only [mul_inv_rev, mul_assoc] using L.mul_mem hmul hb
    · intro hx
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      exact ⟨(r q).val, (r q).property, ((r q).val*s)⁻¹*x, hq, mul_inv_cancel_left _ _⟩
  rw [hcover, measure_iUnion hdis hC, tsum_fintype, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  simp [hm, nsmul_eq_mul]

theorem partSeven : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (I : Subgroup G)
      (t : G) (J : Subgroup I),
      IsCompact (I:Set G) → IsOpen (I:Set G) →
      (∀ x:I, (x ∈ J ↔ t⁻¹*x.val*t ∈ I)) →
      J.FiniteIndex ∧
      (J.index:ENNReal)*μ ((fun x:I => x.val) '' (J:Set I))=μ (I:Set G) ∧
      μ (Set.image2 (fun a b:G => a*t*b) (I:Set G) I) =
        (J.index:ENNReal)*μ (I:Set G)) := by
  classical
  intro G _ _ _ _ _ _ μ _ I t J hcomp hopen hJ
  have hJo : IsOpen (J : Set I) := by
    have he : (J : Set I) = (fun x : I => t⁻¹ * x.val * t) ⁻¹' (I : Set G) :=
      Set.ext hJ
    rw [he]
    exact hopen.preimage (by fun_prop)
  let : CompactSpace I := isCompact_iff_compactSpace.mp hcomp
  let : Finite (I ⧸ J) := J.quotient_finite_of_isOpen hJo
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_, doubleMass μ I J t I hopen hJ⟩
  let L := J.map I.subtype
  have hL : IsOpen (L : Set G) := hopen.isOpenMap_subtype_val _ hJo
  have hJL (x : I) : x ∈ J ↔ (1:G)⁻¹*x.val*1 ∈ L := by
    rw [inv_one, one_mul, mul_one]
    constructor
    · exact fun h => ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact (show y = x from Subtype.ext hxy) ▸ hy
  have he : Set.image2 (fun a b:G => a*1*b) (I:Set G) L = (I : Set G) := by
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨b, _, rfl⟩, rfl⟩
      simpa using I.mul_mem ha b.property
    · intro hx
      exact ⟨x, hx, 1, L.one_mem, by simp⟩
  have hmass := doubleMass μ I J 1 L hL hJL
  rw [he] at hmass
  exact hmass.symm

end Simple111

namespace Simple111

open MeasureTheory

theorem zeroFromMap {N X : Type} [MeasurableSpace N] [MeasurableSpace X]
    {μ : Measure N} {κ : Measure X} {U : Set N} {f : N → ℂ} {L : X → N}
    {g : X → ℂ} {c : NNReal} (hU : MeasurableSet U) (hf : Measurable f)
    (hzero : (∫ x in U, f x ∂μ) = 0) (hL : Measurable L)
    (hmap : Measure.map L (κ.restrict (L ⁻¹' U)) = c • μ.restrict U)
    (hg : ∀ x, (L x ∈ U → g x = f (L x)) ∧ (L x ∉ U → g x = 0)) :
    (∫ x, g x ∂κ) = 0 := by
  have he : g = (L ⁻¹' U).indicator (fun x => f (L x)) := by
    funext x
    by_cases hx : L x ∈ U
    · rw [Set.indicator_of_mem (show x ∈ L ⁻¹' U from hx)]
      exact (hg x).1 hx
    · rw [Set.indicator_of_notMem (show x ∉ L ⁻¹' U from hx)]
      exact (hg x).2 hx
  rw [he, integral_indicator (hU.preimage hL), ← integral_map_of_stronglyMeasurable hL
    hf.stronglyMeasurable, hmap, integral_smul_nnreal_measure, hzero, smul_zero]

theorem partTwo :
(∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N] (μ : MeasureTheory.Measure N)
      [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (S U : Subgroup N)
      (ν : MeasureTheory.Measure S) [ν.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure ν]
      (f : N → ℂ),
      IsCompact (S:Set N) → IsCompact (U:Set N) → S ≤ U → Continuous f →
      ((∀ x, (∫ y:S, f (x*y.val) ∂ν)=0) ∨
        (Function.support f ⊆ U ∧ (∫ x, f x ∂μ)=0)) →
      (∫ x in (U:Set N), f x ∂μ)=0 ∧
      ∀ (X : Type) [MeasurableSpace X] (κ : MeasureTheory.Measure X)
        (L : X → N) (g : X → ℂ) (c : NNReal),
        Measurable L → MeasureTheory.Measure.map L (κ.restrict (L ⁻¹' (U:Set N))) =
          c • μ.restrict (U:Set N) →
        (∀ x, (L x ∈ U → g x=f (L x)) ∧ (L x ∉ U → g x=0)) →
        (∫ x, g x ∂κ)=0) := by
  classical
  intro N _ _ _ _ _ _ _ _ μ _ _ S U ν _ _ f hS hU hSU hf h
  have hUmeas := hU.measurableSet
  have hzero : (∫ x in (U : Set N), f x ∂μ) = 0 := by
    rcases h with hav | ⟨hsup, h0⟩
    · let : CompactSpace S := isCompact_iff_compactSpace.mp hS
      have hright (y : S) : (∫ x in (U : Set N), f (x*y.val) ∂μ) =
          (∫ x in (U : Set N), f x ∂μ) := by
        have he : (U : Set N).indicator (fun x => f (x*y.val)) =
            fun x => (U : Set N).indicator f (x*y.val) := by
          funext x
          have hm : x*y.val ∈ (U : Set N) ↔ x ∈ (U : Set N) :=
            U.mul_mem_cancel_right (hSU y.property)
          by_cases hx : x ∈ (U : Set N)
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mpr hx)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mp hx)]
        rw [← integral_indicator hUmeas, ← integral_indicator hUmeas, he]
        exact integral_mul_right_eq_self (μ := μ) ((U : Set N).indicator f) y.val
      have hc : Continuous (fun p : N × S => f (p.1 * p.2.val)) :=
        hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
      have hi : Integrable (Function.uncurry (fun x (y : S) => f (x * y.val)))
          ((μ.restrict (U : Set N)).prod ν) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        exact hc.continuousOn.integrableOn_compact (hU.prod isCompact_univ)
      have hs := integral_integral_swap (f := fun x (y : S) => f (x*y.val)) hi
      simp_rw [hav, hright] at hs
      simpa using hs.symm
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by_contra fun hne => hx (hsup hne))]
      exact h0
  refine ⟨hzero, ?_⟩
  intro X _ κ L g c hL hmap hg
  exact zeroFromMap hUmeas hf.measurable hzero hL hmap hg

theorem partThree :
(∀ (r C₁ slack : ℕ) (N X : Type) [MeasurableSpace N] [MeasurableSpace X]
      (μ : MeasureTheory.Measure N) (κ : MeasureTheory.Measure X)
      (U : Set N) (f : N → ℂ),
      MeasurableSet U → Measurable f → MeasureTheory.IntegrableOn f U μ →
      (∫ x in U, f x ∂μ)=0 →
      ∃ C₀ : ℕ, ∀ (n:ℕ) (l:Fin r → ℝ) (g:X → ℂ),
        let R := (n+1)/2+C₁
        (∃ j, (n:ℝ)+C₀<l j) →
        (∀ j, ((2*R+slack:ℕ):ℝ)<l j →
          ∃ (L:X → N) (c:NNReal), Measurable L ∧
            MeasureTheory.Measure.map L (κ.restrict (L ⁻¹' U))=c • μ.restrict U ∧
            (∀ x, (L x ∈ U → g x=f (L x)) ∧ (L x ∉ U → g x=0))) →
        (∫ x, g x ∂κ)=0) := by
  intro r C₁ slack N X _ _ μ κ U f hU hf _ hzero
  refine ⟨1 + 2*C₁ + slack, ?_⟩
  intro n l g R hh hinput
  obtain ⟨j, hj⟩ := hh
  have hnat : 2*R + slack ≤ n + (1 + 2*C₁ + slack) := by
    unfold R
    omega
  have hreal : ((2*R + slack : ℕ) : ℝ) ≤ (n : ℝ) + ((1 + 2*C₁ + slack : ℕ) : ℝ) := by
    exact_mod_cast hnat
  obtain ⟨L, c, hL, hmap, hg⟩ := hinput j (hreal.trans_lt hj)
  exact zeroFromMap hU hf hzero hL hmap hg

end Simple111

namespace Simple111

open MeasureTheory Matrix Set
open scoped ENNReal

-- The diagonal and shear steps follow the product integration argument of
-- Mathlib.MeasureTheory.Measure.Lebesgue.Basic with the given one-dimensional Haar law.
theorem scalePi {F : Type} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {m:ℕ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hsc : ∀ a:F, a≠0 → ∀ U:Set F, MeasurableSet U →
      ν₀ ((fun x => a*x) '' U)=ENNReal.ofReal ‖a‖*ν₀ U)
    (M : Matrix (Fin m) (Fin m) F) (hM : M.det ≠ 0) :
    ENNReal.ofReal ‖M.det‖ • Measure.map (toLin' M) (Measure.pi (fun _:Fin m => ν₀)) =
      Measure.pi (fun _:Fin m => ν₀) := by
  have cont (T : Matrix (Fin m) (Fin m) F) : Measurable (toLin' T) :=
    (LinearMap.continuous_on_pi _).measurable
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    refine (Measure.pi_eq (fun s hs => ?_)).symm
    rw [smul_apply, smul_eq_mul,Measure.map_apply (cont _) (MeasurableSet.univ_pi hs)]
    have he : (toLin' (diagonal D)) ⁻¹' univ.pi s =
        univ.pi (fun i => (D i * ·) ⁻¹' s i) := by
      ext f
      simp [diagonal_toLin']
    have he' (i) : ENNReal.ofReal ‖D i‖ * ν₀ ((D i * ·) ⁻¹' s i) = ν₀ (s i) := by
      have h : D i ≠ 0 := Finset.prod_ne_zero_iff.mp (by rwa [det_diagonal] at hD) i (Finset.mem_univ _)
      have sur : Function.Surjective (fun a => D i * a) := fun b => ⟨(D i)⁻¹*b, mul_inv_cancel_left₀ h b⟩
      rw [← hsc _ h _ (measurable_const_mul _ (hs i)),Set.image_preimage_eq _ sur]
    rw [he,Measure.pi_pi,det_diagonal,norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _),← Finset.prod_mul_distrib]
    simp_rw [he']
  · intro t
    rw [t.det,norm_one,ENNReal.ofReal_one,one_smul]
    refine (Measure.pi_eq (fun s hs => ?_)).symm
    have ht := cont t.toMatrix
    have hset : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
    rw [← Measure.pi_pi (fun _:Fin m => ν₀) s,← lintegral_indicator_one hset,
      ← lintegral_indicator_one hset,lintegral_map (measurable_one.indicator hset) ht]
    refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator hset).comp ht)
      (measurable_one.indicator hset) ?_
    simp_rw [lmarginal_singleton]
    ext x
    cases t with
    | mk i j hij c =>
      simp [transvection, single_mulVec, hij.symm, ← Function.update_add,
        lintegral_add_right_eq_self (μ:=ν₀) (fun z => (univ.pi s).indicator 1 (Function.update x i z))]
  · intro A B _ _ hA hB
    have hb' := congrArg (Measure.map (toLin' A)) hB
    rw [Measure.map_smul _ (cont _).aemeasurable] at hb'
    rw [toLin'_mul,LinearMap.coe_comp,← Measure.map_map (cont _) (cont _),det_mul,norm_mul,
      ENNReal.ofReal_mul (norm_nonneg _),← smul_smul,hb',hA]

end Simple111

namespace Simple111
open MeasureTheory Matrix
open scoped ENNReal

theorem partFive : (∀ (F E X G:Type) [NontriviallyNormedField F] [LocallyCompactSpace F]
      [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
      [NontriviallyNormedField E] [Algebra F E] [MeasurableSpace X] [MeasurableSpace G]
      (m:ℕ) (q c:ℝ) (w:Fin m → ℝ) (z:Fin m → E)
      (T:Matrix (Fin m) (Fin m) F) (P:Matrix (Fin m) (Fin m) E)
      (ν₀:MeasureTheory.Measure F) [ν₀.IsAddHaarMeasure]
      (ν:MeasureTheory.Measure (Fin m → F)) [ν.IsAddHaarMeasure]
      (μ:MeasureTheory.Measure X) [MeasureTheory.SigmaFinite μ]
      (σ:MeasureTheory.Measure G)
      (A:Set X) (B:Set (Fin m → F)) (J:Set G) (chart:X × (Fin m → F) → G),
      let t:=fun x => T.mulVec x
      1<q → 0<c → (∀ a:F, ‖algebraMap F E a‖=‖a‖) →
      (∀ a:F, a≠0 → ∀ U:Set F, MeasurableSet U →
        ν₀ ((fun x => a*x) '' U)=ENNReal.ofReal ‖a‖*ν₀ U) →
      P.det≠0 → T.map (algebraMap F E)*P=P*Matrix.diagonal z →
      (∀ i, ‖z i‖=q^(-w i)) →
      MeasurableSet A → IsCompact B → IsOpen B → t '' B ⊆ B →
      chart '' (A ×ˢ (t '' B)) ⊆ J →
      (∀ S:Set (X × (Fin m → F)), MeasurableSet S → S ⊆ A ×ˢ B →
        ENNReal.ofReal c*(μ.prod ν) S ≤ σ (chart '' S)) →
      ‖T.det‖=q^(-(∑ i, w i)) ∧
      ν (t '' B)=ENNReal.ofReal (q^(-(∑ i, w i)))*ν B ∧
      ENNReal.ofReal c*μ A*ν B*ENNReal.ofReal (q^(-(∑ i,w i))) ≤ σ J) := by
  classical
  intro F E X G _ _ _ _ _ _ _ _ _ m q c w z T P ν₀ _ ν _ μ _ σ A B J chart t
    hq _ hn hsc hP hsim hz hA hB _ hTB hsub hl
  have qp : 0 < q := zero_lt_one.trans hq
  have hdet : algebraMap F E T.det = ∏ i, z i := by
    have h := congrArg Matrix.det hsim
    rw [det_mul, det_mul, det_diagonal, mul_comm P.det] at h
    rw [RingHom.map_det]
    exact mul_right_cancel₀ hP h
  have hd : ‖T.det‖ = q^(-(∑ i,w i)) := by
    rw [← hn,hdet,norm_prod, ← Finset.sum_neg_distrib,Real.rpow_sum_of_pos qp]
    simp_rw [hz]
  have hne : T.det ≠ 0 := norm_pos_iff.mp (by rw [hd]; positivity)
  have hinj : Function.Injective t := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hne))
  have ht : Continuous t := (toLin' T).continuous_on_pi
  have htb : MeasurableSet (t '' B) := (hB.image ht).measurableSet
  have hmap : ENNReal.ofReal ‖T.det‖ • Measure.map t ν = ν := by
    let V := Measure.pi (fun _:Fin m => ν₀)
    have hs : ENNReal.ofReal ‖T.det‖ • Measure.map t V = V := scalePi ν₀ hsc T hne
    rw [Measure.isAddLeftInvariant_eq_smul ν V,Measure.map_smul _ ht.aemeasurable,smul_comm,hs]
  have hvol : ν (t '' B) = ENNReal.ofReal (q^(-(∑ i,w i))) * ν B := by
    have h := congrArg (fun m : Measure (Fin m → F) => m (t '' B)) hmap
    rw [smul_apply,smul_eq_mul,Measure.map_apply ht.measurable htb,Set.preimage_image_eq _ hinj,hd] at h
    exact h.symm
  refine ⟨hd,hvol,?_⟩
  have hm := hl (A ×ˢ (t '' B)) (hA.prod htb) (Set.prod_mono Set.Subset.rfl hTB)
  rw [Measure.prod_prod,hvol] at hm
  exact le_trans (by apply le_of_eq; ac_rfl) (hm.trans (measure_mono hsub))

end Simple111

open Simple111

theorem Conjectures.EdgePublic.HcSimpleRootCutoffAndPointwiseGrowth : (by
  classical
  exact ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] (N : Subgroup G) (S : Subgroup N) (P K : Set G)
      (C : Set N) (U : ℕ → Subgroup N),
      IsClosed (N:Set G) → IsCompact (S:Set N) → IsCompact P → IsCompact K → IsCompact C →
      Monotone U → (∀ i, IsOpen (U i:Set N) ∧ IsCompact (U i:Set N)) →
      (∀ y, ∃ i, y ∈ U i) →
      ∃ i, S ≤ U i ∧ C ⊆ U i ∧ ∀ p ∈ P, ∀ y:N, p*y.val ∈ K → y ∈ U i) ∧
    (∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
      [MeasurableSpace N] [BorelSpace N] (μ : MeasureTheory.Measure N)
      [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (S U : Subgroup N)
      (ν : MeasureTheory.Measure S) [ν.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure ν]
      (f : N → ℂ),
      IsCompact (S:Set N) → IsCompact (U:Set N) → S ≤ U → Continuous f →
      ((∀ x, (∫ y:S, f (x*y.val) ∂ν)=0) ∨
        (Function.support f ⊆ U ∧ (∫ x, f x ∂μ)=0)) →
      (∫ x in (U:Set N), f x ∂μ)=0 ∧
      ∀ (X : Type) [MeasurableSpace X] (κ : MeasureTheory.Measure X)
        (L : X → N) (g : X → ℂ) (c : NNReal),
        Measurable L → MeasureTheory.Measure.map L (κ.restrict (L ⁻¹' (U:Set N))) =
          c • μ.restrict (U:Set N) →
        (∀ x, (L x ∈ U → g x=f (L x)) ∧ (L x ∉ U → g x=0)) →
        (∫ x, g x ∂κ)=0) ∧
    (∀ (r C₁ slack : ℕ) (N X : Type) [MeasurableSpace N] [MeasurableSpace X]
      (μ : MeasureTheory.Measure N) (κ : MeasureTheory.Measure X)
      (U : Set N) (f : N → ℂ),
      MeasurableSet U → Measurable f → MeasureTheory.IntegrableOn f U μ →
      (∫ x in U, f x ∂μ)=0 →
      ∃ C₀ : ℕ, ∀ (n:ℕ) (l:Fin r → ℝ) (g:X → ℂ),
        let R := (n+1)/2+C₁
        (∃ j, (n:ℝ)+C₀<l j) →
        (∀ j, ((2*R+slack:ℕ):ℝ)<l j →
          ∃ (L:X → N) (c:NNReal), Measurable L ∧
            MeasureTheory.Measure.map L (κ.restrict (L ⁻¹' U))=c • μ.restrict U ∧
            (∀ x, (L x ∈ U → g x=f (L x)) ∧ (L x ∉ U → g x=0))) →
        (∫ x, g x ∂κ)=0) ∧
    (∀ (G : Type) [Group G] (I A M B : Subgroup G) (t : G),
      (∀ a ∈ A, ∀ m ∈ M, ∀ b ∈ B, a*m*b ∈ I) →
      (∀ a ∈ A, t⁻¹*a*t ∈ A) → (∀ m ∈ M, t*m=m*t) → (∀ b ∈ B, t*b*t⁻¹ ∈ B) →
      ∀ a ∈ A, ∀ m ∈ M, ∀ b ∈ B, let h := a*m*(t*b*t⁻¹)
        h ∈ I ∧ t⁻¹*h*t ∈ I) ∧
    (∀ (F E X G:Type) [NontriviallyNormedField F] [LocallyCompactSpace F]
      [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
      [NontriviallyNormedField E] [Algebra F E] [MeasurableSpace X] [MeasurableSpace G]
      (m:ℕ) (q c:ℝ) (w:Fin m → ℝ) (z:Fin m → E)
      (T:Matrix (Fin m) (Fin m) F) (P:Matrix (Fin m) (Fin m) E)
      (ν₀:MeasureTheory.Measure F) [ν₀.IsAddHaarMeasure]
      (ν:MeasureTheory.Measure (Fin m → F)) [ν.IsAddHaarMeasure]
      (μ:MeasureTheory.Measure X) [MeasureTheory.SigmaFinite μ]
      (σ:MeasureTheory.Measure G)
      (A:Set X) (B:Set (Fin m → F)) (J:Set G) (chart:X × (Fin m → F) → G),
      let t:=fun x => T.mulVec x
      1<q → 0<c → (∀ a:F, ‖algebraMap F E a‖=‖a‖) →
      (∀ a:F, a≠0 → ∀ U:Set F, MeasurableSet U →
        ν₀ ((fun x => a*x) '' U)=ENNReal.ofReal ‖a‖*ν₀ U) →
      P.det≠0 → T.map (algebraMap F E)*P=P*Matrix.diagonal z →
      (∀ i, ‖z i‖=q^(-w i)) →
      MeasurableSet A → IsCompact B → IsOpen B → t '' B ⊆ B →
      chart '' (A ×ˢ (t '' B)) ⊆ J →
      (∀ S:Set (X × (Fin m → F)), MeasurableSet S → S ⊆ A ×ˢ B →
        ENNReal.ofReal c*(μ.prod ν) S ≤ σ (chart '' S)) →
      ‖T.det‖=q^(-(∑ i, w i)) ∧
      ν (t '' B)=ENNReal.ofReal (q^(-(∑ i, w i)))*ν B ∧
      ENNReal.ofReal c*μ A*ν B*ENNReal.ofReal (q^(-(∑ i,w i))) ≤ σ J) ∧
    (∀ (r m : ℕ) (q C c V : ℝ) (b : Fin m → Fin r → ℕ),
      let Q := ∑ i, ∑ j, b i j
      1 < q → 0 ≤ C → 0 < c → 0 < V →
      ∃ A : ℝ, 0<A ∧ ∀ (n : ℕ) (l : Fin r → ℝ) (idx : ℕ) (vol : ℝ),
        (∀ j, 0 ≤ l j ∧ l j ≤ (n:ℝ)+C) →
        let s := ∑ i, ∑ j, (b i j:ℝ)*l j
        c*q^(-s) ≤ vol → (idx:ℝ)*vol=V →
        s ≤ Q*((n:ℝ)+C) ∧ (idx:ℝ) ≤ (V/c)*q^s ∧ (idx:ℝ) ≤ A*q^((Q:ℝ)*n)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (I : Subgroup G)
      (t : G) (J : Subgroup I),
      IsCompact (I:Set G) → IsOpen (I:Set G) →
      (∀ x:I, (x ∈ J ↔ t⁻¹*x.val*t ∈ I)) →
      J.FiniteIndex ∧
      (J.index:ENNReal)*μ ((fun x:I => x.val) '' (J:Set I))=μ (I:Set G) ∧
      μ (Set.image2 (fun a b:G => a*t*b) (I:Set G) I) =
        (J.index:ENNReal)*μ (I:Set G)) ∧
    ∀ (X Λ : Type) (r d Q A : ℕ) (q : ℝ)
      (lab : Λ → Fin d → ℤ) (l : Λ → Fin r → ℝ),
      1<q → Function.Injective lab →
      ∀ (C D : ℕ) (M : ℝ), 0<M →
      ∃ B : ℝ, 0<B ∧ ∀ (n : ℕ) (S : Finset Λ) (v : Λ → X → ℂ)
        (x : X) (close : ℕ → X → Set X),
        let near := fun a => ∀ j, l a j ≤ (n:ℝ)+C
        (∀ a, near a → ∀ i, |lab a i| ≤ ((A*(n+1)+D:ℕ):ℤ)) →
        (∀ a ∈ S, ¬ near a → ∀ y ∈ insert x (close (A*(n+1)+D) x), v a y=0) →
        (∀ a ∈ S, near a → ‖v a x‖ ≤ M*q^((Q:ℝ)*n) ∧
          ∀ y ∈ close (A*(n+1)+D) x, v a y=v a x) →
        ∃ T : Finset Λ, (∀ a, (a ∈ T ↔ a ∈ S ∧ near a)) ∧
          (T.card:ℝ) ≤ B*(1+(n:ℝ))^d ∧ (∑ a ∈ S, v a x)=(∑ a ∈ T, v a x) ∧
          ‖∑ a ∈ S, v a x‖ ≤ B*(1+(n:ℝ))^d*q^((Q:ℝ)*n) ∧
          ∀ y ∈ close (A*(n+1)+D) x, (∑ a ∈ S, v a y)=(∑ a ∈ S, v a x))) := by
  exact ⟨partOne,partTwo,partThree,partFour,partFive,partSix,partSeven,partEight⟩
