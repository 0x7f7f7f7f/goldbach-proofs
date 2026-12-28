import Mathlib
open MeasureTheory Filter Topology
open scoped ENNReal
namespace EH85

lemma uniform {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → Z} (hf : IsLocallyConstant f) {K : Set Y} (hk : IsCompact K) (x : X) :
    ∀ᶠ t in 𝓝 x, ∀ y ∈ K, f (t,y) = f (x,y) := by
  have ho : IsOpen {p : X × Y | f p = f (x,p.2)} :=
    (hf.prodMk (hf.comp_continuous (continuous_const.prodMk continuous_snd)))
      {p | p.1 = p.2}
  obtain ⟨U,T,hu,_,hx,ht,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hk ho (by
      rintro ⟨t,y⟩ ⟨ht,_⟩
      obtain rfl : t = x := ht
      rfl)
  exact (hu.eventually_mem (hx rfl)).mono fun t ht' y hy =>
    h (show (t,y) ∈ U ×ˢ T from ⟨ht',ht hy⟩)

lemma quad {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Y} (hf : IsLocallyConstant f) :
    ∃ (n : ℕ) (p : Fin n → X) (c : Fin n → ℂ), ∀ g : X → ℂ,
      (∀ x y, f x = f y → g x = g y) → (∫ x, g x ∂μ) = ∑ i, c i * g (p i) := by
  classical
  let := hf.range_finite.fintype
  let e := (Fintype.equivFin (Set.range f)).symm
  choose p hp using fun i => (e i).property
  let s := fun i => {x | f x = (e i).val}
  have ms (i) : MeasurableSet (s i) := (hf.isOpen_fiber _).measurableSet
  refine ⟨_,p,fun i => μ.real (s i),fun g hg => ?_⟩
  have eq : g = fun x => ∑ i, (s i).indicator (fun _ => g (p i)) x := by
    ext1 x
    obtain ⟨i,hi⟩ := e.surjective ⟨f x,x,rfl⟩
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (show x ∈ s i by simp [s,hi])]
      exact hg _ _ (by rw [hp,hi])
    · intro j _ hj
      apply Set.indicator_of_notMem
      exact fun h => hj (e.injective (hi.symm ▸ (Subtype.ext (Eq.symm (show f x = (e j).val from h)) : e j = (⟨f x,x,rfl⟩ : Set.range f))))
    · simp
  conv_lhs => rw [eq]
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (ms i))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_indicator_const _ (ms i), Complex.real_smul]

lemma testLC {V : Type} [AddCommGroup V] [TopologicalSpace V]
    {χ : V → AddChar V ℂ} {K : Set V} (hk : IsCompact K)
    (hc : IsLocallyConstant (fun z : V × V => χ z.1 z.2))
    {b : V → ℂ} (hb : Function.support b ⊆ K) :
    IsLocallyConstant (fun x z : V => b z * χ z x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [uniform (hc.comp_continuous continuous_swap) hk x] with t ht
  funext z
  by_cases h : b z = 0
  · simp [h]
  exact congrArg (b z * ·) (ht z (hb h))


set_option maxHeartbeats 12000000 in
lemma part0 : (∀ (a b c : ℕ) (w : Fin c → (Fin a → ℝ) →ₗ[ℝ] ℝ)
      (e : Fin b → Fin a → ℝ) (s : Fin b → ℕ)
      (Y : Fin b → Fin a → ℝ) (h : (Fin a → ℝ) → ℝ) (C : ℝ),
      let Q := fun x => ∑ j, (w j x)^2
      let ip := fun x y => ∑ j, w j x * w j y
      0 ≤ C → (∀ i, 0 < Q (e i) ∧ 0 < s i) →
      (∀ x, |h x-Q x| ≤ C) →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        ∀ i lam, L * Q (e i) ≤ ip lam (e i) →
        h (Y i-lam+(s i : ℝ) • e i) < h (Y i-lam) ∧
    ∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
      (χ : V → AddChar V ℂ) (K : Set V) (N : AddSubgroup V)
      (ball : (Fin a → ℝ) → Set V) (grid : Set (Fin a → ℝ)),
      IsCompact K →
      IsLocallyConstant (fun z : V × V => χ z.1 z.2) →
      Y i-lam ∈ grid → Y i-lam+(s i : ℝ) • e i ∈ grid →
      K ⊆ ball (Y i-lam) →
      (∀ z ∈ K, ∀ y ∈ grid, h y < h (Y i-lam) → z ∉ ball y) →
      (∀ z ∈ K, (∀ u : N, χ z u.val = 1) →
        z ∈ ball (Y i-lam+(s i : ℝ) • e i)) →
      (∀ S : Finset N, ∃ U : AddSubgroup N,
        IsOpen (U : Set N) ∧ IsCompact (U : Set N) ∧ ↑S ⊆ (U : Set N)) →
      ∃ U : AddSubgroup N,
        IsOpen (U : Set N) ∧ IsCompact (U : Set N) ∧
        (∀ z ∈ K, ∃ u : U, χ z u.val.val ≠ 1) ∧
        ∀ (μ : MeasureTheory.Measure U) [μ.IsAddHaarMeasure]
          [MeasureTheory.IsProbabilityMeasure μ] (b : V → ℂ),
          Function.support b ⊆ K →
          let test := fun x z : V => b z * χ z x
          let S := Submodule.span ℂ (Set.range test)
          ∀ W : S →ₗ[ℂ] ℂ,
          ∀ x : V, (∫ u : U,
            W ⟨test (x+u.val.val), Submodule.subset_span ⟨x+u.val.val,rfl⟩⟩ ∂μ) = 0) := by
  classical
  intro a b c w e s Y h C Q ip hC he hh
  let r := fun i => (2*C + 2*(s i : ℝ)*ip (Y i) (e i) + (s i : ℝ)^2*Q (e i)) /
    (2*(s i : ℝ)*Q (e i))
  obtain ⟨M,hM⟩ := (Set.finite_range r).bddAbove
  refine ⟨max 0 M + 1, by positivity, fun L hL i l hl => ?_⟩
  have hs : 0 < (s i : ℝ) := by exact_mod_cast (he i).2
  have hr : r i < L := lt_of_le_of_lt (hM (Set.mem_range_self i))
    (by linarith [le_max_right (0:ℝ) M])
  have h1 := (div_lt_iff₀ (mul_pos (by positivity) (he i).1)).mp hr
  have exp : Q (Y i-l+(s i : ℝ) • e i) =
      Q (Y i-l) + 2*(s i : ℝ)*ip (Y i) (e i) -
      2*(s i : ℝ)*ip l (e i) + (s i : ℝ)^2*Q (e i) := by
    simp only [Q,ip, map_add,map_sub,map_smul,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd : h (Y i-l+(s i : ℝ) • e i) < h (Y i-l) := by
    linarith only [exp,h1,mul_le_mul_of_nonneg_left hl hs.le,
      (abs_le.mp (hh (Y i-l))).1,(abs_le.mp (hh (Y i-l+(s i : ℝ) • e i))).2]
  refine ⟨hd,?_⟩
  intro V _ _ _ _ _ _ χ K N ball grid hk hc _ hg _ hmin hann hen
  let O := fun u : N => {z | χ z u.val ≠ 1}
  have ho (u) : IsOpen (O u) :=
    (hc.comp_continuous (continuous_id.prodMk (continuous_const (y := u.val)))) {v | v ≠ 1}
  obtain ⟨F,hF⟩ := hk.elim_finite_subcover O ho (by
    intro z hz
    by_contra h
    exact hmin z hz _ hg hd (hann z hz fun u => by
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨u,hn⟩)))
  obtain ⟨U,hu,ku,sub⟩ := hen F
  have witness (z) (hz : z ∈ K) : ∃ u : U, χ z u.val.val ≠ 1 := by
    obtain ⟨u,hu'⟩ := Set.mem_iUnion.mp (hF hz)
    obtain ⟨hfu,hn⟩ := Set.mem_iUnion.mp hu'
    exact ⟨⟨u,sub hfu⟩,hn⟩
  refine ⟨U,hu,ku,witness,?_⟩
  intro μ _ _ b' hb test S W x
  let : CompactSpace U := isCompact_iff_compactSpace.mp ku
  let g := fun u : U => x+u.val.val
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨n,p,c',hq⟩ := quad μ ((testLC hk hc hb).comp_continuous cg)
  let t : U → S := fun u => ⟨test (g u),Submodule.subset_span ⟨g u,rfl⟩⟩
  change (∫ u, W (t u) ∂μ) = 0
  rw [hq _ (fun u v h => congrArg W (Subtype.ext h))]
  suffices H : ∑ i, c' i • t (p i) = 0 by
    simpa [map_sum] using congrArg W H
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Submodule.coe_zero,Pi.zero_apply]
  let f := fun u => test (g u) z
  change ∑ i, c' i * f (p i) = 0
  rw [← hq f (fun u v h => congrFun h z)]
  by_cases hz : b' z = 0
  · simp [f,test,hz]
  obtain ⟨a',ha⟩ := witness z (hb hz)
  have eq (u : U) : f (a'+u) = χ z a'.val.val * f u := by
    change b' z * χ z (x+(a'.val.val+u.val.val)) = _ * (b' z * χ z (x+u.val.val))
    simp only [AddChar.map_add_eq_mul]
    ring
  have ht := integral_add_left_eq_self (μ := μ) f a'
  simp_rw [eq] at ht
  rw [integral_const_mul] at ht
  exact (mul_eq_zero.mp (show (χ z a'.val.val - 1) * (∫ u, f u ∂μ) = 0 by
    rw [sub_mul,ht,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ha)


set_option maxHeartbeats 12000000 in
lemma part1 : (∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
      (Ppos P : AddSubgroup V) (N : AddSubgroup Ppos) (τ : V → ℂ),
      IsOpen (N : Set Ppos) → IsCompact (N : Set Ppos) →
      IsLocallyConstant τ →
      (∀ x u, u ∈ P → τ (x+u) = τ x) →
      (∀ (ν : MeasureTheory.Measure N) [ν.IsAddHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure ν], ∀ x,
        (∫ u : N, τ (x+u.val.val) ∂ν) = 0) →
      (∀ K : Set Ppos, IsCompact K → ∃ U : AddSubgroup Ppos,
        IsOpen (U : Set Ppos) ∧ IsCompact (U : Set Ppos) ∧ K ⊆ U) →
      ∀ K : Set Ppos, IsCompact K →
      ∃ U : AddSubgroup Ppos, IsOpen (U : Set Ppos) ∧ IsCompact (U : Set Ppos) ∧
        K ⊆ U ∧ N ≤ U ∧
        ∀ (ν : MeasureTheory.Measure U) [ν.IsAddHaarMeasure]
          [MeasureTheory.IsProbabilityMeasure ν],
          (∀ x, (∫ u : U, τ (x+u.val.val) ∂ν) = 0) ∧
          ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (φ : X → U) (err : X → V) (x : V),
            MeasureTheory.MeasurePreserving φ μ ν →
            (∀ z, err z ∈ P) →
            MeasureTheory.Integrable (fun z => τ (x+(φ z).val.val+err z)) μ ∧
            (∫ z, τ (x+(φ z).val.val+err z) ∂μ) = 0) := by
  classical
  intro V _ _ _ _ _ _ B P N τ _ kn ht per avg enlarge K hk
  obtain ⟨U,op,ku,sub⟩ := enlarge _ (hk.union kn)
  have inc : N ≤ U := fun _ h => sub (Or.inr h)
  refine ⟨U,op,ku,fun _ h => sub (Or.inl h),inc,?_⟩
  intro ν _ _
  let : CompactSpace U := isCompact_iff_compactSpace.mp ku
  let : CompactSpace N := isCompact_iff_compactSpace.mp kn
  let ρ : Measure N := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure ρ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  have ct (x : V) : Continuous (fun u : U => τ (x+u.val.val)) :=
    ht.continuous.comp (by fun_prop : Continuous (fun u : U => x+u.val.val))
  have zero (x : V) : (∫ u : U, τ (x+u.val.val) ∂ν) = 0 := by
    let F := fun p : N × U => τ (x+p.2.val.val+p.1.val.val)
    have lc : IsLocallyConstant F := ht.comp_continuous
      (by fun_prop : Continuous (fun p : N × U => x+p.2.val.val+p.1.val.val))
    have h : IsLocallyConstant (fun v : N => fun u : U => F (v,u)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
      filter_upwards [uniform lc isCompact_univ v] with t ht'
      exact funext fun u => ht' u trivial
    obtain ⟨n,p,c,hq⟩ := quad ρ h
    have one := hq (fun _ => 1) (fun _ _ _ => rfl)
    simp at one
    have eq (u : U) : ∑ i, c i * F (p i,u) = 0 := by
      rw [← hq (fun v => F (v,u)) (fun _ _ he => congrFun he u)]
      exact avg ρ (x+u.val.val)
    have trans (v : N) : (∫ u : U, F (v,u) ∂ν) = ∫ u : U, τ (x+u.val.val) ∂ν := by
      refine Eq.trans ?_ (integral_add_left_eq_self (μ := ν)
        (fun u : U => τ (x+u.val.val)) (⟨v.val,inc v.property⟩ : U))
      apply integral_congr_ae
      filter_upwards with u
      change τ (x+u.val.val+v.val.val) = τ (x+(v.val.val+u.val.val))
      rw [add_assoc,add_comm u.val.val]
    have ci (i) : Continuous (fun u : U => c i * F (p i,u)) :=
      continuous_const.mul (lc.continuous.comp (continuous_const.prodMk continuous_id))
    have H : (∫ u : U, ∑ i, c i * F (p i,u) ∂ν) = 0 := by simp [eq]
    rw [integral_finsetSum _ (fun i _ => (ci i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at H
    simp_rw [integral_const_mul,trans] at H
    rwa [← Finset.sum_mul,← one,one_mul] at H
  refine ⟨zero,?_⟩
  intro X _ μ φ err x hp he
  simp_rw [fun z => per (x+(φ z).val.val) (err z) (he z)]
  refine ⟨hp.integrable_comp_of_integrable ((ct x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),?_⟩
  rw [← integral_map hp.measurable.aemeasurable (ct x).aestronglyMeasurable,hp.map_eq]
  exact zero x


set_option maxHeartbeats 12000000 in
lemma part3 : (∀ a : ℕ,
      2 * (Finset.univ.filter (fun ij : Fin a × Fin a => ij.1 < ij.2)).card = a*(a-1) ∧
      6 * (∑ ij ∈ Finset.univ.filter (fun ij : Fin a × Fin a => ij.1 < ij.2),
        (ij.2.val-ij.1.val)) = a*(a*a-1)) := by
  classical
  intro a
  have step (n : ℕ) (f : ℕ → ℕ) :
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin (n+1) × Fin (n+1) => ij.1 < ij.2),
        f (ij.2.val-ij.1.val)) =
      (∑ j : Fin n, f (j.val+1)) +
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
        f (ij.2.val-ij.1.val) := by
    simp only [Finset.sum_filter,Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false,↓reduceIte,Fin.succ_pos,Fin.val_succ,Fin.val_zero,Nat.sub_zero,zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp
  induction a with
  | zero => simp
  | succ n ih =>
    have hc := step n (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hc
    rw [hc, step n (fun x => x)]
    have hs : (∑ j : Fin n, (j.val+1))*2 = n*(n-1)+n*2 := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one,add_mul,← Finset.sum_range_id_mul_two,Fin.sum_univ_eq_sum_range (fun x : ℕ => x)]
    constructor
    · rw [mul_add,ih.1]
      cases n <;> simp; ring
    · rw [mul_add,ih.2]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel] at hs
        rw [show (n+1)*(n+1)-1 = n*n+2*n by rw [show (n+1)*(n+1)=n*n+2*n+1 by ring]; omega,
          show (n+1+1)*(n+1+1)-1 = (n+1)*(n+1)+2*(n+1) by
            rw [show (n+1+1)*(n+1+1)=(n+1)*(n+1)+2*(n+1)+1 by ring]; omega]
        linarith


set_option maxHeartbeats 12000000 in
lemma part4 : (∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] (χ : V → AddChar V ℂ)
      (K : Set V),
      IsCompact K → IsLocallyConstant (fun z : V × V => χ z.1 z.2) →
      let test := fun x : V => K.indicator (fun z => χ z x)
      let S := Submodule.span ℂ (Set.range test)
      ∀ W : S →ₗ[ℂ] ℂ,
      let Fourier := fun x : V => W ⟨test x, Submodule.subset_span ⟨x,rfl⟩⟩
      IsLocallyConstant Fourier ∧ ∀ C : Set V, IsCompact C →
        ∃ M : ℝ, ∀ x ∈ C, ‖Fourier x‖ ≤ M) := by
  classical
  intro V _ _ _ _ χ K hk hc test S W Fourier
  have h : IsLocallyConstant Fourier := by
    have ht : IsLocallyConstant test := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      filter_upwards [uniform (hc.comp_continuous continuous_swap) hk x] with t ht
      funext z
      by_cases hz : z ∈ K
      · simp only [test,Set.indicator_of_mem hz]
        exact ht z hz
      simp [test,hz]
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ht x] with y hy
    exact congrArg W (Subtype.ext hy)
  refine ⟨h,fun C hC => ?_⟩
  obtain ⟨M,hM⟩ := (hC.image h.continuous.norm).bddAbove
  exact ⟨M,fun x hx => hM ⟨x,hx,rfl⟩⟩



set_option maxHeartbeats 1800000 in
lemma geom {q p t : ℝ} (hq : 1 < q) (ht : t < 0) :
    Summable (fun n : ℕ => (1+(n:ℝ))^p * q^(t*n)) := by
  have h : 0 < q := by linarith
  let r := q^t
  have hr : 0 < r := by unfold r; positivity
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hr]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq ht
  obtain ⟨k,hk⟩ := exists_nat_gt p
  have H : Summable (fun n : ℕ => ((n+1 : ℕ):ℝ)^k*r^(n+1)) := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k hr')
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (H.div_const r)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hr.ne']
  rw [Real.rpow_mul_natCast h.le,add_comm (1:ℝ)]
  exact mul_le_mul_of_nonneg_right (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) hk.le) (by positivity)

set_option maxHeartbeats 1800000 in
lemma series {p q t B : ℝ} (hp : 0 ≤ p) (hq : 1 < q) (ht : t < 0) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, (∑' j : ℕ, ENNReal.ofReal (B*(1+((n+j:ℕ):ℝ))^p*q^(t*((n+j:ℕ):ℝ)))) ≤
        ENNReal.ofReal (C*(1+(n:ℝ))^p*q^(t*n))) ∧
      Tendsto (fun n : ℕ => ENNReal.ofReal (C*(1+(n:ℝ))^p*q^(t*n))) atTop (𝓝 0) := by
  have h : 0 < q := by linarith
  let g := fun n : ℕ => (1+(n:ℝ))^p*q^(t*n)
  have sg : Summable g := geom hq ht
  have pg (n) : 0 < g n := by unfold g; positivity
  let C := B * (∑' j, g j)
  have pc : 0 < C := mul_pos hb (sg.tsum_pos (fun i => (pg i).le) 0 (pg 0))
  refine ⟨C,pc,fun n => ?_,?_⟩
  · calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((B*g n)*g j) := by
        apply tsum_le_tsum
        intro j
        apply ENNReal.ofReal_le_ofReal
        unfold g
        rw [Nat.cast_add,mul_add t,Real.rpow_add h]
        have e := Real.rpow_le_rpow (by positivity : 0 ≤ 1+((n:ℝ)+j))
          (show 1+((n:ℝ)+j) ≤ (1+n:ℝ)*(1+(j:ℝ)) by linarith [show 0 ≤ (n:ℝ)*j by positivity]) hp
        rw [Real.mul_rpow (by positivity) (by positivity)] at e
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hb.le)
          (by positivity)) (by right; ring)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (mul_pos (mul_pos hb (pg n)) (pg j)).le)
          (sg.mul_left _),tsum_mul_left]
        congr 1
        unfold C g
        ring
  · have H := (sg.mul_left C).tendsto_atTop_zero
    simpa only [g,← mul_assoc,ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal H)


lemma sumBound {V : Type} [MeasurableSpace V] {μ : Measure V} {s : Set V}
    (hs : MeasurableSet s) {n : ℕ} (f : Fin n → V → ℂ) (M : ℝ)
    (hm : ∀ i, Measurable (f i)) (_hp : 0 ≤ M)
    (hi : ∀ i, (∫⁻ x in s, ENNReal.ofReal ‖f i x‖ ∂μ) ≤ ENNReal.ofReal M) :
    (∫⁻ x in s, ENNReal.ofReal ‖∑ i, f i x‖ ∂μ) ≤ ENNReal.ofReal (n*M) := by
  calc
    _ ≤ ∫⁻ x in s, ∑ i, ENNReal.ofReal ‖f i x‖ ∂μ := by
      apply setLIntegral_mono' hs
      intro x _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal M := by
      rw [lintegral_finsetSum _ (fun i _ => (hm i).norm.ennreal_ofReal)]
      exact Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [ENNReal.ofReal_mul]

lemma interp {V : Type} [MeasurableSpace V] {μ : Measure V} {s : Set V}
    (hs : MeasurableSet s) {f : V → ℂ} {M R ε w : ℝ}
    (he : 0 ≤ ε) (hw : 0 ≤ w)
    (hi : (∫⁻ x in s, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal R)
    (hu : ∀ x ∈ s, ‖f x‖ ≤ M) {weight : V → ℝ} (hw' : ∀ x ∈ s, weight x = w) :
    (∫⁻ x in s, ENNReal.ofReal (‖f x‖^(1+ε)*weight x) ∂μ) ≤
      ENNReal.ofReal ((M^ε*w)*R) := by
  by_cases em : s.Nonempty
  · obtain ⟨z,hz⟩ := em
    have hm := (norm_nonneg _).trans (hu z hz)
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hs
    intro x hx
    rw [← ENNReal.ofReal_mul (by positivity), hw' x hx,
      Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) he,Real.rpow_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc,mul_comm ‖f x‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hu x hx) he) hw) (norm_nonneg _)
  · simp [Set.not_nonempty_iff_eq_empty.mp em]


lemma calcPower {B q : ℝ} (hb : 0 < B) (hq : 0 < q)
    (ε δ : ℝ) (D Q d n : ℕ) :
    ((B*(1+(n:ℝ))^d*q^((Q:ℝ)*n))^ε*q^(δ*n))*(B*(1+(n:ℝ))^d*q^(-(n:ℝ)/D)) =
    (B^ε*B)*(1+(n:ℝ))^((d:ℝ)*(1+ε))*q^(-((1:ℝ)/D-δ-(Q:ℝ)*ε)*n) := by
  have e : -((1:ℝ)/D-δ-(Q:ℝ)*ε)*n =
      ((Q:ℝ)*n)*ε+δ*n+(-(n:ℝ)/D) := by simp only [div_eq_mul_inv]; ring
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hb.le (by positivity),
    ← Real.rpow_natCast (1+(n:ℝ)) d,← Real.rpow_mul hq.le,
    ← Real.rpow_mul (by positivity), e, Real.rpow_add hq,Real.rpow_add hq,
    mul_add (d:ℝ),mul_one,Real.rpow_add (by positivity)]
  ring


set_option maxHeartbeats 12000000 in
lemma part2 : (∀ (V : Type) [MeasurableSpace V] (μ : MeasureTheory.Measure V)
      (depth : V → WithTop ℕ) (T : ℕ → V → ℂ) (Tlim : V → ℂ)
      (q : ℝ) (rank d : ℕ) (Φ : Finset (Fin rank → ℕ)) (A : ℝ)
      (m : ℕ → ℕ → ℕ) (v : (H n : ℕ) → Fin (m H n) → ℕ)
      (volume : (H n : ℕ) → Fin (m H n) → ℝ)
      (f : (H n : ℕ) → (i : Fin (m H n)) → Fin (v H n i) → V → ℂ),
      let D := 2*Φ.card
      let Q := ∑ β ∈ Φ, ∑ j, β j
      letI : MeasurableSpace (WithTop ℕ) := ⊤
      let shell := fun n : ℕ => {x | depth x = n}
      let tail := fun n : ℕ => {x | depth x ≠ ⊤ ∧ (n : WithTop ℕ) ≤ depth x}
      let weight := fun δ x => if h : depth x = ⊤ then (0 : ℝ)
        else q ^ (δ * ((depth x).untop h : ℝ))
      1 < q → Φ.Nonempty → (∀ β ∈ Φ, 0 < ∑ j, β j) → 0 < A →
      Measurable depth → (∀ H, Measurable (T H)) → Measurable Tlim →
      (∀ H n, (m H n : ℝ) ≤ A*(1+(n : ℝ))^d) →
      (∀ H n i, 0 < volume H n i ∧
        (v H n i : ℝ)*volume H n i ≤ A ∧
        1 ≤ A*q^((Q : ℝ)*n)*volume H n i) →
      (∀ H n i j, Measurable (f H n i j) ∧
        (∀ x ∈ shell n, ‖f H n i j x‖ ≤ A) ∧
        (∫⁻ x in shell n, ENNReal.ofReal ‖f H n i j x‖ ∂μ) ≤
          ENNReal.ofReal (A*q^(-(n : ℝ)/D)*volume H n i)) →
      (∀ H n x, x ∈ shell n → T H x = ∑ i, ∑ j, f H n i j x) →
      (∃ a b : ℝ, 0 < a ∧ ∀ (H n : ℕ) (x : V), x ∈ shell n →
        a*((n : ℝ)+1)+b ≤ (H : ℝ) → T H x = Tlim x) →
      (∃ C : ℝ, 0 < C ∧ ∀ H n,
        (∫⁻ x in shell n, ENNReal.ofReal ‖T H x‖ ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^d*q^(-(n : ℝ)/D)) ∧
        ∀ x ∈ shell n, ‖T H x‖ ≤ C*(1+(n : ℝ))^d*q^((Q : ℝ)*n)) ∧
      (∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → δ+(Q : ℝ)*ε < (1 : ℝ)/D →
        ∃ C : ℝ, 0 < C ∧
        (∀ H n, (∫⁻ x in tail n,
          ENNReal.ofReal (‖T H x‖^(1+ε)*weight δ x) ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^((d : ℝ)*(1+ε))*
            q^(-((1 : ℝ)/D-δ-(Q : ℝ)*ε)*n))) ∧
        (∀ n, (∫⁻ x in tail n,
          ENNReal.ofReal (‖Tlim x‖^(1+ε)*weight δ x) ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^((d : ℝ)*(1+ε))*
            q^(-((1 : ℝ)/D-δ-(Q : ℝ)*ε)*n))) ∧
        Filter.Tendsto (fun H => ∫⁻ x in tail 0,
          ENNReal.ofReal (‖T H x-Tlim x‖^(1+ε)*weight δ x) ∂μ)
          Filter.atTop (nhds 0))) := by
  classical
  intro V _ μ depth T Tlim q rank d Φ A m v volume f D Q shell tail weight
    hq _ _ ha hd hT _ hm hv hf ht stab
  let : MeasurableSpace (WithTop ℕ) := ⊤
  have qp : 0 < q := by linarith
  have sh (n) : MeasurableSet (shell n) :=
    hd (show MeasurableSet ({(n : WithTop ℕ)} : Set (WithTop ℕ)) by exact MeasurableSpace.measurableSet_top)
  let P := fun n : ℕ => (1+(n:ℝ))^d
  let R := fun n : ℕ => q^(-(n:ℝ)/D)
  let G := fun n : ℕ => q^((Q:ℝ)*n)
  have pp (n) : 0 < P n := by unfold P; positivity
  have pr (n) : 0 < R n := by unfold R; positivity
  have pg (n) : 0 < G n := by unfold G; positivity
  let C := A^3+A^4
  have pc : 0 < C := by unfold C; positivity
  let good := fun (B : ℝ) (g : V → ℂ) (n : ℕ) =>
    (∫⁻ x in shell n, ENNReal.ofReal ‖g x‖ ∂μ) ≤ ENNReal.ofReal (B*P n*R n) ∧
    ∀ x ∈ shell n, ‖g x‖ ≤ B*P n*G n
  have base (H n) : good C (T H) n := by
    let F := fun i x => ∑ j, f H n i j x
    have mF (i) : Measurable (F i) := Finset.measurable_fun_sum _ fun j _ => (hf H n i j).1
    have iF (i) : (∫⁻ x in shell n, ENNReal.ofReal ‖F i x‖ ∂μ) ≤
        ENNReal.ofReal (A^2*R n) := by
      obtain ⟨hp,hv',_⟩ := hv H n i
      refine (sumBound (μ := μ) (sh n) (f H n i) (A*R n*volume H n i)
        (fun j => (hf H n i j).1) (by have := pr n; positivity)
        (fun j => (hf H n i j).2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith only [mul_le_mul_of_nonneg_right hv' (mul_pos ha (pr n)).le]
    have uF (i) (x) (hx : x ∈ shell n) : ‖F i x‖ ≤ A^3*G n := by
      obtain ⟨hp,hv',hl⟩ := hv H n i
      calc
        _ ≤ ∑ j, ‖f H n i j x‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin (v H n i), A := Finset.sum_le_sum fun j _ => (hf H n i j).2.1 x hx
        _ = (v H n i : ℝ)*A := by simp
        _ ≤ _ := by
          change 1 ≤ A*G n*volume H n i at hl
          linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (v H n i : ℝ)*A by positivity),
            mul_le_mul_of_nonneg_right hv' (show 0 ≤ A^2*G n by have := pg n; positivity)]
    have hm' : (m H n : ℝ) ≤ A*P n := hm H n
    have := pp n
    constructor
    · refine le_trans (setLIntegral_mono' (μ := μ) (g := fun x => ENNReal.ofReal ‖∑ i, F i x‖)
        (sh n) (fun x hx => by rw [ht H n x hx])) ?_
      refine (sumBound (sh n) F _ mF (by have := pr n; positivity) iF).trans
        (ENNReal.ofReal_le_ofReal ?_)
      unfold C
      have := pr n
      linarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ A^2*R n by positivity),
        show 0 ≤ A^4*P n*R n by have := pp n; positivity]
    · intro x hx
      rw [ht H n x hx]
      calc
        _ ≤ ∑ i, ‖F i x‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin (m H n), A^3*G n := Finset.sum_le_sum fun i _ => uF i x hx
        _ = (m H n : ℝ)*(A^3*G n) := by simp
        _ ≤ _ := by
          unfold C
          have := pg n
          linarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ A^3*G n by positivity),
            show 0 ≤ A^3*P n*G n by have := pp n; positivity]
  refine ⟨⟨C,pc,base⟩,?_⟩

  intro δ ε _ he hgap
  obtain ⟨a,b,ha',hs⟩ := stab
  have lim (n) : good C Tlim n := by
    obtain ⟨H,hH⟩ := exists_nat_gt (a*((n:ℝ)+1)+b)
    exact ⟨(setLIntegral_mono' (sh n) fun x hx =>
      le_of_eq (congrArg (fun y : ℂ => ENNReal.ofReal ‖y‖) (hs H n x hx hH.le).symm)).trans
      (base H n).1,fun x hx => by rw [← hs H n x hx hH.le]; exact (base H n).2 x hx⟩
  let B := C+C
  have pb : 0 < B := add_pos pc pc
  have liftG (g n) (h : good C g n) : good B g n := by
    have l : C*P n ≤ B*P n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pc.le) (pp n).le
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right l (pr n).le)),
      fun x hx => (h.2 x hx).trans (mul_le_mul_of_nonneg_right l (pg n).le)⟩
  have diff (H n) : good B (fun x => T H x-Tlim x) n := by
    constructor
    · calc
        _ ≤ ∫⁻ x in shell n, ENNReal.ofReal ‖T H x‖ + ENNReal.ofReal ‖Tlim x‖ ∂μ := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
        _ ≤ _ := by
          rw [lintegral_add_left (hT H).norm.ennreal_ofReal]
          refine (add_le_add (base H n).1 (lim n).1).trans ?_
          have := pp n
          have hr := pr n
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          unfold B
          simp only [add_mul,le_refl]
    · intro x hx
      exact (norm_sub_le _ _).trans ((add_le_add ((base H n).2 x hx) ((lim n).2 x hx)).trans
        (by unfold B; simp only [add_mul,le_refl]))
  let t := -((1:ℝ)/D-δ-(Q:ℝ)*ε)
  have neg : t < 0 := by unfold t; linarith
  obtain ⟨M,hM,seriesBound,decay⟩ := series
    (p := (d:ℝ)*(1+ε)) (B := B^ε*B) (by positivity) hq neg (by positivity)
  let I := fun (g : V → ℂ) (x : V) => ENNReal.ofReal (‖g x‖^(1+ε)*weight δ x)
  have decomp (n : ℕ) : tail n = ⋃ j : ℕ, shell (n+j) := by
    ext x
    simp only [tail,shell,Set.mem_ofPred_eq,Set.mem_iUnion]
    cases depth x with
    | top =>
      exact ⟨fun h => (h.1 rfl).elim,by rintro ⟨j,hj⟩; exact (WithTop.top_ne_natCast (n+j) hj).elim⟩
    | coe k =>
      constructor
      · intro h
        have le : n ≤ k := WithTop.coe_le_coe.mp h.2
        exact ⟨k-n,by rw [Nat.add_sub_of_le le]; rfl⟩
      · rintro ⟨j,hj⟩
        have h : k = n+j := WithTop.coe_eq_coe.mp hj
        exact ⟨WithTop.coe_ne_top,WithTop.coe_le_coe.mpr (show n ≤ k by omega)⟩
  have bound (g : V → ℂ) (hg : ∀ n, good B g n) (n : ℕ) :
      (∫⁻ x in tail n, I g x ∂μ) ≤ ENNReal.ofReal (M*(1+(n:ℝ))^((d:ℝ)*(1+ε))*q^(t*n)) := by
    rw [decomp]
    refine (lintegral_iUnion_le _ _).trans (le_trans ?_ (seriesBound n))
    apply tsum_le_tsum
    intro j
    dsimp only [t]
    rw [← calcPower pb qp ε δ D Q d (n+j)]
    apply interp (sh (n+j)) he (by positivity) (hg (n+j)).1 (hg (n+j)).2
    intro x hx
    change depth x = ↑(n+j) at hx
    unfold weight
    rw [hx,dite_eq_right (WithTop.natCast_ne_top _)]
    rfl
  refine ⟨M,hM,fun H => bound (T H) (fun n => liftG _ _ (base H n)),
    bound Tlim (fun n => liftG _ _ (lim n)),?_⟩
  refine tendsto_order.2 ⟨fun y hy => False.elim (not_lt_of_ge bot_le hy),fun y hy => ?_⟩
  obtain ⟨n,hn⟩ := (decay.eventually (gt_mem_nhds hy)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a*((n:ℝ)+1)+b))] with H hH
  let g := fun x => T H x-Tlim x
  refine lt_of_le_of_lt (le_trans ?_ (bound g (diff H) n)) hn
  change (∫⁻ x in tail 0, I g x ∂μ) ≤ _
  have mt (k) : MeasurableSet (tail k) := by
    rw [decomp]
    exact MeasurableSet.iUnion fun j => sh _
  rw [← lintegral_indicator (mt 0),← lintegral_indicator (mt n)]
  apply lintegral_mono
  intro x
  by_cases h0 : x ∈ tail 0
  · rw [Set.indicator_of_mem h0]
    by_cases hn' : x ∈ tail n
    · rw [Set.indicator_of_mem hn']
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (show depth x ≠ ⊤ from h0.1)
    have hx : x ∈ shell k := hk.symm
    have lt : k < n := by
      by_contra! h
      exact hn' ⟨h0.1,by rw [← hk]; exact WithTop.coe_le_coe.mpr h⟩
    have eq := hs H k x hx (le_trans (by gcongr) hH)
    simp [I,g,eq,Real.zero_rpow (show (1:ℝ)+ε ≠ 0 by positivity)]
  · rw [Set.indicator_of_notMem h0]
    exact bot_le

end EH85

set_option maxHeartbeats 5000000 in
theorem Conjectures.EdgePublic.HcAbsoluteRootFourierExponentTransfer : (by
  classical
  exact ((∀ (a b c : ℕ) (w : Fin c → (Fin a → ℝ) →ₗ[ℝ] ℝ)
      (e : Fin b → Fin a → ℝ) (s : Fin b → ℕ)
      (Y : Fin b → Fin a → ℝ) (h : (Fin a → ℝ) → ℝ) (C : ℝ),
      let Q := fun x => ∑ j, (w j x)^2
      let ip := fun x y => ∑ j, w j x * w j y
      0 ≤ C → (∀ i, 0 < Q (e i) ∧ 0 < s i) →
      (∀ x, |h x-Q x| ≤ C) →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        ∀ i lam, L * Q (e i) ≤ ip lam (e i) →
        h (Y i-lam+(s i : ℝ) • e i) < h (Y i-lam) ∧
    ∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
      (χ : V → AddChar V ℂ) (K : Set V) (N : AddSubgroup V)
      (ball : (Fin a → ℝ) → Set V) (grid : Set (Fin a → ℝ)),
      IsCompact K →
      IsLocallyConstant (fun z : V × V => χ z.1 z.2) →
      Y i-lam ∈ grid → Y i-lam+(s i : ℝ) • e i ∈ grid →
      K ⊆ ball (Y i-lam) →
      (∀ z ∈ K, ∀ y ∈ grid, h y < h (Y i-lam) → z ∉ ball y) →
      (∀ z ∈ K, (∀ u : N, χ z u.val = 1) →
        z ∈ ball (Y i-lam+(s i : ℝ) • e i)) →
      (∀ S : Finset N, ∃ U : AddSubgroup N,
        IsOpen (U : Set N) ∧ IsCompact (U : Set N) ∧ ↑S ⊆ (U : Set N)) →
      ∃ U : AddSubgroup N,
        IsOpen (U : Set N) ∧ IsCompact (U : Set N) ∧
        (∀ z ∈ K, ∃ u : U, χ z u.val.val ≠ 1) ∧
        ∀ (μ : MeasureTheory.Measure U) [μ.IsAddHaarMeasure]
          [MeasureTheory.IsProbabilityMeasure μ] (b : V → ℂ),
          Function.support b ⊆ K →
          let test := fun x z : V => b z * χ z x
          let S := Submodule.span ℂ (Set.range test)
          ∀ W : S →ₗ[ℂ] ℂ,
          ∀ x : V, (∫ u : U,
            W ⟨test (x+u.val.val), Submodule.subset_span ⟨x+u.val.val,rfl⟩⟩ ∂μ) = 0) ∧
    (∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
      (Ppos P : AddSubgroup V) (N : AddSubgroup Ppos) (τ : V → ℂ),
      IsOpen (N : Set Ppos) → IsCompact (N : Set Ppos) →
      IsLocallyConstant τ →
      (∀ x u, u ∈ P → τ (x+u) = τ x) →
      (∀ (ν : MeasureTheory.Measure N) [ν.IsAddHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure ν], ∀ x,
        (∫ u : N, τ (x+u.val.val) ∂ν) = 0) →
      (∀ K : Set Ppos, IsCompact K → ∃ U : AddSubgroup Ppos,
        IsOpen (U : Set Ppos) ∧ IsCompact (U : Set Ppos) ∧ K ⊆ U) →
      ∀ K : Set Ppos, IsCompact K →
      ∃ U : AddSubgroup Ppos, IsOpen (U : Set Ppos) ∧ IsCompact (U : Set Ppos) ∧
        K ⊆ U ∧ N ≤ U ∧
        ∀ (ν : MeasureTheory.Measure U) [ν.IsAddHaarMeasure]
          [MeasureTheory.IsProbabilityMeasure ν],
          (∀ x, (∫ u : U, τ (x+u.val.val) ∂ν) = 0) ∧
          ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
            (φ : X → U) (err : X → V) (x : V),
            MeasureTheory.MeasurePreserving φ μ ν →
            (∀ z, err z ∈ P) →
            MeasureTheory.Integrable (fun z => τ (x+(φ z).val.val+err z)) μ ∧
            (∫ z, τ (x+(φ z).val.val+err z) ∂μ) = 0) ∧
    (∀ (V : Type) [MeasurableSpace V] (μ : MeasureTheory.Measure V)
      (depth : V → WithTop ℕ) (T : ℕ → V → ℂ) (Tlim : V → ℂ)
      (q : ℝ) (rank d : ℕ) (Φ : Finset (Fin rank → ℕ)) (A : ℝ)
      (m : ℕ → ℕ → ℕ) (v : (H n : ℕ) → Fin (m H n) → ℕ)
      (volume : (H n : ℕ) → Fin (m H n) → ℝ)
      (f : (H n : ℕ) → (i : Fin (m H n)) → Fin (v H n i) → V → ℂ),
      let D := 2*Φ.card
      let Q := ∑ β ∈ Φ, ∑ j, β j
      letI : MeasurableSpace (WithTop ℕ) := ⊤
      let shell := fun n : ℕ => {x | depth x = n}
      let tail := fun n : ℕ => {x | depth x ≠ ⊤ ∧ (n : WithTop ℕ) ≤ depth x}
      let weight := fun δ x => if h : depth x = ⊤ then (0 : ℝ)
        else q ^ (δ * ((depth x).untop h : ℝ))
      1 < q → Φ.Nonempty → (∀ β ∈ Φ, 0 < ∑ j, β j) → 0 < A →
      Measurable depth → (∀ H, Measurable (T H)) → Measurable Tlim →
      (∀ H n, (m H n : ℝ) ≤ A*(1+(n : ℝ))^d) →
      (∀ H n i, 0 < volume H n i ∧
        (v H n i : ℝ)*volume H n i ≤ A ∧
        1 ≤ A*q^((Q : ℝ)*n)*volume H n i) →
      (∀ H n i j, Measurable (f H n i j) ∧
        (∀ x ∈ shell n, ‖f H n i j x‖ ≤ A) ∧
        (∫⁻ x in shell n, ENNReal.ofReal ‖f H n i j x‖ ∂μ) ≤
          ENNReal.ofReal (A*q^(-(n : ℝ)/D)*volume H n i)) →
      (∀ H n x, x ∈ shell n → T H x = ∑ i, ∑ j, f H n i j x) →
      (∃ a b : ℝ, 0 < a ∧ ∀ (H n : ℕ) (x : V), x ∈ shell n →
        a*((n : ℝ)+1)+b ≤ (H : ℝ) → T H x = Tlim x) →
      (∃ C : ℝ, 0 < C ∧ ∀ H n,
        (∫⁻ x in shell n, ENNReal.ofReal ‖T H x‖ ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^d*q^(-(n : ℝ)/D)) ∧
        ∀ x ∈ shell n, ‖T H x‖ ≤ C*(1+(n : ℝ))^d*q^((Q : ℝ)*n)) ∧
      (∀ δ ε : ℝ, 0 ≤ δ → 0 ≤ ε → δ+(Q : ℝ)*ε < (1 : ℝ)/D →
        ∃ C : ℝ, 0 < C ∧
        (∀ H n, (∫⁻ x in tail n,
          ENNReal.ofReal (‖T H x‖^(1+ε)*weight δ x) ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^((d : ℝ)*(1+ε))*
            q^(-((1 : ℝ)/D-δ-(Q : ℝ)*ε)*n))) ∧
        (∀ n, (∫⁻ x in tail n,
          ENNReal.ofReal (‖Tlim x‖^(1+ε)*weight δ x) ∂μ) ≤
          ENNReal.ofReal (C*(1+(n : ℝ))^((d : ℝ)*(1+ε))*
            q^(-((1 : ℝ)/D-δ-(Q : ℝ)*ε)*n))) ∧
        Filter.Tendsto (fun H => ∫⁻ x in tail 0,
          ENNReal.ofReal (‖T H x-Tlim x‖^(1+ε)*weight δ x) ∂μ)
          Filter.atTop (nhds 0))) ∧
    (∀ a : ℕ,
      2 * (Finset.univ.filter (fun ij : Fin a × Fin a => ij.1 < ij.2)).card = a*(a-1) ∧
      6 * (∑ ij ∈ Finset.univ.filter (fun ij : Fin a × Fin a => ij.1 < ij.2),
        (ij.2.val-ij.1.val)) = a*(a*a-1)) ∧
    (∀ (V : Type) [AddCommGroup V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [T2Space V] (χ : V → AddChar V ℂ)
      (K : Set V),
      IsCompact K → IsLocallyConstant (fun z : V × V => χ z.1 z.2) →
      let test := fun x : V => K.indicator (fun z => χ z x)
      let S := Submodule.span ℂ (Set.range test)
      ∀ W : S →ₗ[ℂ] ℂ,
      let Fourier := fun x : V => W ⟨test x, Submodule.subset_span ⟨x,rfl⟩⟩
      IsLocallyConstant Fourier ∧ ∀ C : Set V, IsCompact C →
        ∃ M : ℝ, ∀ x ∈ C, ‖Fourier x‖ ≤ M))) := by
  exact ⟨EH85.part0, EH85.part1, EH85.part2, EH85.part3, EH85.part4⟩

