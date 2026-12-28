import Mathlib

namespace Trace43

theorem partOne : (∀ (X H : Type*) [MetricSpace X] [DecidableEq X] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] (V : Set X) (b : ℕ) (base : Fin b → X)
      (before adjacent : X → X → Prop) (p q : X → H →ₗ[ℂ] H)
      (T : V → X ≃ X) (U : V → H ≃ₗᵢ[ℂ] H) (origin : V → Fin b) (R : ℝ),
      (∀ j, base j ∈ V) →
      (∀ j, Set.Finite {z : X | z ∈ V ∧ dist (base j) z ≤ R}) →
      (∀ y z, T y z ∈ V ↔ z ∈ V) →
      (∀ y, T y (base (origin y)) = y.val) →
      (∀ y z, z ∈ V → ∀ v, p (T y z) (U y v) = U y (p z v)) →
      (∀ y z, y ∈ V → z ∈ V → before z y →
        ∃ z' ∈ V, before z' y ∧ adjacent y z' ∧
          ∀ v, p y (p z v) = p y (p z' (p z v))) →
      (∀ y z, z ∈ V → before z y.val → adjacent y.val z →
        dist (base (origin y)) ((T y).symm z) ≤ R) →
      let removed := fun y => Submodule.span ℂ
        {v : H | ∃ z ∈ V, before z y ∧ ∃ w, v = p y (p z w)}
      let nearby :=  fun y => Submodule.span ℂ
        {v : H | ∃ z ∈ V, before z y ∧ adjacent y z ∧ ∃ w, v = p y (p z w)}
      (∀ y ∈ V, (q y).comp (q y) = q y ∧
        (∀ v w, inner ℂ (q y v) w = inner ℂ v (q y w)) ∧
        LinearMap.range (q y) = LinearMap.range (p y) ⊓ (removed y).orthogonal) →
      (∀ y ∈ V, removed y = nearby y) ∧
      (∃ F : Finset X, (∀ z ∈ F, z ∈ V) ∧
        ∀ y z, z ∈ V → before z y.val → adjacent y.val z → (T y).symm z ∈ F) ∧
      Set.Finite (Set.range (fun y : V =>
        (U y).symm.toLinearMap.comp ((q y.val).comp (U y).toLinearMap)))) := by
  classical
  intro X H _ _ _ _ V b base before adjacent p q T U origin R
    hbase hfin hT horigin hp hfact hdist removed nearby hq
  have heq (y : X) (hy : y ∈ V) : removed y = nearby y := by
    unfold removed nearby
    congr 1
    ext v
    constructor
    · rintro ⟨z, hz, hzy, w, rfl⟩
      obtain ⟨z', hz', hz'y, ha, hw⟩ := hfact y z hy hz hzy
      exact ⟨z', hz', hz'y, ha, p z w, hw w⟩
    · rintro ⟨z, hz, hzy, _, w, h⟩
      exact ⟨z, hz, hzy, w, h⟩
  let F := ⋃ i : Fin b, {z : X | z ∈ V ∧ dist (base i) z ≤ R}
  have hF : F.Finite := Set.finite_iUnion hfin
  have hmem (y : V) (z : X) (hz : z ∈ V) (hb : before z y.val)
      (ha : adjacent y.val z) : (T y).symm z ∈ F := by
    refine Set.mem_iUnion.mpr ⟨origin y, ?_, hdist y z hz hb ha⟩
    exact (hT y _).mp (by simpa using hz)
  refine ⟨heq, ⟨hF.toFinset, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hF.mem_toFinset.mp hz)
    exact hi.1
  · exact fun y z hz hb ha => hF.mem_toFinset.mpr (hmem y z hz hb ha)
  let S (y : V) := {z : X | z ∈ V ∧ before (T y z) y.val ∧ adjacent y.val (T y z)}
  let code (y : V) := (origin y, S y)
  have hcode : (Set.range code).Finite := by
    refine ((Set.range origin).toFinite.prod hF.powerset).subset ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨Set.mem_range_self y, ?_⟩
    intro z hz
    simpa using hmem y (T y z) ((hT y z).mpr hz.1) hz.2.1 hz.2.2
  let Q (y : V) := (U y).symm.toLinearMap.comp ((q y.val).comp (U y).toLinearMap)
  have hsym (y : V) : (Q y).IsSymmetricProjection := by
    obtain ⟨hid, hs, _⟩ := hq y y.property
    constructor
    · change (Q y).comp (Q y) = Q y
      apply LinearMap.ext
      intro v
      have h : ∀ w, q y.val (q y.val w) = q y.val w := LinearMap.congr_fun hid
      change (U y).symm (q y.val (U y ((U y).symm (q y.val (U y v))))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, h]
      rfl
    · exact (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff (q y.val) (U y).symm).mpr hs
  have hp0 (y : V) (w : H) :
      p y.val (U y w) = U y (p (base (origin y)) w) := by
    simpa only [horigin] using hp y _ (hbase (origin y)) w
  have hnear (y : V) (v : H) :
      U y v ∈ (nearby y.val).orthogonal ↔
        ∀ z ∈ S y, ∀ w, inner ℂ (p (base (origin y)) (p z w)) v = 0 := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h z hz w
      have hm : p y.val (p (T y z) (U y w)) ∈ nearby y.val :=
        Submodule.subset_span ⟨T y z, (hT y z).mpr hz.1, hz.2.1, hz.2.2, U y w, rfl⟩
      have hzero := h _ hm
      rw [hp y z hz.1, hp0, LinearIsometryEquiv.inner_map_map] at hzero
      exact hzero
    · intro h u hu
      unfold nearby at hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, hz, hb, ha, w, rfl⟩ := hx
        obtain ⟨z, rfl⟩ := (T y).surjective z
        obtain ⟨w, rfl⟩ := (U y).surjective w
        have hz' := (hT y z).mp hz
        rw [hp y z hz', hp0, LinearIsometryEquiv.inner_map_map]
        exact h z ⟨hz', hb, ha⟩ w
      | zero => exact inner_zero_left _
      | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hrange (y : V) (v : H) :
      v ∈ LinearMap.range (Q y) ↔
        v ∈ LinearMap.range (p (base (origin y))) ∧
          ∀ z ∈ S y, ∀ w, inner ℂ (p (base (origin y)) (p z w)) v = 0 := by
    have he : v ∈ LinearMap.range (Q y) ↔ U y v ∈ LinearMap.range (q y.val) := by
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨U y w, by simp [Q]⟩
      · rintro ⟨u, hu⟩
        obtain ⟨w, rfl⟩ := (U y).surjective u
        exact ⟨w, by change (U y).symm (q y.val (U y w)) = v; rw [hu]; simp⟩
    rw [he, (hq y y.property).2.2, heq y y.property, Submodule.mem_inf, hnear]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨w, rfl⟩ := (U y).surjective u
      rw [hp0] at hu
      exact ⟨w, (U y).injective hu⟩
    · rintro ⟨w, rfl⟩
      exact ⟨U y w, hp0 y w⟩
  have hfactor : Function.FactorsThrough Q code := by
    intro y z hyz
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hyz
    apply (hsym y).ext (hsym z)
    ext v
    rw [hrange, hrange, h₁, h₂]
  change (Set.range Q).Finite
  refine (hcode.image (Function.extend code Q (fun _ => 0))).subset ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨code y, Set.mem_range_self y, hfactor.extend_apply _ y⟩

end Trace43

namespace Trace43

theorem partThree : (∀ (Q : Type*) [Group Q] [Fintype Q] [DecidableEq Q] (r : ℕ)
      (J : Fin r → Finset Q) (J₀ : Finset Q),
      (1 ∈ J₀ ∧ (∀ x ∈ J₀, x⁻¹ ∈ J₀) ∧
        ∀ x ∈ J₀, ∀ y ∈ J₀, x*y ∈ J₀) →
      (∀ j, 1 ∈ J j ∧ (∀ x ∈ J j, x⁻¹ ∈ J j) ∧
        ∀ x ∈ J j, ∀ y ∈ J j, x*y ∈ J j) →
      let P := fun (A : Finset Q) (f : Q → ℂ) (x : Q) =>
        ((A.card : ℂ)⁻¹) * ∑ a ∈ A, f (a⁻¹*x)
      ∀ A : Finset (Fin r),
      let S := Submodule.span ℂ {v : Q → ℂ | ∃ j ∈ A, ∃ f, v = P J₀ (P (J j) f)}
      ∃! q : (Q → ℂ) → (Q → ℂ),
        (∀ f g, q (f+g) = q f + q g) ∧
        (∀ (a : ℂ) f, q (a • f) = a • q f) ∧
        (∀ f, q (q f) = q f) ∧
        (∀ f g, (∑ x, star (q f x) * g x) = ∑ x, star (f x) * q g x) ∧
        (∀ v, (∃ f, q f = v) ↔ P J₀ v = v ∧ ∀ w ∈ S, (∑ x, star (w x) * v x) = 0)) := by
  classical
  intro Q _ _ _ r J J₀ _ _ P A S
  let K : Submodule ℂ (Q → ℂ) := by
    refine { carrier := {v | P J₀ v = v ∧ ∀ w ∈ S, (∑ x, star (w x) * v x) = 0},
             zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
    ·   intro f g hf hg
        constructor
        · calc
            P J₀ (f + g) = P J₀ f + P J₀ g := by
              funext x
              simp [P, Finset.sum_add_distrib, mul_add]
            _ = f + g := congrArg₂ (· + ·) hf.1 hg.1
        · intro w hw
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf.2 w hw, hg.2 w hw, zero_add]
    · constructor
      · funext x
        simp [P]
      · simp
    ·   intro a f hf
        constructor
        · calc
            P J₀ (a • f) = a • P J₀ f := by
              funext x
              simp only [P, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              ring
            _ = a • f := congrArg (a • ·) hf.1
        · intro w hw
          simp only [Pi.smul_apply, smul_eq_mul,
            show ∀ x, star (w x) * (a * f x) = a * (star (w x) * f x) from fun x => by ring,
            ← Finset.mul_sum, hf.2 w hw, mul_zero]
  let e : EuclideanSpace ℂ Q ≃ₗ[ℂ] (Q → ℂ) := WithLp.linearEquiv 2 ℂ _
  let U := K.comap e.toLinearMap
  let q := fun f => e (U.starProjection (e.symm f))
  have hi (v w : EuclideanSpace ℂ Q) :
      inner ℂ v w = ∑ x, star (e v x) * e w x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hmem (v : Q → ℂ) : e.symm v ∈ U ↔ v ∈ K := by
    change e (e.symm v) ∈ K ↔ _
    rw [e.apply_symm_apply]
  refine ⟨q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f g
    simp only [q, map_add]
  · intro a f
    simp only [q, map_smul]
  · intro f
    have h := Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem (e.symm f))
    simp only [q, e.symm_apply_apply, h]
  · intro f g
    have h := U.inner_starProjection_left_eq_right (e.symm f) (e.symm g)
    rw [hi, hi, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  · intro v
    change (∃ f, q f = v) ↔ v ∈ K
    constructor
    · rintro ⟨f, rfl⟩
      exact U.starProjection_apply_mem (e.symm f)
    · intro hv
      exact ⟨v, (congrArg e (Submodule.starProjection_eq_self_iff.mpr
        ((hmem v).mpr hv))).trans (e.apply_symm_apply v)⟩
  · rintro p ⟨_, _, hpp, hsym, hr⟩
    funext f
    apply e.symm.injective
    simp only [q, e.symm_apply_apply]
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (hmem _).mpr ((hr _).mp ⟨f, rfl⟩)
    · intro w hw
      have hkw : e w ∈ K := hw
      obtain ⟨x, hx⟩ := (hr (e w)).mpr hkw
      have hpw : p (e w) = e w := by rw [← hx, hpp]
      rw [inner_sub_left, hi, hi, e.apply_symm_apply, e.apply_symm_apply,
        hsym f (e w), hpw, sub_self]

end Trace43

namespace Trace43

open scoped Pointwise Topology

theorem partFive :
(∀ (G V : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [AddCommGroup V] [Module ℂ V]
      (ρ : G →* (V ≃ₗ[ℂ] V)) (r : ℕ) (W : Fin r → Type*)
      [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
      [∀ j, FiniteDimensional ℂ (W j)]
      (inc : ∀ j, W j →ₗ[ℂ] V) (ret : ∀ j, V →ₗ[ℂ] W j),
      (∀ j, (ret j).comp (inc j) = LinearMap.id) →
      ∀ I : OpenSubgroup G, IsCompact (I : Set G) →
      (∀ j, ∃ U : OpenSubgroup G, ∀ u ∈ U,
        (∀ w, ρ u (inc j w) = inc j w) ∧ (∀ v, ret j (ρ u v) = ret j v)) →
      let q := fun j => (inc j).comp (ret j)
      let τ := fun j g => LinearMap.trace ℂ (W j)
        ((ret j).comp ((ρ g).toLinearMap.comp (inc j)))
      (∀ j g, τ j g ≠ 0 → (q j).comp ((ρ g).toLinearMap.comp (q j)) ≠ 0) ∧
      ∀ K : Set G, IsCompact K →
      ∃ (U : OpenSubgroup G) (B : Set G) (M : ℝ),
        U ≤ I ∧ IsCompact (U : Set G) ∧ IsCompact B ∧ K ⊆ B ∧ 0 ≤ M ∧
        (∀ u ∈ U, ∀ v ∈ U, ∀ g, (u*g*v ∈ B ↔ g ∈ B)) ∧
        (∀ j g, ∀ u ∈ U, ∀ v ∈ U, τ j (u*g*v) = τ j g) ∧
        (∀ j g, g ∈ B → ‖τ j g‖ ≤ M) ∧
        ∀ j, ∀ u ∈ U, ∀ v ∈ U, ∀ g,
          (@ite ℂ (u*g*v ∈ B) (Classical.propDecidable _) (τ j (u*g*v)) 0) =
          (@ite ℂ (g ∈ B) (Classical.propDecidable _) (τ j g) 0)) := by
  classical
  intro G V _ _ _ _ _ _ ρ r W _ _ _ inc ret hret I hI hU q τ
  constructor
  · intro j g hτ hz
    have hi (w : W j) : ret j (inc j w) = w := LinearMap.congr_fun (hret j) w
    have hzero : (ret j).comp ((ρ g).toLinearMap.comp (inc j)) = 0 := by
      apply LinearMap.ext
      intro w
      have h := LinearMap.congr_fun hz (inc j w)
      change inc j (ret j (ρ g (inc j (ret j (inc j w))))) = 0 at h
      rw [hi] at h
      have hh := congrArg (ret j) h
      rw [hi, map_zero] at hh
      exact hh
    apply hτ
    change LinearMap.trace ℂ (W j) _ = 0
    rw [hzero, map_zero]
  intro K hK
  choose H hH using hU
  let U := I ⊓ Finset.univ.inf H
  have hUI : U ≤ I := inf_le_left
  have hUH (j : Fin r) : U ≤ H j :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
  have hUc : IsCompact (U : Set G) := hI.of_isClosed_subset U.isClosed hUI
  let B := (U : Set G) * K * (U : Set G)
  have hBc : IsCompact B := (hUc.mul hK).mul hUc
  have hKB : K ⊆ B := by
    intro g hg
    exact Set.mem_mul.mpr ⟨g, Set.mem_mul.mpr ⟨1, one_mem U, g, hg, one_mul g⟩,
      1, one_mem U, mul_one g⟩
  have hB (u : G) (hu : u ∈ U) (v : G) (hv : v ∈ U) (g : G) (hg : g ∈ B) :
      u*g*v ∈ B := by
    obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨x, hx, k, hk, rfl⟩ := Set.mem_mul.mp ht
    exact Set.mem_mul.mpr ⟨u*x*k, Set.mem_mul.mpr ⟨u*x, mul_mem hu hx, k, hk, rfl⟩,
      y*v, mul_mem hy hv, by simp only [mul_assoc]⟩
  have hiff (u : G) (hu : u ∈ U) (v : G) (hv : v ∈ U) (g : G) :
      u*g*v ∈ B ↔ g ∈ B := by
    refine ⟨fun h => ?_, hB u hu v hv g⟩
    simpa only [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right, inv_mul_cancel,
      one_mul] using hB _ (inv_mem hu) _ (inv_mem hv) _ h
  have ht (j : Fin r) (g : G) (u : G) (hu : u ∈ U) (v : G) (hv : v ∈ U) :
      τ j (u*g*v) = τ j g := by
    unfold τ
    congr 1
    apply LinearMap.ext
    intro w
    rw [map_mul, map_mul]
    change ret j (ρ u (ρ g (ρ v (inc j w)))) = ret j (ρ g (inc j w))
    rw [(hH j u (hUH j hu)).2, (hH j v (hUH j hv)).1]
  have hc (j : Fin r) : Continuous (τ j) := by
    rw [continuous_iff_continuousAt]
    intro g
    apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := τ j g))
    have h : ContinuousAt (fun x : G => x * g⁻¹) g :=
      (continuous_id.mul continuous_const).continuousAt
    have h' : ∀ᶠ x in 𝓝 g, x * g⁻¹ ∈ U :=
      h.preimage_mem_nhds (by simpa only [mul_inv_cancel] using U.mem_nhds_one)
    filter_upwards [h'] with x hx
    simpa only [mul_one, inv_mul_cancel_right] using ht j g _ hx 1 (one_mem U)
  have hb (j : Fin r) : ∃ m : ℝ, ∀ g ∈ B, ‖τ j g‖ ≤ m := by
    obtain ⟨m, hm⟩ := hBc.bddAbove_image (hc j).norm.continuousOn
    exact ⟨m, fun g hg => hm ⟨g, hg, rfl⟩⟩
  choose m hm using hb
  refine ⟨U, B, ∑ j, max (m j) 0, hUI, hUc, hBc, hKB,
    Finset.sum_nonneg (fun _ _ => le_max_right _ _), hiff, ht, ?_, ?_⟩
  · intro j g hg
    exact ((hm j g hg).trans (le_max_left _ 0)).trans
      (Finset.single_le_sum (f := fun i => max (m i) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ j))
  · intro j u hu v hv g
    simp only [hiff u hu v hv g, ht j g u hu v hv]

end Trace43

namespace Trace43

theorem partTwo : (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MetricSpace X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X]
      (d : ℕ) (ν : G → Fin d → ℤ) (O Y : X),
      Continuous ν → (∀ g h, ν (g*h) = ν g + ν h) →
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ R : ℝ, ∀ F : Finset (Fin d → ℤ),
        IsCompact {g : G | dist O (g • O) ≤ R ∧ ν g ∈ F}) →
      ∀ K : Subgroup G, (∀ g, g ∈ K ↔ g • Y = Y ∧ ν g = 0) →
      IsCompact (K : Set G) ∧
      ∀ (r : ℕ) (J : Fin r → OpenSubgroup K),
        ∃ N : OpenNormalSubgroup K,
          (∀ j, N.toOpenSubgroup ≤ J j) ∧
          Finite (K ⧸ N.toOpenSubgroup.toSubgroup)) := by
  classical
  intro G X _ _ _ _ _ _ _ _ d ν O Y hc _ hi hb K hK
  have hcompact : IsCompact (K : Set G) := by
    have hclosed : IsClosed (K : Set G) := by
      have he : (K : Set G) = {g:G | g • Y = Y} ∩ {g:G | ν g = 0} := by
        ext g
        exact hK g
      rw [he]
      exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq hc continuous_const)
    refine (hb (2*dist O Y) {0}).of_isClosed_subset hclosed ?_
    intro g hg
    obtain ⟨hfix,hν⟩ := (hK g).mp hg
    refine ⟨?_, Finset.mem_singleton.mpr hν⟩
    have h := hi g Y O
    rw [hfix, dist_comm Y O] at h
    linarith [dist_triangle O Y (g • O)]
  refine ⟨hcompact, ?_⟩
  intro r J
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  let W : Set K := ⋂ j, (J j : Set K)
  have hW : IsClopen W := isClopen_iInter_of_finite fun j => ⟨(J j).isClosed, (J j).isOpen⟩
  have h1 : (1:K) ∈ W := Set.mem_iInter.mpr fun j => (J j).one_mem
  obtain ⟨N,hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hW h1
  refine ⟨N, ?_, Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen⟩
  intro j u hu
  exact Set.mem_iInter.mp (hN hu) j

set_option maxHeartbeats 700000 in
theorem partFour : (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MetricSpace X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X]
      (d : ℕ) (ν : G → Fin d → ℤ) (O : X) (E : ℝ),
      0 ≤ E → Continuous ν → (∀ g h, ν (g*h) = ν g + ν h) →
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ R : ℝ, ∀ F : Finset (Fin d → ℤ),
        IsCompact {g : G | dist O (g • O) ≤ R ∧ ν g ∈ F}) →
      ∀ (C : Set G) (F : Finset X), IsCompact C →
      ∃ K : Set G, IsCompact K ∧
        ∀ x ∈ C, ∀ Y ∈ F, ∀ a : G,
          dist (a • Y) (x • (a • Y))^2 ≤ 2*dist O (x • O)^2 + 16*E →
          a⁻¹*x*a ∈ K) := by
  classical
  intro G X _ _ _ _ _ _ _ _ d ν O E _ hc ha hi hb C F hC
  have hν := (hC.image hc).finite_of_discrete
  obtain ⟨L,hL⟩ := hC.bddAbove_image
    (show ContinuousOn (fun x:G => dist O (x • O)^2) C from
      ((continuous_const.dist (continuous_id.smul continuous_const)).pow 2).continuousOn)
  obtain ⟨M,hM⟩ := ((F.finite_toSet).image (dist O)).bddAbove
  refine ⟨_,hb (2*M + (2*L + 16*E) + 1) hν.toFinset, ?_⟩
  intro x hx Y hy a he
  let k := a⁻¹*x*a
  have hv : ν k = ν x := by
    have hn : ν 1 = 0 := by
      have h := ha 1 1
      rw [one_mul] at h
      exact (add_left_cancel (show ν 1 + ν 1 = ν 1 + 0 by rw [add_zero]; exact h.symm))
    have hk : ν a⁻¹ + ν a = 0 := by rw [← ha, inv_mul_cancel, hn]
    unfold k
    rw [ha, ha, add_right_comm, hk, zero_add]
  refine ⟨?_,hν.mem_toFinset.mpr ⟨x,hx,hv.symm⟩⟩
  have h1 : dist O (x • O)^2 ≤ L := hL ⟨x,hx,rfl⟩
  have h2 : dist O Y ≤ M := hM ⟨Y,hy,rfl⟩
  have h3 : dist Y (k • Y) = dist (a • Y) (x • (a • Y)) := by
    rw [← hi a Y (k • Y), ← mul_smul]
    rw [show a * k = x * a by unfold k; group, mul_smul]
  have h4 := hi k Y O
  rw [dist_comm Y O] at h4
  have h5 := dist_triangle4 O Y (k • Y) (k • O)
  rw [h4,h3] at h5
  change dist O (k • O) ≤ _
  nlinarith [sq_nonneg (dist (a • Y) (x • (a • Y)) - 1/2)]

end Trace43

theorem Conjectures.EdgePublic.HcFiniteTemplatesAndUniformTraceBox : (by
  classical
  exact ((∀ (X H : Type*) [MetricSpace X] [DecidableEq X] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] (V : Set X) (b : ℕ) (base : Fin b → X)
      (before adjacent : X → X → Prop) (p q : X → H →ₗ[ℂ] H)
      (T : V → X ≃ X) (U : V → H ≃ₗᵢ[ℂ] H) (origin : V → Fin b) (R : ℝ),
      (∀ j, base j ∈ V) →
      (∀ j, Set.Finite {z : X | z ∈ V ∧ dist (base j) z ≤ R}) →
      (∀ y z, T y z ∈ V ↔ z ∈ V) →
      (∀ y, T y (base (origin y)) = y.val) →
      (∀ y z, z ∈ V → ∀ v, p (T y z) (U y v) = U y (p z v)) →
      (∀ y z, y ∈ V → z ∈ V → before z y →
        ∃ z' ∈ V, before z' y ∧ adjacent y z' ∧
          ∀ v, p y (p z v) = p y (p z' (p z v))) →
      (∀ y z, z ∈ V → before z y.val → adjacent y.val z →
        dist (base (origin y)) ((T y).symm z) ≤ R) →
      let removed := fun y => Submodule.span ℂ
        {v : H | ∃ z ∈ V, before z y ∧ ∃ w, v = p y (p z w)}
      let nearby :=  fun y => Submodule.span ℂ
        {v : H | ∃ z ∈ V, before z y ∧ adjacent y z ∧ ∃ w, v = p y (p z w)}
      (∀ y ∈ V, (q y).comp (q y) = q y ∧
        (∀ v w, inner ℂ (q y v) w = inner ℂ v (q y w)) ∧
        LinearMap.range (q y) = LinearMap.range (p y) ⊓ (removed y).orthogonal) →
      (∀ y ∈ V, removed y = nearby y) ∧
      (∃ F : Finset X, (∀ z ∈ F, z ∈ V) ∧
        ∀ y z, z ∈ V → before z y.val → adjacent y.val z → (T y).symm z ∈ F) ∧
      Set.Finite (Set.range (fun y : V =>
        (U y).symm.toLinearMap.comp ((q y.val).comp (U y).toLinearMap)))) ∧
    (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MetricSpace X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X]
      (d : ℕ) (ν : G → Fin d → ℤ) (O Y : X),
      Continuous ν → (∀ g h, ν (g*h) = ν g + ν h) →
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ R : ℝ, ∀ F : Finset (Fin d → ℤ),
        IsCompact {g : G | dist O (g • O) ≤ R ∧ ν g ∈ F}) →
      ∀ K : Subgroup G, (∀ g, g ∈ K ↔ g • Y = Y ∧ ν g = 0) →
      IsCompact (K : Set G) ∧
      ∀ (r : ℕ) (J : Fin r → OpenSubgroup K),
        ∃ N : OpenNormalSubgroup K,
          (∀ j, N.toOpenSubgroup ≤ J j) ∧
          Finite (K ⧸ N.toOpenSubgroup.toSubgroup)) ∧
    (∀ (Q : Type*) [Group Q] [Fintype Q] [DecidableEq Q] (r : ℕ)
      (J : Fin r → Finset Q) (J₀ : Finset Q),
      (1 ∈ J₀ ∧ (∀ x ∈ J₀, x⁻¹ ∈ J₀) ∧
        ∀ x ∈ J₀, ∀ y ∈ J₀, x*y ∈ J₀) →
      (∀ j, 1 ∈ J j ∧ (∀ x ∈ J j, x⁻¹ ∈ J j) ∧
        ∀ x ∈ J j, ∀ y ∈ J j, x*y ∈ J j) →
      let P := fun (A : Finset Q) (f : Q → ℂ) (x : Q) =>
        ((A.card : ℂ)⁻¹) * ∑ a ∈ A, f (a⁻¹*x)
      ∀ A : Finset (Fin r),
      let S := Submodule.span ℂ {v : Q → ℂ | ∃ j ∈ A, ∃ f, v = P J₀ (P (J j) f)}
      ∃! q : (Q → ℂ) → (Q → ℂ),
        (∀ f g, q (f+g) = q f + q g) ∧
        (∀ (a : ℂ) f, q (a • f) = a • q f) ∧
        (∀ f, q (q f) = q f) ∧
        (∀ f g, (∑ x, star (q f x) * g x) = ∑ x, star (f x) * q g x) ∧
        (∀ v, (∃ f, q f = v) ↔ P J₀ v = v ∧ ∀ w ∈ S, (∑ x, star (w x) * v x) = 0)) ∧
    (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MetricSpace X] [DecidableEq X] [MulAction G X] [ContinuousSMul G X]
      (d : ℕ) (ν : G → Fin d → ℤ) (O : X) (E : ℝ),
      0 ≤ E → Continuous ν → (∀ g h, ν (g*h) = ν g + ν h) →
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      (∀ R : ℝ, ∀ F : Finset (Fin d → ℤ),
        IsCompact {g : G | dist O (g • O) ≤ R ∧ ν g ∈ F}) →
      ∀ (C : Set G) (F : Finset X), IsCompact C →
      ∃ K : Set G, IsCompact K ∧
        ∀ x ∈ C, ∀ Y ∈ F, ∀ a : G,
          dist (a • Y) (x • (a • Y))^2 ≤ 2*dist O (x • O)^2 + 16*E →
          a⁻¹*x*a ∈ K) ∧
    (∀ (G V : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [AddCommGroup V] [Module ℂ V]
      (ρ : G →* (V ≃ₗ[ℂ] V)) (r : ℕ) (W : Fin r → Type*)
      [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
      [∀ j, FiniteDimensional ℂ (W j)]
      (inc : ∀ j, W j →ₗ[ℂ] V) (ret : ∀ j, V →ₗ[ℂ] W j),
      (∀ j, (ret j).comp (inc j) = LinearMap.id) →
      ∀ I : OpenSubgroup G, IsCompact (I : Set G) →
      (∀ j, ∃ U : OpenSubgroup G, ∀ u ∈ U,
        (∀ w, ρ u (inc j w) = inc j w) ∧ (∀ v, ret j (ρ u v) = ret j v)) →
      let q := fun j => (inc j).comp (ret j)
      let τ := fun j g => LinearMap.trace ℂ (W j)
        ((ret j).comp ((ρ g).toLinearMap.comp (inc j)))
      (∀ j g, τ j g ≠ 0 → (q j).comp ((ρ g).toLinearMap.comp (q j)) ≠ 0) ∧
      ∀ K : Set G, IsCompact K →
      ∃ (U : OpenSubgroup G) (B : Set G) (M : ℝ),
        U ≤ I ∧ IsCompact (U : Set G) ∧ IsCompact B ∧ K ⊆ B ∧ 0 ≤ M ∧
        (∀ u ∈ U, ∀ v ∈ U, ∀ g, (u*g*v ∈ B ↔ g ∈ B)) ∧
        (∀ j g, ∀ u ∈ U, ∀ v ∈ U, τ j (u*g*v) = τ j g) ∧
        (∀ j g, g ∈ B → ‖τ j g‖ ≤ M) ∧
        ∀ j, ∀ u ∈ U, ∀ v ∈ U, ∀ g,
          (@ite ℂ (u*g*v ∈ B) (Classical.propDecidable _) (τ j (u*g*v)) 0) =
          (@ite ℂ (g ∈ B) (Classical.propDecidable _) (τ j g) 0)))) := by
  exact ⟨Trace43.partOne, Trace43.partTwo, Trace43.partThree, Trace43.partFour, Trace43.partFive⟩
