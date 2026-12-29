import Mathlib

section
namespace WeilOut
variable {k I G Γ : Type} [NontriviallyNormedField k] [Fintype I] [DecidableEq I]
  [Group G] [Group Γ]

def rep (R : G →* Matrix I I k) : G →* ((I → k) ≃ₗ[k] (I → k)) where
  toFun g :=
    { (R g).mulVecLin with
      invFun := (R g⁻¹).mulVec
      left_inv := fun x => by
        change (R g⁻¹).mulVec ((R g).mulVec x) = x
        rw [Matrix.mulVec_mulVec,← map_mul  R,inv_mul_cancel,map_one,Matrix.one_mulVec]
      right_inv := fun x => by
        change (R g).mulVec ((R g⁻¹).mulVec x) = x
        rw [Matrix.mulVec_mulVec,← map_mul R,mul_inv_cancel,map_one,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (R 1).mulVec x = x
    rw [map_one, Matrix.one_mulVec]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change (R (g*h)).mulVec x = (R g).mulVec ((R h).mulVec x)
    rw [map_mul,Matrix.mulVec_mulVec]

variable [TopologicalSpace Γ] [CompactSpace Γ]
  [TopologicalSpace G] [IsTopologicalGroup G]

theorem conj_compact (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (hle : N ≤ W) (hn : N.Normal) (hcl : IsClosed (N : Set Γ))
    (hdec : ∀ w : W, ∃ t : ℤ, (w : Γ) * (z : Γ) ^ t ∈ N)
    (hσ : ContinuousOn σ {w : W | (w : Γ) ∈ N}) (w : W) :
    ∃ K : Set G, IsCompact K ∧ ∀ n : ℤ, σ (z ^ n * w * (z ^ n)⁻¹) ∈ K := by
  have : CompactSpace ↥N := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨t,ht⟩ := hdec w
  let i : N → W := fun x => ⟨x,hle x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hc : Continuous (fun x : N => σ (i x)) :=
    hσ.comp_continuous hi (fun x => x.property)
  let f := fun x : N => σ (i x) * σ ((z ^ t)⁻¹)
  refine ⟨Set.range f,isCompact_range (hc.mul continuous_const),?_⟩
  intro n
  let a := z ^ n * (w * z ^ t) * (z ^ n)⁻¹
  have ha : (a : Γ) ∈ N := by
    change ((z ^ n : W) : Γ) * ((w * z ^ t : W) : Γ) * (((z ^ n : W) : Γ))⁻¹ ∈ N
    apply hn.conj_mem
    simpa using ht
  refine ⟨⟨_,ha⟩,?_⟩
  change σ a * σ ((z ^ t)⁻¹) = _
  rw [← map_mul]
  congr 1
  unfold a
  group

end WeilOut
end

section
namespace WeilOut

theorem bracket {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (F : V ≃ₗ[k] V) (br : V →ₗ[k] V →ₗ[k] V)
    (h : ∀ x y, F (br x y) = br (F x) (F y))
    (a b : k) (x y : V) (hx : x ∈ Module.End.maxGenEigenspace F.toLinearMap a)
    (hy : y ∈ Module.End.maxGenEigenspace F.toLinearMap b) :
    br x y ∈ Module.End.maxGenEigenspace F.toLinearMap (a*b) := by
  let D := fun c : k => F.toLinearMap - c • (1 : Module.End k V)
  let S := Module.End.maxGenEigenspace F.toLinearMap (a*b)
  have hD (c : k) (u : V) : D c u = F u - c • u := rfl
  have hback (u : V) (hu : D (a*b) u ∈ S) : u ∈ S := by
    obtain ⟨l,hl⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    exact ⟨l+1, by rw [pow_succ,mul_apply_eq_comp]; exact hl⟩
  have hid (x y : V) :
      D (a*b) (br x y) = br (D a x) (D b y) + b • br (D a x) y + a • br x (D b y) := by
    simp only [hD,h,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_sub, smul_smul, mul_comm b a]
    abel
  obtain ⟨i,hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨j,hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  clear hx hy
  change (D a ^ i) x = 0 at hi
  change (D b ^ j) y = 0 at hj
  change br x y ∈ S
  induction i generalizing x j y with
  | zero =>
    simp only [pow_zero,one_apply_eq_self] at hi
    simp [hi]
  | succ i ih =>
    have hi' : (D a ^ i) (D a x) = 0 := by
      rw [pow_succ, mul_apply_eq_comp] at hi
      exact hi
    induction j generalizing y with
    | zero =>
      simp only [pow_zero,one_apply_eq_self] at hj
      simp [hj]
    | succ j jh =>
      have hj' : (D b ^ j) (D b y) = 0 := by
        rw [pow_succ, mul_apply_eq_comp] at hj
        exact hj
      apply hback
      rw [hid]
      exact S.add_mem (S.add_mem (ih (D a x) (D b y) j hi' hj')
        (S.smul_mem b (ih (D a x) y (j+1) hi' hj))) (S.smul_mem a (jh (D b y) hj'))

end WeilOut
end

section
namespace WeilOut

theorem bound {k V : Type} [NontriviallyNormedField k] [NormedAddCommGroup V] [NormedSpace k V]
    (F : V ≃ₗ[k] V) (hu : ∀ a b : k, ‖a+b‖ ≤ max ‖a‖ ‖b‖) (a : k) (ha : a ≠ 0)
    (x : V) (hx : x ∈ Module.End.maxGenEigenspace F.toLinearMap a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖(F ^ n) x‖ ≤ C * ‖a‖ ^ n := by
  let T : Module.End k V := F.toLinearMap - a • 1
  let orb := fun (x : V) (n : ℤ) => (a ^ n)⁻¹ • (F ^ n) x
  have step (x : V) (n : ℤ) : orb x (n+1) - orb x n = orb (a⁻¹ • T x) n := by
    change (a ^ (n+1))⁻¹ • (F ^ (n+1)) x - (a ^ n)⁻¹ • (F ^ n) x =
      (a ^ n)⁻¹ • (F ^ n) (a⁻¹ • (F x - a • x))
    rw [zpow_add₀ ha, zpow_add, zpow_one, zpow_one, mul_apply_eq_comp, map_smul,
      map_sub, map_smul, smul_sub, inv_smul_smul₀ ha, smul_sub, smul_smul,
      mul_inv]
  -- Work with bounded additive subgroups, so only the field norm needs to be ultrametric.
  have aux (m : ℕ) (v : V) (hv : (T^m) v = 0) :
      ∃ H : AddSubgroup V, (∃ C : ℝ, ∀ w ∈ H, ‖w‖ ≤ C) ∧ ∀ n : ℤ, orb v n ∈ H := by
    induction m generalizing v with
    | zero =>
      rw [pow_zero] at hv
      change v = 0 at hv
      exact ⟨⊥, ⟨0, by simp⟩, by simp [orb, hv]⟩
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp] at hv
      obtain ⟨H, ⟨C,hC⟩, hH⟩ := ih (a⁻¹ • T v) (by rw [map_smul, hv, smul_zero])
      have diff (n : ℤ) : orb v n - v ∈ H := by
        induction n using Int.induction_on with
        | zero => simp [orb]
        | succ n hn =>
          have h := H.add_mem (hH n) hn
          rwa [← step, sub_add_sub_cancel] at h
        | pred n hn =>
          have h := H.sub_mem hn (hH (-n-1))
          rw [← step, sub_add_cancel] at h
          convert h using 1
          abel
      let L : AddSubgroup V :=
        { toAddSubmonoid := ⟨⟨{w : V | ∃ c : k, ‖c‖ ≤ 1 ∧ w = c • v}, by
            rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
            exact ⟨c+d, (hu c d).trans (max_le hc hd), (add_smul c d v).symm⟩⟩, ⟨0, by simp, by simp⟩⟩
          neg_mem' := by
            rintro _ ⟨c,hc,rfl⟩
            exact ⟨-c, by simpa using hc, (neg_smul c v).symm⟩ }
      refine ⟨H ⊔ L, ⟨C + ‖v‖, ?_⟩, ?_⟩
      · intro w hw
        obtain ⟨u,hu',z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hw
        obtain ⟨c,hc,rfl⟩ := hz
        apply (norm_add_le _ _).trans
        exact add_le_add (hC _ hu') (by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc)
      · intro n
        exact AddSubgroup.mem_sup.mpr
          ⟨_, diff n, v, ⟨1, by simp, by simp⟩, sub_add_cancel _ _⟩
  obtain ⟨m,hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨H, ⟨C,hC⟩, hH⟩ := aux m x hm
  refine ⟨C, le_trans (norm_nonneg _) (hC 0 H.zero_mem), ?_⟩
  intro n
  have h := hC _ (hH n)
  unfold orb at h
  rw [norm_smul, norm_inv, norm_zpow] at h
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (zpow_pos (norm_pos_iff.mpr ha) n)).mp h

end WeilOut
end

section
namespace WeilOut

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem gen_top (f : Module.End k V) (hs : f.charpoly.Splits) :
    iSup f.maxGenEigenspace = ⊤ := by
  classical
  have hdim (s : Finset k) : Module.finrank k ↥(s.sup f.maxGenEigenspace) =
      ∑ a ∈ s, f.charpoly.roots.count a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hd : Disjoint (f.maxGenEigenspace a) (s.sup f.maxGenEigenspace) := by
        rw [Finset.sup_eq_iSup]
        exact f.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set k)) ha
      rw [Finset.sup_insert, Finset.sum_insert ha, ← ih, Polynomial.count_roots,
        ← LinearMap.finrank_maxGenEigenspace_eq,
        ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]
  have htop : f.charpoly.roots.toFinset.sup f.maxGenEigenspace = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, Multiset.toFinset_sum_count_eq, ← hs.natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  exact top_unique (htop.symm.le.trans (Finset.sup_le fun a _ => le_iSup _ a))

theorem weight (F : V ≃ₗ[k] V) (hs : F.toLinearMap.charpoly.Splits) (l : k → k) :
    ∃ D : V →ₗ[k] V, ∀ a : k, ∀ x ∈ (Module.End.maxGenEigenspace F.toLinearMap) a, D x = l a • x := by
  classical
  let E := (Module.End.maxGenEigenspace F.toLinearMap)
  have h : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E).mpr
      ⟨Module.End.independent_maxGenEigenspace F.toLinearMap, gen_top F.toLinearMap hs⟩
  let D := (DirectSum.toModule k k V (fun a => l a • (E a).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm.toLinearMap
  refine ⟨D, ?_⟩
  intro a x hx
  let z := DirectSum.lof k k (fun i => ↥(E i)) a ⟨x, hx⟩
  have hz : DirectSum.coeLinearMap E z = x := DirectSum.coeLinearMap_lof E a ⟨x, hx⟩
  have hz' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm x = z := by
    rw [← hz]
    exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) h).symm_apply_apply z
  simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, hz']
  exact DirectSum.toModule_lof k (M := fun i => ↥(E i)) (φ := fun i => l i • (E i).subtype) a ⟨x, hx⟩

theorem by_gen (F : V ≃ₗ[k] V) (hs : F.toLinearMap.charpoly.Splits)
    (P : V → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hg : ∀ a : k, ∀ x ∈ (Module.End.maxGenEigenspace F.toLinearMap) a, P x) : ∀ x, P x := by
  intro x
  have hx : x ∈ iSup (Module.End.maxGenEigenspace F.toLinearMap) := by
    rw [gen_top F.toLinearMap hs]
    exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := P) hx hg hz ha

end WeilOut
end

section
namespace WeilOut

variable {k V : Type} [NontriviallyNormedField k] [NormedAddCommGroup V] [NormedSpace k V]

private theorem eigen_upper (F : V ≃ₗ[k] V) (b : k) (y : V)
    (hy : y ≠ 0) (he : F y = b • y) (r C : ℝ) (hr : 0 < r)
    (hb : ∀ n : ℕ, ‖(F ^ n) y‖ ≤ C * r ^ n) : ‖b‖ ≤ r := by
  have hpow (n : ℕ) : (F ^ n) y = b ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖y‖) ((one_lt_div hr).mpr h)
  have hle := hb n
  rw [hpow, norm_smul, norm_pow] at hle
  apply hn.not_ge
  rw [div_pow, div_le_div_iff₀ (pow_pos hr n) (norm_pos_iff.mpr hy)]
  exact hle

private theorem eigen_norm (F : V ≃ₗ[k] V) (b : k) (y : V)
    (hy : y ≠ 0) (he : F y = b • y) (r C : ℝ) (hr : 0 < r)
    (hb : ∀ n : ℤ, ‖(F ^ n) y‖ ≤ C * r ^ n) : ‖b‖ = r := by
  have hne : b ≠ 0 := by
    intro h
    apply hy
    apply F.injective
    rw [he, h, zero_smul, map_zero]
  have hinv : F⁻¹ y = b⁻¹ • y := by
    apply F.injective
    rw [map_smul, he, inv_smul_smul₀ hne]
    exact F.apply_symm_apply y
  apply le_antisymm
  · apply eigen_upper F b y hy he r C hr
    intro n
    simpa only [zpow_natCast] using hb n
  · apply (inv_le_inv₀ (norm_pos_iff.mpr hne) hr).mp
    rw [← norm_inv]
    apply eigen_upper F⁻¹ b⁻¹ y hy hinv r⁻¹ C (inv_pos.mpr hr)
    intro n
    simpa only [zpow_neg, zpow_natCast, inv_pow] using hb (-(n : ℤ))

theorem growth_of_span [FiniteDimensional k V]
    (F : V ≃ₗ[k] V) (hspan : (⨆ μ, Module.End.maxGenEigenspace F.toLinearMap μ) = ⊤)
    (l : k → k) (hl : ∀ a b, ‖a‖ = ‖b‖ → l a = l b) (D : V →ₗ[k] V)
    (hD : ∀ a, ∀ x ∈ Module.End.maxGenEigenspace F.toLinearMap a, D x = l a • x)
    (a : k) (ha : a ≠ 0) (x : V) (C : ℝ)
    (hb : ∀ n : ℤ, ‖(F ^ n) x‖ ≤ C * ‖a‖ ^ n) : D x = l a • x := by
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let W : Submodule k V := {
    toAddSubmonoid := ⟨⟨{y | ∃ K : ℝ, ∀ n : ℤ, ‖(F ^ n) y‖ ≤ K * ‖a‖ ^ n}, by
      rintro y z ⟨K, hK⟩ ⟨L, hL⟩
      refine ⟨K+L, fun n => ?_⟩
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hK n) (hL n))⟩, ⟨0, fun n => by simp⟩⟩
    smul_mem' := by
      rintro b y ⟨K, hK⟩
      refine ⟨‖b‖*K, fun n => ?_⟩
      rw [map_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK n) (norm_nonneg b)
  }
  have hstab : ∀ y ∈ W, F.toLinearMap y ∈ W := by
    rintro y ⟨K,hK⟩
    refine ⟨K*‖a‖, fun n => ?_⟩
    have h := hK (n+1)
    rw [zpow_add, zpow_one, mul_apply_eq_comp, zpow_add₀ hr.ne', zpow_one] at h
    exact h.trans_eq (by ring)
  let G : Module.End k W := F.toLinearMap.restrict hstab
  have htop : (⨆ μ, G.maxGenEigenspace μ) = ⊤ :=
    Module.End.genEigenspace_restrict_eq_top (k := ⊤) hstab hspan
  let H := (D.comp W.subtype) - l a • W.subtype
  have hker : (⊤ : Submodule k W) ≤ LinearMap.ker H := by
    rw [← htop]
    refine iSup_le fun b => ?_
    by_cases hz : G.maxGenEigenspace b = ⊥
    · rw [hz]
      exact bot_le
    rw [Module.End.maxGenEigenspace_eq] at hz
    have hev := Module.End.hasEigenvalue_of_hasGenEigenvalue hz
    obtain ⟨y, hy⟩ := hev.exists_hasEigenvector
    have hy0 : y.val ≠ 0 := fun h => hy.2 (Subtype.ext h)
    have hye : F y.val = b • y.val := congrArg Subtype.val hy.apply_eq_smul
    obtain ⟨K, hK⟩ := y.property
    have hval := hl b a (eigen_norm F b y.val hy0 hye _ K hr hK)
    intro z hz'
    change z ∈ Module.End.genEigenspace (F.toLinearMap.restrict hstab) b ⊤ at hz'
    rw [Module.End.genEigenspace_restrict] at hz'
    change D z.val - l a • z.val = 0
    exact sub_eq_zero.mpr ((hD b z.val hz').trans (by rw [hval]))
  let x' : W := ⟨x, C, hb⟩
  exact sub_eq_zero.mp (show D x - l a • x = 0 from hker (Submodule.mem_top : x' ∈ (⊤ : Submodule k W)))

end WeilOut
end

section
namespace WeilOut
open Topology
open scoped Pointwise

private theorem near_powers {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (z : G) (hz : IsCompact (closure (Set.range (fun t : ℤ => z ^ t))))
    (V : Set G) (ho : IsOpen V) (hv : 1 ∈ V) :
    ∃ d : ℕ, 0 < d ∧ ∀ t : ℤ, (d : ℤ) ∣ t → z ^ t ∈ V := by
  let S := (Subgroup.zpowers z).topologicalClosure
  have hs : IsCompact (S : Set G) := by
    rw [show (S : Set G) = closure (Subgroup.zpowers z : Set G) from rfl, Subgroup.coe_zpowers]
    exact hz
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let a : S := ⟨z, subset_closure (Subgroup.mem_zpowers z)⟩
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_subtype_val (p := fun x => x ∈ S))) (show (1 : S).val ∈ V from hv)
  have : H.toSubgroup.FiniteIndex := H.finiteIndex_of_finite_quotient
  refine ⟨H.toSubgroup.index, Subgroup.index_pos, ?_⟩
  rintro t ⟨j,rfl⟩
  have hpow := hH (H.toSubgroup.zpow_mem (H.toSubgroup.pow_index_mem a) j)
  change ((a ^ H.toSubgroup.index) ^ j : S).val ∈ V at hpow
  rw [zpow_mul, zpow_natCast]
  exact hpow

variable {PiGroup G : Type} [Group PiGroup] [TopologicalSpace PiGroup]
    [IsTopologicalGroup PiGroup] [CompactSpace PiGroup] [T2Space PiGroup]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem graph_extend (W : Subgroup PiGroup) (σ : ↥W →* G)
    (hd : Dense (W : Set PiGroup))
    (hbound : ∃ K : Set G, IsCompact K ∧ ∀ w : W, σ w ∈ K)
    (hsmall : ∀ V : Set G, IsOpen V → 1 ∈ V →
      ∃ U : Set PiGroup, IsOpen U ∧ 1 ∈ U ∧ ∀ w : W, w.val ∈ U → σ w ∈ V) :
    ∃! f : PiGroup →* G, Continuous f ∧ ∀ w : ↥W, f (w:PiGroup) = σ w := by
  let γ := W.subtype.prod σ
  let S := γ.range.topologicalClosure
  obtain ⟨K, hK, hr⟩ := hbound
  have hs : IsCompact (S : Set (PiGroup × G)) := by
    apply (isCompact_univ.prod hK).of_isClosed_subset γ.range.isClosed_topologicalClosure
    refine closure_minimal ?_ (isClosed_univ.prod hK.isClosed)
    rintro _ ⟨w,rfl⟩
    exact ⟨Set.mem_univ _, hr w⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let p := (MonoidHom.fst PiGroup G).comp S.subtype
  let q := (MonoidHom.snd PiGroup G).comp S.subtype
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cq : Continuous q := continuous_snd.comp continuous_subtype_val
  let point (w : W) : S := ⟨γ w, subset_closure (show γ w ∈ γ.range from ⟨w,rfl⟩)⟩
  have ps : Function.Surjective p := by
    have hsub : (W : Set PiGroup) ⊆ Set.range p := fun x hx => ⟨point ⟨x,hx⟩,rfl⟩
    exact fun x => closure_minimal hsub (isCompact_range cp).isClosed (hd x)
  have pi : Function.Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    apply eq_bot_iff.mpr
    intro x hx
    change x.val.1 = 1 at hx
    change x = 1
    apply Subtype.ext
    apply Prod.ext hx
    change x.val.2 = 1
    by_contra hne
    obtain ⟨V, J, ho, hj, hv, hxj, hdis⟩ := t2_separation (Ne.symm hne)
    obtain ⟨U, hu, h1, hw⟩ := hsmall V ho hv
    have huj : U ×ˢ J ∈ 𝓝 x.val :=
      (hu.prod hj).mem_nhds ⟨hx.symm ▸ h1, hxj⟩
    have hm : x.val ∈ closure (γ.range : Set (PiGroup × G)) := x.property
    obtain ⟨y,hy,hy'⟩ := (mem_closure_iff_nhds.mp hm) _ huj
    obtain ⟨w,rfl⟩ := MonoidHom.mem_range.mp hy'
    exact Set.disjoint_left.mp hdis (hw w hy.1) hy.2
  let E := MulEquiv.ofBijective p ⟨pi, ps⟩
  have hc : Continuous E.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cp
  let f := q.comp E.symm.toMonoidHom
  have hf : Continuous f := cq.comp hc
  have hσ (w : W) : f w.val = σ w := by
    change q (E.symm (E (point w))) = σ w
    rw [E.symm_apply_apply]
    rfl
  refine ⟨f, ⟨hf, hσ⟩, ?_⟩
  rintro g ⟨hg,he⟩
  have hrange : DenseRange (fun w : W => w.val) := by
    intro x
    apply closure_mono _ (hd x)
    exact fun y hy => ⟨⟨y,hy⟩,rfl⟩
  exact DFunLike.coe_injective (hrange.equalizer hg hf (funext fun w => (he w).trans (hσ w).symm))


theorem extend {PiGroup G : Type} [Group PiGroup] [TopologicalSpace PiGroup]
    [IsTopologicalGroup PiGroup] [CompactSpace PiGroup] [TotallyDisconnectedSpace PiGroup]
    [T2Space PiGroup] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TotallyDisconnectedSpace G] (W N : Subgroup PiGroup) (z : ↥W) (σ : ↥W →* G)
    (hd : Dense (W : Set PiGroup)) (hn : N ≤ W) (_hnorm : N.Normal)
    (hclosed : IsClosed (N : Set PiGroup))
    (hgen : ∀ x : ↥W, ∃ t : ℤ, (x : PiGroup) * (z : PiGroup) ^ t ∈ N)
    (hmod : ∀ d : ℕ, (0 < d → ∃ U : Set PiGroup, IsOpen U ∧ (1 : PiGroup) ∈ U ∧
      ∀ x : ↥N, ∀ t : ℤ, ((x : PiGroup) * (z : PiGroup) ^ t ∈ U → (d : ℤ) ∣ t)))
    (hc : ContinuousOn σ {x : ↥W | (x : PiGroup) ∈ N})
    (hz : IsCompact (closure (Set.range (fun t : ℤ => σ z ^ t)))) :
    ∃! f : PiGroup →* G, Continuous f ∧ ∀ w : ↥W, f (w:PiGroup) = σ w := by
  let ι := Subgroup.inclusion hn
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hcN : Continuous (σ.comp ι) :=
    hc.comp_continuous hι (fun x => x.property)
  have hrep (w : W) : ∃ (a : N) (t : ℤ), w = ι a * z ^ t := by
    obtain ⟨t,ht⟩ := hgen w
    refine ⟨⟨w.val * z.val ^ t, ht⟩, -t, ?_⟩
    change w = (w * z ^ t) * z ^ (-t)
    rw [zpow_neg, mul_inv_cancel_right]
  apply graph_extend W σ hd
  · have : CompactSpace N := isCompact_iff_compactSpace.mp hclosed.isCompact
    refine ⟨_, (isCompact_range hcN).mul hz, ?_⟩
    intro w
    obtain ⟨a,t,rfl⟩ := hrep w
    rw [map_mul, map_zpow]
    exact Set.mul_mem_mul (Set.mem_range_self a) (subset_closure (Set.mem_range_self t))
  intro V ho hv
  obtain ⟨V₀, hv₀, hv₁, hmul⟩ := exists_open_nhds_one_mul_subset (ho.mem_nhds hv)
  obtain ⟨J,hJ,heq⟩ := (isOpen_induced_iff (f := fun a : N => a.val)).mp (hv₀.preimage hcN)
  have hj1 : (1 : PiGroup) ∈ J := by
    change (1 : N) ∈ (fun a : N => a.val) ⁻¹' J
    rw [heq]
    simpa only [Set.mem_preimage, map_one] using hv₁
  obtain ⟨J₀,hj₀,hj₁,hjj⟩ := exists_open_nhds_one_mul_subset (hJ.mem_nhds hj1)
  obtain ⟨a,ha,hpow⟩ := near_powers z.val isClosed_closure.isCompact J₀ hj₀ hj₁
  obtain ⟨b,hb,hpow'⟩ := near_powers (σ z) hz V₀ hv₀ hv₁
  obtain ⟨U,hU,h1,hdiv⟩ := hmod (a*b) (Nat.mul_pos ha hb)
  refine ⟨U ∩ J₀, hU.inter hj₀, ⟨h1,hj₁⟩, ?_⟩
  intro w hw
  obtain ⟨x,t,rfl⟩ := hrep w
  have ht := hdiv x t hw.1
  rw [Nat.cast_mul] at ht
  have hleft := hpow (-t) (dvd_neg.mpr ((dvd_mul_right (a:ℤ) b).trans ht))
  have hright := hpow' t ((dvd_mul_left (b:ℤ) a).trans ht)
  have hx : x.val ∈ J := by
    have hm := hjj (Set.mul_mem_mul hw.2 hleft)
    change x.val * z.val^t * z.val^(-t) ∈ J at hm
    rwa [zpow_neg, mul_inv_cancel_right] at hm
  have hx' : σ (ι x) ∈ V₀ := by
    change x ∈ σ.comp ι ⁻¹' V₀
    rw [← heq]
    exact hx
  rw [map_mul, map_zpow]
  exact hmul (Set.mul_mem_mul hx' hright)

end WeilOut
end

section
namespace WeilOut

open scoped Matrix.Norms.Operator in
theorem action_bound {k G I : Type} [NontriviallyNormedField k] [Group G]
    [TopologicalSpace G] [Fintype I] [DecidableEq I]
    (A : G →* Matrix I I k) (hA : Continuous A) (K : Set G) (hc : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ K, ∀ x : I → k, ‖(A g).mulVec x‖ ≤ C * ‖x‖ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun g hg x => ?_⟩
  exact (Matrix.linfty_opNorm_mulVec (A g) x).trans
    (mul_le_mul_of_nonneg_right ((hC g hg).trans (le_max_left _ _)) (norm_nonneg _))

end WeilOut
end

section
namespace WeilOut

theorem power_compact {k G I : Type} [NontriviallyNormedField k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Fintype I] [DecidableEq I]
    (L : ℕ → Subfield k) (hMono : Monotone L) (hcov : ∀ x : k, ∃ i, x ∈ L i)
    (hcompact : ∀ i, ∀ r : ℝ, IsCompact {x : k | x ∈ L i ∧ ‖x‖ ≤ r})
    (A : G →* Matrix I I k) (hA : Topology.IsClosedEmbedding A) (g : G)
    (hb : ∀ x : I → k, ∃ C : ℝ, ∀ n : ℤ, ‖(A (g^n)).mulVec x‖ ≤ C) :
    IsCompact (closure (Set.range (fun n : ℤ => g^n))) := by
  choose idx hidx using hcov
  let source := fun u : Bool × I × I => A (if u.1 then g else g⁻¹) u.2.1 u.2.2
  let l := Finset.univ.sup (fun u => idx (source u))
  have hsource (u : Bool × I × I) : source u ∈ L l :=
    hMono (Finset.le_sup (f := fun v => idx (source v)) (Finset.mem_univ u)) (hidx _)
  have hnat (a : G) (ha : ∀ i j, A a i j ∈ L l) (m : ℕ) : ∀ i j, A (a^m) i j ∈ L l := by
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, map_one, Matrix.one_apply]
      split
      · exact (L l).one_mem
      · exact (L l).zero_mem
    | succ m ih =>
      intro i j
      rw [pow_succ, map_mul, Matrix.mul_apply]
      exact (L l).sum_mem fun t _ => (L l).mul_mem (ih i t) (ha t j)
  have hint (n : ℤ) : ∀ i j, A (g^n) i j ∈ L l := by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hnat g (fun i j => hsource (true,i,j)) m
    | negSucc m =>
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, ← inv_pow]
      exact hnat g⁻¹ (fun i j => hsource (false,i,j)) (m+1)
  choose C hC using fun j : I => hb (Pi.single j 1)
  let B (j : I) := {x : k | x ∈ L l ∧ ‖x‖ ≤ C j}
  let T := {M : Matrix I I k | ∀ i j, M i j ∈ B j}
  have hT : IsCompact T := by
    have row : IsCompact {u : I → k | ∀ j, u j ∈ B j} :=
      isCompact_pi_infinite (s := B) (fun j => hcompact l (C j))
    exact isCompact_pi_infinite (s := fun _ : I => {u : I → k | ∀ j, u j ∈ B j})
      (fun _ => row)
  have hsub : (Set.range fun n : ℤ => g^n) ⊆ A ⁻¹' T := by
    rintro _ ⟨n,rfl⟩ i j
    refine ⟨hint n i j, ?_⟩
    have h := hC j n
    rw [Matrix.mulVec_single_one] at h
    exact (norm_le_pi_norm _ i).trans h
  have hp := hA.isCompact_preimage hT
  exact hp.of_isClosed_subset isClosed_closure (closure_minimal hsub hp.isClosed)

end WeilOut
end

section
namespace WeilOut

private theorem divisible_units {k : Type} [Field k] [IsAlgClosed k] :
    Nonempty (DivisibleBy (Additive kˣ) ℤ) := by
  have root (x : kˣ) (n : ℕ) (hn : 0 < n) : ∃ y : kˣ, y ^ n = x := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) hn
    have hne : z ≠ 0 := by
      intro hz'
      exact x.ne_zero (hz.symm.trans (by rw [hz', zero_pow hn.ne']))
    exact ⟨Units.mk0 z hne, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩
  refine ⟨divisibleByOfSMulRightSurj (Additive kˣ) ℤ ?_⟩
  intro n hn x
  cases n with
  | ofNat n =>
    obtain ⟨y, hy⟩ := root x.toMul n (Nat.pos_of_ne_zero (by rintro rfl; exact hn rfl))
    refine ⟨Additive.ofMul y, ?_⟩
    change Additive.ofMul (y ^ (n : ℤ)) = x
    rw [zpow_natCast, hy]
    rfl
  | negSucc n =>
    obtain ⟨y, hy⟩ := root x.toMul⁻¹ (n+1) (by omega)
    refine ⟨Additive.ofMul y, ?_⟩
    change Additive.ofMul (y ^ (Int.negSucc n)) = x
    rw [zpow_negSucc, hy, inv_inv]
    rfl

theorem scale_char {k : Type} [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
    (v : k → ℚ) (hv : ∀ x y : k, x ≠ 0 → y ≠ 0 →
      v (x*y) = v x + v y ∧ (v x = v y ↔ ‖x‖ = ‖y‖))
    (c : k) (hc : c ≠ 0) (hn : ‖c‖ ≠ 1) :
    ∃ l : k → k, (∀ a, l a ≠ 0) ∧ (∀ a b, ‖a‖ = ‖b‖ → l a = l b) ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → l (a*b) = l a * l b) ∧ ‖l c‖ ≠ 1 := by
  have h1 : v 1 = 0 := by simpa using (hv 1 1 one_ne_zero one_ne_zero).1
  have hvc : v c ≠ 0 := by
    intro h0
    exact hn (((hv c 1 hc one_ne_zero).2.mp (h0.trans h1.symm)).trans norm_one)
  let _ : DivisibleBy (Additive kˣ) ℤ := (divisible_units (k := k)).some
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (zmultiplesHom ℚ (v c)) (zmultiplesHom_injective hvc)
    (zmultiplesHom (Additive kˣ) (Additive.ofMul (Units.mk0 c hc)))
  have hψc : ψ (v c) = Additive.ofMul (Units.mk0 c hc) := by
    simpa using DFunLike.congr_fun hψ 1
  refine ⟨fun a => ((ψ (v a)).toMul : k), fun a => (ψ (v a)).toMul.ne_zero, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = 0
    · have hb : b = 0 := norm_eq_zero.mp (hab.symm.trans (ha ▸ norm_zero))
      rw [ha, hb]
    have hb : b ≠ 0 := fun h => ha (norm_eq_zero.mp (hab.trans (h ▸ norm_zero)))
    dsimp only
    rw [(hv a b ha hb).2.mpr hab]
  · intro a b ha hb
    dsimp only
    rw [(hv a b ha hb).1, map_add]
    rfl
  · dsimp only
    rw [hψc]
    exact hn

end WeilOut
end

section
namespace WeilOut

theorem finite_norm {k G W I : Type} [NontriviallyNormedField k] [Group G] [Group W]
    [Fintype I] [DecidableEq I] (A : G →* Matrix I I k) (σ : W →* G)
    (hfin : Set.Finite {g : G | ∀ w, g * σ w = σ w * g})
    (g : G) (hg : ∀ w, g * σ w = σ w * g) (c : k) (x : I → k) (hx : x ≠ 0)
    (he : (A g).mulVec x = c • x) : ‖c‖ = 1 := by
  have horder : IsOfFinOrder g := by
    by_contra h
    exact Set.infinite_of_injective_forall_mem
      (injective_pow_iff_not_isOfFinOrder.mpr h)
      (fun n w => ((show Commute g (σ w) from hg w).pow_left n).eq) hfin
  obtain ⟨n, hn, hpow⟩ := horder.exists_pow_eq_one
  have hv (m : ℕ) : (A (g ^ m)).mulVec x = c ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul,
        ih, smul_smul, pow_succ']
  have hc : c ^ n = 1 := by
    apply smul_left_injective k hx
    change c ^ n • x = (1 : k) • x
    rw [← hv n, hpow, map_one, Matrix.one_mulVec, one_smul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hn.ne').mp
    (by rw [← norm_pow, hc, norm_one])

end WeilOut
end

section
namespace WeilOut

theorem single_field {k Γ I : Type} [NontriviallyNormedField k] [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
    [Fintype I] [DecidableEq I] (L : ℕ → Subfield k) (hMono : Monotone L)
    (hcov : ∀ x : k, ∃ i, x ∈ L i) (hcl : ∀ i, IsClosed ((L i) : Set k))
    (F : Γ →* Matrix I I k) (hF : Continuous F) :
    ∃ i, ∀ x : Γ, ∀ a b, F x a b ∈ L i := by
  classical
  let S := fun i => {x : Γ | ∀ a b, F x a b ∈ L i}
  have monoS : Monotone S := by
    intro i j hij x hx a b
    exact hMono hij (hx a b)
  have closedS (i : ℕ) : IsClosed (S i) := by
    simp only [S, Set.ofPred_forall]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    exact (hcl i).preimage ((continuous_apply_apply a b).comp hF)
  have cover (x : Γ) : ∃ i, x ∈ S i := by
    choose n hn using fun p : I × I => hcov (F x p.1 p.2)
    refine ⟨Finset.univ.sup n, ?_⟩
    intro a b
    exact hMono (Finset.le_sup (f := n) (Finset.mem_univ (a,b))) (hn (a,b))
  have mulS {i : ℕ} {x y : Γ} (hx : x ∈ S i) (hy : y ∈ S i) : x*y ∈ S i := by
    intro a b
    rw [map_mul, Matrix.mul_apply]
    exact (L i).sum_mem fun j _ => (L i).mul_mem (hx a j) (hy j b)
  have hU : ⋃ i, S i = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover x)
  obtain ⟨j,y,hy⟩ := nonempty_interior_of_iUnion_of_closed closedS hU
  have hopen : (Set.univ : Set Γ) ⊆ ⋃ i, interior (S i) := by
    intro x _
    let g := x * y⁻¹
    obtain ⟨i,hi⟩ := cover g
    refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
    let U := (fun z : Γ => g⁻¹ * z) ⁻¹' interior (S j)
    have hu : IsOpen U := isOpen_interior.preimage (continuous_const.mul continuous_id)
    have hu' : U ⊆ S (max i j) := by
      intro z hz
      have hgz : g⁻¹ * z ∈ S j := interior_subset hz
      have h := mulS (monoS (le_max_left i j) hi) (monoS (le_max_right i j) hgz)
      rwa [mul_inv_cancel_left] at h
    apply interior_maximal hu' hu
    change (x*y⁻¹)⁻¹*x ∈ interior (S j)
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hy
  obtain ⟨i,hi⟩ := isCompact_univ.elim_directed_cover (fun i => interior (S i))
    (fun _ => isOpen_interior) hopen (fun a b => ⟨max a b,
      interior_mono (monoS (le_max_left a b)), interior_mono (monoS (le_max_right a b))⟩)
  exact ⟨i, fun x => interior_subset (hi (Set.mem_univ x))⟩

end WeilOut
end

section
namespace WeilOut
open Module.End
variable {k V W : Type} [NontriviallyNormedField k] [NormedAddCommGroup V]
  [NormedSpace k V] [FiniteDimensional k V] [Group W]

omit [FiniteDimensional k V] in
theorem nonzero_weight (F : V ≃ₗ[k] V) {a : k} {x : V}
    (hx : x ∈ maxGenEigenspace F.toLinearMap a) (h : x ≠ 0) : a ≠ 0 := by
  rintro rfl
  obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  rw [zero_smul,sub_zero] at hn
  have hinj (m : ℕ) : Function.Injective (F.toLinearMap ^ m) := by
    induction m with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ m ih => rw [pow_succ']; exact F.injective.comp ih
  exact h (hinj n (hn.trans (map_zero _).symm))

theorem finite_slope (s : W →* (V ≃ₗ[k] V)) (z : W)
    (br : V →ₗ[k] V →ₗ[k] V) (hu : ∀ a b : k, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hs : (s z).toLinearMap.charpoly.Splits)
    (hconj : ∀ w : W, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (x : V),
      ‖s (z^n*w*(z^n)⁻¹) x‖ ≤ C * ‖x‖)
    (hbr : ∀ w x y, s w (br x y) = br (s w x) (s w y))
    (hscale : ∀ c : k, c ≠ 0 → ‖c‖ ≠ 1 → ∃ l : k → k, (∀ a, l a ≠ 0) ∧
      (∀ a b, ‖a‖ = ‖b‖ → l a = l b) ∧
      (∀ a b, a ≠ 0 → b ≠ 0 → l (a*b) = l a * l b) ∧ ‖l c‖ ≠ 1)
    (hfinite : ∀ D : V →ₗ[k] V, Function.Injective D →
      (∀ x y, D (br x y) = br (D x) (D y)) → (∀ w x, D (s w x) = s w (D x)) →
      ∀ a : k, ∀ x : V, x ≠ 0 → D x = a • x → ‖a‖ = 1) :
    ∀ x : V, ∃ C : ℝ, ∀ n : ℤ, ‖(s z ^ n) x‖ ≤ C := by
  let F := s z
  have hsp : (⨆ μ, maxGenEigenspace F.toLinearMap μ) = ⊤ := by
    apply top_unique
    intro x _
    exact by_gen F hs (fun x => x ∈ ⨆ μ, maxGenEigenspace F.toLinearMap μ)
      (Submodule.zero_mem _) (fun _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
      (fun a _ hx => (le_iSup (maxGenEigenspace F.toLinearMap) a) hx) x
  have hunit (c : k) (v : V) (hv : v ∈ maxGenEigenspace F.toLinearMap c)
      (hv0 : v ≠ 0) : ‖c‖ = 1 := by
    by_contra hn
    obtain ⟨l,hl0,hl,hm,hlc⟩ := hscale c (nonzero_weight F hv hv0) hn
    obtain ⟨D,hD⟩ := weight F hs l
    have der : ∀ x y, D (br x y) = br (D x) (D y) := by
      refine by_gen F hs (fun x => ∀ y, D (br x y) = br (D x) (D y)) ?_ ?_ ?_
      · simp
      · intro x y hx hy t
        simp only [map_add, LinearMap.add_apply,hx,hy]
      intro a x hx
      refine by_gen F hs _ ?_ ?_ ?_
      · simp
      · intro u w hu hw
        simp only [map_add,hu,hw]
      intro b y hy
      by_cases ha : x = 0
      · simp [ha]
      by_cases hb : y = 0
      · simp [hb]
      rw [hD _ _ (bracket F br (hbr z) a b x y hx hy),hD _ _ hx,hD _ _ hy,
        hm a b (nonzero_weight F hx ha) (nonzero_weight F hy hb),
        map_smul br,LinearMap.smul_apply,map_smul,mul_smul]
    have comm (w : W) : ∀ x, D (s w x) = s w (D x) := by
      obtain ⟨C,hC,hb⟩ := hconj w
      refine by_gen F hs _ (by simp) (fun x y hx hy => by simp only [map_add,hx,hy]) ?_
      intro a x hx
      by_cases h : x = 0
      · simp [h]
      have ha := nonzero_weight F hx h
      obtain ⟨B,_,hB⟩ := bound F hu a ha x hx
      rw [hD _ _ hx,map_smul]
      apply growth_of_span F hsp l hl D hD a ha _ (C * B)
      intro n
      have he : (F ^ n) (s w x) = s (z^n*w*(z^n)⁻¹) ((F ^ n) x) := by
        change (s z ^ n) (s w x) = s _ ((s z ^ n) x)
        rw [← map_zpow,← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul s,
          ← map_mul s,inv_mul_cancel_right]
      rw [he,mul_assoc C B]
      exact (hb n _).trans (mul_le_mul_of_nonneg_left (hB n) hC)
    obtain ⟨P,hP⟩ := weight F hs (fun a => (l a)⁻¹)
    have hleft : Function.LeftInverse P D := by
      refine by_gen F hs (fun x => P (D x) = x) (by simp) ?_ ?_
      · intro x y hx hy
        rw [map_add,map_add,hx,hy]
      intro a x hx
      rw [hD _ _ hx,map_smul,hP a x hx,smul_inv_smul₀ (hl0 a)]
    exact hlc (hfinite D hleft.injective der comm _ v hv0 (hD c v hv))
  refine by_gen F hs _ ⟨0,by simp⟩ ?_ ?_
  · rintro x y ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hA n) (hB n))
  intro a x hx
  by_cases hx0 : x = 0
  · exact ⟨0,by simp [hx0]⟩
  obtain ⟨C,_,hC⟩ := bound F hu a (nonzero_weight F hx hx0) x hx
  exact ⟨C,fun n => by simpa only [hunit a x hx hx0,one_zpow,mul_one] using hC n⟩

end WeilOut
end

theorem Conjectures.LanglandsBridges.AlbertParameterContinuousExtension : (by
  classical
  exact
    ∀ (k : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
      (L : ℕ → Subfield k) (v : k → ℚ)
      (Γ G : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [T2Space Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
      (∀ x y : k, x ≠ 0 → y ≠ 0 →
        v (x*y) = v x + v y ∧ (v x = v y ↔ ‖x‖ = ‖y‖)) →
      Monotone L → (∀ x : k, ∃ i, x ∈ L i) →
      (∀ i, IsClosed ((L i) : Set k) ∧
        ∀ r : ℝ, IsCompact {x : k | x ∈ L i ∧ ‖x‖ ≤ r}) →
      let I := Fin 27
      let V := I → k
      let M := Matrix I I k
      ∀ (A : G →* M) (J : V →ₗ[k] V →ₗ[k] V),
        Topology.IsClosedEmbedding A →
        (∀ x : M, (x ∈ Set.range A ↔
          IsUnit x ∧ ∀ a b, x.mulVec (J a b) = J (x.mulVec a) (x.mulVec b))) →
        ∀ (W N : Subgroup Γ) (z : ↥W) (σ : ↥W →* G),
          Dense (W : Set Γ) → N ≤ W → N.Normal → IsClosed (N : Set Γ) →
          (∀ w : ↥W, ∃ x : ↥N, ∃ m : ℤ, (w : Γ) = (x : Γ) * (z : Γ)^m) →
          (∀ d : ℕ, 0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
            ∀ x : ↥N, ∀ m : ℤ, ((x : Γ) * (z : Γ)^m ∈ U → (d : ℤ) ∣ m)) →
          ContinuousOn σ {w : ↥W | (w : Γ) ∈ N} →
          Set.Finite {g : G | ∀ w : ↥W, g * σ w = σ w * g} →
          (∃! f : Γ →* G, Continuous f ∧ ∀ w : ↥W, f (w : Γ) = σ w) ∧
          (∀ f : Γ →* G, Continuous f → (∀ w : ↥W, f (w : Γ) = σ w) →
            (∃ i, ∀ x : Γ, ∀ a b, A (f x) a b ∈ L i) ∧
            (∀ U : Subgroup Γ, U ≤ N →
              ((∀ x : ↥U, f (x : Γ) = 1) ↔
               (∀ w : ↥W, (w : Γ) ∈ U → σ w = 1))))) := by
  classical
  intro k _ _ _ L v Γ G _ _ _ _ _ _ _ _ _ _ hu hv hmono hcov hcompact I V M A J hA him
    W N z σ hd hn hnormal hclosed hgen hmod hσ hfin
  have : IsUltrametricDist k := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hu
  have : TotallyDisconnectedSpace G := by
    refine ⟨?_⟩
    intro S _ hS x hx y hy
    apply hA.injective
    ext i j
    have hh := (hS.image (fun g => A g i j)
      (hA.continuous.matrix_elem i j).continuousOn).subsingleton
    exact hh (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
  let s : W →* (V ≃ₗ[k] V) := (WeilOut.rep A).comp σ
  have hdec (w : W) : ∃ t : ℤ, (w : Γ) * (z : Γ)^t ∈ N := by
    obtain ⟨x,m,hm⟩ := hgen w
    exact ⟨-m, by rw [hm,zpow_neg,mul_inv_cancel_right]; exact x.property⟩
  have hconj (w : W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (x : V),
      ‖s (z^n*w*(z^n)⁻¹) x‖ ≤ C * ‖x‖ := by
    obtain ⟨K,hK,hmem⟩ := WeilOut.conj_compact W N z σ hn hnormal hclosed hdec hσ w
    obtain ⟨C,hC,he⟩ := WeilOut.action_bound A hA.continuous K hK
    exact ⟨C,hC,fun n => he _ (hmem n)⟩
  have hb : ∀ x : V, ∃ C : ℝ, ∀ n : ℤ, ‖(s z ^ n) x‖ ≤ C := by
    refine WeilOut.finite_slope s z J hu (IsAlgClosed.splits _) hconj ?_
      (WeilOut.scale_char v hv) ?_
    · intro w
      exact ((him _).mp ⟨σ w,rfl⟩).2
    intro D hD hmul hcomm a x hx he
    let T : M := Matrix.toLin'.symm D
    have heq (u : V) : T.mulVec u = D u := by
      change (Matrix.toLin' (Matrix.toLin'.symm D)) u = _
      rw [LinearEquiv.apply_symm_apply]
    have hT : IsUnit T := by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      intro y u hy
      apply hD
      rwa [heq,heq] at hy
    obtain ⟨g,hg⟩ := (him T).mpr ⟨hT,fun u w => by simp only [heq,hmul]⟩
    apply WeilOut.finite_norm A σ hfin g _ a x hx
    · rw [hg,heq,he]
    · intro w
      apply hA.injective
      rw [map_mul,map_mul,hg]
      apply Matrix.mulVec_injective
      funext y
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,heq,heq]
      exact hcomm w y
  have hz : IsCompact (closure (Set.range fun n : ℤ => σ z ^ n)) := by
    refine WeilOut.power_compact L hmono hcov (fun i => (hcompact i).2) A hA (σ z) ?_
    intro x
    obtain ⟨C,hC⟩ := hb x
    refine ⟨C,fun n => ?_⟩
    change ‖WeilOut.rep A (σ z ^ n) x‖ ≤ C
    rw [map_zpow]
    exact hC n
  refine ⟨WeilOut.extend W N z σ hd hn hnormal hclosed hdec hmod hσ hz,?_⟩
  intro f hf he
  refine ⟨WeilOut.single_field L hmono hcov (fun i => (hcompact i).1)
    (A.comp f) (hA.continuous.comp hf),?_⟩
  intro U hU
  constructor
  · intro h w hw
    rw [← he]
    exact h ⟨_,hw⟩
  · intro h x
    let w : W := ⟨x,hn (hU x.property)⟩
    exact (he w).trans (h w x.property)
