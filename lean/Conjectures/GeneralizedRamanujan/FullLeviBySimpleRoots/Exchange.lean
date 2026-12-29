import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.FixedPoints
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Streams

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V}

def alongPath (T : TorusChart r G) (δ : Weight r) (u : G) (z : K) : G :=
  ⟨path T δ u.val z,by
    rw [path]
    split
    · exact G.one_mem
    · exact stable_of_le T.inside _ _ u.property⟩

omit [IsAlgClosed K] in
theorem alongPath_ne (T : TorusChart r G) (δ : Weight r) (u : G) (z : Kˣ) :
    alongPath T δ u z = torusMon T (coEval δ z) * u * (torusMon T (coEval δ z))⁻¹ := by
  apply Subtype.ext
  change path T δ u.val z = _
  rw [path,dite_eq_right z.ne_zero,Units.mk0_val]
  rfl

theorem alongPath_poly (hr : Regular (ST.coords G) ρ) (hδ : δ ≠ 0)
    (hu : u.val ∈ posStream T G δ) (y : V) (l : V →ₗ[K] K) :
    ∃ p : Polynomial K, ∀ z : K, l (ρ (alongPath T δ u z) y) = p.eval z := by
  obtain ⟨g,hg⟩ := path_poly (posRay_direction hδ) hu
  obtain ⟨q,hq⟩ := (hr y l).1
  refine ⟨MvPolynomial.aeval (vec g) q,fun z => ?_⟩
  refine (hq _).trans ?_
  rw [← aeval_scalar,MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  have e : (fun i => Polynomial.aeval z (vec g i)) = ST.coords G (alongPath T δ u z) := by
    funext i
    have h := (vec_map (Polynomial.aeval z).toRingHom g i).symm
    change Polynomial.aeval z (vec g i) = vec (plug z g) i at h
    rw [hg] at h
    exact h
  rw [e]

omit [IsAlgClosed K] in
theorem VSplit.project_act (D : VSplit T ρ) (hb : b ∈ D.S) (v : V)
    (t : SplitPoints r K) : D.P b (ρ (torusMon T t) v) = ev b t • D.P b v := by
  rw [← mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply]

theorem VSplit.path_low (D : VSplit T ρ) (hr : Regular (ST.coords G) ρ)
    (hδ : δ ≠ 0) (hu : u.val ∈ posStream T G δ) (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hle : pairing b δ ≤ pairing a δ) :
    D.P b (ρ u v) = D.P b v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨p,hp⟩ := alongPath_poly hr hδ hu v (l.comp (D.P b))
  let d := (pairing a δ - pairing b δ).toNat
  let z0 := l (D.P b (ρ u v))
  have h1 (z : Kˣ) : (z:K)^d * p.eval (z:K) = z0 := by
    rw [← hp,LinearMap.comp_apply,alongPath_ne,← map_inv,map_mul,map_mul,
      mul_apply_eq_comp,mul_apply_eq_comp,hv,map_smul,map_smul,map_smul,
      D.project_act hb,map_smul]
    change _ = l _
    have hc : (z:K)^d * (ev a (coEval δ z)⁻¹ * ev b (coEval δ z)) = 1 := by
      rw [← Units.val_pow_eq_pow_val,ev,ev,← Units.val_mul,← Units.val_mul]
      rw [show (coEval δ z)⁻¹ = coEval δ z⁻¹ by funext i; simp [coEval],eval_pair,eval_pair,inv_zpow,← zpow_neg,← zpow_add,
        ← zpow_natCast,← zpow_add]
      rw [show (d : ℤ) + (-pairing a δ + pairing b δ) = 0 by dsimp [d];omega,zpow_zero]
      rfl
    rw [smul_eq_mul,map_smul,smul_eq_mul,← mul_assoc (ev a _),← mul_assoc,hc,one_mul]
  have hp' : Polynomial.X^d * p = Polynomial.C z0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
    intro z hz
    change Polynomial.eval z _ = Polynomial.eval z _
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    exact h1 (Units.mk0 z hz.2)
  have hzero := congrArg (Polynomial.eval (0:K)) hp'
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,← hp,
    LinearMap.comp_apply,show alongPath T δ u 0 = 1 from Subtype.ext (path_zero T δ u.val),
    map_one,one_apply_eq_self] at hzero
  rw [map_sub,sub_eq_zero]
  by_cases he : a = b
  · subst b
    simpa [d,z0] using hzero.symm
  · have hx : D.P b v = 0 := by
      by_contra hn
      exact he (D.project_eq hv hb hn)
    rw [hx,map_zero,mul_zero] at hzero
    rw [hx,map_zero]
    exact hzero.symm

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3 PI PI.SS ST
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V}

theorem VSplit.aligned_proj (D : VSplit T ρ) (hr : PI.SS.Regular (ST.coords G) ρ)
    (g : G) {a b δ : Weight r} {v : V} (hg : g.val ∈ aligned T δ) (hv : VWeight T ρ a v)
    (hb : b ∈ D.S) (hne : D.P b (ρ g v) ≠ 0) : ∃ k : ℤ, b = a + k • δ := by
  classical
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hne
  obtain ⟨p,hp⟩ := (hr v (l.comp (D.P b))).1
  let h (t : SplitPoints r K) := torusMon T t * g * (torusMon T t)⁻¹
  have ha : ∀ i : PI.Slot n, (fun t => ST.coords G (h t) i) ∈ rayAlg δ := by
    rintro ⟨e,i,j⟩
    cases e
    · have hi (t : SplitPoints r K) : (h t).val⁻¹ =
          T.t t * g.val⁻¹ * (T.t t)⁻¹ := by
        change (T.t t * g.val * (T.t t)⁻¹)⁻¹ = _
        group
      change (fun t => ((h t).val⁻¹).val i j) ∈ rayAlg δ
      simp_rw [hi]
      exact hg.2 i j
    · exact hg.1 i j
  have he (t : SplitPoints r K) :
      MvPolynomial.eval (ST.coords G (h t)) p = ST.ev (b-a) t := by
    rw [← hp]
    change l (D.P b (ρ (h t) v)) = _
    dsimp only [h]
    rw [map_mul,mul_apply_eq_comp,←map_inv,hv,map_smul,map_smul,map_smul,
      map_mul,mul_apply_eq_comp,←mul_apply_eq_comp,D.right t b hb,LinearMap.smul_apply,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_one]
    have hprod : wtEval a t⁻¹ * wtEval b t = wtEval (b-a) t := by
      rw [wt_sub,div_eq_mul_inv,mul_comm]
      simp only [wtEval,Pi.inv_apply,inv_zpow,Finset.prod_inv_distrib]
    exact congrArg Units.val hprod
  have hur : (PI.CQ.charHom K (b-a) : SplitPoints r K → K) ∈ rayAlg δ := by
    change ST.ev (b-a) ∈ rayAlg (K:=K) δ
    rw [← funext he]
    exact poly_many _ _ ha _
  obtain ⟨m,he⟩ := hom_in_ray _ _ hur
  have ht : b-a = m • δ := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    change ST.ev (b-a) t = (wtEval (m • δ) t).val
    rw [wt_smul]
    exact DFunLike.congr_fun he t
  exact ⟨m,by rw [←ht];abel⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V}

def OnRail (D : VSplit T ρ) (δ a : Weight r) (x : V) : Prop :=
  ∀ b ∈ D.S, D.P b x ≠ 0 → ∃ j : ℤ, b = a + j • δ

structure Ends (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V)
    (δ a b : Weight r) : Prop where
  ne : δ ≠ 0
  lo : a ∈ FixWeights T ρ C
  hi : b ∈ FixWeights T ρ C
  dir : ∃ j : ℤ, 0 < j ∧ b = a + j • δ

theorem pair_rail (a b δ : Weight r) (z : ℤ) :
    pairing (a + z • δ) b = pairing a b + z * pairing δ b := by
  rw [show a + z • δ = a - (-z) • δ by rw [neg_smul,sub_neg_eq_add],pair_sub_mul,
    neg_mul,sub_neg_eq_add]

theorem pair_minus (a b : Weight r) : pairing a (-b) = -pairing a b := by
  simp only [pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem pos_pair_self (hδ : δ ≠ 0) : 0 < pairing δ δ := ray_direction hδ δ (self_ray δ)

omit [IsAlgClosed K] in
theorem Ends.lt (e : Ends T ρ C δ a b) : pairing a δ < pairing b δ := by
  obtain ⟨j,hj,rfl⟩ := e.dir
  rw [pair_rail]
  exact lt_add_of_pos_right _ (mul_pos hj (pos_pair_self e.ne))

omit [IsAlgClosed K] in
theorem Ends.different (e : Ends T ρ C δ a b) : a ≠ b := by
  have h := e.lt
  rintro rfl
  exact lt_irrefl _ h

theorem Ends.either (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hc' : c ∈ FixWeights T ρ C) (hs : ∃ k : ℤ, c = a + k • δ) : c = a ∨ c = b := by
  obtain ⟨j,hj,rfl⟩ := e.dir
  obtain ⟨k,rfl⟩ := hs
  rcases hc.ray_endpoints D a δ e.ne (show (0:ℤ) < j from hj)
      (by simpa using e.lo) e.hi k hc' with rfl | rfl
  · left; simp
  · right; rfl

variable {D : VSplit T ρ}

theorem OnRail.top (h : OnRail D δ a x) (hc : HomCone ρ C) (hx : x ∈ C) (hn : x ≠ 0)
    (γ : Weight r) (hγ : pairing δ γ ≠ 0) :
    ∃ b ∈ D.S, D.P b x ≠ 0 ∧ D.P b x ∈ C ∧
      ∀ c ∈ D.S, D.P c x ≠ 0 → c ≠ b → pairing c γ < pairing b γ := by
  classical
  let L := D.S.filter (fun b => D.P b x ≠ 0)
  obtain ⟨k,hk,hkn⟩ := D.supported hn
  obtain ⟨b,hb,hmax⟩ := L.exists_max_image (fun b => pairing b γ)
    ⟨k,Finset.mem_filter.mpr ⟨hk,hkn⟩⟩
  obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hb
  have hi (c : Weight r) (hc : c ∈ D.S) (hc' : D.P c x ≠ 0) (hne : c ≠ b) :
      pairing c γ < pairing b γ := by
    apply lt_of_le_of_ne (hmax c (Finset.mem_filter.mpr ⟨hc,hc'⟩))
    obtain ⟨i,rfl⟩ := h c hc hc'
    obtain ⟨j,rfl⟩ := h b hs hz
    rw [pair_rail,pair_rail]
    exact fun heq => hne (by rw [mul_right_cancel₀ hγ (add_left_cancel heq)])
  exact ⟨b,hs,hz,D.highest hc.closed (hc.t_stable T) x hx b γ hs hi,hi⟩

theorem Ends.bound (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hl : c ∈ D.S) (hn : D.P c x ≠ 0) :
    (c ≠ a → pairing a δ < pairing c δ) ∧ (c ≠ b → pairing c δ < pairing b δ) := by
  have hn' : x ≠ 0 := fun he => hn (by rw [he,map_zero])
  have hp := pos_pair_self e.ne
  obtain ⟨i,hi,hni,hiC,him⟩ := h.top hc hx hn' (-δ) (by rw [pair_minus]; omega)
  obtain ⟨j,hj,hnj,hjC,hjm⟩ := h.top hc hx hn' δ hp.ne'
  constructor
  · intro hca
    have hle : pairing a δ ≤ pairing i δ := by
      rcases e.either hc D ⟨_,hiC,hni,D.is_weight hi _⟩ (h _ hi hni) with eq|eq
      · rw [eq]
      · rw [eq];exact e.lt.le
    by_cases he : c = i
    · subst c
      rcases e.either hc D ⟨_,hiC,hni,D.is_weight hi _⟩ (h _ hi hni) with eq|eq
      · contradiction
      · rw [eq]; exact e.lt
    have hlt := him c hl hn he
    rw [pair_minus,pair_minus] at hlt
    omega
  · intro hcb
    have hle : pairing j δ ≤ pairing b δ := by
      rcases e.either hc D ⟨_,hjC,hnj,D.is_weight hj _⟩ (h _ hj hnj) with eq|eq
      · rw [eq];exact e.lt.le
      · rw [eq]
    by_cases he : c = j
    · subst c
      rcases e.either hc D ⟨_,hjC,hnj,D.is_weight hj _⟩ (h _ hj hnj) with eq|eq
      · rw [eq];exact e.lt
      · contradiction
    exact (hjm c hl hn he).trans_le hle

theorem Ends.only_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hn : x ≠ 0) (hz : D.P b x = 0) : VWeight T ρ a x := by
  obtain ⟨j,hj,hne,hjc,hm⟩ := h.top hc hx hn δ (pos_pair_self e.ne).ne'
  rcases e.either hc D ⟨_,hjc,hne,D.is_weight hj _⟩ (h _ hj hne) with eq|eq
  · subst j
    have hh := D.apply_total x
    rw [Finset.sum_eq_single_of_mem a hj] at hh
    · rw [← hh]
      exact D.is_weight hj _
    intro c hc' hca
    by_contra hn'
    exact ((e.bound hc h hx hc' hn').1 hca).not_ge (hm c hc' hn' hca).le
  · subst j;contradiction

theorem Ends.only_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (h : OnRail D δ a x)
    (hx : x ∈ C) (hn : x ≠ 0) (hz : D.P a x = 0) : VWeight T ρ b x := by
  obtain ⟨j,hj,hne,hjc,hm⟩ := h.top hc hx hn (-δ)
    (by rw [pair_minus]; exact neg_ne_zero.mpr (pos_pair_self e.ne).ne')
  rcases e.either hc D ⟨_,hjc,hne,D.is_weight hj _⟩ (h _ hj hne) with eq|eq
  · subst j;contradiction
  · subst j
    have hh := D.apply_total x
    rw [Finset.sum_eq_single_of_mem b hj] at hh
    · rw [← hh]
      exact D.is_weight hj _
    intro c hc' hcb
    by_contra hn'
    have ht := hm c hc' hn' hcb
    rw [pair_minus,pair_minus] at ht
    exact ((e.bound hc h hx hc' hn').2 hcb).not_ge (neg_lt_neg_iff.mp ht).le

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

theorem VSplit.align_rail (D : VSplit T ρ) (hc : HomCone ρ C) (g : G)
    (hg : g.val ∈ aligned T δ) (hv : VWeight T ρ a v) : OnRail D δ a (ρ g v) :=
  fun _ hb hne => D.aligned_proj hc.hr g hg hv hb hne

theorem OnRail.move (h : OnRail D δ a x) (hc : HomCone ρ C) (g : G)
    (hg : g.val ∈ aligned T δ) : OnRail D δ a (ρ g x) := by
  intro b hb hn
  have ex : ∃ i ∈ D.S, D.P b (ρ g (D.P i x)) ≠ 0 := by
    by_contra! he
    apply hn
    rw [← D.apply_total x,map_sum,map_sum]
    exact Finset.sum_eq_zero he
  obtain ⟨i,hi,hb'⟩ := ex
  obtain ⟨j,hj⟩ := h i hi (fun e => hb' (by rw [e,map_zero,map_zero]))
  obtain ⟨k,hk⟩ := D.aligned_proj hc.hr g hg (D.is_weight hi x) hb hb'
  exact ⟨j+k,by rw [hk,hj,add_smul,add_assoc]⟩

theorem OnRail.of_weight (D : VSplit T ρ) (hv : VWeight T ρ b v) (hs : ∃ k : ℤ, b = a + k • δ) :
    OnRail D δ a v := by
  intro c hc hn
  rwa [← D.project_eq hv hc hn]

theorem VSplit.moved_high (D : VSplit T ρ) (hc : HomCone ρ C) (hδ : δ ≠ 0)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hw : VWeight T ρ a y)
    (hm : u.val ∉ LineStab ρ y) :
    ∃ b, Ends T ρ C δ a b ∧ D.P b (ρ u y) ≠ 0 := by
  have mem := hc.stable u y hy
  have hn := action_ne ρ hy0 u
  have line := D.align_rail hc u hua hw
  obtain ⟨b,hb,hne,hC,htop⟩ := line.top hc mem hn δ (pos_pair_self hδ).ne'
  have ha := (D.project_self hw hy0).1
  have he : a ≠ b := by
    rintro rfl
    apply hm
    refine (mem_lineStab ρ _ u).mpr ⟨1,?_⟩
    rw [one_smul]
    conv_lhs => rw [← D.apply_total (ρ u y)]
    conv_rhs => rw [← D.apply_total y]
    refine Finset.sum_congr rfl fun c hc' => ?_
    by_cases hz : pairing c δ ≤ pairing a δ
    · exact D.path_low hc.hr hδ hu hw hc' hz
    have ne : c ≠ a := fun e => hz (e ▸ le_rfl)
    have hc₀ : D.P c y = 0 := by
      by_contra hn'
      exact ne (D.project_eq hw hc' hn').symm
    rw [hc₀]
    by_contra hn'
    exact hz (htop c hc' hn' ne).le
  have hp : D.P a (ρ u y) ≠ 0 := by
    rw [D.path_low hc.hr hδ hu hw ha le_rfl,(D.project_self hw hy0).2]
    exact hy0
  have lt := htop a ha hp he
  obtain ⟨k,hk⟩ := line b hb hne
  have pos : 0 < k := by
    rw [hk,pair_rail] at lt
    exact pos_of_mul_pos_left (show 0 < k * pairing δ δ by omega) (pos_pair_self hδ).le
  exact ⟨b,⟨hδ,⟨y,hy,hy0,hw⟩,⟨_,hC,hne,D.is_weight hb _⟩,k,pos,hk⟩,hne⟩

theorem Ends.fix_upper (e : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hw : VWeight T ρ b y) : ρ u y = y := by
  have line : OnRail D δ a (ρ u y) :=
    (OnRail.of_weight D hw (by obtain ⟨k,_,hk⟩ := e.dir;exact ⟨k,hk⟩)).move hc u hua
  conv_lhs => rw [← D.apply_total (ρ u y)]
  conv_rhs => rw [← D.apply_total y]
  refine Finset.sum_congr rfl fun c hm => ?_
  by_cases h : pairing c δ ≤ pairing b δ
  · exact D.path_low hc.hr e.ne hu hw hm h
  have hne : c ≠ b := fun he => h (he ▸ le_rfl)
  have he : D.P c y = 0 := by
    by_contra hn
    exact hne (D.project_eq hw hm hn).symm
  rw [he]
  by_contra hn
  exact h ((e.bound hc line (hc.stable u _ hy) hm hn).2 hne).le

theorem ray_neg (hδ : δ ≠ 0) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e) : e δ = -δ := by
  apply PI.CQ.character_unique (K := K)
  intro t
  obtain ⟨s,hs,ht⟩ := ray_action T δ hδ ((rayNorm T δ).inv_mem hw)
    (fun h => hn ((Subgroup.inv_mem_iff _).mp h)) t
  have h' : torusMon T s = w⁻¹ * torusMon T t * w :=
    Subtype.ext (by change T.t s = w.val⁻¹ * T.t t * w.val; rw [inv_inv] at hs;exact hs.symm)
  change ev (e δ) t = ev (-δ) t
  rw [ev,ev,he t s h',ht,show -δ = (-1:ℤ) • δ by simp,wt_smul,zpow_neg_one]

theorem Ends.exchange (p : Ends T ρ C δ a b) (hc : HomCone ρ C) (D : VSplit T ρ)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T w e) : e a = b ∧ e b = a := by
  have swap (d : Weight r) (hd : d ∈ FixWeights T ρ C) (hd' : ∃ i : ℤ, d = a + i • δ) :
      e d = a ∨ e d = b := by
    obtain ⟨v,hv,hv0,hwt⟩ := hd
    have hx := hwt.move w hw.1.2 he
    have hx0 := action_ne ρ hv0 w
    have hr := (OnRail.of_weight D hwt hd').move hc w hw.2
    obtain ⟨hm,hp⟩ := D.project_self hx hx0
    exact p.either hc D ⟨_,hc.stable w _ hv,hx0,hx⟩ (hr _ hm (hp.trans_ne hx0))
  obtain ⟨k,hk,heq⟩ := p.dir
  have ha := swap a p.lo ⟨0,by simp⟩
  have hb := swap b p.hi ⟨k,heq⟩
  have hz : e b = e a - k • δ := by
    rw [heq,map_add,map_zsmul,ray_neg p.ne hw hn he,smul_neg,sub_eq_add_neg]
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · exact False.elim (p.different (e.injective (ha.trans hb.symm)))
    · rw [ha,hb] at hz
      have hlt := p.lt
      rw [hz,pair_sub_mul] at hlt
      have hn' := mul_pos hk (pos_pair_self p.ne)
      omega
  · exact ⟨ha,hb.resolve_right (fun h => p.different (e.injective (ha.trans h.symm)))⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

theorem Ends.left_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) :
    ∀ i ∈ D.S, D.P i x ≠ 0 → i ≠ a → pairing i (-δ) < pairing a (-δ) := by
  intro i hi hn hne
  rw [pair_minus,pair_minus]
  exact neg_lt_neg ((e.bound hc h hx hi hn).1 hne)

theorem Ends.right_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) :
    ∀ i ∈ D.S, D.P i x ≠ 0 → i ≠ b → pairing i δ < pairing b δ :=
  fun _ hi hn => (e.bound hc h hx hi hn).2

theorem Ends.lo_in (e : Ends T ρ C δ a b) (D : VSplit T ρ) : a ∈ D.S :=
  (D.fixed_cloud C e.lo).1

theorem Ends.hi_in (e : Ends T ρ C δ a b) (D : VSplit T ρ) : b ∈ D.S :=
  (D.fixed_cloud C e.hi).1

theorem Ends.proj_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) : D.P a x ∈ C :=
  D.highest hc.closed (hc.t_stable T) x hx a (-δ) (e.lo_in D) (e.left_high hc h hx)

theorem Ends.proj_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) : D.P b x ∈ C :=
  D.highest hc.closed (hc.t_stable T) x hx b δ (e.hi_in D) (e.right_high hc h hx)

theorem Ends.cross (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (h : OnRail D δ a x) (hx : x ∈ C) (l : V →ₗ[K] K)
    (hlo : l (D.P a x) ≠ 0) (hhi : l (D.P b x) ≠ 0) :
    ∃ t : SplitPoints r K, l (ρ (torusMon T t) x) = 0 := by
  obtain ⟨P,hP⟩ := D.contract_poly x a (-δ) l
  obtain ⟨Q,hQ⟩ := D.contract_poly x b δ l
  have hL := e.left_high hc h hx
  have hR := e.right_high hc h hx
  have hP0 : P.eval 0 ≠ 0 := by
    rw [← hP,D.contract_zero x a (-δ) (e.lo_in D) hL]
    exact hlo
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [← hQ,D.contract_zero x b δ (e.hi_in D) hR]
    exact hhi
  let m := (pairing b δ - pairing a δ).toNat
  have hm := e.lt
  have gm (z : Kˣ) : Q.eval (z:K) = (z:K)^m * P.eval (z⁻¹:Kˣ).val := by
    rw [← hP,← hQ,D.contract_eq x b δ hR,D.contract_eq x a (-δ) hL,inv_inv,
      show coEval (-δ) z = coEval δ z⁻¹ by funext i; simp [coEval],
      map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
    congr 1
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,pair_minus,inv_zpow,
      zpow_neg,inv_inv,← zpow_natCast,← zpow_add]
    rw [show (m:ℤ)+pairing a δ = pairing b δ by dsimp [m];omega]
  have hdeg : P.degree ≠ 0 := by
    intro he
    have heq : Q = Polynomial.X^m * Polynomial.C (P.coeff 0) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:K))).mono ?_
      intro z hz
      change Q.eval z = Polynomial.eval z _
      rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
      have hz' : P.eval ((Units.mk0 z hz.2)⁻¹ : Kˣ).val = P.coeff 0 := by
        conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero he.le]
        exact Polynomial.eval_C
      exact (gm (Units.mk0 z hz.2)).trans (congrArg ((z^m)*·) hz')
    apply hQ0
    rw [heq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
       zero_pow (by dsimp [m];omega),zero_mul]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P hdeg
  have nz : z ≠ 0 := by rintro rfl;exact hP0 hz
  let t := Units.mk0 z nz
  have hv : l (D.contract x a (-δ) t) = 0 := (hP z).trans hz
  rw [D.contract_eq x a (-δ) hL,map_smul,smul_eq_mul] at hv
  exact ⟨_,(mul_eq_zero.mp hv).resolve_left (Units.ne_zero _)⟩

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

theorem Ends.flip_lo (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hy : VWeight T ρ a y) : VWeight T ρ b (ρ w y) := by
  obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
  rw [← (e.exchange hc D hw hn hφ).1]
  exact hy.move w hw.1.2 hφ

theorem Ends.flip_hi (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (D : VSplit T ρ) (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hy : VWeight T ρ b y) : VWeight T ρ a (ρ w y) := by
  obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
  rw [← (e.exchange hc D hw hn hφ).2]
  exact hy.move w hw.1.2 hφ

theorem Ends.both (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hx : x ∈ C) (h0 : x ≠ 0) (h : OnRail D δ a x)
    (hx1 : D.P a x ≠ 0) (hx2 : D.P b x ≠ 0) :
    D.P a (ρ w x) ≠ 0 ∧ D.P b (ρ w x) ≠ 0 := by
  have h1 : (w⁻¹).val ∈ rayNorm T δ := (rayNorm T δ).inv_mem hw
  have h2 : (w⁻¹).val ∉ T.t.range := fun h => hn ((Subgroup.inv_mem_iff _).mp h)
  have r := h.move hc w hw.2
  have hz := action_ne ρ h0 w
  have hm := hc.stable w _ hx
  have he : ρ w⁻¹ (ρ w x) = x := by rw [←mul_apply_eq_comp,←map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  constructor
  · intro hb
    have hwt := e.flip_hi hc D h1 h2 (e.only_hi hc r hm hz hb)
    rw [he] at hwt
    exact e.different (D.project_eq hwt (e.hi_in D) hx2)
  · intro ha
    have hwt := e.flip_lo hc D h1 h2 (e.only_lo hc r hm hz ha)
    rw [he] at hwt
    exact e.different (D.project_eq hwt (e.lo_in D) hx1).symm

theorem Ends.kill_high (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y)
    (hub : D.P b (ρ u y) ≠ 0) (hx : x ∈ C) (h : OnRail D δ a x)
    (hx1 : D.P a x ≠ 0) (hx2 : D.P b x ≠ 0) :
    ∃ t : SplitPoints r K, VWeight T ρ a (ρ u (ρ (torusMon T t) x)) := by
  let v := D.P b (ρ u y)
  have hy' : ρ u y ∈ C := hc.stable u _ hy
  have hv : v ∈ C := e.proj_hi hc (D.align_rail hc _ hua hwy) hy'
  have hvw : VWeight T ρ b v := D.is_weight (e.hi_in D) _
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (show v ≠ 0 from hub)
  let L : V →ₗ[K] K := l.comp ((D.P b).comp (ρ u))
  have h1 : L (D.P a x) ≠ 0 := by
    obtain ⟨z,hz⟩ := (hc.vertex D a e.lo).2 y hy hy0 hwy
      _ (e.proj_lo hc h hx) (D.is_weight (e.lo_in D) _)
    have hzne : z ≠ 0 := fun eq => hx1 (by rw [hz,eq,zero_smul])
    rw [hz,map_smul,smul_eq_mul,show L y = 1 from hl,mul_one]
    exact hzne
  have h2 : L (D.P b x) ≠ 0 := by
    obtain ⟨z,hz⟩ := (hc.vertex D b e.hi).2 v hv hub hvw
      _ (e.proj_hi hc h hx) (D.is_weight (e.hi_in D) _)
    have hzne : z ≠ 0 := fun eq => hx2 (by rw [hz,eq,zero_smul])
    have he := e.fix_upper hc D hu hua hv hvw
    have hL : L v = 1 := by
      change l (D.P b (ρ u v)) = 1
      rw [he,(D.project_self hvw hub).2,hl]
    rw [hz,map_smul,smul_eq_mul,hL,mul_one]
    exact hzne
  obtain ⟨t,ht⟩ := e.cross hc h hx L h1 h2
  have hT : (torusMon T t).val ∈ aligned T δ := torus_aligned T δ ⟨_,rfl⟩
  have hZ := (h.move hc _ hT).move hc _ hua
  have hz := hc.stable u _ (hc.stable (torusMon T t) _ hx)
  have hx0 : x ≠ 0 := fun e => hx1 (by rw [e,map_zero])
  have hn := action_ne ρ (action_ne ρ hx0 (torusMon T t)) u
  refine ⟨t,e.only_lo hc hZ hz hn ?_⟩
  obtain ⟨c,he⟩ := (hc.vertex D b e.hi).2 v hv hub hvw
    _ (e.proj_hi hc hZ hz) (D.is_weight (e.hi_in D) _)
  change l (D.P b (ρ u (ρ (torusMon T t) x))) = 0 at ht
  rw [he,map_smul,hl,smul_eq_mul,mul_one] at ht
  rw [he,ht,zero_smul]

theorem Ends.switch (e : Ends T ρ C δ a b) (hc : HomCone ρ C)
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y)
    (hub : D.P b (ρ u y) ≠ 0) :
    ∃ t : SplitPoints r K, VWeight T ρ b (ρ (w⁻¹ * (u * torusMon T t) * w * u) y) := by
  have hv : D.P a (ρ u y) ≠ 0 := by
    rw [D.path_low hc.hr e.ne hu hwy (e.lo_in D) le_rfl,(D.project_self hwy hy0).2]
    exact hy0
  have hux := hc.stable u _ hy
  have r := D.align_rail hc u hua hwy
  obtain ⟨hx1,hx2⟩ := e.both hc hw hn hux (action_ne ρ hy0 u) r hv hub
  obtain ⟨t,ht⟩ := e.kill_high hc hu hua hy hy0 hwy hub
    (hc.stable w _ hux) (r.move hc w hw.2) hx1 hx2
  refine ⟨t,?_⟩
  simp only [map_mul,mul_apply_eq_comp]
  exact e.flip_lo hc D (w := w⁻¹) ((rayNorm T δ).inv_mem hw)
    (fun h => hn ((Subgroup.inv_mem_iff _).mp h)) ht

end
end FL
end

section
namespace FL
noncomputable section
open ST PI PI.SS
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c δ : Weight r} {g u w : G}
    {V : Type} [AddCommGroup V] [Module K V] {ρ : G →* Module.End K V}
    {x y v : V} {C : Set V} {D : VSplit T ρ}

theorem no_double_fix (D : VSplit T ρ) (hc : HomCone ρ C) (hδ : δ ≠ 0)
    {w u : G} (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hua : u.val ∈ aligned T δ)
    (hy : y ∈ C) (hy0 : y ≠ 0) (hwy : VWeight T ρ a y) (hm : u.val ∉ LineStab ρ y)
    (_hv : v ∈ C) (hv0 : v ≠ 0) (hwv : VWeight T ρ c v) (hwm : w.val ∉ LineStab ρ v)
    (hf : u.val ∈ LineStab ρ v) (hf' : u.val ∈ LineStab ρ (ρ w v)) : False := by
  obtain ⟨b,e,hb⟩ := D.moved_high hc hδ hu hua hy hy0 hwy hm
  obtain ⟨t,ht⟩ := e.switch hc hw hn hu hua hy hy0 hwy hb
  let g := w⁻¹ * (u * torusMon T t) * w * u
  have hg : VWeight T ρ b (ρ g y) := ht
  have hg0 : ρ g y ≠ 0 := action_ne ρ hy0 _
  have hgY : g.val ∉ LineStab ρ y := by
    intro hh
    obtain ⟨l,hl⟩ := (mem_lineStab ρ y g).mp hh
    exact e.different (VWeight.unique (hl.symm ▸ hwy.scaled l) hg hg0)
  have hgV : g.val ∈ LineStab ρ v := by
    obtain ⟨φ,hφ⟩ := weight_equiv T w hw.1.2
    have hfix : (torusMon T t).val ∈ LineStab ρ (ρ w v) :=
      (hwv.move w hw.1.2 hφ).stab ⟨_,rfl⟩
    have hh : (u * torusMon T t).val ∈ LineStab ρ (ρ w v) :=
      (LineStab ρ (ρ w v)).mul_mem hf' hfix
    have e' := (stab_translates ρ (v:=v) (w:=ρ w v) one_ne_zero w
      (one_smul K _).symm (u * torusMon T t)).mp hh
    exact (LineStab ρ v).mul_mem e' hf
  let L := LineStab ρ v ⊓ LineStab ρ y
  have hcL : ZClosed L := by
    intro x hx
    exact ⟨lineStab_closed ρ hc.hc hc.hr v hv0 _ (fun p h => hx p fun g hg => h g hg.1),
      lineStab_closed ρ hc.hc hc.hr y hy0 _ (fun p h => hx p fun g hg => h g hg.2)⟩
  have hl : L ≤ G := inf_le_left.trans (LineStab_le ρ v)
  have htL : T.t.range ≤ L := le_inf hwv.stab hwy.stab
  have hgt (r : SplitPoints r K) : g.val⁻¹ * T.t r * g.val ∈ L := by
    refine ⟨(LineStab ρ v).mul_mem ((LineStab ρ v).mul_mem
      ((LineStab ρ v).inv_mem hgV) (hwv.stab ⟨r,rfl⟩)) hgV, ?_⟩
    exact (stab_translates ρ (v:=y) (w:=ρ g y) one_ne_zero g
      (one_smul K _).symm (torusMon T r)).mp (hg.stab ⟨r,rfl⟩)
  have hga : g.val ∈ aligned T δ := by
    let S := aligned T δ
    have ht : (torusMon T t).val ∈ S := torus_aligned T δ ⟨_,rfl⟩
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.inv_mem hw.2)
      (S.mul_mem hua ht)) hw.2) hua
  obtain ⟨z,hz,d,hd,hzd⟩ := ray_lift T δ L hcL hl htL _ g.property hga hgt
  have hzv : z ∈ LineStab ρ v := by
    rw [← hzd] at hgV
    exact (Subgroup.mul_mem_cancel_right (LineStab ρ v) hd.1).mp hgV
  rcases ray_cosets T δ hδ hw hn hz with hz'|⟨q,hq⟩
  · apply hgY
    rw [← hzd]
    exact (LineStab ρ y).mul_mem (hwy.stab hz') hd.2
  · apply hwm
    rw [← hq] at hzv
    exact (Subgroup.mul_mem_cancel_right (LineStab ρ v) (hwv.stab ⟨q,rfl⟩)).mp hzv

end
end FL
end
