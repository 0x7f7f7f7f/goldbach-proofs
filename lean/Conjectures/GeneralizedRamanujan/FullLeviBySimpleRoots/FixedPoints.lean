import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.ProjectiveOrbits
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Reflections
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.TorusLines

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


variable {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V)


theorem fixed_lines_trans [IsAlgClosed K] (T : TorusChart r G)
    (hc : ZClosed G) (hr : Regular (ST.coords G) ρ)
    {v w : V} (hv : v ≠ 0) (ht : T.t.range ≤ LineStab ρ v)
    (hu : T.t.range ≤ LineStab ρ w)
    (he : ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v) :
    ∃ g : G, g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) ∧
      ∃ c : K, c ≠ 0 ∧ w = c • ρ g v := by
  obtain ⟨g,a,ha,e⟩ := he
  have hf : ∀ t, g.val⁻¹ * T.t t * g.val ∈ LineStab ρ v :=
    fun t => (stab_translates ρ ha g e (torusMon T t)).mp (hu ⟨_,rfl⟩)
  obtain ⟨z,hz,hn,d,hd,eq⟩ :=
    fixed_lift T _ (lineStab_closed ρ hc hr v hv) (LineStab_le ρ v) ht g.val g.property hf
  let k : G := ⟨d,LineStab_le ρ v hd⟩
  let y : G := ⟨z,hz⟩
  have eg : y * k = g := Subtype.ext eq
  obtain ⟨b,hb⟩ := (mem_lineStab ρ v k).mp hd
  have b0 : b ≠ 0 := fun h => action_ne ρ hv k (by rw [hb,h,zero_smul])
  refine ⟨y,hn,a*b,mul_ne_zero ha b0,?_⟩
  rw [e,← eg,map_mul,mul_apply_eq_comp,hb,map_smul,smul_smul]

theorem regular_sub (hr : Regular (ST.coords G) ρ) (h : B ≤ G) :
    Regular (ST.coords B) (ρ.comp (Subgroup.inclusion h)) := by
  intro v l
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hr v l
  exact ⟨⟨p,fun g => hp (Subgroup.inclusion h g)⟩,⟨q,fun g => hq (Subgroup.inclusion h g)⟩⟩

theorem component_le {S : Subgroup (MatGroup n K)} (hi : ZIrreducible B) (h : B ≤ S) :
    B ≤ partGroup S :=
  fun _ hx => ⟨B,hi,h,B.one_mem,hx⟩

theorem borel_point [IsAlgClosed K] [Module.Finite K V] (hB : IsBorelOf B G)
    (hr : Regular (ST.coords G) ρ)
    (U : Set V) (hU : ClosedCone K U) (hne : ∃ v ∈ U, v ≠ 0)
    (hst : ∀ g : G, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ v ∈ U, v ≠ 0 ∧ B ≤ LineStab ρ v := by
  obtain ⟨v,hv,hv0,h⟩ :=
    borel_fixed B hB.2.2.1 hB.2.2.2.1 (ρ.comp (Subgroup.inclusion hB.1))
      (regular_sub ρ hr hB.1) U hU hne (fun b => hst (Subgroup.inclusion hB.1 b))
  exact ⟨v,hv,hv0,fun g hg => (mem_lineStab ρ v ⟨_,hB.1 hg⟩).mpr (h ⟨g,hg⟩)⟩

theorem borel_is_part (hc : ZClosed G) (hB : IsBorelOf B G)
    (hr : Regular (ST.coords G) ρ) {v : V} (hv : v ≠ 0)
    (hs : Group.IsSolvable (LineStab ρ v)) (hb : B ≤ LineStab ρ v) :
    partGroup (LineStab ρ v) = B := by
  have le : partGroup (LineStab ρ v) ≤ LineStab ρ v := part_subset _
  have solv : Group.IsSolvable (partGroup (LineStab ρ v)) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective le)
  exact hB.2.2.2.2 _ (component_le hB.2.2.1 hb) (le.trans (LineStab_le ρ v))
    (part_closed _ (lineStab_closed ρ hc hr v hv)) (irr_part _) solv

structure FlagOrbit (U : Set V) (v : V) (T : TorusChart r G) (B : Subgroup (MatGroup n K)) : Prop where
  regular : Regular (ST.coords G) ρ
  closed : ClosedCone K U
  base : v ∈ U
  nonzero : v ≠ 0
  fixed : T.t.range ≤ LineStab ρ v
  borel : partGroup (LineStab ρ v) = B
  stable : ∀ g : G, ∀ w ∈ U, ρ g w ∈ U
  transitive : ∀ w ∈ U, w ≠ 0 → ∃ (g : G) (a : K), a ≠ 0 ∧ w = a • ρ g v
  solvable : ∀ w ∈ U, w ≠ 0 → Group.IsSolvable (LineStab ρ w)

theorem make_orbit [IsAlgClosed K] [Module.Finite K V]
    (hc : ZClosed G) (hi : ZIrreducible G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B) (hr : Regular (ST.coords G) ρ)
    (C : Set V) (hC : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hst : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C)
    (hsolv : ∀ v ∈ C, v ≠ 0 → Group.IsSolvable (LineStab ρ v)) :
    ∃ (U : Set V) (v : V), U ⊆ C ∧ FlagOrbit ρ U v T B := by
  obtain ⟨U,hUC,cu,ne,su,tr⟩ := minimal_orbit G hc hi ρ hr C hC hne hst
  obtain ⟨v,hv,hv0,hb⟩ := borel_point ρ hB hr U cu ne su
  exact ⟨U,v,hUC,hr,cu,hv,hv0,ht.trans hb,borel_is_part ρ hc hB hr hv0
    (hsolv v (hUC hv) hv0) hb,su,tr v hv hv0,fun w hw => hsolv w (hUC hw)⟩

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS ST Finset
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]

omit [IsAlgClosed K] in
theorem wt_sum {ι : Type} (f : ι → Weight r) (s : Finset ι) (t : SplitPoints r K) :
    wtEval (∑ i ∈ s, f i) t = ∏ i ∈ s, wtEval (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wtEval]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,←ih]
    exact PI.CQ.character_add _ _ _

omit [IsAlgClosed K] in
theorem hom_character (f : SplitPoints r K →* K) (hf : LaurentCoord (f : SplitPoints r K → K)) :
    ∃ a : Weight r, ∀ t, f t = ST.ev a t := by
  have he : f ∈ Set.range (PI.CQ.charHom (n:=r) K) := by
    by_contra h
    apply (linearIndependent_monoidHom (SplitPoints r K) K).notMem_span_image h
    obtain ⟨s,c,hc⟩ := hf
    have eq : (f : SplitPoints r K → K) = ∑ a ∈ s, c a • (ST.ev a : SplitPoints r K → K) := by
      funext t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hc t
    rw [eq]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨PI.CQ.charHom K a,⟨a,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := he
  exact ⟨a,fun _ => rfl⟩

omit [IsAlgClosed K] in
theorem pull_torus (T : TorusChart r G) (g : G)
    (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∃ τ : SplitPoints r K →* SplitPoints r K,
      (∀ t, torusMon T (τ t) = g⁻¹ * torusMon T t * g) ∧
      ∃ e : Weight r →+ Weight r, ∀ a t, wtEval (e a) t = wtEval a (τ t) := by
  classical
  have hh (t : SplitPoints r K) :
      ∃ s : SplitPoints r K, torusMon T s = g⁻¹ * torusMon T t * g := by
    have he := (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
    obtain ⟨s,hs⟩ := (he _).mp (show T.t t ∈ (T.t.range : Set (MatGroup n K)) from ⟨t,rfl⟩)
    rw [inv_inv] at hs
    exact ⟨s,Subtype.ext hs⟩
  choose y hy using hh
  have inj : Function.Injective (torusMon T) :=
    fun _ _ h => T.injective (congrArg Subtype.val h)
  let τ : SplitPoints r K →* SplitPoints r K :=
    { toFun := y
      map_one' := inj (by simp [hy])
      map_mul' := by intro t s; apply inj; rw [hy,map_mul,map_mul,hy,hy]; group }
  have hτ (t : SplitPoints r K) : torusMon T (τ t) = g⁻¹ * torusMon T t * g := hy t
  let χ (i : Fin r) : SplitPoints r K →* K :=
    { toFun := fun t => (τ t i : K)
      map_one' := by simp
      map_mul' := by intros; simp }
  have hχ (i : Fin r) : LaurentCoord (χ i : SplitPoints r K → K) := by
    obtain ⟨p,hp⟩ := T.inverse i
    have H : Morph G (fun y => g⁻¹ * y * g) :=
      ((morph_const G g⁻¹).mul (morph_id G)).mul (morph_const G g)
    let f : G → K := fun y => MvPolynomial.eval (ST.coords G y) p
    have hf : f ∈ Rg G := (mem_regAlg _ _).mpr ⟨p,fun _ => rfl⟩
    have h0 := reg_torus T _ ((mem_regAlg _ _).mp (H.precomp hf))
    have eq : (χ i : SplitPoints r K → K) = fun t => f (g⁻¹ * torusMon T t * g) := by
      funext t
      rw [← hτ]
      exact (hp (τ t)).symm
    rw [eq]
    exact h0
  choose b hb using fun i => hom_character (χ i) (hχ i)
  let e : Weight r →+ Weight r :=
    { toFun := fun a => ∑ i, a i • b i
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib] }
  refine ⟨τ,hτ,e,fun a t => ?_⟩
  change wtEval (∑ i, a i • b i) t = ∏ i, (τ t i) ^ a i
  rw [wt_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wt_smul,show wtEval (b i) t = τ t i from Units.ext (hb i t).symm]

def ActsOnWeights (T : TorusChart r G) (g : G) (e : Weight r ≃+ Weight r) : Prop :=
  ∀ t s, torusMon T s = g⁻¹ * torusMon T t * g → ∀ a, wtEval (e a) t = wtEval a s

theorem weight_equiv (T : TorusChart r G) (g : G)
    (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∃ e : Weight r ≃+ Weight r, ActsOnWeights T g e := by
  obtain ⟨τ,hτ,e,he⟩ := pull_torus T g hn
  obtain ⟨η,hη,d,hd⟩ := pull_torus T g⁻¹
    ((Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn)
  have inj : Function.Injective (torusMon T) :=
    fun _ _ h => T.injective (congrArg Subtype.val h)
  have h1 (t) : τ (η t) = t := inj (by rw [hτ,hη]; group)
  have h2 (t) : η (τ t) = t := inj (by rw [hη,hτ]; group)
  have h3 (a) : d (e a) = a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    exact congrArg Units.val (show wtEval (d (e a)) t = wtEval a t by rw [hd,he,h1])
  have h4 (a) : e (d a) = a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    exact congrArg Units.val (show wtEval (e (d a)) t = wtEval a t by rw [he,hd,h2])
  let E : Weight r ≃+ Weight r := ⟨⟨e,d,h3,h4⟩,e.map_add⟩
  refine ⟨E,fun t s h a => ?_⟩
  have eq : s = τ t := inj (h.trans (hτ t).symm)
  exact eq.symm ▸ he a t

variable {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

omit [IsAlgClosed K] in
theorem VWeight.scaled {v : V} {a : Weight r} (h : VWeight T ρ a v) (c : K) :
    VWeight T ρ a (c • v) := by
  intro t
  rw [map_smul,h t,smul_comm]

theorem VWeight.unique {v : V} {a b : Weight r} (ha : VWeight T ρ a v)
    (hb : VWeight T ρ b v) (hv : v ≠ 0) : a = b := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have he : (ST.ev a t - ST.ev b t) • v = 0 := by
    rw [sub_smul,←ha t,←hb t,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hv)

omit [IsAlgClosed K] in
theorem VWeight.move {v : V} {a : Weight r} (h : VWeight T ρ a v)
    (g : G) (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)))
    {e : Weight r ≃+ Weight r} (he : ActsOnWeights T g e) : VWeight T ρ (e a) (ρ g v) := by
  intro t
  obtain ⟨τ,hτ,_⟩ := pull_torus T g hn
  have e1 : torusMon T t * g = g * torusMon T (τ t) := by rw [hτ]; group
  have e2 : ST.ev (e a) t = ST.ev a (τ t) := congrArg Units.val (he t _ (hτ t) a)
  rw [←mul_apply_eq_comp,←map_mul,e1,map_mul,mul_apply_eq_comp,h (τ t),map_smul,e2]

theorem HomCone.vertex (hc : HomCone ρ C) (D : VSplit T ρ) (a : Weight r)
    (ha : a ∈ FixWeights T ρ C) :
    (∃ L : Weight r →+ ℤ, ∀ b ∈ FixWeights T ρ C, b ≠ a → L b < L a) ∧
    (∀ v ∈ C, v ≠ 0 → VWeight T ρ a v →
      ∀ w ∈ C, VWeight T ρ a w → ∃ c : K, w = c • v) := by
  classical
  obtain ⟨b,d,⟨u,hu,hu0,hb⟩,hm,hp⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  obtain ⟨v,hv,hv0,hva⟩ := ha
  obtain ⟨g,hn,c,hc0,he⟩ :=
    fixed_lines_trans ρ T hc.hc hc.hr hv0 hva.stab hb.stab (hc.trans _ hv hv0 _ hu hu0)
  obtain ⟨e,het⟩ := weight_equiv T g hn
  have hea : e a = b := by
    have ht := (hva.move g hn het).scaled c
    rw [←he] at ht
    exact ht.unique hb hu0
  constructor
  · let L : Weight r →+ ℤ :=
      { toFun := fun x => pairing (e x) d
        map_zero' := by simp [pairing]
        map_add' := by intro x y;rw [map_add,pair_add] }
    refine ⟨L,?_⟩
    rintro f ⟨z,hz,hz0,hzf⟩ hne
    have hez : e f ∈ FixWeights T ρ C :=
      ⟨_,hc.stable g _ hz,action_ne ρ hz0 g,hzf.move g hn het⟩
    change pairing (e f) d < pairing (e a) d
    rw [hea]
    exact hm _ (D.fixed_cloud C hez) (by rw [←hea]; exact e.injective.ne hne)
  intro y hy hy0 hya z hz hza
  by_cases hz0 : z = 0
  · exact ⟨0,by rw [hz0,zero_smul]⟩
  obtain ⟨w,hw⟩ := hc.projected_line D b (D.project_self hb hu0).1 hp
  have hvw (y : V) (hy : y ∈ C) (hy0 : y ≠ 0) (hya : VWeight T ρ a y) :
      ∃ k : K, k • w = ρ g y := by
    have h := hya.move g hn het
    rw [hea] at h
    have hm := hw _ (hc.stable g y hy)
    rw [(D.project_self h (action_ne ρ hy0 g)).2] at hm
    exact Submodule.mem_span_singleton.mp hm
  obtain ⟨k,hk⟩ := hvw y hy hy0 hya
  obtain ⟨l,hl⟩ := hvw z hz hz0 hza
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact action_ne ρ hy0 g (hk.symm.trans (zero_smul _ _))
  have eq : ρ g z = (l*k⁻¹) • ρ g y := by
    rw [←hl,←hk, mul_smul,inv_smul_smul₀ hk0]
  refine ⟨l*k⁻¹,?_⟩
  have h := congrArg (ρ g⁻¹) eq
  simpa only [map_smul,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    using h

theorem HomCone.no_middle (hc : HomCone ρ C) (D : VSplit T ρ)
    (a b c : Weight r) (ha : a ∈ FixWeights T ρ C) (hb : b ∈ FixWeights T ρ C)
    (hc' : c ∈ FixWeights T ρ C) (i j : ℤ) (hi : 0 < i) (hj : 0 < j)
    (he : i • a + j • b = (i+j) • c) : a = c := by
  obtain ⟨L,hL⟩ := (hc.vertex D c hc').1
  by_contra hn
  have ha' := hL _ ha hn
  have hb' : L b ≤ L c := (eq_or_ne b c).elim (fun e => by rw [e]) (fun h => (hL _ hb h).le)
  have h := congrArg L he
  rw [map_add,map_zsmul,map_zsmul,map_zsmul] at h
  change i * L a + j * L b = (i+j) * L c at h
  rw [add_mul] at h
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha' hi)
    (mul_le_mul_of_nonneg_left hb' hj.le)).ne h

theorem HomCone.ray_no_middle (hc : HomCone ρ C) (D : VSplit T ρ)
    (a δ : Weight r) (hδ : δ ≠ 0) {i j k : ℤ} (hij : i < j) (hjk : j < k)
    (hi : a + i • δ ∈ FixWeights T ρ C)
    (hj : a + j • δ ∈ FixWeights T ρ C)
    (hk : a + k • δ ∈ FixWeights T ρ C) : False := by
  have e : (k-j) • (a + i • δ) + (j-i) • (a + k • δ) =
      ((k-j)+(j-i)) • (a + j • δ) := by
    funext l
    change (k-j) * (a l + i * δ l) + (j-i) * (a l + k * δ l) =
      ((k-j)+(j-i)) * (a l + j * δ l)
    ring
  have h := hc.no_middle D _ _ _ hi hk hj _ _ (sub_pos.mpr hjk) (sub_pos.mpr hij) e
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hδ
  exact hij.ne (mul_right_cancel₀ (show δ l ≠ 0 from hl)
    (show i * δ l = j * δ l from congrFun (add_left_cancel h) l))

theorem HomCone.ray_endpoints (hc : HomCone ρ C) (D : VSplit T ρ)
    (a δ : Weight r) (hδ : δ ≠ 0) {i j : ℤ} (hij : i < j)
    (hi : a + i • δ ∈ FixWeights T ρ C) (hj : a + j • δ ∈ FixWeights T ρ C)
    (k : ℤ) (hk : a + k • δ ∈ FixWeights T ρ C) : k = i ∨ k = j := by
  rcases lt_trichotomy k i with h|h|h
  · exact False.elim (hc.ray_no_middle D a δ hδ h hij hk hi hj)
  · exact Or.inl h
  rcases lt_trichotomy k j with w|w|w
  · exact False.elim (hc.ray_no_middle D a δ hδ h w hi hk hj)
  · exact Or.inr w
  exact False.elim (hc.ray_no_middle D a δ hδ hij w hi hj hk)

end
end FL
end

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {H : Subgroup (MatGroup n K)}

def raySubspace (T : TorusChart r H) (a : Weight r) : Submodule K (ST.Mat n K) := by
  let L : Set (ST.Mat n K) := {g | ∀ i j,
    (fun t => ((T.t t).val * g * ((T.t t)⁻¹).val) i j) ∈ rayAlg a}
  have h0 : L.Nonempty := by
    refine ⟨0,fun i j => ?_⟩
    simp only [mul_zero,zero_mul,Matrix.zero_apply]
    exact const_mem _ _
  have ha : ∀ g h, g ∈ L → h ∈ L → g + h ∈ L := by
    intro g h hg hh i j
    simp only [mul_add,add_mul,Matrix.add_apply]
    exact (rayAlg a).add_mem (hg i j) (hh i j)
  have hs : ∀ (c : K) (g : ST.Mat n K), g ∈ L → c • g ∈ L := by
    intro c g hg i j
    simp only [mul_smul_comm,smul_mul_assoc,Matrix.smul_apply]
    exact (rayAlg a).smul_mem (hg i j) c
  exact Submodule.ofLinearComb L h0 fun g hg h hh a b => ha _ _ (hs a g hg) (hs b h hh)

theorem linear_eq (f : ST.Mat n K →ₗ[K] K) (x : ST.Mat n K) :
    (∑ i, ∑ j, x i j * f (Matrix.single i j 1)) = f x := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := f.map_smul (x i j) (Matrix.single i j 1)
  rw [Matrix.smul_single,smul_eq_mul,mul_one,smul_eq_mul] at h
  exact h.symm

theorem closure_subspace (U : Submodule K (ST.Mat n K))
    (H : Subgroup (MatGroup n K)) (b : Bool)
    (x : MatGroup n K) (hx : ∀ p : Reg n K, (∀ g ∈ H, MvPolynomial.eval (entriesInv g) p = 0) →
      MvPolynomial.eval (entriesInv x) p = 0)
    (h : ∀ g ∈ H, (if b then g.val else (g⁻¹).val) ∈ U) :
    (if b then x.val else (x⁻¹).val) ∈ U := by
  classical
  by_contra ht
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem ht
  let p : Reg n K := ∑ i, ∑ j, MvPolynomial.X (b,i,j) *
    MvPolynomial.C (f (Matrix.single i j 1))
  have he (g : MatGroup n K) :
      MvPolynomial.eval (entriesInv g) p = f (if b then g.val else (g⁻¹).val) := by
    simp only [p,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,entriesInv]
    cases b
    · exact linear_eq f _
    · exact linear_eq f _
  apply hf
  rw [← he]
  exact hx p fun g hg => (he g).trans (LinearMap.mem_ker.mp (hker (h g hg)))

theorem aligned_closed (T : TorusChart r H) (a : Weight r) : ZClosed (aligned T a) := by
  intro x hx
  refine ⟨?_,?_⟩
  · exact closure_subspace (raySubspace T a) (aligned T a) true x hx (fun _ hg => hg.1)
  · exact closure_subspace (raySubspace T a) (aligned T a) false x hx (fun _ hg => hg.2)

variable [IsAlgClosed K]

theorem flip_weight (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    (g : MatGroup n K) (hg : g ∈ H) (hn : g ∉ T.t.range) (hu : g ∈ aligned T a)
    (hnorm : ∀ t, g * T.t t * g⁻¹ ∈ T.t.range) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, g * T.t t * g⁻¹ = T.t s ∧ wtEval a s = (wtEval a t)⁻¹ := by
  obtain ⟨b,he,hr⟩ := coroot_formula T H le_rfl a ha g hg hn hu hnorm
  refine ⟨_,hr t,?_⟩
  rw [← wt_reflect,reflWeight,he,show (2:ℤ) = 1+1 by norm_num,add_smul,one_smul,
    show a - (a + a) = -a by abel,show -a = (-1:ℤ) • a by simp,wt_smul,zpow_neg_one]

def rayNorm (T : TorusChart r H) (a : Weight r) : Subgroup (MatGroup n K) :=
  normGrp T ⊓ aligned T a

theorem ray_action (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {g : MatGroup n K} (hg : g ∈ rayNorm T a) (hn : g ∉ T.t.range) (t : SplitPoints r K) :
    ∃ s : SplitPoints r K, g * T.t t * g⁻¹ = T.t s ∧ wtEval a s = (wtEval a t)⁻¹ := by
  refine flip_weight T a ha g hg.1.1 hn hg.2 ?_ t
  intro v
  have hh : g ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) := hg.1.2
  exact (hh _).mp ⟨v,rfl⟩

theorem ray_product (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {g h : MatGroup n K} (hg : g ∈ rayNorm T a) (hh : h ∈ rayNorm T a)
    (hgn : g ∉ T.t.range) (hhn : h ∉ T.t.range) : g*h ∈ T.t.range := by
  by_contra hn
  have e : a = -a := by
    apply PI.CQ.character_unique (K:=K)
    intro t
    obtain ⟨s,hs,es⟩ := ray_action T a ha hh hhn t
    obtain ⟨v,hv,ev⟩ := ray_action T a ha hg hgn s
    obtain ⟨w,hw,ew⟩ := ray_action T a ha ((rayNorm T a).mul_mem hg hh) hn t
    have eq : v = w := by
      apply T.injective
      rw [← hv,← hs,← hw]
      group
    rw [eq,es,inv_inv] at ev
    change (wtEval a t).val = (wtEval (-a) t).val
    rw [show -a = (-1:ℤ) • a by simp,wt_smul,zpow_neg_one,← ew,ev]
  apply ha
  funext i
  have he := congrFun e i
  change a i = -(a i) at he
  change a i = 0
  omega

theorem ray_cosets (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    {w : MatGroup n K} (hw : w ∈ rayNorm T a) (hn : w ∉ T.t.range)
    {g : MatGroup n K} (hg : g ∈ rayNorm T a) :
    g ∈ T.t.range ∨ ∃ t, w * T.t t = g := by
  by_cases h : g ∈ T.t.range
  · exact Or.inl h
  obtain ⟨t,ht⟩ := ray_product T a ha ((rayNorm T a).inv_mem hw) hg
    (fun h' => hn ((Subgroup.inv_mem_iff _).mp h')) h
  exact Or.inr ⟨t,by rw [ht,mul_inv_cancel_left]⟩

omit [IsAlgClosed K] in
theorem ray_inter_closed (T : TorusChart r H) (a : Weight r)
    {D : Subgroup (MatGroup n K)} (hc : ZClosed D) : ZClosed (D ⊓ aligned T a) := by
  intro x hx
  exact ⟨hc x fun p h => hx p fun g hg => h g hg.1,
    aligned_closed T a x fun p h => hx p fun g hg => h g hg.2⟩

theorem ray_lift (T : TorusChart r H) (a : Weight r) (D : Subgroup (MatGroup n K))
    (hc : ZClosed D) (hd : D ≤ H) (ht : T.t.range ≤ D)
    (g : MatGroup n K) (hg : g ∈ H) (ga : g ∈ aligned T a) (hf : ∀ t, g⁻¹*T.t t*g ∈ D) :
    ∃ w ∈ rayNorm T a, ∃ d ∈ D, w*d = g := by
  have htc : T.t.range ≤ D ⊓ aligned T a := le_inf ht (torus_aligned T a)
  obtain ⟨w,hw,hn,d,hd',rfl⟩ :=
    fixed_lift T _ (ray_inter_closed T a hc) (inf_le_left.trans hd) htc g hg
      (fun t => ⟨hf t,(aligned T a).mul_mem
        ((aligned T a).mul_mem ((aligned T a).inv_mem ga) (torus_aligned T a ⟨t,rfl⟩)) ga⟩)
  have e : w ∈ aligned T a := by
    simpa only [mul_inv_cancel_right] using
      (aligned T a).mul_mem ga ((aligned T a).inv_mem hd'.2)
  exact ⟨w,⟨⟨hw,hn⟩,e⟩,d,hd'.1,rfl⟩

theorem ray_fixed {Y : Type} (T : TorusChart r H) (a : Weight r) (ha : a ≠ 0)
    (D : Subgroup (MatGroup n K)) (hc : ZClosed D) (hd : D ≤ H) (ht : T.t.range ≤ D)
    (f : MatGroup n K → Y) (hinv : ∀ x ∈ H, ∀ d ∈ D, f (x*d) = f x)
    (g : MatGroup n K) (hg : g ∈ H) (ga : g ∈ aligned T a) (gf : ∀ t, g⁻¹*T.t t*g ∈ D)
    (h : MatGroup n K) (hh : h ∈ H) (ha' : h ∈ aligned T a) (hf : ∀ t, h⁻¹*T.t t*h ∈ D) :
    f g = f 1 ∨ f h = f 1 ∨ f g = f h := by
  obtain ⟨w,hw,d,hd',rfl⟩ := ray_lift T a D hc hd ht g hg ga gf
  obtain ⟨v,hv,u,hu,rfl⟩ := ray_lift T a D hc hd ht h hh ha' hf
  rw [hinv _ hw.1.1 _ hd',hinv _ hv.1.1 _ hu]
  have h0 {x} (hx : x ∈ T.t.range) : f x = f 1 := by
    simpa using hinv 1 H.one_mem x (ht hx)
  by_cases hn : w ∈ T.t.range
  · exact Or.inl (h0 hn)
  rcases ray_cosets T a ha hw hn hv with hy|⟨t,rfl⟩
  · exact Or.inr (Or.inl (h0 hy))
  exact Or.inr (Or.inr (hinv w hw.1.1 _ (ht ⟨t,rfl⟩)).symm)

end
end FL
end
