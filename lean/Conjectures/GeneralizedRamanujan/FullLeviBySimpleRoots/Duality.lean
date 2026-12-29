import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.FixedPoints

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS ST Finset Module
noncomputable section

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (MatGroup n K)}
    {V : Type} [AddCommGroup V] [Module K V]
    {T : TorusChart r G} {ρ : G →* Module.End K V} {C : Set V}

theorem VSplit.scalar_hit (D : VSplit T ρ) (v : V) (f : Module.Dual K V) (h : f v ≠ 0) :
    ∃ i ∈ D.S, f (D.P i v) ≠ 0 := by
  by_contra! hn
  apply h
  rw [← D.apply_total v,map_sum]
  exact Finset.sum_eq_zero hn

theorem detects_span (hspan : Submodule.span K C = ⊤) {f : Module.Dual K V} (hf : f ≠ 0) :
    ∃ x ∈ C, f x ≠ 0 := by
  by_contra! h
  apply hf
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  exact Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx)

theorem VSplit.point_peak [Infinite K] (D : VSplit T ρ)
    (hc : HomCone ρ C) (x : V) (hx : x ∈ C) (hn : x ≠ 0) :
    ∃ i ∈ D.S, D.P i x ≠ 0 ∧ D.P i x ∈ C := by
  classical
  obtain ⟨j,hj,hj'⟩ := D.supported hn
  obtain ⟨b,hb⟩ := sep_height D.S
  let s := D.S.filter (fun i => D.P i x ≠ 0)
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => pairing i b)
    ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  refine ⟨i,hi,hne,D.highest hc.closed (hc.t_stable T) x hx i b hi ?_⟩
  intro k hk hk0 he
  exact lt_of_le_of_ne (hm k (mem_filter.mpr ⟨hk,hk0⟩)) (fun h => he (hb hk hi h))

variable [IsAlgClosed K]

theorem VWeight.dual_pair {a b : Weight r} {v : V} {f : Module.Dual K V}
    (hv : VWeight T ρ a v) (hf : VWeight T (dualAct G ρ) b f) (h : f v ≠ 0) : b = -a := by
  apply PI.CQ.character_unique (K:=K)
  intro t
  have e := congrArg (fun l : Module.Dual K V => l v) (hf t)
  change f (ρ ((torusMon T t)⁻¹) v) = ST.ev b t * f v at e
  rw [← map_inv,hv t⁻¹,map_smul,smul_eq_mul] at e
  change ST.ev b t = ST.ev (-a) t
  rw [← mul_right_cancel₀ h e]
  simp only [ST.ev,wtEval,Pi.inv_apply,Pi.neg_apply,inv_zpow,zpow_neg]

theorem HomCone.dual_pairing (hc : HomCone ρ C) (D : VSplit T ρ)
    (hspan : Submodule.span K C = ⊤) {Y : Set (Module.Dual K V)}
    (hcY : ClosedCone K Y) (hnY : ∃ f ∈ Y, f ≠ 0)
    (hsY : ∀ g : G, ∀ f ∈ Y, dualAct G ρ g f ∈ Y)
    (E : VSplit T (dualAct G ρ))
    (a b : Weight r) (hm : ∀ i ∈ D.cloud C, i ≠ a → pairing i b < pairing a b)
    (v : V) (hv : v ∈ C) (hne : v ≠ 0) (ha : VWeight T ρ a v) :
    ∃ f : Module.Dual K V, f ∈ Y ∧ VWeight T (dualAct G ρ) (-a) f ∧ f v ≠ 0 := by
  obtain ⟨l,hl,hl0⟩ := hnY
  obtain ⟨x,hx,hxl⟩ := detects_span hspan hl0
  have hx0 : x ≠ 0 := fun e => hxl (by rw [e,map_zero])
  obtain ⟨g,c,_,rfl⟩ := hc.trans v hv hne x hx hx0
  let f := dualAct G ρ g⁻¹ l
  have hf : f v ≠ 0 := by
    change l (ρ g⁻¹⁻¹ v) ≠ 0
    rw [inv_inv]
    intro h
    exact hxl (by rw [map_smul,h,smul_zero])
  obtain ⟨i,hi,he⟩ := E.scalar_hit f (Module.Dual.eval K V v) hf
  have eq : i = -a := ha.dual_pair (E.is_weight hi f) he
  subst i
  refine ⟨E.P (-a) f,?_,E.is_weight hi f,he⟩
  refine E.highest hcY (fun t => hsY (torusMon T t)) f (hsY _ _ hl) (-a) (-b) hi ?_
  intro j hj hjn hja
  obtain ⟨w,hw,hw'⟩ := detects_span hspan hjn
  obtain ⟨d,hd,hd'⟩ := D.scalar_hit w _ hw'
  have eq : j = -d := (D.is_weight hd w).dual_pair (E.is_weight hj f) hd'
  subst j
  have hdc : d ∈ D.cloud C := ⟨hd,w,hw,fun h => hd' (by rw [h,map_zero])⟩
  have heq (u : Weight r) : pairing (-u) (-b) = pairing u b := by
    simp only [pairing,Pi.neg_apply,neg_mul_neg]
  rw [heq,heq]
  exact hm d hdc (fun e => hja (congrArg Neg.neg e))

theorem HomCone.dual_detect [Module.Finite K V] (hc : HomCone ρ C) (T : TorusChart r G)
    (hspan : Submodule.span K C = ⊤) {Y : Set (Module.Dual K V)}
    (hcY : ClosedCone K Y) (hnY : ∃ f ∈ Y, f ≠ 0)
    (hsY : ∀ g : G, ∀ f ∈ Y, dualAct G ρ g f ∈ Y)
    (x : V) (hx : x ∈ C) (hne : x ≠ 0) :
    ∃ (f : Module.Dual K V) (a : Weight r), f ∈ Y ∧ VWeight T (dualAct G ρ) a f ∧ f x ≠ 0 := by
  classical
  obtain ⟨D⟩ := split_rep T ρ hc.hr
  obtain ⟨E⟩ := split_rep T _ (dual_regular G ρ hc.hr)
  obtain ⟨a,b,⟨v,hv,hv0,hva⟩,hm,_⟩ := D.peak hc.closed hc.nonzero (hc.t_stable T)
  obtain ⟨l,hl,hla,hlv⟩ := hc.dual_pairing D hspan hcY hnY hsY E a b hm v hv hv0 hva
  obtain ⟨i,hi,hi0,hiC⟩ := D.point_peak hc x hx hne
  obtain ⟨g,hg,c,_,he⟩ := fixed_lines_trans ρ T hc.hc hc.hr hi0 (D.is_weight hi x).stab
    hva.stab (hc.trans _ hiC hi0 _ hv hv0)
  have hgn : (g⁻¹).val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K)) :=
    (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hg
  obtain ⟨e,he'⟩ := weight_equiv T g⁻¹ hgn
  let f := dualAct G ρ g⁻¹ l
  have hfw : VWeight T (dualAct G ρ) (e (-a)) f := hla.move _ hgn he'
  have hfi : f (D.P i x) ≠ 0 := by
    change l (ρ g⁻¹⁻¹ (D.P i x)) ≠ 0
    rw [inv_inv]
    intro hz
    exact hlv (by rw [he,map_smul,hz,smul_zero])
  refine ⟨f,_,hsY _ _ hl,hfw,?_⟩
  have hwi := (D.is_weight hi x).dual_pair hfw hfi
  rw [← D.apply_total x,map_sum,Finset.sum_eq_single_of_mem _ hi]
  · exact hfi
  · intro j hj hji
    by_contra h
    exact hji (neg_injective ((D.is_weight hj x).dual_pair hfw h |>.symm.trans hwi))

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

theorem FlagOrbit.toHomCone (h : FlagOrbit ρ C v T B) (hc : ZClosed G)
    (hi : ZIrreducible G) : HomCone ρ C := by
  refine ⟨hc,hi,h.regular,h.closed,⟨v,h.base,h.nonzero⟩,h.stable,?_⟩
  intro x hx hx0 y hy hy0
  obtain ⟨g,a,ha,rfl⟩ := h.transitive _ hx hx0
  obtain ⟨k,b,hb,rfl⟩ := h.transitive _ hy hy0
  refine ⟨k*g⁻¹,b/a,div_ne_zero hb ha,?_⟩
  rw [map_smul,smul_smul,div_mul_cancel₀ _ ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]

theorem sub_stable (h : HomCone ρ C) : Stable ρ (Submodule.span K C) := by
  intro g
  change Submodule.span K C ≤ (Submodule.span K C).comap (ρ g)
  exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (h.stable g x hx)

theorem HomCone.to_span (h : HomCone ρ C) :
    HomCone (subAction (sub_stable h)) ((Submodule.span K C).subtype ⁻¹' C) := by
  let L := Submodule.span K C
  obtain ⟨x,hx,hx0⟩ := h.nonzero
  refine ⟨h.hc,h.hi,h.hr.subAction _,h.closed.restrict L,
    ⟨⟨x,Submodule.subset_span hx⟩,hx,fun he => hx0 (congrArg Subtype.val he)⟩,?_,?_⟩
  · exact fun g w hw => h.stable g _ hw
  intro y hy hy0 z hz hz0
  obtain ⟨g,a,ha,he⟩ := h.trans _ hy (fun e => hy0 (Subtype.ext e)) _ hz
    (fun e => hz0 (Subtype.ext e))
  exact ⟨g,a,ha,Subtype.ext he⟩

theorem spans_span (C : Set V) :
    Submodule.span K ((Submodule.span K C).subtype ⁻¹' C) = ⊤ := by
  let L := Submodule.span K C
  rw [eq_top_iff]
  intro x _
  have h : x.val ∈ Submodule.span K C := x.property
  suffices ∀ h : x.val ∈ L, (⟨x.val,h⟩ : L) ∈ Submodule.span K (L.subtype ⁻¹' C) from this _
  generalize x.val = y at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy => intro h; exact Submodule.subset_span hy
  | zero => intro h; exact (Submodule.span K (L.subtype ⁻¹' C)).zero_mem
  | add a b ha hb ia ib => intro h;exact Submodule.add_mem _ (ia ha) (ib hb)
  | smul c a ha ih => intro h;exact Submodule.smul_mem _ c (ih ha)

theorem cone_constant [IsAlgClosed K] [Module.Finite K V] (hC : ClosedCone K C)
    {D : Subgroup (MatGroup n K)} (hi : ZIrreducible D)
    (u : D → V) (hu : ∀ x, u x ∈ C) (h0 : u 1 ≠ 0)
    (hr : ∀ l : V →ₗ[K] K, RegOn (coords D) fun x => l (u x))
    (hdet : ∀ v ∈ C, v ≠ 0 → ∃ l : V →ₗ[K] K, l v ≠ 0 ∧ ∀ x, l (u x) = l (u 1)) :
    ∀ x : D, u x = u 1 := by
  obtain ⟨l,hl,hlc⟩ := hdet _ (hu 1) h0
  let Y := {y : V | y ∈ C ∧ ∀ b : V →ₗ[K] K, (∀ x, b (u x) = b (u 1)) →
    l (u 1) * b y = b (u 1) * l y}
  have hy : ClosedCone K Y := by
    constructor
    · rintro t v ⟨hv,he⟩
      refine ⟨hC.1 _ _ hv,fun b hb => ?_⟩
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,he b hb,mul_left_comm]
    intro v hv
    refine ⟨hC.2 _ (fun p h => hv p (fun _ h' => h _ h'.1)),fun b hb => ?_⟩
    have hc := hv (MvPolynomial.C (l (u 1)) * MvPolynomial.X b -
      MvPolynomial.C (b (u 1)) * MvPolynomial.X l)
    simp only [map_sub,map_mul,eval_C,eval_X,sub_eq_zero] at hc
    exact hc fun _ h => h.2 b hb
  have huy : ∀ x, u x ∈ Y := by
    intro x
    refine ⟨hu x,fun b hb => ?_⟩
    rw [hb x,hlc x,mul_comm]
  have hline (v : V) (hv : v ∈ Y) (hn : v ≠ 0) : l v ≠ 0 := by
    intro he
    obtain ⟨b,hb,hbc⟩ := hdet _ hv.1 hn
    exact (mul_ne_zero hl hb) ((hv.2 b hbc).trans (by rw [he,mul_zero]))
  let _ := PI.SS.domain_of_irred hi
  intro x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro b
  have hp : ∃ a : K, ∀ g, b (u g) = a * l (u g) := by
    by_contra h
    obtain ⟨w,hw,hn,e⟩ := cone_specialize (coords D) u hr hy huy l b 1 hl h
    exact hline _ hw hn e
  obtain ⟨a,ha⟩ := hp
  rw [map_sub,ha x,ha 1,hlc x,sub_self]

end
end FL
end

section
namespace FL
open ST PI PI.SS InnerForms
open ResearchSupport.Defs.Ramanujan.C3
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n r : ℕ}
    {G B H : Subgroup (MatGroup n K)}


open Module
variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : G →* Module.End K V} {T : TorusChart r G}
  {C : Set V} {v : V}

variable [IsAlgClosed K] {D : Subgroup (MatGroup n K)}

def Silent (T : TorusChart r G) (ρ : G →* Module.End K V) (C : Set V)
    (D : Subgroup (MatGroup n K)) : Prop :=
  ∀ w ∈ C, w ≠ 0 → T.t.range ≤ LineStab ρ w → D ≤ LineStab ρ w


omit [IsAlgClosed K] in
theorem FlagOrbit.silent_conj (hv : FlagOrbit ρ C v T B) (hs : Silent T ρ C D)
    (hi : ZIrreducible D) (hd : D ≤ G)
    (g : G) (hn : g.val ∈ Subgroup.normalizer (T.t.range : Set (MatGroup n K))) :
    ∀ x ∈ D, g.val⁻¹*x*g.val ∈ B := by
  have hb : T.t.range ≤ LineStab ρ (ρ g v) := by
    intro x hx
    let a : G := ⟨x,T.inside hx⟩
    refine (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm a).mpr ?_
    apply hv.fixed
    have hn' := (Subgroup.normalizer (T.t.range : Set (MatGroup n K))).inv_mem hn
    have h := (hn' x).mp hx
    rw [inv_inv] at h
    exact h
  have le := hs _ (hv.stable g _ hv.base) (action_ne ρ hv.nonzero g) hb
  intro x hx
  rw [← hv.borel]
  refine ⟨_,irr_translate (show Irr (D : Set (MatGroup n K)) from hi) g.val⁻¹ g.val,
    ?_,⟨1,D.one_mem,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (stab_translates ρ one_ne_zero g (one_smul K (ρ g v)).symm ⟨y,hd hy⟩).mp (le hy)

theorem FlagOrbit.silent_transport {W : Type} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hv : FlagOrbit ρ C v T B) (hB : IsBorelOf B G)
    (hs : Silent T ρ C D) (hi : ZIrreducible D) (hd : D ≤ G)
    {σ : G →* Module.End K W} {Y : Set W} (hy : HomCone σ Y) :
    Silent T σ Y D := by
  obtain ⟨y,yy,yn,yb⟩ := borel_point σ hB hy.hr Y hy.closed hy.nonzero hy.stable
  have ty : T.t.range ≤ LineStab σ y := by
    apply le_trans _ yb
    rw [← hv.borel]
    exact split_part _ T.t hv.fixed
  intro w hw hw0 htw
  obtain ⟨g,hg,a,ha,he⟩ := fixed_lines_trans σ T hy.hc hy.hr yn ty htw
    (hy.trans _ yy yn _ hw hw0)
  intro x hx
  exact (stab_translates σ ha g he ⟨x,hd hx⟩).mpr (yb (hv.silent_conj hs hi hd g hg x hx))

omit [IsAlgClosed K] in
theorem commutator_fixed {W : Type} [AddCommGroup W] [Module K W]
    {σ : G →* Module.End K W} {w : W} (x y : G)
    (hx : x.val ∈ LineStab σ w) (hy : y.val ∈ LineStab σ w) :
    σ (x*y*x⁻¹*y⁻¹) w = w := by
  have hx' : (x⁻¹).val ∈ LineStab σ w := (LineStab σ w).inv_mem hx
  have hy' : (y⁻¹).val ∈ LineStab σ w := (LineStab σ w).inv_mem hy
  obtain ⟨a,ha⟩ := (mem_lineStab σ w x⁻¹).mp hx'
  obtain ⟨b,hb⟩ := (mem_lineStab σ w y⁻¹).mp hy'
  calc
    _ = σ (x*y) (σ x⁻¹ (σ y⁻¹ w)) := by rw [map_mul _ _ y⁻¹,map_mul _ _ x⁻¹];rfl
    _ = σ (x*y) (σ y⁻¹ (σ x⁻¹ w)) := by
      apply congrArg (σ (x*y))
      rw [hb,ha,map_smul,map_smul,ha,hb,smul_comm]
    _ = w := by rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
      mul_inv_cancel_right,mul_inv_cancel,map_one,one_apply_eq_self]

theorem FlagOrbit.silent_fix_all {W : Type} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hv : FlagOrbit ρ C v T B) (hB : IsBorelOf B G)
    (hs : Silent T ρ C D) (hi : ZIrreducible D) (hd : D ≤ G)
    {σ : G →* Module.End K W} {Y : Set W} (hy : HomCone σ Y)
    (hspan : Submodule.span K Y = ⊤)
    (x y : D) (z : W) (hz : z ∈ Y) :
    σ (Subgroup.inclusion hd (x*y*x⁻¹*y⁻¹)) z = z := by
  classical
  by_cases h0 : z = 0
  · simp [h0]
  let τ := dualAct G σ
  have hrτ := dual_regular G σ hy.hr
  have hC : ClosedCone K (Set.univ : Set (Module.Dual K W)) :=
    ⟨fun _ _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K h0
  have hn : l ≠ 0 := fun h => one_ne_zero (hl.symm.trans (by rw [h];rfl))
  obtain ⟨U,_,hcl,hne,hst,htr⟩ := minimal_orbit G hy.hc hy.hi τ hrτ _ hC ⟨l,trivial,hn⟩
    (fun _ _ _ => trivial)
  have hτ : HomCone τ U := ⟨hy.hc,hy.hi,hrτ,hcl,hne,hst,htr⟩
  have silentτ := hv.silent_transport hB hs hi hd hτ
  let ι := Subgroup.inclusion hd
  let c : D → D := fun d => d*y*d⁻¹*y⁻¹
  have hc : Morph D c := (((morph_id D).mul (morph_const D y)).mul (morph_id D).inv).mul
    (morph_const D y).inv
  let u := fun d => σ (ι (c d)) z
  have u1 : u 1 = z := by simp [u,c,ι]
  have hr (f : W →ₗ[K] K) : RegOn (coords D) (fun d => f (u d)) := by
    have ha := (regular_sub σ hy.hr hd z f).1
    exact (mem_regAlg _ _).mp (hc.precomp ((mem_regAlg _ _).mpr ha))
  have det : ∀ w ∈ Y, w ≠ 0 → ∃ f : W →ₗ[K] K, f w ≠ 0 ∧ ∀ d, f (u d) = f (u 1) := by
    intro w hw hwn
    obtain ⟨f,a,hf,ha,hn⟩ := hy.dual_detect T hspan hcl hne hst _ hw hwn
    have fn : f ≠ 0 := fun e => hn (by rw [e];rfl)
    have hfix := silentτ f hf fn ha.stab
    refine ⟨f,hn,fun d => ?_⟩
    rw [u1]
    have hcom := commutator_fixed (σ := τ) (w := f) (ι y) (ι d) (hfix y.property) (hfix d.property)
    have he : (ι y * ι d * (ι y)⁻¹ * (ι d)⁻¹)⁻¹ = ι (c d) := by simp [c,mul_assoc]
    change f (σ (ι (c d)) z) = f z
    rw [← he]
    exact DFunLike.congr_fun hcom z
  exact (cone_constant hy.closed hi u (fun d => hy.stable _ _ hz) (u1.symm ▸ h0) hr det x).trans u1

end
end FL
end
