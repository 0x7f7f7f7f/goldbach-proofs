import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Duality
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Exchange
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.FixedPoints
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Flags
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Streams

/- SPDX-License-Identifier: Apache-2.0 -/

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

def LineFlags (ρ : G →* End K V) (C : Set V) :=
  ∀ v ∈ C, v ≠ 0 → ∃ F : ℕ → Submodule K (Fin n → K), Monotone F ∧
    (∀ i ≤ n, finrank K (F i) = i) ∧
      ∀ g ∈ LineStab ρ v, ∀ i, ∀ x ∈ F i, Matrix.toLin' g.val x ∈ F i

variable [IsAlgClosed K]

theorem full_flags (hG : GeomReductive G) (hB : IsBorelOf B G)
    (T : TorusChart r G) (ht : T.t.range ≤ B) :
    ∃ (ρ : G →* End K (FP K n)) (C : Set (FP K n)) (v : FP K n),
      FlagOrbit ρ C v T B ∧ LineFlags ρ C := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨σ,Y,hr,hy,hn,hs,hf⟩ := flag_model G
  have hf' : LineFlags σ Y := by
    intro v hv h0
    obtain ⟨F,hM,hD,hI⟩ := hf v hv h0
    refine ⟨F,hM,hD,fun g hg => ?_⟩
    let u : G := ⟨g,LineStab_le σ v hg⟩
    exact hI u ((mem_lineStab _ _ u).mp hg)
  have hsol : ∀ v ∈ Y, v ≠ 0 → Group.IsSolvable (LineStab σ v) := by
    intro v hv h0
    obtain ⟨F,hM,hD,hI⟩ := hf' v hv h0
    exact flag_solvable _ F hM hD hI
  obtain ⟨U,v,hUY,hs⟩ := make_orbit σ hG.1 hG.2.1 hB T ht hr Y hy hn hs hsol
  exact ⟨σ,U,v,hs,fun x hx => hf' x (hUY hx)⟩

/-- The subgroup which preserves every torus-fixed line in the orbit. -/
def coreT (T : TorusChart r G) (ρ : G →* End K V) (C : Set V) :
    Subgroup (MatGroup n K) :=
  G ⊓ ⨅ w ∈ C, ⨅ (_ : w ≠ 0) (_ : T.t.range ≤ LineStab ρ w), LineStab ρ w

omit [IsAlgClosed K] in
theorem le_coreT {D : Subgroup (MatGroup n K)} :
    D ≤ coreT T ρ C ↔ D ≤ G ∧ Silent T ρ C D := by
  simp only [coreT,le_inf_iff,le_iInf_iff,Silent]

omit [IsAlgClosed K] in
theorem mem_coreT {x : MatGroup n K} :
    x ∈ coreT T ρ C ↔ x ∈ G ∧ ∀ w ∈ C, w ≠ 0 → T.t.range ≤ LineStab ρ w →
      x ∈ LineStab ρ w := by
  simp only [coreT, Subgroup.mem_inf,Subgroup.mem_iInf]

variable [Module.Finite K V]

theorem FlagOrbit.rigid (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) :
    partGroup (coreT T ρ C) = T.t.range := by
  let D := partGroup (coreT T ρ C)
  have hD : ZIrreducible D := irr_part _
  have le : D ≤ coreT T ρ C := part_subset _
  obtain ⟨hd,sil⟩ := le_coreT.mp le
  have hT : T.t.range ≤ D := split_part _ T.t
    (le_coreT.mpr ⟨T.inside,fun _ _ _ h => h⟩)
  obtain ⟨F,hM,hR,hs⟩ := hf v h.base h.nonzero
  have hI : ∀ x ∈ D, ∀ i, ∀ w ∈ F i, Matrix.toLin' x.val w ∈ F i :=
    fun _ hx => hs _ (sil v h.base h.nonzero h.fixed hx)
  have ho := h.toHomCone hG.1 hG.2.1
  have hC : ∀ g ∈ G, ∀ x ∈ D, ∀ y ∈ D, ∀ i, ∀ w ∈ F i,
      Matrix.toLin' (g*(x*y*x⁻¹*y⁻¹)*g⁻¹).val w ∈ F i := by
    intro g hg x hx y hy
    apply hs
    let a : G := ⟨g,hg⟩
    let s : D := ⟨x,hx⟩
    let t : D := ⟨y,hy⟩
    let u := Subgroup.inclusion hd (s*t*s⁻¹*t⁻¹)
    have he : ρ u (ρ a⁻¹ v) = ρ a⁻¹ v := by
      have hb := h.stable a⁻¹ v h.base
      let z : Submodule.span K C := ⟨_,Submodule.subset_span hb⟩
      have e := h.silent_fix_all hB sil hD hd ho.to_span (spans_span C) s t z hb
      exact congrArg Subtype.val e
    refine (mem_lineStab ρ v (a*u*a⁻¹)).mpr ⟨1,?_⟩
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,he,← mul_apply_eq_comp,← map_mul,
      mul_inv_cancel,map_one,one_apply_eq_self,one_smul]
  have abb := no_invisible hG hD hd F hM hR hI hC
  refine le_antisymm (fun x hx => T.maximal x (hd hx) (fun t => ?_)) hT
  exact (abb x hx _ (hT ⟨t,rfl⟩)).eq

theorem FlagOrbit.normalizes (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {x : MatGroup n K} (hx : x ∈ coreT T ρ C) :
    x ∈ normGrp T := by
  have hxG := (mem_coreT.mp hx).1
  refine ⟨hxG,torus_norm T hxG ?_⟩
  intro z hz
  have eq := h.rigid hf hG hB
  have hn : NormalIn (coreT T ρ C) (coreT T ρ C) :=
    ⟨le_rfl,fun _ hu _ hy => (coreT T ρ C).mul_mem
      ((coreT T ρ C).mul_mem hu hy) ((coreT T ρ C).inv_mem hu)⟩
  rw [← eq] at hz ⊢
  exact (part_normal hn).2 x hx _ hz

end
end FL
end

section
namespace FL
noncomputable section
open ST Polynomial
open ResearchSupport.Defs.Ramanujan.C3
open PI.CQ.Tangent (OH atPoint)

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {Y X₀ : Mat n K}
    {u : K → MatGroup n K} {g : GroupMatrices n K[X]}

/-- A closed immersion of the affine line contains the universal point
of any matrix subgroup whose field points lie on that line. -/
theorem root_universal (hu : RootMap T H a u) (he : ∀ z : K, plug z g = u z)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) :
    ∃ t : OH D, plug t g = uni D := by
  obtain ⟨_,_,_,_,_,⟨p,hp⟩,_⟩ := hu
  let t := MvPolynomial.aeval (R := K)
    (fun b : Fin n × Fin n => (uni D).val b.1 b.2) p
  have htt (h : D) : plug (atPoint (OH D) h t) g = h.val := by
    let f := atPoint (OH D) h
    have ht (i j : Fin n) : f ((uni D).val i j) = h.val.val i j := gen_eval (true,i,j) h
    have eq : f t = MvPolynomial.eval (fun b : Fin n × Fin n => h.val.val b.1 b.2) p := by
      unfold t
      rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval]
      simp only [ht]
    obtain ⟨z,hz⟩ := hr h.property
    change plug (f t) g = h.val
    rw [eq,← hz,hp,he]
  refine ⟨t,Units.ext ?_⟩
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext h
  have e := htt h
  rw [← map_plug] at e
  exact (congrArg (fun A : MatGroup n K => A.val i j) e).trans
    (gen_eval (true,i,j) h).symm

theorem root_point {A : Type} [CommRing A] [Algebra K A] (hu : RootMap T H a u)
    (he : ∀ z : K, plug z g = u z) (hr : (D : Set (MatGroup n K)) ⊆ Set.range u)
    {x : GroupMatrices n A} (hx : Point D x) : ∃ t : A, plug t g = x := by
  obtain ⟨f,rfl⟩ := realize hx
  obtain ⟨t,ht⟩ := root_universal hu he hr
  exact ⟨f t,by rw [← ht,map_plug]⟩

theorem root_inj (hu : RootMap T H a u) : Function.Injective u := by
  obtain ⟨_,_,_,_,_,⟨p,hp⟩,_⟩ := hu
  intro x y h
  exact (hp x).symm.trans (by rw [h,hp])

theorem dual_form {x : Jet K 2} (hx : evaluateZero K 1 x = 0) :
    ∃ c : K, x = algebraMap K (Jet K 2) c * tau K 2 := by
  have hm : x ∈ layer (jetI K) 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [layer_mk,pow_one]
    exact (baseIdeal_mk (jetI K) 0 p).mp (zero_iff.mp hx)
  obtain ⟨a,ha⟩ := top_repr hm
  rw [topCoeff,pow_one,mul_comm] at ha
  exact ⟨a,ha⟩

theorem tangent_of_range (hu : RootMap T H a u) (hc : Curve T H a Y g)
    (he : ∀ z : K, plug z g = u z) (hr : (D : Set (MatGroup n K)) ⊆ Set.range u)
    (hx : X₀ ∈ tangent D) : ∃ c : K, X₀ = c • Y := by
  obtain ⟨z,hz,hval⟩ := (mem_tangent_iff _ _).mp hx
  obtain ⟨t,rfl⟩ := root_point hu he hr hz
  have ht : evaluateZero K 1 t = 0 := by
    apply root_inj hu
    rw [hu.2.1,← he,← map_plug]
    apply Units.ext
    let q := evaluateZero K 1
    change q.toRingHom.mapMatrix (plug t g).val = 1
    rw [hval,map_add,map_one]
    change 1 + q.toRingHom.mapMatrix (dilation (tau K 2) X₀) = _
    rw [dilation_map,show q (tau K 2) = 0 from fromJet_tau _ _ _,dilation_zero,add_zero]
  obtain ⟨c,rfl⟩ := dual_form ht
  rw [← plug_resize,plug_val,hc.fx] at hval
  refine ⟨c,dilation_inj (i := 0) ?_⟩
  rw [topCoeff,pow_one]
  exact (add_left_cancel hval).symm

variable [IsAlgClosed K]

theorem weight_unique (hn : Y ≠ 0) (ha : weight T a Y) (hb : weight T b Y) : a = b := by
  classical
  obtain ⟨t,ht⟩ := separate (K := K) ({a,b} : Finset (Weight r))
  exact ht (by simp) (by simp) (smul_left_injective K hn ((ha t).symm.trans (hb t)))

theorem tangent_range_weight (hu : RootMap T H a u)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) (hx : X₀ ∈ tangent D) :
    weight T a X₀ := by
  obtain ⟨Y,g,_,_,hw,hc,he⟩ := from_rootMap hu
  obtain ⟨c,rfl⟩ := tangent_of_range hu hc he hr hx
  exact weight_smul hw c

theorem occurs_range_unique (hu : RootMap T H a u)
    (hr : (D : Set (MatGroup n K)) ⊆ Set.range u) (ho : occurs T D b) : b = a := by
  obtain ⟨Y,hy,hn,hw⟩ := ho
  exact weight_unique hn hw (tangent_range_weight hu hr hy)

theorem tangent_range_span (hu : RootMap T H a u)
    (hr : Set.range u = (D : Set (MatGroup n K))) :
    ∃ Y : Mat n K, Y ≠ 0 ∧ weight T a Y ∧ tangent D = Submodule.span K {Y} := by
  obtain ⟨Y,g,_,hn,hw,hc,he⟩ := from_rootMap hu
  refine ⟨Y,hn,hw,le_antisymm ?_ ?_⟩
  · intro Z hz
    obtain ⟨c,rfl⟩ := tangent_of_range hu hc he (D := D) hr.ge hz
    exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hD : Point D g := by
      apply poly_point
      intro x
      rw [he]
      exact hr.le (Set.mem_range_self x)
    exact (mem_tangent_iff _ _).mpr ⟨_,hD.map (aeval (tau K 2)),hc.one⟩

theorem tangent_range_dim (hu : RootMap T H a u)
    (hr : Set.range u = (D : Set (MatGroup n K))) :
    Module.finrank K (tangent D) = 1 := by
  obtain ⟨Y,hy,_,he⟩ := tangent_range_span hu hr
  rw [he,finrank_span_singleton hy]

theorem no_ray_multiple (hu : RootMap T H a u) (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hr : Set.range u = (posStream T H a : Set (MatGroup n K)))
    (hb : b ∈ posRay a) (ho : occurs T H b) : b = a :=
  occurs_range_unique hu (D := posStream T H a) hr.ge
    ((occurs_posStream_iff hi hc ht hu.1).mpr ⟨ho,hb⟩)

theorem no_multiple (hu : RootMap T H a u) (hi : ZIrreducible H) (hc : ZClosed H)
    (ht : stable T H) (hr : Set.range u = (posStream T H a : Set (MatGroup n K))) :
    ∀ i : ℕ, 2 ≤ i → ¬ occurs T H (i • a) := by
  intro i hi' ho
  have h := no_ray_multiple hu hi hc ht hr (ray_subset_posRay a ⟨i,by omega,rfl⟩) ho
  have e := IsAddTorsionFree.nsmul_left_injective hu.1 (h.trans (one_smul ℕ a).symm)
  omega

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

theorem stable_of_torus (T : TorusChart r G) (h : T.t.range ≤ H) : stable T H := by
  intro t x hx
  have h1 := h (show T.t t ∈ T.t.range from ⟨t,rfl⟩)
  exact H.mul_mem (H.mul_mem h1 hx) (H.inv_mem h1)

theorem torus_trivial [IsAlgClosed K] {s : Set (Weight r)} {hs : additive s}
    (hz : 0 ∉ s) {x : MatGroup n K} (hx : x ∈ flow T H s hs)
    (ht : x ∈ T.t.range) : x = 1 := by
  have hw : weight T 0 (x.val - 1) := by
    intro t
    have he : (T.t t).val * x.val = x.val * (T.t t).val :=
      congrArg Units.val (torus_comm T ⟨t,rfl⟩ ht).eq
    rw [mul_sub,mul_one,sub_mul,he,mul_assoc,Units.mul_inv,mul_one]
    simp [ev,wtEval]
  apply Units.ext
  apply sub_eq_zero.mp
  exact Classical.byContradiction fun h => hz (support_of_weight hx.2.1 hw h)

variable [IsAlgClosed K] [Module.Finite K V]

theorem FlagOrbit.moves (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {s : Set (Weight r)} {hs : additive s} (b : Weight r) (hb : ∀ a ∈ s, 0 < pairing a b)
    {x : MatGroup n K} (hx : x ∈ flow T G s hs) (hn : x ≠ 1) :
    ∃ w ∈ C, w ≠ 0 ∧ T.t.range ≤ LineStab ρ w ∧ x ∉ LineStab ρ w := by
  by_contra! hh
  have hT : T.t.range ≤ coreT T ρ C :=
    le_coreT.mpr ⟨T.inside,fun _ _ _ h => h⟩
  have hm : x ∈ flow T (coreT T ρ C) s hs :=
    ⟨mem_coreT.mpr ⟨hx.1,hh⟩,hx.2⟩
  have hc := component_le (flow_irred (stable_of_torus T hT) hs b hb)
    (flow_le T (coreT T ρ C) s hs) hm
  rw [h.rigid hf hG hB] at hc
  have hz : 0 ∉ s := by
    intro h0
    have he := hb _ h0
    simp [pairing] at he
  exact hn (torus_trivial hz hx hc)

theorem FlagOrbit.pos_moves (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G)
    {a : Weight r} (ha : a ≠ 0)
    {x : MatGroup n K} (hx : x ∈ posStream T G a) (hn : x ≠ 1) :
    ∃ w ∈ C, w ≠ 0 ∧ T.t.range ≤ LineStab ρ w ∧ x ∉ LineStab ρ w :=
  h.moves hf hG hB a (posRay_direction ha) hx hn

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

theorem supported_ray_le (T : TorusChart r G) (a : Weight r) :
    supported T {b | ∃ m : ℤ, b = m • a} ≤ raySubspace T a := by
  apply Submodule.span_le.mpr
  rintro Y ⟨_,⟨m,rfl⟩,hY⟩
  intro i j
  have he : (fun t => ((T.t t).val * Y * ((T.t t)⁻¹).val) i j) =
      Y i j • (fun t : SplitPoints r K => ((wtEval a t)^m : Kˣ).val) := by
    funext t
    rw [hY t,Matrix.smul_apply,ev,wt_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [he]
  exact (rayAlg a).smul_mem (power_mem a m) _

theorem stream_aligned (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ aligned T a := by
  have hs : supported T (ray a) ≤ raySubspace T a := by
    apply le_trans _ (supported_ray_le T a)
    apply supported_mono
    rintro b ⟨i,_,rfl⟩
    exact ⟨i,by simp⟩
  have he (M : Mat n K) (h : M - 1 ∈ supported T (ray a)) : M ∈ raySubspace T a := by
    have one : (1 : Mat n K) ∈ raySubspace T a := (aligned T a).one_mem.1
    simpa only [sub_add_cancel] using (raySubspace T a).add_mem (hs h) one
  intro x hx
  exact ⟨he _ hx.2.1, he _ hx.2.2⟩

theorem aligned_tangent (h : H ≤ aligned T a) : tangent H ≤ raySubspace T a := by
  apply tangent_supported
  intro g hg
  exact (raySubspace T a).sub_mem (h hg).1 (aligned T a).one_mem.1

theorem aligned_weight [IsAlgClosed K] (h : H ≤ aligned T a)
    (ho : occurs T H b) : ∃ m : ℤ, b = m • a := by
  obtain ⟨Y,hY,hn,hw⟩ := ho
  obtain ⟨i,j,hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! he
    exact hn (Matrix.ext he)
  have he : (fun t : SplitPoints r K => ev b t) =
      (Y i j)⁻¹ • (fun t => ((T.t t).val * Y * ((T.t t)⁻¹).val) i j) := by
    funext t
    rw [Pi.smul_apply,hw t,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,
      inv_mul_cancel₀ hij,mul_one]
  let f : SplitPoints r K →* K := {
    toFun := ev b
    map_one' := by simp [ev,wtEval]
    map_mul' := by intro x y; rw [ev,wt_mul,Units.val_mul] }
  have hm : (f : SplitPoints r K → K) ∈ rayAlg a := by
    change (fun t : SplitPoints r K => ev b t) ∈ rayAlg a
    rw [he]
    exact (rayAlg a).smul_mem (aligned_tangent h hY i j) _
  obtain ⟨m,hem⟩ := hom_in_ray a f hm
  obtain ⟨t,ht⟩ := separate (K := K) ({b,m • a} : Finset (Weight r))
  refine ⟨m,ht (by simp) (by simp) ?_⟩
  change ev b t = ev (m • a) t
  rw [ev,ev,wt_smul]
  exact DFunLike.congr_fun hem t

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


variable {a b c : Weight r}

def Prim (a : Weight r) : Prop := a ≠ 0 ∧ posRay a = ray a

theorem along_diff (ha : a ≠ 0) (hb : b ∈ posRay a) (k : ℕ)
    (h : 0 < pairing b a - (k:ℤ) * pairing a a) : b-k • a ∈ posRay a := by
  obtain ⟨i,j,hi,hj,e⟩ := hb
  have hmul : (i:ℤ)*pairing a a = (j:ℤ)*pairing b a := by
    rw [← pairing_natural,e,pairing_natural]
  have hp := posRay_direction ha a (self_posRay a)
  have he : (0:ℤ) < ((i:ℤ) - j*k)*pairing a a := by
    rw [sub_mul,hmul,mul_assoc,← mul_sub]
    exact mul_pos (by exact_mod_cast hj) h
  have hk : j*k < i := by
    have : (0:ℤ) < i - (j:ℤ)*k := pos_of_mul_pos_left he hp.le
    exact_mod_cast (sub_pos.mp this)
  refine ⟨i-j*k,j,by omega,hj,?_⟩
  rw [smul_sub,eq_sub_iff_add_eq,← mul_smul,← add_smul,Nat.sub_add_cancel hk.le,e]

theorem minimal_integral (ha : a ≠ 0)
    (hh : ∀ c ∈ posRay a, pairing a a ≤ pairing c a) : Prim a := by
  have hp := posRay_direction ha a (self_posRay a)
  refine ⟨ha,Set.Subset.antisymm ?_ (ray_subset_posRay _)⟩
  intro y hy
  let k := (pairing y a / pairing a a).toNat
  have hk : (k:ℤ) = pairing y a / pairing a a :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (posRay_direction ha y hy).le hp.le)
  have hk0 : 0 < k := by
    have h : 1 ≤ (k:ℤ) := by rw [hk]; exact (Int.le_ediv_iff_mul_le hp).mpr (by simpa using hh y hy)
    omega
  have rem : pairing y a - (k:ℤ) * pairing a a = pairing y a % pairing a a := by
    rw [hk,mul_comm,Int.emod_def]
  have he : pairing y a = (k:ℤ) * pairing a a := by
    have l := Int.emod_nonneg (pairing y a) hp.ne'
    have u := Int.emod_lt_of_pos (pairing y a) hp
    by_contra hn
    have ht := hh _ (along_diff ha hy k (by omega))
    have hd : pairing (y - k • a) a = pairing y a - pairing (k • a) a := by
      simp only [pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [hd,pairing_natural] at ht
    omega
  refine ⟨k,hk0,?_⟩
  obtain ⟨i,j,_,hj,e⟩ := hy
  have hmul : (i:ℤ)*pairing a a = (j:ℤ)*pairing y a := by
    rw [← pairing_natural,e,pairing_natural]
  rw [he,← mul_assoc] at hmul
  have hi : i = j*k := by exact_mod_cast mul_right_cancel₀ hp.ne' hmul
  rw [hi,mul_smul] at e
  funext u
  have h := congrFun e u
  simp only [Pi.smul_apply,nsmul_eq_mul] at h ⊢
  exact (mul_left_cancel₀ (by exact_mod_cast hj.ne' : (j:ℤ) ≠ 0) h).symm

theorem primitive_exists (ha : a ≠ 0) : ∃ b ∈ posRay a, Prim b := by
  classical
  let P := fun k : ℕ => ∃ b ∈ posRay a, pairing b a = (k:ℤ)
  have ex : ∃ k, P k := ⟨_,a,self_posRay a,(Int.toNat_of_nonneg
    (posRay_direction ha a (self_posRay a)).le).symm⟩
  obtain ⟨b,hb,he⟩ := Nat.find_spec ex
  have hb0 : b ≠ 0 := fun h => posRay_zero ha (h ▸ hb)
  refine ⟨b,hb,minimal_integral hb0 ?_⟩
  intro c hc
  have hc' := posRay_trans hb hc
  have hm : pairing b a ≤ pairing c a := by
    rw [he]
    have le := Nat.find_min' ex (show P (pairing c a).toNat from
      ⟨c,hc',(Int.toNat_of_nonneg (posRay_direction ha c hc').le).symm⟩)
    have pos := posRay_direction ha c hc'
    omega
  obtain ⟨i,j,hi,hj,e⟩ := hb
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<j by exact_mod_cast hj)
  rw [← pairing_natural, pairing_comm c b, ← pairing_natural,←e,pairing_natural,pairing_natural,
    pairing_comm a b,pairing_comm a c]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem Prim.aligned (ha : Prim a) (T : TorusChart r G) (H : Subgroup (MatGroup n K)) :
    posStream T H a ≤ FL.aligned T a :=
  le_trans (flow_mono le_rfl ha.2.le) (stream_aligned T H a)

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

variable [Module.Finite K V] {B : Subgroup (MatGroup n K)}

theorem Ends.moves_lower (p : Ends T ρ C δ a b) (hδ : Prim δ) (D : VSplit T ρ)
    (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) {w u : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hu1 : u.val ≠ 1)
    {x : V} (hx : x ∈ C) (hx0 : x ≠ 0) (hwt : VWeight T ρ a x) :
    u.val ∉ LineStab ρ x := by
  let hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨y,hy,hy0,hst,hm⟩ := h.pos_moves hf hG hB hδ.1 hu hu1
  obtain ⟨d,_,hd⟩ := D.fixed_weight hy0 (fun t =>
    (mem_lineStab ρ y (torusMon T t)).mp (hst ⟨_,rfl⟩))
  have hhi := p.flip_lo hc D hw hn hwt
  have ho := hδ.aligned T G hu
  have he := p.fix_upper hc D hu ho (hc.stable w _ hx) hhi
  have hwx : w.val ∉ LineStab ρ x := by
    intro he'
    obtain ⟨c,hec⟩ := (mem_lineStab ρ x w).mp he'
    exact p.different (VWeight.unique (hec.symm ▸ hwt.scaled c) hhi (action_ne ρ hx0 w))
  intro hu'
  apply no_double_fix D hc hδ.1 hw hn hu ho hy hy0 hd hm hx hx0 hwt hwx hu'
  exact (mem_lineStab ρ (ρ w x) u).mpr ⟨1,he.trans (one_smul K _).symm⟩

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

variable [Module.Finite K V] {B : Subgroup (MatGroup n K)}

theorem pos_transitive (hδ : Prim δ) (D : VSplit T ρ)
    (h : FlagOrbit ρ C v T B) (hf : LineFlags ρ C)
    (hG : GeomReductive G) (hB : IsBorelOf B G) {w u z : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    (hu : u.val ∈ posStream T G δ) (hu1 : u.val ≠ 1)
    (hz : z.val ∈ posStream T G δ) (hz1 : z.val ≠ 1) :
    ∃ t : SplitPoints r K, (T.t t)⁻¹ * u.val * T.t t * z.val = 1 := by
  let hc := h.toHomCone hG.1 hG.2.1
  obtain ⟨y,hy,hy0,hst,hm⟩ := h.pos_moves hf hG hB hδ.1 hu hu1
  obtain ⟨a,_,hya⟩ := D.fixed_weight hy0 (fun t =>
    (mem_lineStab ρ y (torusMon T t)).mp (hst ⟨_,rfl⟩))
  have hu' := hδ.aligned T G hu
  have hz' := hδ.aligned T G hz
  obtain ⟨b,p,hb⟩ := D.moved_high hc hδ.1 hu hu' hy hy0 hya hm
  have hzx := hc.stable z _ hy
  have hr := D.align_rail hc z hz' hya
  have h1 : D.P a (ρ z y) ≠ 0 := by
    rw [D.path_low h.regular hδ.1 hz hya (p.lo_in D) le_rfl,(D.project_self hya hy0).2]
    exact hy0
  have h2 : D.P b (ρ z y) ≠ 0 := by
    intro he
    have hwt := p.only_lo hc hr hzx (action_ne ρ hy0 z) he
    exact p.moves_lower hδ D h hf hG hB hw hn hz hz1 hy hy0 hya
      ((mem_lineStab ρ y z).mpr ((hc.vertex D a p.lo).2 y hy hy0 hya _ hzx hwt))
  obtain ⟨t,ht⟩ := p.kill_high hc hu hu' hy hy0 hya hb hzx hr h1 h2
  have hm : (u * torusMon T t * z).val ∈ LineStab ρ y := by
    apply (mem_lineStab ρ y _).mpr
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    exact (hc.vertex D a p.lo).2 y hy hy0 hya _
      (hc.stable u _ (hc.stable (torusMon T t) _ hzx)) ht
  let k := (torusMon T t)⁻¹ * (u * torusMon T t * z)
  have hk : k.val = (T.t t)⁻¹ * u.val * T.t t * z.val := by
    change (T.t t)⁻¹ * (u.val * T.t t * z.val) = _
    simp only [mul_assoc]
  have hk' : k.val ∈ posStream T G δ := by
    rw [hk]
    apply (posStream T G δ).mul_mem _ hz
    have h := posStream_stable (stable_of_le T.inside) δ t⁻¹ _ hu
    rwa [map_inv,inv_inv] at h
  refine ⟨t,?_⟩
  rw [← hk]
  by_contra hh
  exact p.moves_lower hδ D h hf hG hB hw hn hk' hh hy hy0 hya
    ((LineStab ρ y).mul_mem ((LineStab ρ y).inv_mem (hst ⟨t,rfl⟩)) hm)

theorem root_range_eq (hδ : Prim δ) (D : VSplit T ρ) (h : FlagOrbit ρ C v T B)
    (hf : LineFlags ρ C) (hG : GeomReductive G) (hB : IsBorelOf B G) {w : G}
    (hw : w.val ∈ rayNorm T δ) (hn : w.val ∉ T.t.range)
    {α : Weight r} (ha : α ∈ posRay δ) {u : K → MatGroup n K}
    (hu : RootMap T G α u) :
    Set.range u = (posStream T G δ : Set (MatGroup n K)) := by
  have mem (r : K) : u r ∈ posStream T G δ := by
    rw [← posStream_eq T G ha]
    exact root_in_posStream hG.1 hu r
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨r,rfl⟩
    exact mem r
  intro z hz
  by_cases h0 : z = 1
  · exact ⟨0,hu.2.1.trans h0.symm⟩
  let p : G := ⟨u 1,(mem 1).1⟩
  let q : G := ⟨z,(posStream_le T G δ) hz⟩
  have hp : u 1 ≠ 1 := fun he => one_ne_zero (root_inj hu (he.trans hu.2.1.symm))
  obtain ⟨t,ht⟩ := pos_transitive hδ D h hf hG hB (u := p) (z := q)
    hw hn (mem 1) hp hz h0
  change (T.t t)⁻¹ * u 1 * T.t t * z = 1 at ht
  have e := hu.2.2.2.2.2.2 t⁻¹ 1
  rw [map_inv,inv_inv,mul_one] at e
  rw [e] at ht
  refine ⟨-(wtEval α t⁻¹ : K),?_⟩
  apply mul_left_cancel (a := u (wtEval α t⁻¹ : K))
  rw [← hu.2.2.1,add_neg_cancel,hu.2.1,ht]

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem torus_nil_one (T : TorusChart r G) {x : MatGroup n K} (ht : x ∈ T.t.range)
    (hx : IsNilpotent (x.val - 1)) : x = 1 := by
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨s,A,hA,hw⟩ := ST.decompose T
  let X := (T.t t).val - 1
  have eq (a) (ha : a ∈ s) : X * A a = (ST.ev a t - 1) • A a := by
    dsimp only [X]
    rw [sub_mul,one_mul,(hw t a ha).1,sub_smul,one_smul]
  obtain ⟨m,hm⟩ := hx
  have hz (a) (ha : a ∈ s) : X * A a = 0 := by
    have pw (j : ℕ) : X^j * A a = (ST.ev a t - 1)^j • A a := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_assoc,ih,mul_smul_comm,eq a ha,smul_smul,pow_succ]
    have h := pw m
    change X^m = 0 at hm
    rw [hm,zero_mul,eq_comm,smul_eq_zero] at h
    rw [eq a ha]
    rcases h with h|h
    · rw [eq_zero_of_pow_eq_zero h,zero_smul]
    · rw [h,smul_zero]
  apply Units.ext
  apply sub_eq_zero.mp
  change X = 0
  rw [← mul_one X,← hA,Finset.mul_sum]
  exact Finset.sum_eq_zero hz

theorem normalizer_in_flag (T : TorusChart r G) {D : Subgroup (MatGroup n K)}
    (ht : T.t.range ≤ D)
    (F : ℕ → Submodule K (Fin n → K)) (hm : Monotone F)
    (hd : ∀ i ≤ n, finrank K (F i) = i)
    (hs : ∀ g ∈ D, ∀ i, ∀ v ∈ F i, Matrix.toLin' g.val v ∈ F i)
    {x : MatGroup n K} (hx : x ∈ D) (hn : x ∈ normGrp T) : x ∈ T.t.range := by
  have hst : ∀ g : D, ∀ i, ∀ v ∈ F i, standard D g v ∈ F i := fun g => hs g.val g.property
  apply T.maximal x hn.1
  intro t
  apply (commutatorElement_eq_one_iff_commute.mp _).eq
  have ht' : T.t t ∈ T.t.range := ⟨t,rfl⟩
  apply torus_nil_one T (T.t.range.mul_mem ((hn.2 _).mp ht') (T.t.range.inv_mem ht'))
  apply Invis.falls_nil F hd
  intro i hi v hv
  let a : D := ⟨x,hx⟩
  let b : D := ⟨T.t t,ht ht'⟩
  have he : ⁅a,b⁆ ∈ Subgroup.derivedSeries D 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  exact flag_derived (standard D) F hm hd hst 1 _ he i hi v hv

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem normalizer_power (T : TorusChart r G) {x : MatGroup n K} (hx : x ∈ normGrp T) :
    ∃ m : ℕ, 0 < m ∧ x^m ∈ T.t.range := by
  obtain ⟨t,ht⟩ := ST.reg_element T
  let f : normGrp T → ST.Mat n K := fun y => (y.val * T.t t * y.val⁻¹).val
  let _ : Finite (Set.range f) := (finite_conjugates T t).to_subtype
  let q : ℕ → ↥(Set.range f) := fun i => ⟨_,⟨_,(normGrp T).pow_mem hx i⟩,rfl⟩
  have aux (i j : ℕ) (hij : i < j) (he : q i = q j) :
      ∃ m : ℕ, 0 < m ∧ x^m ∈ T.t.range := by
    have h : x^i * T.t t * (x^i)⁻¹ = x^j * T.t t * (x^j)⁻¹ :=
      Units.ext (congrArg Subtype.val he)
    refine ⟨j-i,Nat.sub_pos_of_lt hij,ht _ (G.pow_mem hx.1 _) ?_⟩
    rw [show x^j = x^i * x^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le]] at h
    calc
      _ = (x^i)⁻¹ * (x^i * x^(j-i) * T.t t * (x^i * x^(j-i))⁻¹) * (x^i * x^(j-i)) := by group
      _ = _ := by rw [← h];group
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite q
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h he
  · exact aux j i h he.symm

theorem normalized_down (T : TorusChart r G) {x : MatGroup n K} (hx : x ∈ normGrp T)
    (ht : T.t.range ≤ B) (hb : B ≤ H) (h : ∀ u ∈ H, x*u*x⁻¹ ∈ B) :
    H = B := by
  obtain ⟨m,hm,he⟩ := normalizer_power T hx
  apply le_antisymm _ hb
  intro u hu
  have hh (j : ℕ) : x^(j+1)*u*(x^(j+1))⁻¹ ∈ B := by
    induction j with
    | zero => simpa using h u hu
    | succ j ih =>
      rw [pow_succ' x (j+1),show x * x^(j+1) * u * (x * x^(j+1))⁻¹ =
        x*(x^(j+1)*u*(x^(j+1))⁻¹)*x⁻¹ by group]
      exact h _ (hb ih)
  have hxB := ht he
  have hy := hh (m-1)
  rw [Nat.sub_add_cancel hm] at hy
  simpa [mul_assoc] using B.mul_mem (B.mul_mem (B.inv_mem hxB) hy) hxB

theorem solvable_fixed (ρ : G →* End K V) (C : Set V)
    (hr : Regular (ST.coords G) ρ) (hc : ClosedCone K C) (hne : ∃ v ∈ C, v ≠ 0)
    (hs : ∀ g : G, ∀ v ∈ C, ρ g v ∈ C)
    (hg : H ≤ G) (hi : ZIrreducible H) (hsol : Group.IsSolvable H) :
    ∃ w ∈ C, w ≠ 0 ∧ H ≤ LineStab ρ w := by
  obtain ⟨w,hw,hw0,hfix⟩ := borel_fixed H hi hsol _ (regular_sub ρ hr hg) C hc hne
    (fun g => hs (Subgroup.inclusion hg g))
  exact ⟨w,hw,hw0,fun y hy => (mem_lineStab ρ w ⟨y,hg hy⟩).mpr (hfix ⟨y,hy⟩)⟩

end
end FL
end

section
namespace FL
noncomputable section
open ResearchSupport.Defs.Ramanujan.C3
open PI PI.SS InnerForms Module
open scoped commutatorElement
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]


variable {n r : ℕ} {G B H : Subgroup (MatGroup n K)} [IsAlgClosed K]

theorem borel_exists (T : TorusChart r G) (hc : ZClosed G) (hi : ZIrreducible G) :
    ∃ B, IsBorelOf B G ∧ T.t.range ≤ B := by
  let _ : Module.Finite K (FP K n) := fp_finite K n
  obtain ⟨ρ,C,hr,hC,hne,hs,hf⟩ := flag_model G
  obtain ⟨U,hUC,hu,hu0,hst,htr⟩ := minimal_orbit G hc hi ρ hr C hC hne hs
  have hsol : Group.IsSolvable T.t.range :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (torus_comm T a.property b.property).eq
  obtain ⟨v,hv,hv0,ht⟩ := solvable_fixed ρ U hr hu hu0 hst T.inside (torus_irred T) hsol
  let D := partGroup (LineStab ρ v)
  have hle : D ≤ LineStab ρ v := part_subset _
  have ht' : T.t.range ≤ D := split_part _ T.t ht
  have hsolD : Group.IsSolvable D := by
    obtain ⟨F,hm,hd,hstab⟩ := hf _ (hUC hv) hv0
    apply flag_solvable D F hm hd
    intro x hx
    let g : G := ⟨x,LineStab_le ρ v (hle hx)⟩
    exact hstab g ((mem_lineStab ρ v g).mp (hle hx))
  refine ⟨D,⟨hle.trans (LineStab_le ρ v),part_closed _ (lineStab_closed ρ hc hr v hv0),
    irr_part _,hsolD,?_⟩,ht'⟩
  intro A hDA hAG _ hiA hsA
  obtain ⟨w,hw,hw0,hfix⟩ := solvable_fixed ρ U hr hu hu0 hst hAG hiA hsA
  obtain ⟨g,hg,c,hc0,he⟩ := fixed_lines_trans ρ T hc hr hv0 ht
    (ht'.trans (hDA.trans hfix)) (htr v hv hv0 w hw hw0)
  have hg' : g.val⁻¹ ∈ normGrp T := (normGrp T).inv_mem (show g.val ∈ normGrp T from
    ⟨g.property,hg⟩)
  apply normalized_down T hg' ht' hDA
  intro x hx
  rw [inv_inv]
  refine ⟨_,irr_translate (show Irr (A : Set (MatGroup n K)) from hiA) g.val⁻¹ g.val,
    ?_,⟨1,A.one_mem,by simp⟩,⟨x,hx,rfl⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (stab_translates ρ hc0 g he ⟨y,hAG hy⟩).mp (hfix hy)

end
end FL
end
