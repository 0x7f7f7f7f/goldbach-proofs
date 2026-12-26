import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Mathlib.Basic.Real.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_EllipticRank_Inv_Scale
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Over
import Conjectures.Bsd.ClosureOaiPort07.OAI_LinearAlgebra_TensorProduct_Induction
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Over_Embeddings
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase02

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_ANG_Polyhedron -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

-- Compare OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match's Motzkin lemma; using explicit
-- upper/lower indexing here, avoiding that additional dependency.

open Set
open scoped Classical
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Cut out by finitely many linear inequalities. -/
def PolyCone (s : Set A) :=
  ∃ T : Finset (A →L[ℝ] ℝ), ∀ x, x ∈ s ↔ ∀ f ∈ T, f x ≤ 0

namespace PolyCone

lemma half (f : A →L[ℝ] ℝ) : PolyCone {x | f x ≤ 0} :=
  ⟨{f}, by simp⟩

lemma inter {s t : Set A} (h : PolyCone s) (j : PolyCone t) :
    PolyCone (s ∩ t) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,j⟩ := j
  exact ⟨F ∪ G, by simp [h,j,or_imp,forall_and]⟩

lemma preimage {s : Set A} (h : PolyCone s) (g : B →L[ℝ] A) :
    PolyCone (g ⁻¹' s) := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.image (·.comp g), by simp [h]⟩

lemma sweep {s : Set A} (h : PolyCone s) (a : A) :
    PolyCone {x | ∃ t : ℝ, x + t • a ∈ s} := by
  obtain ⟨F,h⟩ := h
  let Z := F.filter fun f => f a = 0
  let n (f : A →L[ℝ] ℝ) := -(f a)⁻¹ • f
  let L := (F.filter fun f => f a < 0).image n
  let H := (F.filter fun f => 0 < f a).image n
  refine ⟨Z ∪ Finset.image₂ (· - ·) L H, fun x => ?_⟩
  have neg (t : ℝ) (f : A →L[ℝ] ℝ) (e : f a < 0) :
      f (x + t • a) ≤ 0 ↔ n f x ≤ t := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, ← div_eq_inv_mul, div_le_iff_of_neg e]
    constructor <;> intro hle <;> linarith only [hle]
  have pos (t : ℝ) (f : A →L[ℝ] ℝ) (e : 0 < f a) :
      f (x + t • a) ≤ 0 ↔ t ≤ n f x := by
    rw [map_add,map_smul]
    simp only [n,smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_neg, le_inv_mul_iff₀ e]
    constructor <;> intro hle <;> linarith only [hle]
  constructor
  · rintro ⟨t,m⟩ r hr
    rw [h] at m
    rcases Finset.mem_union.mp hr with z | pair
    · obtain ⟨u,e⟩ := Finset.mem_filter.mp z
      simpa [e] using m _ u
    · obtain ⟨l,ml,g,mg,rfl⟩ := Finset.mem_image₂.mp pair
      simp only [L,H,Finset.mem_image,Finset.mem_filter] at ml mg
      obtain ⟨_,⟨p,hp⟩,rfl⟩ := ml
      obtain ⟨_,⟨q,hq⟩,rfl⟩ := mg
      rw [sub_apply]
      exact sub_nonpos.mpr (((neg t _ hp).mp (m _ p)).trans ((pos t _ hq).mp (m _ q)))
  · intro g
    obtain ⟨t,lo,hi⟩ : ∃ t, (∀ f ∈ L, f x ≤ t) ∧ ∀ f ∈ H, t ≤ f x := by
      rcases L.eq_empty_or_nonempty with e | m
      · obtain ⟨t,j⟩ := (H.image (· x)).bddBelow
        exact ⟨t, by simp [e], fun _ p => j (Finset.mem_image_of_mem _ p)⟩
      refine ⟨L.sup' m (· x), fun f p => Finset.le_sup' (f := (· x)) p, fun f p =>
        Finset.sup'_le _ _ fun r q => ?_⟩
      simpa using g (r-f) (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨r,q,f,p,rfl⟩))
    refine ⟨t,(h _).mpr fun f m => ?_⟩
    rcases lt_trichotomy (f a) 0 with e|e|e
    · exact (neg t f e).mpr (lo _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))
    · simpa [e] using g f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,e⟩))
    · exact (pos t f e).mpr (hi _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨m,e⟩)))

private lemma span {I : Type} {s : Set A} (h : PolyCone s) (a : I → A)
    (F : Finset I) :
    PolyCone {x | ∃ t : I → ℝ, x + ∑ i ∈ F, t i • a i ∈ s} := by
  induction F using Finset.induction with
  | empty => simpa
  | insert i F m ih =>
    convert ih.sweep (a i) using 1
    ext x
    simp only [mem_ofPred, Finset.sum_insert m, add_assoc]
    refine ⟨fun ⟨t,g⟩ => ⟨_,t,g⟩, fun ⟨v,t,g⟩ => ⟨Function.update t i v,?_⟩⟩
    rw [Function.update_self,
      Finset.sum_congr (g := fun i => t i • a i) rfl (fun j mj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])]
    exact g

lemma proj {s : Set (A × B)} (h : PolyCone s) [FiniteDimensional ℝ B] :
    PolyCone {x | ∃ y, (x,y) ∈ s} := by
  let b := Module.finBasis ℝ B
  convert (h.span (fun i => ((0 : A),b i)) Finset.univ).preimage
    (ContinuousLinearMap.inl ℝ A B) using 1
  ext x
  have eq (t : Fin (Module.finrank ℝ B) → ℝ) :
      (x,(0:B)) + ∑ i, t i • ((0:A), b i) = (x, ∑ i, t i • b i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  simp only [mem_ofPred,mem_preimage,ContinuousLinearMap.inl_apply,eq]
  constructor
  · rintro ⟨y,m⟩
    exact ⟨b.repr y, by simpa only [b.sum_repr] using m⟩
  · rintro ⟨_,m⟩; exact ⟨_,m⟩

open Wind

lemma sector {ι : Type} [Fintype ι] (k : Sector ι) : PolyCone k.cone :=
  ⟨k.faces, fun _ => Sector.cone_faces⟩

end PolyCone
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Hull -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

def hullSet (k l : Sector ι) : Set (Slope ι) :=
  {x | ∃ p ∈ k.cone, dir x - p ∈ l.cone}

lemma hullSet_left (k l : Sector ι) : k.carrier ⊆ hullSet k l :=
  fun x m => ⟨dir x,(Sector.dir_mem_cone x).mpr m,by simp⟩

lemma hullSet_poly (k l : Sector ι) : Poly (hullSet k l) := by
  let r := ContinuousLinearMap.fst ℝ (Mom ι) (Mom ι)
  let p := ContinuousLinearMap.snd ℝ (Mom ι) (Mom ι)
  obtain ⟨F,h⟩ := (((PolyCone.sector k).preimage p).inter
    ((PolyCone.sector l).preimage (r - p))).proj
  exact ⟨F, fun x => h (dir x)⟩

lemma hullSet_compact (k l : Sector ι) : IsCompact (hullSet k l) := by
  let g (z : Mom ι × Mom ι) (i : ι) := (z.1 + z.2) (some i)
  apply (((k.cone_slice_compact 1).prod (l.cone_slice_compact 1)).image
    (show Continuous g by unfold g; fun_prop)).of_isClosed_subset (hullSet_poly k l).isClosed
  rintro x ⟨p,m,n⟩
  refine ⟨(p,dir x - p), ⟨⟨m,?_⟩,⟨n,?_⟩⟩, ?_⟩
  · simpa using Sector.nonneg n
  · simpa using Sector.nonneg m
  · ext; simp [g]

/-- Hull of two sectors. -/
def hull (k l : Sector ι) : Sector ι :=
  ⟨hullSet k l, hullSet_poly k l, hullSet_compact k l, k.solid.mono (interior_mono (hullSet_left k l))⟩

lemma hull_left (k l : Sector ι) : k ≤ hull k l := hullSet_left k l
lemma hull_right (k l : Sector ι) : l ≤ hull k l := fun x m =>
  ⟨0,k.zero_mem_cone,by simpa using (Sector.dir_mem_cone x).mpr m⟩

variable {k l : Sector ι}

lemma hull_split {r : Mom ι} (m : r ∈ (hull k l).cone) :
    ∃ p ∈ k.cone, ∃ q ∈ l.cone, p + q = r := by
  obtain ⟨t,t0,x,⟨p,p0,q0⟩,rfl⟩ := m
  exact ⟨_,Sector.smul t0 p0,_,Sector.smul t0 q0,by rw [←smul_add,add_sub_cancel]⟩

lemma hull_le {n : Sector ι} (m : k ≤ n) (j : l ≤ n) :
    hull k l ≤ n := by
  intro x mx
  obtain ⟨p,h,q,g,e⟩ := hull_split ((Sector.dir_mem_cone x).mpr mx)
  exact (Sector.dir_mem_cone _).mp (e ▸ Sector.add (Sector.cone_mono m h) (Sector.cone_mono j g))

lemma side_cone {f : Face ι} (m : k.carrier ⊆ side f) {p : Mom ι} (hp : p ∈ k.cone) :
    f p ≤ 0 := by
  obtain ⟨t,t0,x,h,rfl⟩ := hp
  rw [map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos t0 (m h)

lemma hull_side {f : Face ι} (m : k.carrier ⊆ side f) (j : l.carrier ⊆ side f) :
    (hull k l).carrier ⊆ side f := by
  intro x hx
  obtain ⟨p,h,q,g,e⟩ := hull_split ((Sector.dir_mem_cone x).mpr hx)
  change f (dir x) ≤ 0
  rw [← e,map_add]
  exact add_nonpos (side_cone m h) (side_cone j g)

lemma hull_interior {r : Mom ι} (m : r ∈ interior (hull k l).cone) :
    ∃ p ∈ interior k.cone, ∃ q ∈ interior l.cone, p + q = r := by
  obtain ⟨x,hx⟩ := k.solid
  obtain ⟨y,hy⟩ := l.solid
  have t : Tendsto (fun t : ℝ => r - t • (dir x + dir y)) (𝓝[>] 0) (𝓝 r) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const (dir x + dir y)).const_sub r
  obtain ⟨t,t0,g⟩ := ((eventually_mem_nhdsWithin).and (t.eventually
    (mem_interior_iff_mem_nhds.mp m))).exists
  obtain ⟨p,h,q,j,e⟩ := hull_split g
  exact ⟨_, Sector.interior_add
      (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hx)) h,
    _, Sector.interior_add
      (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hy)) j,
    by rw [add_add_add_comm, ← smul_add,e,add_sub_cancel]⟩

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Balance -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

variable {x y z : Sector ι}

private def bad (x y z : Sector ι) (a b c : Face ι) : Set (Mom ι × ℝ) :=
  {s | ∃ p ∈ x.cone, ∃ q ∈ y.cone, p+q-s.1 ∈ z.cone ∧
    a p + b q - c (p+q-s.1) ≤ s.2}

private lemma bad_poly (a b c : Face ι) : PolyCone (bad x y z a b c) := by
  let l := ContinuousLinearMap.fst ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
  let r := ContinuousLinearMap.snd ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
  let p := (ContinuousLinearMap.fst ℝ _ _).comp r
  let q := (ContinuousLinearMap.snd ℝ _ _).comp r
  let t := p + q - (ContinuousLinearMap.fst ℝ _ _).comp l
  let h := (ContinuousLinearMap.snd ℝ _ _).comp l
  convert ((((PolyCone.sector x).preimage p).inter
    (((PolyCone.sector y).preimage q).inter
      (((PolyCone.sector z).preimage t).inter (.half (a.comp p + b.comp q - c.comp t - h))))).proj) using 1
  ext
  simp [bad,l,r,p,q,t,h,exists_and_left]

/-- Forward price certificate. -/
theorem balance {a b c : Face ι}
    (h : ∀ p ∈ x.cone, ∀ q ∈ y.cone, p+q ∈ z.cone → (p+q) none = 1 →
      c (p+q) ≤ a p + b q) :
    ∃ f : Face ι, (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧
      (∀ s ∈ y, f (dir s) ≤ b (dir s)) ∧
      (∀ s ∈ z, c (dir s) ≤ f (dir s)) := by
  have out : ((0 : Mom ι),-1) ∉ bad x y z a b c := by
    rintro ⟨p,hp,q,hq,r,e⟩
    simp only [sub_zero] at r e
    have p0 := Sector.nonneg hp
    have q0 := Sector.nonneg hq
    rcases eq_or_lt_of_le (add_nonneg p0 q0) with w|w
    · obtain rfl := Sector.eq_zero hp (by linarith)
      obtain rfl := Sector.eq_zero hq (by linarith)
      norm_num at e
    · have v := inv_pos.mpr w
      have g := h _ (Sector.smul v.le hp) _ (Sector.smul v.le hq)
        (by rw [← smul_add]; exact Sector.smul v.le r)
        (by rw [← smul_add]; simpa using inv_mul_cancel₀ w.ne')
      rw [← smul_add,map_smul,map_smul,map_smul,← smul_add] at g
      have := le_of_mul_le_mul_left g v
      linarith only [this,e]
  obtain ⟨T,m⟩ := bad_poly (x := x) (y := y) (z := z) a b c
  rw [m] at out
  push Not at out
  obtain ⟨g,hg,pos⟩ := out
  let f := (g (0,-1))⁻¹ • g.comp (ContinuousLinearMap.inl ℝ (Mom ι) ℝ)
  have low (t : Mom ι) (r) (w : (t,r) ∈ bad x y z a b c) : f t ≤ r := by
    have j := (m _).mp w _ hg
    rw [show (t,r) = (t,0) - r • ((0 : Mom ι),-1) by ext <;> simp,
      map_sub,map_smul,smul_eq_mul,mul_comm] at j
    exact (inv_mul_le_iff₀ pos).mpr (sub_nonpos.mp j)
  refine ⟨f, fun s m => low _ _ ⟨_,(Sector.dir_mem_cone _).mpr m,
    0,y.zero_mem_cone,by simp,by simp⟩,
    fun s m => low _ _ ⟨0,x.zero_mem_cone,_,(Sector.dir_mem_cone _).mpr m,by simp,by simp⟩,
    fun s m => ?_⟩
  simpa using low (-(dir s)) (-(c (dir s)))
    ⟨0,x.zero_mem_cone,0,y.zero_mem_cone, by simpa, by simp⟩

theorem across (dis : Disjoint (x : Set (Slope ι)) (y : Set (Slope ι))) (a b : Face ι) :
    ∃ f : Face ι, (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧ (∀ s ∈ y, b (dir s) ≤ f (dir s)) := by
  obtain ⟨f,h,_,j⟩ := balance (a := a) (b := a) (c := b) (x := x) (y := x) (z := y)
    (fun p hp q hq r e => by
      have pos := e.symm ▸ zero_lt_one (α := ℝ)
      exact (Set.disjoint_left.mp dis
        ((Sector.cone_iff pos).mp (Sector.add hp hq))
        ((Sector.cone_iff pos).mp r)).elim)
  exact ⟨_,h,j⟩

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hop_Step -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical


namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

def grouping (A : Problem ι) : Grouping A where
  X := A.X
  Y := A.Y
  Z := A.Z
  gx := id
  gy := id
  gz := id
  E := A.edge

variable (h : ℝ)

def tint : Tint := ⟨C.q,h,C.δ,(1-C.δ)/C.δ⟩
def χ : Face ι := C.δ⁻¹ • coord none

abbrev fiber (y : A.Y) := {i // C.y i = y}
def chunk (y : A.Y) : Chunk := ⟨1,1,Nat.card (C.fiber y)⟩
def lane (y : A.Y) : (C.chunk y).Lane ≃ C.fiber y := (Finite.equivFin _).symm
def idAt {y} (j : (C.chunk y).Lane) := (C.lane y j).val

def X (i : C.I) := spot (C.K i) 0 (1-C.δ) h (C.x i)
def Y (y : A.Y) := spot (A.sy y) 0 C.δ h y
def Z (i : C.I) := spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)

def a (i : C.I) := (1-4*C.q)*h*(C.K i).mass
def b (y : A.Y) := (1-4*C.q)*h/C.δ*(A.sy y).mass

/-- Shared scalar Y multiplying many X, one lane per matched edge
using this Y. Slots worth rates `a` (X), `b` (Y) by collar mass. -/
def facet (y : A.Y) : Facet (grouping A) where
  c := C.chunk y
  r := Sum.elim (fun p => C.a h (C.idAt p.2)) (fun _ => C.b h y)
  χ := C.χ
  x _ j := C.X h (C.idAt j)
  y _ _ := C.Y h y
  z _ j := C.Z h (C.idAt j)

namespace Works
variable {C h} (g : C.Works h)
include g

lemma tiny : 0 < C.δ ∧ C.δ ≤ C.q ∧ C.q ≤ 1/10^6 ∧ 0 < h ∧ h ≤ C.q :=
  ⟨g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le⟩

lemma pos_w : 0 < (C.tint h).w := by dsimp only [tint]; exact div_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.cert.δ_pos

lemma hue : (C.tint h).Good :=
  ⟨g.pos,g.le,g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos_w.le,
    fun e => (g.pos_w.ne' e).elim⟩

lemma gx (i : C.I) :
    Facet.GoodX (grouping A) (C.tint h) C.χ (C.a h i) (C.X h i) := by
  have t := g.tiny
  refine ⟨spot_good (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (Sector.zero_mem_cone _),
    spot_offers (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos g.le (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])
      (by
        unfold a
        apply mul_le_mul_of_nonneg_right _ (C.K i).mass_pos.le
        rw [le_div_iff₀ (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])]
        exact mul_le_of_le_one_right
          (mul_nonneg (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos.le) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])),?_,?_,?_,fun e => (g.pos_w.ne' e).elim⟩
  · exact fun _ hp => ⟨_,rfl,Sector.cone_mono (g.cert.subset i)
      (cuff_cone (Sector.zero_mem_cone _) hp)⟩
  · intro p hp
    dsimp only [tint]
    have u := abs_le.mp (cuff_vert hp)
    rw [abs_le]
    constructor <;> linarith only [u,g.cert.δ_le,g.cert.δ_pos,g.le,g.pos,mul_pos g.cert.δ_pos g.pos]
  · intro _ p hp
    simp [χ,tint]
    have d := g.cert.δ_pos
    have u := abs_le.mp (cuff_vert hp)
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [u]

lemma gy (y : A.Y) :
    Facet.GoodY (grouping A) (C.tint h) C.χ (C.b h y) (C.Y h y) := by
  have t := g.tiny
  refine ⟨spot_good (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (Sector.zero_mem_cone _),
    spot_offers (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos g.le (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) le_rfl,
    fun _ hp => ⟨_,rfl,cuff_cone (Sector.zero_mem_cone _) hp⟩,?_,?_⟩
  · intro p hp
    dsimp only [tint]
    exact (cuff_vert hp).trans (by linarith only [mul_le_mul_of_nonneg_left g.le g.cert.δ_pos.le,mul_pos g.cert.δ_pos g.pos])
  · intro p hp
    simp [χ,tint]
    have d := g.cert.δ_pos
    have u := abs_le.mp (cuff_vert hp)
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [u]

lemma gz (i : C.I) :
    Facet.GoodZ (grouping A) (C.tint h) (C.Z h i) := by
  have t := g.tiny
  have v := C.shift_in i g.pos
  refine ⟨spot_good zero_lt_one (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (interior_subset v),?_,?_,
    fun e => (g.pos_w.ne' e).elim⟩
  · intro p hp
    have h1 : p ∈ interior (A.sz (C.z i)).cone := by
      simpa using Sector.interior_add v hp.2
    refine interior_mono ?_ h1
    exact fun _ h => ⟨_,rfl,h⟩
  · intro p hp
    dsimp only [tint]
    linarith only [cuff_vert hp,g.le,g.pos]

omit g in
lemma row (y : A.Y) :
    (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) =
      ∑ᶠ i : C.fiber y, C.a h i.1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (C.lane y) (f := fun i => C.a h i.1)

/-- Scalar rate requirement follows from Hop load. -/
lemma wet (y : A.Y) :
    (C.chunk y).Wet (C.facet h y).r C.q := by
  have t := g.tiny
  refine ⟨by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le],by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le],?_,fun _ => Or.inl ⟨rfl,rfl,fun i k => ?_⟩⟩
  · rintro (⟨i,j⟩|⟨k,i⟩)
    · change 0 < C.a h (C.idAt j)
      exact mul_pos (mul_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos) (C.K (C.idAt j)).mass_pos
    · change 0 < C.b h y
      exact mul_pos (div_pos (mul_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos) g.cert.δ_pos) (A.sy y).mass_pos
  · change (∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) ≤ _ * C.b h y
    rw [row]
    unfold a
    rw [← mul_finsum]
    have k := g.cert.load y
    rw [one_mul] at k
    refine (mul_le_mul_of_nonneg_left k (mul_nonneg (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos.le)).trans ?_
    unfold b
    have d := g.cert.δ_pos
    have mq := (A.sy y).mass_pos
    have q : 0 < C.q := d.trans_le g.cert.δ_le
    have hq : 0 < 1-4*C.q := by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]
    have := g.pos
    field_simp
    <;> norm_num

omit g in
lemma location {y : A.Y} (j : (C.chunk y).Lane) :
    C.y (C.idAt j) = y := (C.lane y j).property

lemma facet_good (y : A.Y) :
    (C.facet h y).Good (C.tint h) := by
  refine ⟨g.wet y,fun _ _ => g.gx _,fun _ _ => g.gy _,fun _ _ => g.gz _,?_,?_⟩
  · intro _ _ j
    have e := g.cert.match_edge (C.idAt (y := y) j)
    rw [location (C := C) (y := y) j] at e
    exact e
  · intro _ _ j p hp r hr
    have m := g.mix (C.idAt (y := y) j) p hp r
    rw [location (C := C) (y := y) j] at m
    exact ⟨m hr,zero_add _,zero_add _⟩

end Works
end Hop.Cert
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Hop_Light -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Hop.Cert

variable (C : Cert A)

variable (h : ℝ)

def prism : Prism A where
  G := grouping A
  T := C.tint h
  K := A.Y
  F := C.facet h

lemma fuel (y : A.Y) :
    (C.facet h y).fuel = ∑ᶠ i : C.fiber y, C.a h i.1 := by
  change (∑ _ : Fin 1, ∑ j : (C.chunk y).Lane, C.a h (C.idAt j)) = _
  rw [Fin.sum_univ_one,Works.row]

lemma fuel_sum :
    (∑ᶠ y, (C.facet h y).fuel) =
      (1-4*C.q)*h * ∑ᶠ i, (C.K i).mass := by
  simp_rw [fuel]
  rw [mul_finsum,← finsum_comp_equiv (Equiv.sigmaFiberEquiv C.y)]
  let := Fintype.ofFinite A.Y
  let := Fintype.ofFinite C.I
  simp only [fiber,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  rfl

lemma single (y : A.Y) : Subsingleton (C.chunk y).Col :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {C h}

lemma Works.light {r : ℝ} (g : C.Works h) (hr : r ≤ C.claim) : Light A r := by
  refine ⟨C.prism h,g.hue,g.cert.range,fun _ _ _ => Iff.rfl,g.facet_good,?_,?_,?_⟩
  · intros; exact ⟨rfl,rfl⟩
  · intro a b c i j r i' r' j' X Y Z he _ _ _ _ _ _
    refine ⟨zero_add _,fun _ => ?_⟩
    obtain ⟨e,f⟩ := g.cert.diagonal (C.idAt (y := a) j) (C.idAt (y := c) j') b he
    have t : a = c := ((location (y := a) j).symm.trans
      (congrArg _ e)).trans (location j')
    have hb : a = b := (location (y := a) j).symm.trans f
    clear f
    subst b
    subst a
    exact ⟨rfl,rfl,heq_of_eq ((C.single c).allEq i i'),
      heq_of_eq ((C.single c).allEq r r'),
      heq_of_eq ((C.lane c).injective (Subtype.ext e))⟩
  · dsimp [prism,tint]
    rw [fuel_sum]
    have nn : 0 ≤ ∑ᶠ i, (C.K i).mass := finsum_nonneg fun _ => (Sector.mass_pos _).le
    refine (mul_le_mul_of_nonneg_right hr g.pos.le).trans ?_
    rw [claim]
    calc
      _ ≤ (1-1000*C.q)*(1-4*C.q)*Real.log 2 * (∑ᶠ i, (C.K i).mass)*h := by
        have := g.pos
        gcongr
        nlinarith [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]
      _ = _ := by ring

end Hop.Cert

/-- Scalar facets from Hop. Zero scores work thanks to the diagonal condition. -/
theorem Hop.Activates.light {r : ℝ} (h : Hop.Activates A 1 r) : Light A r := by
  obtain ⟨C,g,h⟩ := h
  obtain ⟨_,w⟩ := g.works
  exact w.light h

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Grains_Chain -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
Certificates for the `grains` tactic (arithmetic modulo separated scales).
-/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Grains

/-- Each pair gives the next scale and its separation exponent on
the previous scale, starting at `b`. -/
def Gaps (b : ℝ) : List (ℝ × ℕ) → Prop
  | [] => True
  | (x,d)::xs => b^d ≤ x ∧ Gaps x xs

/-- Spacing starting at an explicit numeral (use a literal ≥2). -/
def Grain (b : ℕ) (xs : List (ℝ × ℕ)) : Prop := Gaps b xs

namespace Proof

def base (n : ℕ) : ℝ := n

theorem unpack (n : ℕ) (xs : List (ℝ × ℕ)) (g : Grain n xs) : Gaps (base n) xs := g

theorem b_one (n : ℕ) (h : Nat.ble 1 n = true) : 1 ≤ base n :=
  Nat.one_le_cast.mpr (Nat.le_of_ble_eq_true h)

theorem head (x y : ℝ) (r : ℕ) (ys : List (ℝ × ℕ)) (g : Gaps x ((y,r)::ys)) :
    x^r ≤ y := (Gaps.eq_2 .. ▸ g : _ ∧ _).1

theorem tail (x y : ℝ) (r : ℕ) (ys : List (ℝ × ℕ)) (g : Gaps x ((y,r)::ys)) :
    Gaps y ys := (Gaps.eq_2 .. ▸ g : _ ∧ _).2

theorem lower (x y : ℝ) (r : ℕ) (hx : 1 ≤ x) (gap : x^r ≤ y) : 1 ≤ y :=
  (one_le_pow₀ hx).trans gap

open OAI.NumberTheory.RankCircuits.Cash.Proof

local instance : Setup ℝ := { toField := inferInstance, toLinearOrder := inferInstance, h := inferInstance }

def maybe (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n == 0 then t else pre x n t

theorem maybe_eq (x : ℝ) (n : ℕ) (t : ℝ) : maybe x n t = x^n*t := by
  by_cases h : n=0
  · simp [maybe,h]
  · simp [maybe,h,pre]

def Dom (x : ℝ) (d : ℕ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ x^d*s ≤ t

theorem nil (x : ℝ) : Dom x 0 eps eps :=
  ⟨zero_le_one,by simp⟩

/-- Prepend powers of one scale `y`; roll residual dominance down the scale chain.
After accounting for exponents, k spare copies of y give r*k of previous scale x. -/
theorem step (x y : ℝ) (r : ℕ) (hx : 1 ≤ x) (gap : x^r ≤ y)
    (i j d k : ℕ) (s t : ℝ) (h : Dom y d s t) (hh : j + d == k + i) :
    Dom x (r*k) (maybe y i s) (maybe y j t) := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy : 0 ≤ y := zero_le_one.trans (lower x y r hx gap)
  rw [maybe_eq,maybe_eq]
  refine ⟨mul_nonneg (pow_nonneg hy _) h.1, ?_⟩
  rw [← mul_assoc]
  exact calc
    _ ≤ y^k * y^i * s := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
           (pow_le_pow_left₀ (pow_nonneg hx' _) gap k) (pow_nonneg hy _)) h.1
    _ = y^j * (y^d * s) := by
      rw [← pow_add, ← eq_of_beq hh, pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 (pow_nonneg hy _)

theorem repay (b d k : ℕ) (s t p : ℝ) (hb : 1 ≤ base b)
    (h : Dom (base b) d s t) (hk : Nat.ble k d = true)
    (hp : AddOK (leaf ⟨0,b^k,0⟩ s) (leaf ⟨1,0,0⟩ t) p) :
    Holds .ge p := by
  unfold AddOK at hp
  subst p
  have h' := (pow_le_pow_right₀ hb (Nat.le_of_ble_eq_true hk))
  have h'' := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h' h.1).trans h.2)
  simpa [Holds,leaf,val,base,sub_eq_neg_add] using h''

theorem eps_pos : 0 < (eps : ℝ) := zero_lt_one

theorem pre_pos (x : ℝ) (n : ℕ) (u : ℝ) (h : 1 ≤ x) (hu : 0 < u) :
    0 < pre x n u := mul_pos (pow_pos (zero_lt_one.trans_le h) _) hu

theorem pos (a : Q) (u : ℝ) (h : 0 < u) (ha : Nat.ble (a.n+1) a.p = true) :
    Holds .gt (leaf a u) :=
  mul_pos (pos_ok a ha) h

-- Inverse clearing utilities

theorem invert (x d y u p : ℝ) (hx : x=d) (hy : x⁻¹ = y)
    (h : Holds .gt d) (hu : MulOK d y u)
    (hp : AddOK u (leaf ⟨0,1,0⟩ eps) p) : Holds .eq p := by
  subst d y
  unfold AddOK at hp
  subst p

  unfold MulOK at hu
  subst u
  change 0 < x at h
  simp [Holds,leaf,val,eps,mul_inv_cancel₀ h.ne']

theorem of_neg_false (p q : ℝ) (h : AddOK p q z) (hq : Holds .ge q → False) :
    Holds .gt p := by
  by_cases hp : 0 < p
  · exact hp
  · exact (hq ((le_of_eq (show 0 = p+q from h.symm)).trans
      (add_le_of_nonpos_left (le_of_not_gt hp)))).elim

theorem reduce (k : Kind) (x y z : ℝ) (hx : Holds .gt x) (hz : Holds k z)
    (m : MulOK x y z) : Holds k y := by
  unfold MulOK at m
  subst z
  change 0 < x at hx
  cases k
  · exact (mul_eq_zero.mp hz).resolve_left hx.ne'
  · exact nonneg_of_mul_nonneg_right hz hx
  · exact pos_of_mul_pos_right hz hx.le

end Proof
end OAI.NumberTheory.EllipticRank.Grains
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Grains -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
end

/- OAI_NumberTheory_EllipticRank_Inv_Spacing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
open Grains

variable (s : Scale)

private theorem spacing_bounds (s : Scale) :
    2 ≤ s.M ∧ (s.l : ℝ) ≤ s.M ∧ 0 < s.L := by
  have a : (2 : ℝ) ≤ s.l := by
    exact_mod_cast (show 2 ≤ s.l from (by decide : 2 ≤ 10^6).trans (s.large.trans s.J_le))
  have b : 1 ≤ (s.l : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans a
  have c : (s.l : ℝ) ≤ s.L := (le_self_pow₀ b (by decide : (32 : ℕ) ≠ 0)).trans s.l_le
  have d : s.L ≤ s.G := (le_self_pow₀ (b.trans c) (by decide : (32 : ℕ) ≠ 0)).trans s.L_le
  have e : (s.G : ℝ) ≤ s.M :=
    (le_self_pow₀ ((b.trans c).trans d) (by decide : (64 : ℕ) ≠ 0)).trans s.G_le
  have f := c.trans (d.trans e)
  exact ⟨by exact_mod_cast a.trans f, f, zero_lt_one.trans_le (b.trans c)⟩

/-- Primary internal working scale: e.g. trade rounding, route workload, execution radii. -/
def T : ℕ := s.M ^ s.J

/-- Room for one stabilization layer. -/
def F : ℕ := s.T ^ s.J

/-- Room for `J` layers. -/
def R : ℕ := s.F ^ s.J

theorem H_eq : s.H = (s.R : ℝ)^s.J := by
  simp [H,R,F,T, ← pow_mul, show s.J^4 = s.J*s.J*s.J*s.J by simp [pow_succ]]

theorem grain0 : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64)] := by
  simp only [Grain,Gaps,pow_one]
  exact ⟨Nat.cast_le.mpr s.large,Nat.cast_le.mpr s.J_le,s.l_le,s.L_le,s.G_le,trivial⟩

/-- Scale chain used by `pay`. -/
theorem grain : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64),
    (s.T,1000000),(s.F,1000000),(s.R,1000000),(s.H,1000000)] := by
  have h := s.grain0
  simp only [Grain,Gaps] at h ⊢
  obtain ⟨a,b,c,d,e,_⟩ := h
  have mup {x : ℕ} (hx : 1 ≤ x) : (x : ℝ)^1000000 ≤ ((x ^ s.J : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hx) s.large
  have m : 1 ≤ s.M := Nat.le_trans (by decide : 1 ≤ 2) (spacing_bounds s).1
  have t : 1 ≤ s.T := one_le_pow₀ m
  have f : 1 ≤ s.F := one_le_pow₀ t

  refine ⟨a,b,c,d,e,mup m,mup t,mup f,?_,trivial⟩
  simpa [H_eq] using mup (show 1 ≤ s.R from one_le_pow₀ f)

theorem H_pos : 0 < s.H := by
  have m : 0 < s.M := (by decide : 0 < 2).trans_le (spacing_bounds s).1
  exact pow_pos (Nat.cast_pos.mpr m) _
theorem M_pos : 0 < s.M := (by decide : 0 < 2).trans_le (spacing_bounds s).1
theorem L_pos : 0 < s.L := (spacing_bounds s).2.2
theorem B_pos : 0 < s.B := zero_lt_one.trans_le s.B_ge

end OAI.NumberTheory.EllipticRank.Inv.Scale
end
end
end

/- OAI_NumberTheory_RankCircuits_World -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set

variable {S : Scene} {p : Nat.Primes} {α β γ : Type}

section
variable {E : Type}

/-- Horizontal band -/
def strip (a b : ℝ) : Set (FloorSpace E) := {q | q.fst ∈ Ioo a b}

def HBd (U : Set (FloorSpace E)) : Prop := ∃ a b, U ⊆ strip a b

def PosBand (U : Set (FloorSpace E)) : Prop := ∃ a b, 0 < a ∧ U ⊆ strip a b

lemma PosBand.hBd {U : Set (FloorSpace E)} : PosBand U → HBd U := by
  rintro ⟨a,b,_,h⟩; exact ⟨a,b,h⟩
end

structure World (S : Scene) (p : Nat.Primes) (α : Type) where
  M : Model.{1} S (Cp p)
  x : M.Symbol α

/-- W-probe label -/
structure WLabel (S : Scene) where
  F : Frame S
  U : Set F.M
  cell : IsCell U
  pos : PosBand U
  k : ℕ


namespace Model

/-- Slope valuation criterion on U with affine target
`h + r * d`, r = horizontal momentum. -/
def Clears (M : Model S (Cp p)) (F : Frame S) (U : Set F.M)
    (k : ℕ) (h d : ℝ) (x : W p M.A) : Prop :=
  ∀ V : Set F.M, IsCell V → V ⊆ U → ∀ b, (∀ q ∈ V, b ≤ h + q.fst * d) →
    W.Deep k b (M.wact.e F V x)

end Model

namespace World

variable (w : World S p α)

def map (f : α → β) : World S p β := ⟨w.M, w.x.map f⟩

def N (v : Word S (Cp p) α) : ℝ := ‖w.x.eval v‖

lemma N_map (f : α → β) (v) : (w.map f).N v = w.N (v.map f) := by
  exact congrArg _ (w.x.eval_map f v)

def proj (F : Frame S) (U : Set F.M) : (α → Ainf p) →ₗ[Ainf p] W p w.M.A :=
  (w.M.wact.e F U).comp w.x.wval.toLinearMap

lemma proj_map (f : α → β) (F : Frame S) (U : Set F.M) (g) :
    (w.map f).proj F U g = w.proj F U (g ∘ f) :=
  congrArg (w.M.wact.e F U) (w.x.wval_map f g)

def Forward : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U →
    (∃ a < 0, ∀ q ∈ U, q.fst < a) → ∀ f, w.proj F U f = 0


/-- Probe achieved through the label precision, with optional intercept h. -/
def Hit (l : WLabel S) (h d : ℝ) (f : α → Ainf p) : Prop :=
  w.M.Clears l.F l.U l.k h d (w.x.wval f)

def QuietThrough (f : α → Ainf p) (k : ℕ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∃ h > 0, W.Deep k h (w.proj F U f)

def Quiet {X : Type*} (f : α → X) : Prop :=
  ∀ (l : X → Ainf p) (k : ℕ), w.QuietThrough (l ∘ f) k

def Xi (n : ℕ) (F : Frame S) (U : Set F.M) (f : α → Ainf p) : Prop :=
  W.scalar w.M.A (W.xi p) ^ n ∣ w.proj F U f

variable {X Y : Type*}

/-- Persistence on a signal. -/
structure Carries (f : α → X) (w' : World S p β) (g : β → X) : Prop where
  zero (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.proj F U (l ∘ f) = 0 → w'.proj F U (l ∘ g) = 0
  xi (n : ℕ) (F : Frame S) (U : Set F.M) : IsCell U → HBd U → ∀ (l : X → Ainf p),
    w.Xi n F U (l ∘ f) → w'.Xi n F U (l ∘ g)


lemma Carries.refl (f : α → X) : w.Carries f w f :=
  ⟨fun _ _ _ _ _ => id, fun _ _ _ _ _ _ => id⟩

variable {w} {w' : World S p β} {w'' : World S p γ}
    {f : α → X} {g : β → X} {h : γ → X}

lemma Carries.trans (h₁ : w.Carries f w' g) (h₂ : w'.Carries g w'' h) :
    w.Carries f w'' h where
  zero F U a b l := (h₂.zero F U a b l) ∘ h₁.zero F U a b l
  xi n F U a b l := (h₂.xi n F U a b l) ∘ h₁.xi n F U a b l

lemma Carries.comp (h : w.Carries f w' g) (t : X → Y) :
    w.Carries (t ∘ f) w' (t ∘ g) where
  zero F U a b l := h.zero F U a b (l ∘ t)
  xi n F U a b l := h.xi n F U a b (l ∘ t)

end World

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Mesh -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

section
variable {E : Type} {U V : Set (FloorSpace E)}

lemma HBd.mono (hU : HBd U) (h : V ⊆ U) : HBd V :=
  let ⟨a,b,g⟩ := hU; ⟨a,b,h.trans g⟩

lemma PosBand.mono (hU : PosBand U) (h : V ⊆ U) : PosBand V :=
  let ⟨a,b,ha,g⟩ := hU; ⟨a,b,ha,h.trans g⟩

lemma PosBand.fst_pos (hU : PosBand U) {q} (hq : q ∈ U) : 0 < q.fst :=
  let ⟨_,_,ha,g⟩ := hU; ha.trans (g hq).1

variable [NormedAddCommGroup E]

lemma PosBand.zero_notMem (hU : PosBand U) : 0 ∉ U := fun h => lt_irrefl 0 (hU.fst_pos h)

variable [InnerProductSpace ℝ E]

lemma HBd.smul (hU : HBd U) {t : ℝ} (ht : 0 < t) : HBd (t • U) := by
  obtain ⟨a,b,h⟩ := hU
  refine ⟨t*a,t*b,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (h hq).1 ht, mul_lt_mul_of_pos_left (h hq).2 ht⟩

end


variable {S : Scene}

namespace Frame
variable (F : Frame S)

def below (a : ℝ) : Set F.M := {q | q.fst < a}
def above (a : ℝ) : Set F.M := {q | a < q.fst}

lemma below_eq (a : ℝ) : F.below a = half F.H a := by ext; rw [mem_half,F.inner_H]; rfl
lemma above_eq (a : ℝ) : F.above a = half (-F.H) (-a) := by ext; rw [mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]; rfl
lemma below_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.below a) :=
  F.below_eq a ▸ isCell_half _ ha
lemma above_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.above a) :=
  F.above_eq a ▸ isCell_half _ (neg_ne_zero.mpr ha)

lemma strip_cell {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCell (strip a b : Set F.M) := (F.above_cell ha).inter (F.below_cell hb)

end Frame

lemma exists_level {a b : ℝ} (h : a < b) : ∃ c ≠ 0, a < c ∧ c < b := by
  obtain ⟨c,hc,hc'⟩ := exists_between h
  by_cases h : c = 0
  · subst c
    obtain ⟨d,g,g'⟩ := exists_between hc
    exact ⟨d,g'.ne,g,g'.trans hc'⟩
  · exact ⟨c,h,hc,hc'⟩

namespace Action
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M} {x y : A}
  {a b ε : ℝ}


lemma e_subset (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V) (x) :
    p.e F U (p.e F V x) = p.e F U x := by rw [p.inter F hU hV, inter_eq_left.mpr h]

lemma support_mono (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V)
    (hx : p.e F U x = x) : p.e F V x = x := by
  rw [← hx,p.inter F hV hU,inter_eq_right.mpr h]

lemma project_support (hU : IsCell U) (hV : IsCell V) (hx : p.e F U x = x) :
    p.e F U (p.e F V x) = p.e F V x := by
  rw [p.inter F hU hV, inter_comm, ← p.inter F hV hU, hx]

lemma hcut (hU : IsCell U) (ha : a ≠ 0) (x) :
    p.e F (U ∩ F.below a) x + p.e F (U ∩ F.above a) x = p.e F U x := by
  rw [F.above_eq,F.below_eq]
  exact p.cut F ⟨hU,F.H_ne_zero,fun _ => ha⟩ x

lemma hsplit (ha : a ≠ 0) (x) : p.e F (F.below a) x + p.e F (F.above a) x = x := by
  simpa [p.univ] using p.hcut F IsCell.univ ha x

/-- Nonnegative horizontal support. -/
def Forward (x : A) : Prop := ∀ a < 0, p.e F (F.above a) x = x

variable {p F}


lemma Forward.add (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x+y) := by
  intro a ha; rw [map_add,hx a ha,hy a ha]

lemma Forward.project (hx : p.Forward F x) (hU : IsCell U) :
    p.Forward F (p.e F U x) :=
  fun a ha => p.project_support F (F.above_cell ha.ne) hU (hx a ha)

lemma Forward.mul (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x*y) := by
  intro a ha
  have g : a/2 < 0 := by linarith
  apply p.mul F (F.above_cell g.ne) (F.above_cell g.ne) (F.above_cell ha.ne)
    _ (hx _ g) (hy _ g)
  rintro _ ⟨q,hq,r,hr,rfl⟩
  change a < q.fst + r.fst
  simpa using add_lt_add (show a/2 < q.fst from hq) (show a/2 < r.fst from hr)

lemma forward_pos (hU : IsCell U) (h : PosBand U) (hx : p.e F U x = x) :
    p.Forward F x :=
  fun _ ha => p.support_mono F hU (F.above_cell ha.ne) (fun _ g => ha.trans (h.fst_pos g)) hx

/-- To compute bounded output of forwarded signals we may truncate. -/
lemma trunc_left (hy : p.Forward F y) (hU : IsCell U) (ha : 0 < a) (h : U ⊆ F.below a)
    (hb : a < b) :
    p.e F U (p.e F (F.below b) x * y) = p.e F U (x*y) := by
  have gd : a-b < 0 := sub_neg.mpr hb

  have gb := (ha.trans hb).ne'
  have eq : p.e F U (p.e F (F.above b) x * y) = 0 := by
    apply p.disjoint_range F hU (F.above_cell ha.ne')
      (disjoint_left.mpr fun q hq => (show q.fst < a from h hq).not_gt)
    apply p.mul F (F.above_cell gb) (F.above_cell gd.ne) (F.above_cell ha.ne')
      _ (p.idempotent F (F.above_cell gb) _) (hy _ gd)
    rintro _ ⟨q,hq,r,hr,rfl⟩
    change a < q.fst + r.fst
    simpa using add_lt_add (show b < q.fst from hq) (show a-b < r.fst from hr)
  conv => rhs; rw [← p.hsplit F gb x,add_mul,map_add,eq,add_zero]

variable (p F)

/-- To prove an additive property on horizontal slab, may check on thin subcells. -/
lemma mesh (hU : IsCell U) (hb : HBd U) (x : A) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V : Set F.M), IsCell V → V ⊆ U → V.Nonempty →
      ∀ c : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → P (p.e F V x)) :
    P (p.e F U x) := by
  obtain ⟨a,b,h⟩ := hb
  suffices aux : ∀ (n : ℕ) (V : Set F.M), IsCell V → V ⊆ U →
      ∀ a, V ⊆ strip a b → b-a < (n:ℝ)*ε → P (p.e F V x) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
    exact aux n U hU Subset.rfl a h ((div_lt_iff₀ hε).mp hn)
  intro n
  induction n with
  | zero =>
    intro V _ _ c g h
    push_cast at h
    rw [show V = ∅ from not_nonempty_iff_eq_empty.mp (by
      rintro ⟨q,hq⟩; linarith [(g hq).1,(g hq).2]), p.empty]
    exact P0
  | succ n ih =>
    intro V hV hVU a g h
    obtain ⟨c,hc,c1,c2⟩ := exists_level (show a+ε < a+2*ε by linarith)
    rw [← p.hcut F hV hc]
    apply add
    · rcases (V ∩ F.below c).eq_empty_or_nonempty with e|e
      · rwa [e,p.empty]
      apply thin _ (hV.inter (F.below_cell hc)) (inter_subset_left.trans hVU) e (a+ε)
      rintro q ⟨qv,qc⟩
      rw [abs_lt]
      change q.fst < c at qc
      constructor <;> linarith [(g qv).1]
    · apply ih _ (hV.inter (F.above_cell hc)) (inter_subset_left.trans hVU) c
        (fun _ hq => ⟨hq.2,(g hq.1).2⟩)
      push_cast at h
      linarith

/-- Horizontal convolution mesh lemma. -/
lemma mesh_mul (hx : p.Forward F x) (hy : p.Forward F y)
    (hU : IsCell U) (hb : HBd U) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V W : Set F.M), IsCell V → IsCell W → HBd V → HBd W →
      ∀ c d : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → (∀ q ∈ W, |q.fst-d| < ε) →
      (∃ q ∈ U, |q.fst-(c+d)| < ε) → P (p.e F U (p.e F V x * p.e F W y))) :
    P (p.e F U (x*y)) := by
  obtain ⟨a,ha⟩ : ∃ a > 0, U ⊆ F.below a := by
    obtain ⟨_,b,h⟩ := hb
    exact ⟨max 1 b, lt_of_lt_of_le one_pos (le_max_left 1 b),
      fun _ g => (h g).2.trans_le (le_max_right 1 b)⟩
  obtain ⟨ha,h⟩ := ha
  obtain ⟨b,gb⟩ := exists_gt a
  have bh := (ha.trans gb).ne'
  rw [← trunc_left hy hU ha h gb,mul_comm,
    ← trunc_left (hx.project (F.below_cell bh)) hU ha h gb,mul_comm,
    ← hx (-1) (by norm_num),← hy (-1) (by norm_num)]
  have mn : (-1 : ℝ) ≠ 0 := by norm_num
  rw [p.inter F (F.below_cell bh) (F.above_cell mn),p.inter F (F.below_cell bh) (F.above_cell mn),
    inter_comm]
  have hS : HBd (strip (-1) b : Set F.M) := ⟨_,_,Subset.rfl⟩
  have t : 0 < ε/4 := by positivity
  refine p.mesh F (F.strip_cell mn bh) hS x t (fun z =>
    P (p.e F U (z * p.e F (strip (-1) b) y))) (by simpa)
    (by intros; rw [add_mul,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro V hV v _ c hc
  refine p.mesh F (F.strip_cell mn bh) hS y t (fun z =>
    P (p.e F U (p.e F V x * z))) (by simpa)
    (by intros; rw [mul_add,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro W hW w _ d hd
  obtain ⟨l,hl,hl1,hl2⟩ := exists_level (show c+d-ε < c+d-ε/2 by linarith)
  obtain ⟨r,hr,hr1,hr2⟩ := exists_level (show c+d+ε/2 < c+d+ε by linarith)
  by_cases g : Disjoint U (strip l r)
  · have m : V + W ⊆ strip l r := by
      rintro _ ⟨q,hq,s,hs,rfl⟩
      change q.fst + s.fst ∈ Ioo l r
      constructor <;> linarith [abs_lt.mp (hc _ hq),abs_lt.mp (hd _ hs)]
    have hs := F.strip_cell hl hr
    rwa [p.disjoint_range F hU hs g (p.mul F hV hW hs m (p.idempotent F hV x)
      (p.idempotent F hW y))]
  · obtain ⟨q,hq,hs⟩ := not_disjoint_iff.mp g
    have t' : ε/4 < ε := by linarith
    refine thin _ _ hV hW (hS.mono v) (hS.mono w) c d (fun q h => (hc q h).trans t')
      (fun q h => (hd q h).trans t') ⟨q,hq,abs_lt.mpr ?_⟩
    constructor <;> linarith [hs.1,hs.2]

end Action

lemma mul_cont (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ ε > 0, ∀ a b : ℝ, |a-b| < ε → |a*d-b*d| < t := by
  have h : 0 < |d| + 1 := by positivity
  refine ⟨t / (|d|+1), by positivity, fun a b g => ?_⟩
  rw [← sub_mul, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)) ((lt_div_iff₀ h).mp g)

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Slope -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Set
open scoped Pointwise

variable {p : Nat.Primes} {S : Scene}

namespace Spectrum.Model
open W

variable {M : Model S (Cp p)} {F : Frame S} {U V : Set F.M}
  {k : ℕ} {h g d : ℝ} {x y : W p M.A}

lemma deep_e (F : Frame S) (U : Set F.M) (hx : Deep k h x) :
    Deep k h (M.wact.e F U x) :=
  hx.apply (M.wact.e F U).toAddMonoidHom fun _ _ => by
    rw [← M.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (M.wact.e F U).map_smul _ _


/-- Global slope filtration, including a forward support condition. -/
structure Slope (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d h : ℝ)
    (x : W p M.A) : Prop where
  forward : M.wact.Forward F x
  deep : ∀ (U : Set F.M), IsCell U → HBd U →
    ∀ b, (∀ q ∈ U, b ≤ h + q.fst*d) → Deep k b (M.wact.e F U x)

lemma Slope.shorten (hx : M.Slope F k d h x) {n} (hn : n ≤ k) :
    M.Slope F n d h x :=
  ⟨hx.forward,fun _ hu hb _ ht => (hx.deep _ hu hb _ ht).shorten hn⟩

lemma Slope.project (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (M.wact.e F U x) := by
  refine ⟨hx.forward.project hu, ?_⟩
  intro V hv hb b ht
  rw [M.wact.inter F hv hu]
  exact hx.deep _ (hv.inter hu) (hb.mono inter_subset_left) b (fun q h => ht q h.1)

lemma clears_slope (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔ M.Slope F k d h (M.wact.e F U x) := by
  constructor
  · intro hx
    refine ⟨Action.forward_pos hu hpos (M.wact.idempotent F hu _), ?_⟩
    intro V hv _ b ht
    rw [M.wact.inter F hv hu]
    exact hx _ (hv.inter hu) inter_subset_right b (fun q h => ht q h.1)
  · intro hx V hv sub b ht
    rw [← M.wact.e_subset F hv hu sub]
    exact hx.deep _ hv (hpos.hBd.mono sub) b ht


lemma slope_empty (hx : M.wact.Forward F x) : M.Slope F 0 d h x :=
  ⟨hx,fun _ _ _ _ _ => deep_empty⟩

lemma slope_zero : M.Slope F k d h 0 :=
  ⟨fun _ _ => map_zero _, fun _ _ _ _ _ => by simp⟩

lemma slope_scalar (r : Ainf p) :
    M.Slope F k d 0 (scalar M.A r) := by
  rw [← M.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro a ha
    rw [map_smul,M.wact.one F (F.above_cell ha.ne) ha]
  · intro U hu _ b ht
    by_cases hz : 0 ∈ U
    · exact deep_nonpos (by simpa using ht 0 hz)
    rw [map_smul,M.wact.one_zero F hu hz,smul_zero]
    exact deep_zero

lemma Slope.add (hx : M.Slope F k d h x) (hy : M.Slope F k d h y) :
    M.Slope F k d h (x+y) :=
  ⟨hx.forward.add hy.forward,fun _ hu hb _ ht => by
    rw [map_add]
    exact (hx.deep _ hu hb _ ht).add (hy.deep _ hu hb _ ht)⟩

lemma Slope.mul (hx : M.Slope F k d h x) (hy : M.Slope F k d g y) :
    M.Slope F k d (h+g) (x*y) := by
  refine ⟨hx.forward.mul hy.forward,?_⟩
  intro U hu hb b ht
  apply deep_of_lt
  intro c hc
  let t := (b-c)/3
  obtain ⟨ε,hε,he⟩ := mul_cont d (show 0 < t by dsimp [t]; linarith)
  refine M.wact.mesh_mul F hx.forward hy.forward hu hb hε (Deep k c)
    deep_zero (fun _ _ => Deep.add) ?_
  rintro V W hV hW bV bW i j hi hj ⟨q,hq,hq'⟩
  have dx := hx.deep _ hV bV (h+i*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hi r hr))])
  have dy := hy.deep _ hW bW (g+j*d-t) (fun r hr => by
    linarith [abs_lt.mp (he _ _ (hj r hr))])
  refine deep_e F U ((dx.mul dy).mono ?_)
  linarith [abs_lt.mp (he _ _ hq'),ht q hq, show t = (b-c)/3 from rfl]

lemma Slope.phi (hx : M.Slope F k d h x) (j : ℤ) :
    M.Slope F k d ((p.val:ℝ)^j*h) (W.phi j x) := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := scale_pos p j
  constructor
  · intro a ha
    have h : F.above a = t • F.above (a/t) := by
      ext q
      obtain ⟨r,rfl⟩ : ∃ r, t • r = q := ⟨t⁻¹ • q,smul_inv_smul₀ ht.ne' _⟩
      rw [smul_mem_smul_set_iff₀ ht.ne']
      exact (div_lt_iff₀' ht).symm
    have h' := div_neg_of_neg_of_pos ha ht
    rw [h,← M.phi_e F (F.above_cell h'.ne),hx.forward _ h']
  · intro U hu hb b g
    let V := t⁻¹ • U
    have hV : IsCell V := hu.smul (inv_pos.mpr ht)
    have eq : t • V = U := smul_inv_smul₀ ht.ne' _

    rw [← eq, ← M.phi_e F hV, ← mul_div_cancel₀ b ht.ne']

    apply (deep_phi j).mpr
    apply hx.deep _ hV (hb.smul (inv_pos.mpr ht))
    intro q hq
    rw [div_le_iff₀' ht,mul_add,← mul_assoc]
    exact g (t • q) (eq ▸ smul_mem_smul_set hq)

lemma slope_filtered (M : Model S (Cp p)) (F : Frame S) (k : ℕ) (d : ℝ) :
    Filtered (M.Slope F k d) :=
  ⟨fun _ => slope_zero, fun n => by simpa using slope_scalar (M:=M) (F:=F) (k:=k) (d:=d) n,
    Slope.add,Slope.mul,fun j hx => hx.phi j⟩

/-- Commutator correction is small at unchanged digit count. -/
lemma Slope.error (hx : M.Slope F k d h x) (hu : IsCell U) :
    M.Slope F k d h (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  induction hu with
  | univ => simpa [M.wact.univ] using (slope_zero (M:=M) (F:=F) (k:=k) (d:=d) (h:=h))
  | empty =>
    rw [M.wact.empty,M.wact.empty,D_zero,sub_self]
    exact slope_zero
  | @cut U hu z a hz ha ih =>
    have c : IsCut U z a := ⟨hu,hz,ha⟩
    have s := (slope_filtered ..).error_add (hx.project c.left) (hx.project c.flip.left)
    rw [M.wact.cut F c] at s
    have t := s.add ih
    rw [sub_add_sub_cancel] at t
    have u := t.project c.left
    rw [map_sub,map_add,M.wact.e_subset F c.left hu inter_subset_left] at u

    have dy := M.D_support F c.left (M.wact.idempotent F c.left x)
    have dz := M.D_support F c.flip.left (M.wact.idempotent F c.flip.left x)
    have disj : Disjoint (U ∩ half z a) (U ∩ half (-z) (-a)) := by
      apply disjoint_left.mpr
      rintro q ⟨_,hq⟩ ⟨_,g⟩
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at g
      exact g.not_gt hq
    rwa [dy,M.wact.disjoint_range F c.left c.flip.left disj dz,add_zero] at u

lemma Slope.error_deep (hx : M.Slope F k d h x) (hu : IsCell U) (hb : HBd U)
    (b : ℝ) (ht : ∀ q ∈ U, b ≤ h + q.fst*d) :
    Deep k b (D (M.wact.e F U x) - M.wact.e F U (D x)) := by
  have s := (hx.error hu).deep U hu hb b ht
  rwa [map_sub,M.wact.idempotent F hu,M.D_support F hu (M.wact.idempotent F hu x)] at s

lemma Slope.D (hx : M.Slope F (k+1) d h x) : M.Slope F k d h (W.D x) := by
  constructor
  · intro a ha
    exact M.D_support F (F.above_cell ha.ne) (hx.forward _ ha)
  · intro U hu hb b ht
    have s := (hx.shorten k.le_succ).error_deep hu hb b ht
    simpa using (deep_succ.mp (hx.deep _ hu hb b ht)).2.sub s


lemma slope_succ :
    M.Slope F (k+1) d h x ↔ M.Slope F 1 d h x ∧ M.Slope F k d h (D x) := by
  refine ⟨fun hx => ⟨hx.shorten (by omega),hx.D⟩,?_⟩
  rintro ⟨hx,hy⟩
  induction k with
  | zero => exact hx
  | succ k ih =>
    refine ⟨hx.forward,?_⟩
    intro U hu hb b ht
    refine deep_succ.mpr ⟨(deep_succ.mp (hx.deep _ hu hb b ht)).1, ?_⟩
    have s := (ih (hy.shorten k.le_succ)).error_deep hu hb b ht
    simpa using s.add (hy.deep _ hu hb b ht)

lemma slope_iff (hf : M.wact.Forward F x) :
    M.Slope F k d h x ↔ ∀ i < k, M.Slope F 1 d h (D^[i] x) := by
  induction k generalizing x with
  | zero => simp [slope_empty hf]
  | succ k ih =>
    rw [slope_succ, ih (fun a ha => M.D_support F (F.above_cell ha.ne) (hf a ha))]
    constructor
    · rintro ⟨hx,hy⟩ (_|i) hi
      · exact hx
      · exact hy i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

lemma clears_iff (hu : IsCell U) (hpos : PosBand U) :
    M.Clears F U k h d x ↔
      ∀ i < k, M.Clears F U 1 h d (D^[i] (M.wact.e F U x)) := by
  simp only [clears_slope hu hpos]

  have s (i : ℕ) :
      M.wact.e F U (D^[i] (M.wact.e F U x)) = D^[i] (M.wact.e F U x) := by
    induction i with
    | zero => exact M.wact.idempotent F hu x
    | succ i ih => rw [Function.iterate_succ_apply']; exact M.D_support F hu ih
  simp only [s]
  exact slope_iff (Action.forward_pos hu hpos (M.wact.idempotent F hu x))

lemma clears_of_deep (hu : IsCell U) (hx : Deep k g (M.wact.e F U x))
    (ht : ∀ q ∈ U, h + q.fst*d ≤ g) :
    M.Clears F U k h d x := by
  intro V hv sub b hb
  rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,M.wact.empty]
    exact deep_zero
  rw [← M.wact.e_subset F hv hu sub]
  exact (deep_e F V hx).mono ((hb q hq).trans (ht q (sub hq)))

end Spectrum.Model

namespace Spectrum.World

variable {α : Type} {w : World S p α} {l : WLabel S} {f g : α → Ainf p} {h d : ℝ}

lemma hit_of_deep {b : ℝ} (hf : W.Deep l.k b (w.proj l.F l.U f))
    (ht : ∀ q ∈ l.U, h + q.fst*d ≤ b) :
    w.Hit l h d f := Model.clears_of_deep l.cell hf ht


lemma Hit.sub (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f-g) := by
  intro V hv sub b hb
  rw [map_sub,map_sub]
  exact (hf V hv sub b hb).sub (hg V hv sub b hb)

lemma Hit.add (hf : w.Hit l h d f) (hg : w.Hit l h d g) : w.Hit l h d (f+g) := by
  intro V hv sub b hb
  rw [map_add,map_add]
  exact (hf V hv sub b hb).add (hg V hv sub b hb)

lemma Hit.lower (hf : w.Hit l h d f) {k : ℕ} {h' d' : ℝ} (hk : k ≤ l.k)
    (ht : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    w.Hit {l with k} h' d' f :=
  fun V hv sub b hb => (hf V hv sub b (fun q h => (hb q h).trans (ht q (sub h)))).shorten hk

lemma QuietThrough.hit (hf : w.QuietThrough f l.k) :
    ∃ d > 0, w.Hit l 0 d f := by
  obtain ⟨h,hh,g⟩ := hf _ _ l.cell l.pos
  obtain ⟨_,b,_,hb⟩ := l.pos
  have hp : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left ..)
  refine ⟨h / max 1 b,by positivity, hit_of_deep g (fun q hq => ?_)⟩
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_right ((hb hq).2.le.trans (le_max_right ..))
    (by positivity)).trans (mul_div_cancel₀ _ hp.ne').le

end Spectrum.World
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_WCompiler -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open scoped Pointwise
open Set

variable {S : Scene} {p : Nat.Primes} {α β : Type}

lemma PosBand.smul {F : Frame S} {U : Set F.M} (h : PosBand U) {t : ℝ}
    (ht : 0 < t) : PosBand (t • U) := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨t*a,t*b,mul_pos ht ha, ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (hb hq).1 ht,
    mul_lt_mul_of_pos_left (hb hq).2 ht⟩

lemma PosBand.window {F : Frame S} {U : Set F.M} (h : PosBand U) (hu : IsCell U) :
    F.Window U := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨hu, ⟨a, max (a+1) b, ha,
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩,
    fun _ hx => ⟨(hb hx).1,lt_of_lt_of_le (hb hx).2 (le_max_right _ _)⟩⟩


namespace WLabel

variable (p : Nat.Primes)

private def con (c : Cp p) : Word S (Cp p) α := .leaf fun _ => c

private def power (w : Word S (Cp p) α) : ℕ → Word S (Cp p) α
  | 0 => con p 1
  | n+1 => .mul (power w n) w

private lemma eval_con (X : World S p α) (c) :
    X.x.eval (con p c) = algebraMap (Cp p) X.M.A c :=
  X.x.val.commutes c

private lemma eval_power (X : World S p α) (w) (n : ℕ) :
    X.x.eval (power p w n) = X.x.eval w ^ n := by
  induction n <;> simp_all [power,pow_succ,Model.Symbol.eval, eval_con]

def sensorWord (F : Frame S) (U : Set F.M) (h : IsCell U) :
    ℕ → ℤ → Word S (Cp p) (Ainf p)
  | 0, j => .cut F (((p.val : ℝ)^j) • U)
      (h.smul (Model.scale_pos p j)) (.leaf (W.ghost j))
  | n+1, j => .mul (con p (p.val : Cp p)⁻¹)
      (.add (sensorWord F U h n j)
        (.mul (con p (-1)) (power p (sensorWord F U h n (j + -1)) p.val)))

lemma eval_word (X : World S p (Ainf p)) (F : Frame S) (U : Set F.M) (h : IsCell U)
    (n : ℕ) (j : ℤ) :
    X.x.eval (sensorWord p F U h n j) =
      W.ghost j (W.D^[n] (X.proj F U id)) := by
  induction n generalizing j with
  | zero =>
    simp [sensorWord,Model.Symbol.eval,World.proj, X.M.ghost_e F h, X.x.ghost_wval]

  | succ n ih =>
    simp [sensorWord,Model.Symbol.eval,eval_con,eval_power,ih,Function.iterate_succ_apply']
    rw [W.ghost_eq _ (W.D _),W.seq_D,W.ghost_eq,W.ghost_eq]
    simp [W.delta, W.shift,Algebra.smul_def,sub_eq_add_neg]

variable (l : WLabel S)

/-- Eligibility: the range where the compiled test implements the W test. -/
def Ready (j : ℤ) (h d : ℝ) :=
  ∀ q ∈ l.U, (p.val : ℝ)^j * (h + q.fst * d) ≤ Real.log p.val

variable {p}

/-- One of the compiled operand tests. -/
def test (f : α → Ainf p) (j : ℤ) (c h d : ℝ) (n : ℕ) :
    ATest S (Cp p) α where
  F := l.F
  U := ((p.val : ℝ)^j) • l.U
  window := (l.pos.smul (Model.scale_pos p j)).window (l.cell.smul (Model.scale_pos p j))
  center := c
  word := (sensorWord p l.F l.U l.cell n j).map f
  h := (p.val : ℝ)^j * h
  d := d

def compile (f : α → Ainf p) (j : ℤ) (c h d : ℝ) : Multiset (ATest S (Cp p) α) :=
  (Multiset.range l.k).map (l.test f j c h d)


variable (f : α → Ainf p) (j : ℤ) (c h d : ℝ)

lemma mem_compile (t) : t ∈ l.compile f j c h d ↔ ∃ n < l.k, t = l.test f j c h d n := by
  simp [compile,eq_comm]

lemma compile_pull (x : β → α) :
    (l.compile f j c h d).map (ATest.pull x) = l.compile (f ∘ x) j c h d := by
  unfold compile
  rw [Multiset.map_map]
  congr 1
  ext n
  simp [ATest.pull,test,Word.map_map]

lemma compile_shift (a : ℝ) :
    (l.compile f j c h d).map (ATest.shift a) = l.compile f j (c+a) h d := by
  unfold compile
  rw [Multiset.map_map]
  rfl

lemma compile_held {K : Type} [Field K] (C : Config S K α)
    (hf : C.Holds (S.core c) f) :
    ∀ t ∈ l.compile f j c h d, t.Held C := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := (mem_compile ..).mp ht
  simp only [test,ATest.Held,Word.all_map]
  exact Word.all_of_forall (fun g _ _ h => congrArg g (hf h)) _

lemma compile_mix (t h₀ h₁ d₀ d₁ : ℝ) :
    ATest.Mix t (l.compile f j c h₀ d₀) (l.compile f j c h₁ d₁)
      (l.compile f j c ((1-t)*h₀+t*h₁) ((1-t)*d₀+t*d₁)) := by
  unfold compile
  generalize Multiset.range l.k = ns
  induction ns using Multiset.induction_on with
  | empty => simpa using ATest.Mix.refl _

  | @cons n ns ih =>
    simp only [Multiset.map_add, Multiset.map_singleton, ← Multiset.singleton_add]
    refine ATest.Mix.add ?_ ih
    unfold test
    rw [show (p.val : ℝ)^j * ((1-t)*h₀+t*h₁) =
      (1-t)*((p.val : ℝ)^j*h₀)+t*((p.val : ℝ)^j*h₁) by ring]
    exact .test

open Filter Topology

lemma eventually_ready (p : Nat.Primes) (l : WLabel S) (h d : ℝ) :
    ∀ᶠ j in atBot, l.Ready p j h d := by
  obtain ⟨a,b,_,hb⟩ := l.pos
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have g : Tendsto (fun j : ℤ => (p.val : ℝ)^j) atBot (𝓝 0) := by
    simp_rw [← Real.rpow_intCast]
    exact (tendsto_rpow_atBot_of_base_gt_one _ hp).comp (tendsto_intCast_atBot_iff.mpr tendsto_id)
  have e (x : ℝ) : ∀ᶠ j : ℤ in atBot, (p.val : ℝ)^j * (h + x*d) ≤ Real.log p.val :=
    (g.mul_const (h+x*d)).eventually (ge_mem_nhds (by simpa using Real.log_pos hp))
  filter_upwards [e a,e b] with j ja jb
  intro q hq
  rcases le_total d 0 with hd|hd
  · apply le_trans _ ja
    gcongr 2
    exact mul_le_mul_of_nonpos_right (hb hq).1.le hd
  · apply le_trans _ jb
    gcongr
    exact (hb hq).2.le


end WLabel

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_WTag -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Module
open scoped Pointwise
open scoped NumberField TensorProduct

variable {S : Scene} {p : Nat.Primes} {K α ι : Type} [Field K]

namespace W

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Evaluation by a given color and ghost. -/
def branchEval (v : FinEmb K p) (j : ℤ) :
    Over K (W p A) →+* A :=
  Over.lift (ghost j)
    ((algebraMap (Cp p) A).comp (v.comp (algebraMap (𝓞 K) K)))

@[simp] lemma branchEval_tmul (v : FinEmb K p) (j : ℤ) (x : W p A) (y : 𝓞 K) :
    branchEval v j (x ⊗ₜ y) =
      ghost j x * algebraMap (Cp p) A (v (y : K)) := by
  simp [branchEval]

/-- Branch ideal. -/
def branch (v : FinEmb K p) (j : ℤ) : Ideal (Over K (W p A)) :=
  RingHom.ker (branchEval v j)

lemma mem_branch (v : FinEmb K p) (j : ℤ) (x : Over K (W p A)) :
    x ∈ branch v j ↔ branchEval v j x = 0 := Iff.rfl

end W


namespace Spectrum

namespace Model

variable (M : Model S (Cp p))

def oe (F : Frame S) (U : Set F.M) :
    Over K (W p M.A) →+ Over K (W p M.A) :=
  Over.lmap (M.wact.e F U).toAddMonoidHom

lemma coord_oe (b : Basis ι ℤ (𝓞 K)) (i : ι) (F : Frame S) (U : Set F.M)
    (x : Over K (W p M.A)) :
    Over.coord b i (M.oe F U x) = M.wact.e F U (Over.coord b i x) := by simp [oe]

lemma branchEval_oe (v : FinEmb K p) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (x : Over K (W p M.A)) :
    W.branchEval v 0 (M.oe F U x) = M.act.e F U (W.branchEval v 0 x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [oe, Over.lmap_tmul, LinearMap.toAddMonoidHom_coe, W.branchEval_tmul,
      ghost_e M F h]
    rw [zpow_zero, one_smul,mul_comm (W.ghost 0 x), mul_comm _ (algebraMap _ _ _),
      ← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | _ => simp_all

end Model


namespace World

variable [NumberField K] (w : World S p α)

def overVal : (α → Over K (Ainf p)) →+* Over K (W p w.M.A) :=
  (Over.map w.x.wval.toRingHom).comp (Over.pi _ _ _).symm.toRingHom

lemma coord_overVal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → Over K (Ainf p)) :
    Over.coord b i (w.overVal f) = w.x.wval (fun a => Over.coord b i (f a)) := by
  simp [overVal]

lemma branchEval_overVal (v : FinEmb K p) (j : ℤ) (f : α → Over K (Ainf p)) :
    W.branchEval v j (w.overVal f) = w.x.val (fun a => W.branchEval v j (f a)) := by
  obtain ⟨z,rfl⟩ := (Over.pi _ _ _).surjective f
  simp [overVal,Over.pi_apply]
  induction z using TensorProduct.inductionWithZero with
  | zero => simp; exact (map_zero _).symm
  | add _ _ hx hy =>
    simp [hx,hy]
    rw [← map_add]
    rfl
  | tmul x y =>
    simp [Model.Symbol.ghost_wval]

    rw [← w.x.val.commutes,← map_mul]
    rfl

def signal : (α → 𝓞 K) →+* Over K (W p w.M.A) :=
  w.overVal.comp (RingHom.pi fun a => (Over.ofR _).comp (Pi.evalRingHom _ a))

lemma coord_signal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → 𝓞 K) :
    Over.coord b i (w.signal f) = w.x.wval (fun a => (b.repr (f a) i : Ainf p)) := by
  simp [signal,coord_overVal]

lemma branchEval_signal (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) :
    W.branchEval v j (w.signal f) = w.x.val (fun a => v (f a)) := by
  simp [signal,branchEval_overVal,Over.ofR_apply]

/-- Tag of order n on a particular cell. Demand on subcells/bands where indicated. -/
def Tag (F : Frame S) (U : Set F.M) (v : FinEmb K p) (n : ℕ)
    (f : α → 𝓞 K) : Prop :=
  w.M.oe F U (w.signal f) ∈ (W.branch v 0) ^ n

lemma tag_one (F : Frame S) {U : Set F.M} (h : IsCell U) (v : FinEmb K p) (f : α → 𝓞 K) :
    w.Tag F U v 1 f ↔ w.M.act.e F U (w.x.val (fun a => v (f a))) = 0 := by
  rw [Tag,pow_one (W.branch (A := w.M.A) v 0),W.mem_branch, w.M.branchEval_oe v F h,branchEval_signal]

end World

end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_WAPI -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# W seam specifications

Temporary hypotheses for pressure desks. To be proved.
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped NumberField

variable {S : Scene} {p : Nat.Primes} {α β : Type}

/-- Explicit form of one compiled test's target. -/
def WLabel.Accepts (l : WLabel S) (N : Word S (Cp p) α → ℝ)
    (f : α → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) : Prop :=
  let t := l.test f j 0 h d n
  Meets N t.word t.F t.U (fun r => t.h + t.d*r)

/-- Label for a single p-shell. -/
def WLabel.shell (p : Nat.Primes) (F : Frame S) (a : ℝ) (ha : 0 < a) (k : ℕ) : WLabel S where
  F := F
  U := strip a (p.val * a)
  cell := F.slab_cell ⟨a, _, ha, by
    simpa using mul_lt_mul_of_pos_right (show 1 < (p.val : ℝ) by
      exact_mod_cast p.property.one_lt) ha⟩
  pos := ⟨a,p.val*a,ha,Subset.rfl⟩
  k := k

namespace World


/-- transport to center+e, possibly also extending -/
def Shift (w w' : World S p α) (e : ℝ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M) (h : IsCell U), HBd U → ∀ b,
    (∀ q ∈ U, e*q.fst ≤ b) → ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U h) ≤ Real.exp b * w.N (v.cut F U h)

lemma proj_eq_zero_iff (w : World S p α) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (f : α → Ainf p) :
    w.proj F U f = 0 ↔ ∀ j : ℤ,
      w.N ((Word.leaf (fun a => W.ghost j (f a))).cut F _
        (h.smul (Model.scale_pos p j))) = 0 := by
  simp only [N,Model.Symbol.eval,norm_eq_zero]
  have g (j) : W.ghost j (w.proj F U f) = _ := Eq.trans
    (w.M.ghost_e F h _ j) (congrArg _ (w.x.ghost_wval f j))
  simp only [← g]
  constructor
  · intro e j; rw [e,map_zero]
  · intro e; exact W.ext fun j => by rw [e,map_zero]

lemma hit_map (w : World S p α) (f : α → β) (l : WLabel S) (h d) (g) :
    (w.map f).Hit l h d g ↔ w.Hit l h d (g ∘ f) := by
  change w.M.Clears _ _ _ _ _ ((w.x.map f).wval g) ↔ _
  rw [Model.Symbol.wval_map]
  rfl


/-- main scalar spectral placeholders -/
class Rules (S : Scene) (p : Nat.Primes) : Prop where
  accepts {α : Type} (w : World S p α) (l : WLabel S) (j : ℤ) (h d) (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ n < l.k, l.Accepts w.N f j h d n

  hit_mono {α : Type} {w : World S p α} {l : WLabel S} {h d h' d' : ℝ} {k : ℕ} {f} :
    w.Hit l h d f → k ≤ l.k →
    (∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) → w.Hit {l with k} h' d' f

  hit_free {α : Type} (w : World S p α) (l : WLabel S) (h d) (f) :
    (∀ q ∈ l.U, h + q.fst*d ≤ 0) → w.Hit l h d f

  shift_hit {α : Type} {w w' : World S p α} {e} {l : WLabel S} {h d f} :
    w.Shift w' e → w.Hit l h d f → w'.Hit l h (d - e) f

  shift_carries {α : Type} {w w' : World S p α} {e} :
    w.Shift w' e → w.Carries id w' id

  carries_closed {α β X : Type} {f : α → X} {g : β → X}
      {w : World S p α} {w' : World S p β} :
    w'.N ∈ closure (World.N '' {u | w.Carries f u g}) → w.Carries f w' g


  /-- Information sampled in the first k digits of an integer signal.
  This form interfaces to Arena.copy_bit. -/
  digit {α : Type} {w : World S p α} : w.Forward →
    ∀ (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ) (F : Frame S) {d}, 0 ≤ d →
    w.Hit (.shell p F a ha k) 0 d (fun j => x j) →
    ∀ (z : α → Bool), (∀ i j, x i ≡ x j [ZMOD ((p.val : ℤ)^k)] → z i = z j) →
    ∀ b : Band,
      w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
        (F.slab_cell b)) ≤ Real.exp (-(d*b.a))

  /-- Small-distance digit probe free from quietthrough. -/
  quiet_hit {α : Type} {w : World S p α} (f) (l : WLabel S) :
    w.QuietThrough f l.k → ∃ d > 0, w.Hit l 0 d f

  /-- Quiet observed through joint residues of tuple. -/
  quiet_residue {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → ℤ) (k : ι → ℕ),
      (∀ i, w.QuietThrough (fun j => x i j) (k i)) →
      ∀ z : α → X,
      (∀ j j', (∀ i, x i j ≡ x i j' [ZMOD ((p.val : ℤ)^(k i))]) → z j = z j') →
      w.Quiet z


  /-- Quiet observed from A projections of integral payloads mod residue. -/
  quiet_mod {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → Cp p), (∀ i j, ‖x i j‖ ≤ 1) →
      ∀ (F : Frame S), (∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1) →
      ∀ z : α → X,
      (∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') →
      w.Quiet z

/-- Tag transport placeholder -/
class TagRules (S : Scene) (p : Nat.Primes) : Prop where
  carries_tag {α β K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      {w : World S p α} {w' : World S p β} {F : Frame S} {U : Set F.M}
      {v : FinEmb K p} {n : ℕ} {x : α → 𝓞 K} {y : β → 𝓞 K} :
    w.Carries x w' y → IsCell U → HBd U →
      w.Tag F U v n x → w'.Tag F U v n y

end World

class WAPI : Prop where
  rules (S : Scene) (p : Nat.Primes) : World.Rules S p
  tagRules (S : Scene) (p : Nat.Primes) : World.TagRules S p

instance [WAPI] (S : Scene) (p : Nat.Primes) : World.Rules S p := WAPI.rules S p
instance [WAPI] (S : Scene) (p : Nat.Primes) : World.TagRules S p := WAPI.tagRules S p

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Shell -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {F : Frame S} {a d : ℝ}

/-- Gluing on finitely many shells. -/
lemma Action.shell_glue {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (act : Action S K A) (ha : 0 < a) {t : ℝ} (ht : 1 < t)
    {U : Set F.M} (hu : IsCell U) (hb : PosBand U) (x : A)
    (P : A → Prop) (add : ∀ x y, P x → P y → P (x+y))
    (shell : ∀ (V : Set F.M), IsCell V → V ⊆ U → ∀ j : ℤ,
      V ⊆ strip (t^j*a) (t^(j+1)*a) → P (act.e F V x)) :
    P (act.e F U x) := by
  obtain ⟨l,r,hl,h⟩ := hb

  have t0 : 0 < t := one_pos.trans ht
  obtain ⟨i,hi,_⟩ := exists_mem_Ico_zpow (div_pos hl ha) ht
  obtain ⟨k,_,hk⟩ := exists_mem_Ico_zpow (div_pos (show 0 < max 1 r from
    lt_of_lt_of_le one_pos (le_max_left 1 r)) ha) ht
  suffices g : ∀ j : ℤ, i ≤ j → ∀ V : Set F.M, IsCell V → V ⊆ U →
      V ⊆ F.below (t^(j+1)*a) → P (act.e F V x) by
    apply g (max i k) (le_max_left i k) U hu Subset.rfl
    intro q hq
    have hk' : t ^ (k + 1) * a ≤ t ^ (max i k + 1) * a :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht.le (by omega)) ha.le
    exact (((h hq).2.trans_le (le_max_right 1 r)).trans
      ((div_lt_iff₀ ha).mp hk)).trans_le hk'
  intro j hj
  induction j, hj using Int.leInduction with
  | base =>
    intro V hv sub high
    exact shell V hv sub i fun q hq =>
      ⟨((le_div_iff₀ ha).mp hi).trans_lt (h (sub hq)).1,high hq⟩
  | succ j hj ih =>
    intro V hv sub high
    have e : t^(j+1)*a ≠ 0 := by positivity
    rw [← act.hcut F hv e]
    apply add
    · exact ih _ (hv.inter (F.below_cell e)) (inter_subset_left.trans sub) inter_subset_right
    · exact shell _ (hv.inter (F.above_cell e)) (inter_subset_left.trans sub) (j+1)
        fun _ hq => ⟨hq.2,high hq.1⟩


namespace World
variable {α : Type} {w : World S p α} {f : α → Ainf p} {k : ℕ}

lemma Forward.wval (h : w.Forward) (F : Frame S) (f) :
    w.M.wact.Forward F (w.x.wval f) := by
  intro a ha
  have e : w.M.wact.e F (F.below a) (w.x.wval f) = 0 :=
    h F _ (F.below_cell ha.ne) ⟨a,ha,fun _ g => g⟩ f
  simpa only [e,zero_add] using w.M.wact.hsplit F ha.ne (w.x.wval f)

lemma Hit.slope {ha : 0 < a} (h : w.Hit (.shell p F a ha k) 0 d f)
    (hw : w.Forward) (hd : 0 ≤ d) (hf : ∀ i j, phi j (f i) = f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  let l := WLabel.shell p F a ha k
  have s := (Model.clears_slope l.cell l.pos).mp h
  refine ⟨hw.wval F f,?_⟩
  intro U hu hb b ht
  rcases le_or_gt b 0 with hb'|hb'
  · exact deep_nonpos hb'
  have hp : PosBand U := by
    obtain ⟨_,r,g⟩ := hb
    refine ⟨b/(d+1),r,by positivity,fun q hq => ⟨(div_lt_iff₀ (by positivity)).mpr ?_,(g hq).2⟩⟩
    have : 0 < q.fst := pos_of_mul_pos_left (by linarith [ht q hq]) hd
    linarith [ht q hq]

  apply w.M.wact.shell_glue ha (q_gt p) hu hp _ (Deep k b) (fun _ _ => Deep.add)
  intro V hv sub j sh
  have t := Model.scale_pos p j
  have sv : V ⊆ ((p.val:ℝ)^j) • l.U := by
    intro q hq
    obtain ⟨r,rfl⟩ : ∃ r, ((p.val:ℝ)^j) • r = q :=
      ⟨_,smul_inv_smul₀ t.ne' _⟩
    obtain ⟨g,g'⟩ := sh hq
    rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
    exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,(mul_lt_mul_iff_right₀ t).mp g'⟩
  rw [← w.M.wact.e_subset F hv (l.cell.smul t) sv]
  have s' := s.phi j
  rw [mul_zero,w.M.phi_e l.F l.cell,w.x.phi_wval,show (fun i => phi j (f i)) = f from
    funext (fun i => hf i j)] at s'
  exact s'.deep V hv (hb.mono sub) b (fun q h => ht q (sub h))

end World

end OAI.NumberTheory.RankCircuits.Spectrum

namespace OAI.NumberTheory.RankCircuits.W
open Real Filter Topology
variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {x : W p A} {h : ℝ}


lemma Deep.norm_le {k : ℕ} (hx : Deep k h x) :
    ‖ghost 0 x‖ ≤ max (exp (-h)) (((p.val:ℝ)⁻¹)^k) := by
  induction k generalizing x with
  | zero => rw [pow_zero]; exact le_max_of_le_right (norm_ghost_le ..)
  | succ k ih =>
    obtain ⟨y,hy⟩ := head_dvd x
    have h1 := (deep_succ.mp hx).1
    have ht : Deep (k+1) h (head x) := by
      rw [deep_succ,show D (head x) = 0 from head_teich x,High,(head_teich x).head]
      exact ⟨h1,deep_zero⟩
    have hd : Deep k h y := by
      rw [← deep_p_mul,← hy]
      exact hx.sub ht
    nth_rw 1 [sub_eq_iff_eq_add'.mp hy]
    rw [map_add,map_mul,map_natCast]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le_max_of_le_left h1) ?_)
    rw [norm_p_mul,pow_succ']
    rcases le_max_iff.mp (ih hd) with g|g
    · exact le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _)
        (inv_lt_one_of_one_lt₀ (q_gt p)).le).trans g)
    · exact le_max_of_le_right (by gcongr)

lemma norm_le_of_deep (hx : ∀ k, Deep k h x) :
    ‖ghost 0 x‖ ≤ exp (-h) := by
  obtain ⟨k,hk⟩ := ((inv_pow_tendsto p).eventually (ge_mem_nhds (exp_pos (-h)))).exists
  exact (hx k).norm_le.trans (max_le le_rfl hk)

end OAI.NumberTheory.RankCircuits.W
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Transport -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open Set Filter Topology W
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α : Type}
  {w w' : World S p α} {l : WLabel S} {j : ℤ} {h d e : ℝ}

lemma clears_accepts (hj : l.Ready p j h d) (f) (i) :
    w.M.Clears l.F l.U 1 h d (D^[i] (w.proj l.F l.U f)) ↔ l.Accepts w.N f j h d i := by
  let t := (p.val:ℝ)^j
  have ht : 0 < t := Model.scale_pos _ _
  let x := D^[i] (w.proj l.F l.U f)
  have val : w.x.eval ((WLabel.sensorWord p l.F l.U l.cell i j).map f) = ghost j x := by
    have v := WLabel.eval_word p (w.map f) l.F l.U l.cell i j
    rw [proj_map] at v
    rw [← w.x.eval_map]
    exact v
  simp only [WLabel.Accepts,WLabel.test,Meets,N,Model.Symbol.eval,val]


  have eq (V : Set l.F.M) (hv : IsCell V) (sub : V ⊆ l.U) (b : ℝ)
      (hb : ∀ q ∈ V, b ≤ h + q.fst*d) :
      Deep 1 b (w.M.wact.e l.F V x) ↔
        ‖w.M.act.e l.F (t • V) (ghost j x)‖ ≤ Real.exp (-(t*b)) := by
    rw [← w.M.ghost_e l.F hv]
    rcases V.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · simp [w.M.wact.empty,(Real.exp_pos _).le]
    have ht' := (mul_le_mul_of_nonneg_left (hb q hq) ht.le).trans (hj _ (sub hq))
    simp [t,deep_succ,high_ghost ht']
  constructor
  · intro hx V sub hv b hb
    obtain ⟨V,rfl⟩ : ∃ W, t • W = V := ⟨t⁻¹ • V,smul_inv_smul₀ ht.ne' _⟩
    change IsCell (t • V) at hv
    have hv' : IsCell V := by simpa [inv_smul_smul₀ ht.ne'] using hv.smul (inv_pos.mpr ht)
    have sub' : V ⊆ l.U := fun q hq =>
      (smul_mem_smul_set_iff₀ ht.ne' _ _).mp (sub (smul_mem_smul_set hq))
    have g : ∀ q ∈ V, b/t ≤ h + q.fst*d := by
      intro q hq
      rw [div_le_iff₀' ht,mul_add,← mul_assoc,mul_comm _ d]
      exact hb (t • q) (smul_mem_smul_set hq)
    rw [← mul_div_cancel₀ b ht.ne',← eq _ hv' sub' _ g]
    exact hx V hv' sub' _ g


  · intro hx V hv sub b hb
    refine (eq _ hv sub _ hb).mpr (hx _ (smul_set_mono sub) (hv.smul ht) _ ?_)
    rintro _ ⟨q,hq,rfl⟩
    have g := mul_le_mul_of_nonneg_left (hb q hq) ht.le
    rw [mul_add,← mul_assoc,mul_comm _ d] at g
    exact g

lemma hit_accepts (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ i < l.k, l.Accepts w.N f j h d i := by
  rw [Hit, Model.clears_iff l.cell l.pos]
  simp only [← clears_accepts hj]
  rfl


lemma Shift.shear (hs : w.Shift w' e) {F : Frame S} {U : Set F.M} (hb : HBd U)
    {v : Word S (Cp p) α} {g : ℝ → ℝ} (hv : Meets w.N v F U g) :
    Meets w'.N v F U (fun r => g r - e*r) := by
  intro V sub hV b ht
  have cl : IsClosed {c : ℝ | w'.N (v.cut F V hV) ≤ Real.exp (-c)} :=
    isClosed_le continuous_const (by fun_prop)
  apply cl.mem_of_tendsto (f:=id) (b:=𝓝[<] b) nhdsWithin_le_nhds
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro c (hc : c < b)
  obtain ⟨ε,hε,he⟩ := mul_cont e (show 0 < (b-c)/2 by linarith)
  refine w'.M.act.mesh F hV (hb.mono sub) (w'.x.eval v) hε
    (fun z => ‖z‖ ≤ Real.exp (-c)) (by simp [(Real.exp_pos _).le])
    (fun _ _ h h' => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')) ?_
  intro X hX sx _ a ha
  let r := a*e + (b-c)/2

  have est := hs F X hX (hb.mono (sx.trans sub)) r
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq))]) v
  have ineq := hv X (sx.trans sub) hX (c+r)
    (fun q hq => by dsimp [r]; linarith [abs_lt.mp (he _ _ (ha q hq)),ht q (sx hq)])
  refine est.trans ((mul_le_mul_of_nonneg_left ineq (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma Shift.carry_hit (hs : w.Shift w' e) {f} (hf : w.Hit l h d f) :
    w'.Hit l h (d-e) f := by
  obtain ⟨j,hj,hj'⟩ := ((WLabel.eventually_ready p l h d).and
    (WLabel.eventually_ready p l h (d-e))).exists
  rw [hit_accepts hj] at hf
  rw [hit_accepts hj']
  intro i hi
  specialize hf i hi
  simp only [WLabel.Accepts,WLabel.test] at hf ⊢
  simpa only [sub_mul, ← add_sub_assoc] using
    hs.shear (l.pos.hBd.smul (Model.scale_pos p j)) hf

end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Digit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace W

variable {p : Nat.Primes}

private lemma D_int (p : Nat.Primes) (x : ℤ) :
    ∃ y : ℤ, D (x : Ainf p) = y ∧ p.val * y = x - x ^ p.val := by

  have e : (p.val:ℤ) ∣ x - x ^ p.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (map_intCast (frobenius (ZMod p.val) p.val) x).symm
  obtain ⟨y,hy⟩ := e
  refine ⟨y,regular.left ?_,hy.symm⟩
  beta_reduce
  rw [D_spec,map_intCast]
  simpa using congrArg (Int.cast : ℤ → Ainf p) hy

lemma unit_int {x : ℤ} (hx : ¬(p.val:ℤ) ∣ x) : IsUnit (x : Ainf p) := by
  have h : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.prop
  obtain ⟨a,b,e⟩ := h.coprime_iff_not_dvd.mpr hx
  have e' : (b:Ainf p) * x = 1 + -(a * (p.val:Ainf p)) := by
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq']
    simpa using congrArg (Int.cast : ℤ → Ainf p) e
  exact isUnit_of_mul_isUnit_right (show IsUnit ((b:Ainf p) * x) by
    rw [e']; exact unit_one_add (by simp))


/-- Separation of residues by δ iterates. -/
lemma digit_separate {x y : ℤ} {k : ℕ} (h : ¬x ≡ y [ZMOD (p.val:ℤ)^k]) :
    ∃ i < k, IsUnit (D^[i] (x:Ainf p) - D^[i] (y:Ainf p)) := by
  contrapose! h
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h0 : (p.val:ℤ) ∣ x-y := by
      by_contra g
      exact h 0 (by omega) (by simpa using unit_int g)
    rcases k with _|n
    · simpa using h0
    have hp : (p.val:ℤ)^(n+1) ∣ x-y := ih (fun i hi => h i (by omega))
    have he : (p.val:ℤ)^(n+1+1) ∣ x^p.val-y^p.val := by
      nth_rw 1 [← sub_add_cancel x y]
      apply p.prop.dvd_add_pow_sub_pow_of_dvd
      · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by nlinarith [p.prop.two_le])).trans
          (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hp _)
      · rw [pow_succ']; exact mul_dvd_mul_left _ hp
    obtain ⟨a,ha,hx⟩ := D_int p x
    obtain ⟨b,hb,hy⟩ := D_int p y

    have hx' : (p.val:ℤ)^(n+1) ∣ a-b := ih (by
      intro i hi
      rw [← ha,← hb]
      exact h (i+1) (by omega))
    rw [show x-y = (x^p.val-y^p.val) + p.val*(a-b) by linarith]
    exact dvd_add he (by rw [pow_succ']; exact mul_dvd_mul_left _ hx')

end W

namespace Spectrum

open W

/-- Elementary finite interpolation. -/
lemma interpolate {R α : Type*} [CommRing R] [Finite α] (B : Subring (α → R))
    (hc : ∀ r, (fun _ => r) ∈ B) (f : α → R)
    (sep : ∀ i j, f i ≠ f j → ∃ g ∈ B, IsUnit (g i - g j)) :
    f ∈ B := by
  classical
  let := Fintype.ofFinite α
  have localize (i : α) : ∃ g ∈ B, g i = 1 ∧ ∀ j, f i ≠ f j → g j = 0 := by
    have pair (j : α) : ∃ g ∈ B, g i = 1 ∧ (f i ≠ f j → g j = 0) := by
      by_cases h : f i = f j
      · exact ⟨1,B.one_mem,rfl,fun e => False.elim (e h)⟩
      obtain ⟨g,hg,u⟩ := sep i j h
      obtain ⟨r,e⟩ := isUnit_iff_exists_inv.mp u
      exact ⟨_,B.mul_mem (B.sub_mem hg (hc (g j))) (hc r), e,fun _ => by simp⟩

    choose g hg hi hj using pair
    refine ⟨∏ j, g j, B.prod_mem fun _ _ => hg _, by simp [hi], ?_⟩
    intro j h
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hj j h)
  have aux (s : Finset α) : ∃ z ∈ B, ∀ i ∈ s, z i = f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,B.zero_mem,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨g,hg,hi,e⟩ := localize i
      refine ⟨_,B.add_mem hz (B.mul_mem hg (B.sub_mem (hc (f i)) hz)),?_⟩
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Finset.mem_insert]
      rintro j (rfl|hj)
      · simp [hi]
      rw [h j hj]
      by_cases h : f i = f j
      · simp [h]
      · simp [e j h]
  obtain ⟨z,hz,h⟩ := aux Finset.univ
  rwa [← show z = f from funext fun _ => h _ (Finset.mem_univ _)]

variable {S : Scene} {p : Nat.Primes} {α : Type}

lemma Model.Symbol.wval_D {M : Model S (Cp p)} (x : M.Symbol α) (f) :
    x.wval (fun i => D (f i)) = D (x.wval f) := by
  apply regular.left
  beta_reduce
  rw [D_spec,phi_wval,← map_pow,← map_sub,← map_natCast x.wval,← map_mul]
  exact congrArg _ (funext fun i => by simp [D_spec])


lemma Model.Symbol.wval_iter {M : Model S (Cp p)} (x : M.Symbol α) (f) (i : ℕ) :
    x.wval (fun a => D^[i] (f a)) = D^[i] (x.wval f) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',wval_D,ih]

namespace World

variable {w : World S p α} {F : Frame S} {d : ℝ} {k : ℕ}

private lemma slope_const (r : Ainf p) :
    w.M.Slope F k d 0 (w.x.wval (fun _ => r)) := by
  change w.M.Slope _ _ _ _ (w.x.wval (algebraMap _ _ r))
  rw [AlgHom.commutes,w.M.algebraMap_apply]
  exact Model.slope_scalar r

private def slopeRing (w : World S p α) (F : Frame S) (k : ℕ) (d : ℝ) :
    Subring (α → Ainf p) := {
  carrier := {f | w.M.Slope F k d 0 (w.x.wval f)}
  zero_mem' := slope_const 0
  one_mem' := slope_const 1
  , add_mem' := by
    simp only [Set.mem_ofPred_eq,map_add]
    exact fun hf hg => Model.Slope.add hf hg
  neg_mem' := by
    simp only [Set.mem_ofPred_eq,map_neg]
    exact fun hf => (w.M.slope_filtered ..).neg hf
  mul_mem' := by
    simp only [Set.mem_ofPred_eq,map_mul]
    intro f g hf hg
    simpa using hf.mul hg

}

/-- Integer digits slope readout on finite alphabets. -/
lemma finite_digit [Finite α] (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  rw [Model.slope_iff (hw.wval F f)]
  intro m _
  rw [← w.x.wval_iter]
  apply interpolate (w.slopeRing F 1 d) (fun _ => slope_const _)
  intro i j h
  obtain ⟨l,hl,u⟩ := digit_separate
    (show ¬x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
  refine ⟨fun a => D^[l] (x a:Ainf p), ?_, u⟩
  change w.M.Slope ..
  rw [w.x.wval_iter]
  exact (Model.slope_iff hx.forward).mp hx l hl

lemma Forward.mapped_digit {β : Type} (hw : w.Forward) (f : α → β) :
    (w.map f).Forward := by
  intro F U h g v
  rw [proj_map]
  exact hw F U h g _


lemma slope_dvd (hw : w.Forward) (f : α → Ainf p) (hf : ∀ i, (p.val:Ainf p)^k ∣ f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  refine ⟨hw.wval F f,?_⟩
  choose z hz using hf
  have e : f = (p.val:α → Ainf p)^k * z := funext fun i => by simpa using hz i
  intro U _ _ b _
  apply Model.deep_e
  rw [e,map_mul,map_pow,map_natCast]
  exact deep_of_p_pow_dvd (dvd_mul_right ..)

open Set
open scoped Pointwise

lemma slope_digit (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  let r := (p.val:ℤ)^k
  have hr : 0 < r := pow_pos (by exact_mod_cast p.prop.pos) _
  let y : α → Ico 0 r := fun i => ⟨x i % r, Int.emod_nonneg _ hr.ne', Int.emod_lt_of_pos _ hr⟩
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff (f:=y) f).mp
    (fun i j h => hf i j (congrArg Subtype.val h))
  rw [← w.x.wval_map]
  apply finite_digit (k:=k) (hw.mapped_digit y) Subtype.val _ g _ n

  · change w.M.Slope _ _ _ _ ((w.x.map y).wval _)
    rw [Model.Symbol.wval_map]
    rw [← sub_add_cancel (w.x.wval _) (w.x.wval (fun i => x i))]
    apply Model.Slope.add _ hx
    rw [← map_sub]
    apply slope_dvd hw
    intro i
    have h : r ∣ (y i:ℤ) - x i := Int.modEq_iff_dvd.mp (Int.mod_modEq _ r).symm
    simpa [r] using map_dvd (Int.castRingHom (Ainf p)) h
  · intro i j h
    apply congrArg g
    apply Subtype.ext
    rwa [Int.ModEq,Int.emod_eq_of_lt i.prop.1 i.prop.2,Int.emod_eq_of_lt j.prop.1 j.prop.2] at h

lemma digit_readout (hw : w.Forward) (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ)
    (F : Frame S) {d} (hd : 0 ≤ d)
    (hx : w.Hit (.shell p F a ha k) 0 d (fun j => x j))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val : ℤ)^k] → z i = z j)
    (b : Band) :
    w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
      (F.slab_cell b)) ≤ Real.exp (-(d*b.a)) := by
  let f : α → Ainf p := fun j => if z j then 1 else 0
  have s := slope_digit hw x (hx.slope hw hd (fun _ _ => map_intCast ..)) f
    (fun i j h => by simp [f,hz i j h])

  have g := norm_le_of_deep (fun n => (s n).deep _ (F.slab_cell b)
    ⟨b.a,b.b,Subset.rfl⟩ (d*b.a) (fun q hq => by
      rw [zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right hq.1.le hd))
  rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval] at g
  simpa [N,Model.Symbol.eval,f,apply_ite] using g

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Quiet -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

variable {p : Nat.Primes}

namespace W

open Real Filter Topology

variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

/-- Small in tilt residue through k digits. -/
def hush (k : ℕ) : Ideal (W p A) := {
  carrier := {x | ∃ h > 0, Deep k h x}
  zero_mem' := ⟨1,one_pos,deep_zero⟩
  , add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨min a b,lt_min ha hb,(hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))⟩
  smul_mem' := by
    rintro x y ⟨b,hb,hy⟩
    exact ⟨b,hb,hy.mul_left x⟩
}

lemma mem_hush {k : ℕ} {x : W p A} : x ∈ hush k ↔ ∃ h > 0, Deep k h x := Iff.rfl

lemma hush_one (x : W p A) : x ∈ hush 1 ↔ ‖ghost 0 x‖ < 1 := by
  rw [mem_hush]
  constructor
  · rintro ⟨h,hh,hx⟩
    exact hx.norm_le.trans_lt (max_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
      (by rw [pow_one]; exact inv_lt_one_of_one_lt₀ (q_gt p)))

  · intro hx
    have g : ∀ᶠ h in 𝓝 (0 : ℝ), ‖ghost 0 x‖ ≤ exp (-h) :=
      (show Continuous (fun h => exp (-h)) by fun_prop).continuousAt.eventually
        (le_mem_nhds (by simpa))
    have g' := g.and (ge_mem_nhds (log_pos p))
    have d : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,hx,hp⟩ := (d.and
      (g'.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨h,hh,deep_succ.mpr ⟨(high_ghost (j:=0) (by simpa using hp)).mpr (by simpa),deep_empty⟩⟩

end W

namespace Spectrum

open W Set
open scoped Pointwise

variable {S : Scene} {α : Type} {k : ℕ}

lemma Model.e_hush {M : Model S (Cp p)} (F : Frame S) (U : Set F.M)
    {x : W p M.A} (hx : x ∈ hush k) :
    M.wact.e F U x ∈ hush k :=
  let ⟨a,ha,h⟩ := mem_hush.mp hx
  mem_hush.mpr ⟨a,ha,Model.deep_e F U h⟩

namespace World

variable {w : World S p α} {f g : α → Ainf p}

lemma quiet_iff_hush :
    w.QuietThrough f k ↔
      ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
        w.proj F U f ∈ hush k := by
  simp only [QuietThrough,mem_hush]


lemma quiet_iff_slab (F : Frame S) :
    w.QuietThrough f k ↔ ∀ b : Band, w.proj F (F.slab b) f ∈ hush k := by
  rw [quiet_iff_hush]
  constructor
  · exact fun h b => h F _ (F.slab_cell b) ⟨_,_,b.pos,Subset.rfl⟩
  · intro h G U hu hb
    obtain ⟨b,sub⟩ := (hb.window hu).bounded
    change w.M.wact.e G U _ ∈ _
    rw [← w.M.wact.e_subset G hu (G.slab_cell b) sub,
      w.M.wact.cross_eq (G.slab_tandem F b)]
    exact Model.e_hush G U (h b)

private lemma quiet_const (r : Ainf p) : w.QuietThrough (fun _ => r) k := by
  rw [quiet_iff_hush]
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval (algebraMap _ _ r)) ∈ _
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
    w.M.wact.one_zero F hu hb.zero_notMem,smul_zero]
  exact Ideal.zero_mem _

private lemma quiet_mul (hw : w.Forward) (hf : w.QuietThrough f k) (hg : w.QuietThrough g k) :
    w.QuietThrough (f*g) k := by
  rw [quiet_iff_hush] at *
  intro F U hu hb
  change w.M.wact.e F U (w.x.wval _) ∈ _
  rw [map_mul]

  have bh := hb.hBd
  obtain ⟨a,b,ha,h⟩ := hb
  have ht : 0 < a/4 := by positivity
  refine w.M.wact.mesh_mul F (hw.wval F f) (hw.wval F g) hu bh ht
    (· ∈ hush k) (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _) ?_
  rintro V X hV hX _ _ c d hc hd ⟨q,hq,e⟩
  apply Model.e_hush
  have test {c} {V : Set F.M} (g : ∀ r ∈ V, |r.fst-c| < a/4)
      (gt : a/4 < c) : PosBand V := by
    refine ⟨c-a/4,c+a/4,by linarith,fun r hr => ?_⟩
    constructor <;> linarith [abs_lt.mp (g r hr)]
  rcases lt_or_ge (a/4) c with hi|hi
  · exact Ideal.mul_mem_right _ _ (hf F V hV (test hc hi))
  · exact Ideal.mul_mem_left _ _ (hg F X hX (test hd (by linarith [(h hq).1,abs_lt.mp e])))

def quietRing (hw : w.Forward) (k : ℕ) : Subring (α → Ainf p) := {
  carrier := {f | w.QuietThrough f k}
  zero_mem' := quiet_const 0
  one_mem' := quiet_const 1
  mul_mem' := quiet_mul hw
  , add_mem' := by
    simp only [mem_ofPred_eq,quiet_iff_hush,map_add]
    intro _ _ hf hg F U hu hb
    exact Ideal.add_mem _ (hf F U hu hb) (hg F U hu hb)
  neg_mem' := by
    simp only [mem_ofPred_eq,quiet_iff_hush,map_neg]
    intro _ hf F U hu hb
    exact Submodule.neg_mem _ (hf F U hu hb)

}

lemma mem_quietRing (hw : w.Forward) : f ∈ quietRing hw k ↔ w.QuietThrough f k := Iff.rfl

lemma quiet_integer (hw : w.Forward) (x : α → ℤ) (hx : w.QuietThrough (fun i => x i) k)
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j)
    (n : ℕ) : w.QuietThrough f n := by
  intro F U hu hb
  obtain ⟨d,hd,h⟩ := QuietThrough.hit (l := .shell p F 1 one_pos k) hx
  have s := slope_digit hw x (h.slope hw hd.le (fun _ _ => map_intCast ..)) f hf n
  have bh := hb.hBd
  obtain ⟨a,_,ha,e⟩ := hb
  exact ⟨a*d,mul_pos ha hd,s.deep U hu bh _ (fun q hq => by
    rw [zero_add]; exact mul_le_mul_of_nonneg_right (e hq).1.le hd.le)⟩

variable [Finite α] {ι X : Type*}

lemma quiet_residue_tuple (hw : w.Forward) (x : ι → α → ℤ) (k : ι → ℕ)
    (hx : ∀ i, w.QuietThrough (fun j => x i j) (k i))
    (z : α → X)
    (hz : ∀ j j', (∀ i, x i j ≡ x i j' [ZMOD (p.val : ℤ)^(k i)]) → z j = z j') :
    w.Quiet z := by
  intro f n
  apply interpolate (quietRing hw n) (fun r => quiet_const r)
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') (fun e => h (congrArg f e)))

  classical
  unfold Int.ModEq at hi
  refine ⟨fun a => if x i j % (p.val:ℤ)^k i = x i a % (p.val:ℤ)^k i then 1 else 0,
    quiet_integer hw _ (hx i) _ ?_ n, by simp [hi]⟩
  intro a b e
  unfold Int.ModEq at e
  rw [e]

lemma quiet_of_separation (hw : w.Forward) (z : α → X)
    (hz : ∀ i j, z i ≠ z j → ∃ g, w.QuietThrough g 1 ∧ IsUnit (g i - g j)) :
    w.Quiet z := by
  classical
  let x (r : X) (i : α) : ℤ := if z i = r then 1 else 0
  apply quiet_residue_tuple hw x (fun _ => 1)
  · intro r
    apply interpolate (quietRing hw 1) (fun s => quiet_const s)
    intro i j h
    exact hz i j (by rintro e; apply h; simp [x,e])
  · intro i j h
    by_contra g
    have h' := h (z j)
    rw [pow_one,Int.modEq_iff_dvd] at h'
    simp [x,g] at h'

    have d : p.val ∣ 1 := by exact_mod_cast h'
    exact p.prop.ne_one (Nat.dvd_one.mp d)

lemma quiet_residue_Cp (hw : w.Forward) (x : ι → α → Cp p) (hx : ∀ i j, ‖x i j‖ ≤ 1)
    (F : Frame S) (hs : ∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1)
    (z : α → X)
    (hz : ∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') :
    w.Quiet z := by
  apply quiet_of_separation hw
  intro j j' h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hz j j') h)
  choose g _ hg using fun a => teich_exists _ (hx i a)
  refine ⟨g,(quiet_iff_slab F).mpr (fun b => ?_),?_⟩
  · rw [hush_one]
    change ‖ghost 0 (w.M.wact.e F _ (w.x.wval g))‖ < 1
    rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval]
    simp only [hg]
    exact hs i b
  · rw [unit_ghost _ 0]
    refine le_antisymm (norm_ghost_le _ _) ?_
    rw [map_sub,hg,hg]
    exact not_lt.mp hi

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_W_Branch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {K : Type} [Field K] [NumberField K]

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma ζ_u (j : Shift J) : ‖P.ζ j P.u‖ = Real.exp (-((p.val : ℝ)^j.val * P.μ)) :=
  P.teich.ghost_norm P.teich_norm _

lemma ζ_Xi (j : Shift J) : P.ζ j (P.Xi j) = 0 := by
  have hd : P.β (j,1) ∣ Over.ofL K (P.Xi j) :=
    (P.prod_beta j) ▸ Finset.dvd_prod_of_mem (fun σ => P.β (j,σ)) (Finset.mem_univ _)
  rwa [P.beta_dvd, PrismRaw.eval_ofL] at hd

private lemma Xi_head (j : Shift J) :
    ‖W.ghost j.val (W.head (-P.map (P.Xi j)))‖ = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,b,ha,hb,e⟩ := P.Xi_eq j
  have h : (p.val : Ainf p) ∣ (-P.map (P.Xi j)) - (P.map P.u ^ P.e j * P.map b) := by
    rw [e,map_sub,map_mul,map_mul,map_pow,map_natCast]
    exact ⟨-P.map a, by ring⟩


  have hb' := (W.ghost_head_unit _ j.val).mp
    ((W.unit_ghost _ _).mp (hb.map P.map))
  rw [W.head_congr h, W.head_mul, (P.teich.power _).head,
    map_mul, map_pow, norm_mul, norm_pow, hb', mul_one, P.teich.ghost_norm P.teich_norm,
    ← Real.exp_nat_mul, mul_neg, mul_left_comm _ _ P.μ, P.e_mul,
    ← mul_assoc, zpow_neg, mul_inv_cancel₀ (W.qpow_pos _ _).ne', one_mul,
    Real.exp_neg, Real.exp_log (W.q_pos p)]

variable (A) in
def wmap : P.R →+* W p A := (W.scalar A).comp P.map

lemma Xi_regular (j : Shift J) : IsRegular (P.wmap A (P.Xi j)) := by
  apply W.scalar_regular_head
  intro h
  have he : W.head (-P.map (P.Xi j)) = 0 := by
    rwa [W.head_eq_zero, dvd_neg, ← W.head_eq_zero]
  exact (inv_pos.mpr (W.q_pos p)).ne (by simpa [he] using P.Xi_head j)

lemma Xi_dvd (j : Shift J) (x : W p A) :
    P.wmap A (P.Xi j) ∣ x ↔ W.ghost j.val x = 0 := by
  rw [wmap,RingHom.comp_apply,← neg_dvd,← map_neg]
  refine W.generator _ _ ?_ (P.Xi_head j).ge _
  rw [map_neg, neg_eq_zero]
  exact P.ζ_Xi j

variable (A) in
def overMap : P.T →+* Over K (W p A) := Over.map (P.wmap A)


def color (v : FinEmb K p) (i : Node K J) : FinEmb K p :=
  PrismRaw.changeColor v i.2

lemma color_eval (i : Node K J) (x : P.T) :
    W.branchEval (color v i) i.1.val (P.overMap A x) =
      algebraMap (Cp p) A (P.eval i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [overMap, Over.map_tmul, W.branchEval_tmul, PrismRaw.eval, Over.lift_tmul,
      wmap, RingHom.comp_apply, W.ghost_scalar, map_mul]
    rfl
  | _ => simp_all

lemma prod_overMap_beta (j : Shift J) :
    ∏ σ, P.overMap A (P.β (j,σ)) = Over.ofL K (P.wmap A (P.Xi j)) := by
  rw [← map_prod, P.prod_beta, overMap, Over.map_ofL]

lemma overMap_beta_regular (i : Node K J) :
    IsRegular (P.overMap A (P.β i)) := by
  obtain ⟨y,hy⟩ : P.overMap A (P.β i) ∣ Over.ofL K (P.wmap A (P.Xi i.1)) := by
    rw [← P.prod_overMap_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.overMap A (P.β (i.1,σ))) (Finset.mem_univ i.2)
  exact ((hy ▸ Over.regular_ofL K (P.Xi_regular _)) :
      IsRegular (P.overMap A (P.β i) * y)).of_mul_left


private lemma color_at (i : Node K J) (x : Over K (W p A)) :
    W.branchEval (color v i) i.1.val x =
      Over.atColor (W.ghost i.1.val) ((algebraMap (Cp p) A).comp v) i.2 x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y => rw [W.branchEval_tmul, Over.atColor_tmul]; rfl
  | _ => simp_all

variable [IsGalois ℚ K]

lemma overMap_beta_dvd (i : Node K J) (x : Over K (W p A)) :
    P.overMap A (P.β i) ∣ x ↔ W.branchEval (color v i) i.1.val x = 0 := by
  rw [color_at]
  refine Over.dvd_of_color _ _ _ (P.Xi_regular _) (P.Xi_dvd _)
    _ (P.prod_overMap_beta i.1) ?_ _ _
  intro σ
  rw [← color_at (i.1,σ), P.color_eval, (P.beta_dvd ..).mp (dvd_refl _), map_zero]

lemma branch_eq (i : Node K J) :
    W.branch (color v i) i.1.val = Ideal.span {P.overMap A (P.β i)} := by
  ext
  rw [W.mem_branch, Ideal.mem_span_singleton, P.overMap_beta_dvd]

lemma mem_branch_pow (i : Node K J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch (color v i) i.1.val ^ n ↔ P.overMap A (P.β i) ^ n ∣ x := by
  rw [P.branch_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]


/-- Cancel scalar not vanishing in branch. -/
lemma beta_cancel (i : Node K J) (t : P.T) (ht : P.eval i t ≠ 0)
    (n : ℕ) (x : Over K (W p A))
    (hx : P.overMap A (P.β i) ^ n ∣ P.overMap A t * x) :
    P.overMap A (P.β i) ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := (P.overMap_beta_dvd _ _).mp ((dvd_pow_self _ n.succ_ne_zero).trans hx)
    rw [map_mul, P.color_eval] at h
    obtain ⟨y,rfl⟩ := (P.overMap_beta_dvd i x).mpr
      (((isUnit_iff_ne_zero.mpr ht).map (algebraMap _ A)).mul_right_inj.mp (by rw [h,mul_zero]))
    rw [mul_left_comm, pow_succ'] at hx
    obtain ⟨a,ha⟩ := hx
    rw [mul_assoc] at ha
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨a,(P.overMap_beta_regular i).left ha⟩)

/-- Coprimality over the fraction coefficient field shows up here by
a joint-tag test despite potentially badly colliding branch lattices. -/
lemma prod_overMap_beta_dvd (s : Finset (Node K J)) (m : Node K J → ℕ)
    (x : Over K (W p A)) :
    (∏ i ∈ s, P.overMap A (P.β i) ^ m i) ∣ x ↔
      ∀ i ∈ s, P.overMap A (P.β i) ^ m i ∣ x := by
  classical
  constructor
  · exact fun h _ hi => (Finset.dvd_prod_of_mem _ hi).trans h

  · induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      intro h
      obtain ⟨y,rfl⟩ := h i (by simp)
      rw [Finset.prod_insert hi]
      apply mul_dvd_mul_left
      apply ih
      intro k hk
      apply P.beta_cancel k ((P.β i)^m i)
      · have hne : k ≠ i := by rintro rfl; contradiction
        rw [map_pow]
        exact pow_ne_zero _ (P.eval_beta_ne_zero hne)
      · rw [map_pow]
        exact h k (by simp [hk])

end WPrism
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Miss -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p : Action S K A)
variable {x y : A}

/-- Product contribution vanishes if input sums miss output (and sums confined to
a cell excluding 0). Use separating hyperplane to invoke `p.mul`. -/
lemma mul_miss (u : IsCell U) (v : IsCell V) (w : IsCell W)
    {L : Set C.M} (l : IsCell L) (away : 0 ∉ L)
    (sum : U + V ⊆ L) (d : Disjoint (U+V) W)
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  obtain ⟨f,a,before,after⟩ := geometric_hahn_banach_open
    (u.convex.add v.convex) u.isOpen.add_right w.convex d
  have cell := l.inter_half ((InnerProductSpace.toDual ℝ C.M).symm f) a
    (fun h => (away h).elim)
  refine p.disjoint_range C w cell (disjoint_left.mpr fun k hk hm => ?_)
    (p.mul C u v cell (fun k hk => ⟨sum hk,?_⟩) hx hy)
  · exact (after k hk).not_gt (by
      rw [←InnerProductSpace.toDual_symm_apply]; exact hm.2)
  · rw [mem_half,InnerProductSpace.toDual_symm_apply]
    exact before k hk

/-- Even if inputs not bounded away from zero: split high/low;
high-plus-anything away from zero, low-plus-low too low. -/
lemma mul_miss_above (u : IsCell U) (v : IsCell V) (w : IsCell W)
    (d : Disjoint (U+V) W)
    {a : ℝ} (ha : 0 < a) (high : W ⊆ C.above a)
    (ux : U ⊆ C.above (-(a/4))) (vy : V ⊆ C.above (-(a/4)))
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  let L := C.below (a/2)
  let H := C.above (a/2)

  have h := (half_pos ha).ne'
  have xl : IsCell (U ∩ L) := u.inter (C.below_cell h)
  have yl : IsCell (V ∩ L) := v.inter (C.below_cell h)
  have xh : IsCell (U ∩ H) := u.inter (C.above_cell h)
  have yh : IsCell (V ∩ H) := v.inter (C.above_cell h)
  have q : 0 < a/4 := by positivity
  have away : 0 ∉ C.above (a/4) := q.le.not_gt
  have arith : a/4 = a/2 + -(a/4) := by ring
  rw [←hx,←p.hcut C u h,add_mul,map_add]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  have zero : p.e C W (p.e C (U ∩ H) x * y) = 0 := by
    refine mul_miss p xh v w (C.above_cell q.ne') away ?_
      (d.mono_left (add_subset_add inter_subset_left Subset.rfl))
      (p.idempotent C xh x) hy
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact arith.trans_lt (add_lt_add hx'.2 (vy hy'))
  rw [zero,neg_zero,←hy,←p.hcut C v h,mul_add,map_add]
  convert add_zero (0 : A) using 2
  · refine p.disjoint_range C w (C.below_cell ha.ne')
      (disjoint_left.mpr fun k hw hl => lt_asymm (show k.fst < a from hl) (high hw))
      (p.mul C xl yl (C.below_cell ha.ne') ?_
        (p.idempotent C xl _) (p.idempotent C yl _))
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact (add_lt_add hx'.2 hy'.2).trans_eq (add_halves a)
  · refine mul_miss p xl yh w (C.above_cell q.ne') away ?_
      (d.mono_left (add_subset_add inter_subset_left inter_subset_left))
      (p.idempotent C xl _) (p.idempotent C yh _)
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact (arith.trans (add_comm ..)).trans_lt (add_lt_add (ux hx'.1) hy'.2)

/-- Product contribution vanishes if window sums miss output. -/
lemma mul_miss_window (u : C.Window U) (v : C.Window V) (w : IsCell W)
    (d : Disjoint (U+V) W)
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  obtain ⟨a,ha⟩ := u.bounded
  obtain ⟨b,hb⟩ := v.bounded
  have pos := add_pos a.pos b.pos
  refine mul_miss p u.cell v.cell w (C.above_cell pos.ne') pos.le.not_gt ?_ d hx hy
  rintro _ ⟨_,hu,_,hv,rfl⟩
  exact add_lt_add (ha hu).1 (hb hv).1

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Local -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise

variable {S : Scene} {F : Frame S} {U V W G H : Set F.M}

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p : Action S K A)
variable (u : IsCell U) (v : IsCell V) (w : IsCell W)
variable {a : ℝ} (ha : 0 < a) (high : W ⊆ F.above a)
variable (ux : U ⊆ F.above (-(a/4))) (vy : V ⊆ F.above (-(a/4)))

include u v w ha high ux vy

lemma local_left (g : IsCell G) (hit : ∀ r ∈ U, ∀ s ∈ V, r+s ∈ W → r ∈ G)
    (x y : A) :
    (p.e F) W ((p.e F) U x * (p.e F) V y) = (p.e F) W ((p.e F) (G ∩ U) x * (p.e F) V y) := by
  induction g with
  | univ => rw [univ_inter]
  | empty =>
    rw [empty_inter,p.empty,zero_mul,map_zero]
    refine mul_miss_above p u v w (disjoint_left.mpr ?_) ha high ux vy
      (p.idempotent F u x) (p.idempotent F v y)
    rintro _ ⟨r,hr,s,hs,rfl⟩ hrs
    exact hit r hr s hs hrs
  | @cut G g z b hz ok ih =>
    have k : IsCut (G ∩ U) z b := ⟨g.inter u,hz,fun h => ok h.1⟩
    rw [ih (fun r hr s hs h => (hit r hr s hs h).1),←p.cut F k,add_mul,map_add,
      inter_right_comm G (half z b) U,add_eq_left]
    refine mul_miss_above p k.flip.left v w (disjoint_left.mpr ?_) ha high
      (fun _ h => ux h.1.2) vy (p.idempotent F k.flip.left x) (p.idempotent F v y)
    rintro _ ⟨r,⟨⟨_,hr⟩,opp⟩,s,hs,rfl⟩ hrs
    rw [mem_half,inner_neg_left,neg_lt_neg_iff] at opp
    exact lt_asymm opp (hit r hr s hs hrs).2

/-- In a projected product, discard input frequencies that can't contribute. -/
lemma local_pair (g : IsCell G) (h : IsCell H)
    (hit : ∀ r ∈ U, ∀ s ∈ V, r+s ∈ W → r ∈ G ∧ s ∈ H)
    (x y : A) :
    (p.e F) W ((p.e F) U x * (p.e F) V y) = (p.e F) W ((p.e F) (G ∩ U) x * (p.e F) (H ∩ V) y) := by
  rw [local_left p u v w ha high ux vy g (fun r hr s hs k => (hit r hr s hs k).1),
    mul_comm,local_left p v (g.inter u) w ha high vy (inter_subset_right.trans ux) h
      (fun s hs r hr k => (hit r hr.2 s hs (add_comm s r ▸ k)).2),mul_comm]

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_CompilerEq -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

lemma compile_eq {S : Scene} {p : Nat.Primes} {α : Type}
    (l : WLabel S) (f : α → Ainf p) (j : ℤ) (c h d : ℝ) :
    l.compile f j c h d = (Multiset.range l.k).map (l.test f j c h d) := by unfold WLabel.compile; rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
