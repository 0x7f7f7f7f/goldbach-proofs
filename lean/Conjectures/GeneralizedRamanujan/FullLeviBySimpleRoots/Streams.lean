import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Infinitesimal
import Conjectures.GeneralizedRamanujan.FullLeviBySimpleRoots.Unipotents

/- SPDX-License-Identifier: Apache-2.0 -/

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b : Weight r} {s : Set (Weight r)} {Y : Mat n K}

theorem stable_of_le (ht : T.t.range ≤ H) : stable T H := by
  intro t x hx
  have h := ht (show T.t t ∈ T.t.range from ⟨_,rfl⟩)
  exact H.mul_mem (H.mul_mem h hx) (H.inv_mem h)

theorem occurs_mono (h : H ≤ D) (ho : occurs T H a) : occurs T D a := by
  obtain ⟨Z,hZ,hne,hw⟩ := ho
  exact ⟨Z,tangent_mono h hZ,hne,hw⟩

theorem flow_mono {t : Set (Weight r)} {hs : additive s} {ht : additive t}
    (hl : H ≤ D) (h : s ⊆ t) : flow T H s hs ≤ flow T D t ht := by
  intro x hx
  exact ⟨hl hx.1,supported_mono T h hx.2.1,supported_mono T h hx.2.2⟩

theorem stream_mono {s : Set (Weight r)} {hs : additive s}
    (hl : H ≤ D) (h : a ∈ s) : stream T H a ≤ flow T D s hs := by
  apply flow_mono hl
  rintro _ ⟨j,hj,rfl⟩
  exact hs.nsmul h j hj

theorem stream_sub (h : H ≤ D) (T : TorusChart r G) (a : Weight r) :
    stream T H a ≤ stream T D a := flow_mono h (fun _ hx => hx)

variable [IsAlgClosed K]

theorem tangent_flow_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (hz : 0 ∉ s) :
    tangent (flow T H s hs) = tangent H ⊓ supported T s := by
  refine le_antisymm (le_inf (tangent_mono (flow_le _ _ _ _)) (tangent_flow_le _ _ _)) ?_
  intro X h
  obtain ⟨hx,hsx⟩ := (show X ∈ tangent H ∧ X ∈ supported T s from h)
  obtain ⟨d,f,he,hf⟩ := decomp T H ht X hx
  have hh : ∀ a ∈ d, f a ∈ supported T s := by
    apply extract
    intro t
    have h := support_conj hsx t
    rw [← he,Matrix.mul_sum,Matrix.sum_mul] at h
    exact (Finset.sum_congr rfl fun a ha => (hf a ha).2 t) ▸ h
  rw [← he]
  apply Submodule.sum_mem
  intro a ha
  by_cases h0 : f a = 0
  · rw [h0];exact Submodule.zero_mem _
  have hm := support_of_weight (hh a ha) (hf a ha).2 h0
  exact tangent_flow hi hc ht hs hm (by rintro rfl;exact hz hm) (hf a ha).1 (hf a ha).2

theorem tangent_stream_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) :
    tangent (stream T H a) = tangent H ⊓ supported T (ray a) :=
  tangent_flow_eq hi hc ht _ (ray_zero ha)

theorem occurs_flow_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (hs : additive s) (hz : 0 ∉ s) :
    occurs T (flow T H s hs) a ↔ occurs T H a ∧ a ∈ s := by
  refine ⟨fun h => ⟨occurs_mono (flow_le _ _ _ _) h,occurs_flow_mem h⟩,?_⟩
  rintro ⟨⟨X,hx,hn,hw⟩,ha⟩
  exact ⟨X,tangent_flow hi hc ht hs ha (by rintro rfl; exact hz ha) hx hw,hn,hw⟩

theorem occurs_stream_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) : occurs T (stream T H a) b ↔ occurs T H b ∧ b ∈ ray a :=
  occurs_flow_iff hi hc ht _ (ray_zero ha)

theorem ray_root (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (ho : occurs T H a) : ∃ i : ℕ, 0 < i ∧ Positive T H (i • a) := by
  let E := {i : ℕ | occurs T H (i • a)}
  have hf : E.Finite := (finite_occurs T H).preimage
    (IsAddTorsionFree.nsmul_left_injective ha).injOn
  have he : 1 ∈ E := by
    change occurs _ _ ((1:ℕ) • a)
    simpa using ho
  obtain ⟨i,hiE,hmax⟩ := hf.exists_maximalFor id E ⟨_,he⟩
  have hm {j : ℕ} (hj : j ∈ E) : j ≤ i := le_of_not_gt (fun he => he.not_ge (hmax hj he.le))
  have hpos : 0 < i := hm he
  have hn : i • a ≠ 0 := fun eq =>
    hpos.ne' (IsAddTorsionFree.nsmul_left_injective ha (eq.trans (zero_smul ℕ a).symm))
  refine ⟨i,hpos,root T H hi hc ht hn hiE ?_⟩
  intro j hj hji
  rw [← mul_smul] at hji
  have hh := hm (show j*i ∈ E from hji)
  nlinarith

theorem stream_eq_bot (ht : stable T H)
    (ha : a ≠ 0) (hn : ∀ b ∈ ray a, ¬ occurs T H b) :
    stream T H a = ⊥ := by
  have hbi : ZIrreducible (⊥ : Subgroup (MatGroup n K)) := by
    rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    rw [Subgroup.mem_bot] at hx hy
    exact ⟨1,Subgroup.one_mem _,hx ▸ hp,hy ▸ hq⟩
  have hbc : ZClosed (⊥ : Subgroup (MatGroup n K)) := by
    intro g hg
    rw [Subgroup.mem_bot]
    apply Units.ext
    exact sub_eq_zero.mp (show g.val - 1 = 0 from
      (Submodule.mem_bot K).mp (obs_closed (H := ⊥) ⊥ true (by
        intro x hx
        rw [Subgroup.mem_bot] at hx
        subst x
        simp) _ hg))
  symm
  apply equal_of_tangent bot_le hbc hbi (stream_irred ht ha)
  intro X hx
  obtain ⟨d,f,he,hf⟩ := decomp T _ (stream_stable ht a) X hx
  rw [← he]
  apply Submodule.sum_mem
  intro b hb
  by_cases h0 : f b = 0
  · rw [h0];exact Submodule.zero_mem _
  have h : occurs T (stream T H a) b := ⟨_,(hf b hb).1,h0,(hf b hb).2⟩
  exact False.elim (hn b (occurs_flow_mem h) (occurs_mono (stream_le _ _ _) h))

theorem group_of_streams (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hr : ∀ a : Weight r, a ≠ 0 → occurs T G a → stream T G a ≤ H) :
    G ≤ H := by
  apply group_of_weights T hi hc hL hiL hcL ht
  intro a ha X hx hw
  by_cases h0 : X = 0
  · rw [h0];exact Submodule.zero_mem _
  exact tangent_mono (hr a ha ⟨X,hx,h0,hw⟩)
    (tangent_stream hi hc (stable_of_le T.inside) ha hx hw)

end
end FL
end

section
namespace FL
noncomputable section
open ST
open ResearchSupport.Defs.Ramanujan.C3

variable {K : Type} [Field K] {n r : ℕ} {G H D : Subgroup (MatGroup n K)}
    {T : TorusChart r G} {a b c : Weight r} {s : Set (Weight r)} {Y : Mat n K}

def posRay (a : Weight r) : Set (Weight r) :=
  {b | ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i • a = j • b}

theorem self_posRay (a : Weight r) : a ∈ posRay a := ⟨1,1,by decide,by decide,rfl⟩

theorem posRay_add (a : Weight r) : additive (posRay a) := by
  rintro b ⟨i,j,hi,hj,hb⟩ c ⟨k,l,hk,hl,hc⟩
  refine ⟨l*i+j*k,l*j,by positivity,by positivity,?_⟩
  rw [add_smul,mul_smul,mul_smul,hb,hc,smul_add,mul_smul,smul_comm j l,mul_smul]

theorem posRay_symm (h : b ∈ posRay a) : a ∈ posRay b := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

theorem posRay_trans (h : b ∈ posRay a) (k : c ∈ posRay b) : c ∈ posRay a := by
  obtain ⟨i,j,hi,hj,hb⟩ := h
  obtain ⟨m,l,hm,hl,hc⟩ := k
  exact ⟨m*i,j*l,by positivity,by positivity,by rw [mul_smul,mul_smul,hb,smul_comm m j,hc]⟩

theorem posRay_eq (h : b ∈ posRay a) : posRay b = posRay a :=
  Set.Subset.antisymm (fun _ hx => posRay_trans h hx) (fun _ hx => posRay_trans (posRay_symm h) hx)

theorem ray_subset_posRay (a : Weight r) : ray a ⊆ posRay a := by
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,1,hi,by decide,(one_smul ℕ _).symm⟩

theorem posRay_zero (ha : a ≠ 0) : 0 ∉ posRay a := by
  rintro ⟨i,j,hi,_,he⟩
  rw [smul_zero] at he
  exact ray_zero ha ⟨_,hi,he.symm⟩

theorem pairing_natural (i : ℕ) (a b : Weight r) : pairing (i • a) b = (i:ℤ)*pairing a b := by
  simp only [pairing,Pi.smul_apply,nsmul_eq_mul,Finset.mul_sum,mul_assoc]

theorem posRay_direction (ha : a ≠ 0) : ∀ b ∈ posRay a, 0 < pairing b a := by
  rintro b ⟨i,j,hi,hj,he⟩
  have hp := ray_direction ha a (self_ray a)
  have h : 0 < pairing (i • a) a := by rw [pairing_natural]; positivity
  rw [he,pairing_natural] at h
  exact pos_of_mul_pos_right h (by positivity)

def posStream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :=
  flow T H (posRay a) (posRay_add a)

theorem posStream_le (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    posStream T H a ≤ H := flow_le _ _ _ _

theorem posStream_sub (h : H ≤ D) (T : TorusChart r G) (a : Weight r) :
    posStream T H a ≤ posStream T D a := flow_mono h (fun _ hx => hx)

theorem posStream_eq (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (h : b ∈ posRay a) :
    posStream T H b = posStream T H a := by
  unfold posStream
  generalize_proofs hb ha
  congr 1
  exact posRay_eq h

theorem stream_le_posStream (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (a : Weight r) :
    stream T H a ≤ posStream T H a := flow_mono le_rfl (ray_subset_posRay a)

theorem posStream_stable (h : stable T H) (a : Weight r) : stable T (posStream T H a) :=
  flow_stable h _

theorem posStream_closed (T : TorusChart r G) (hc : ZClosed H) (a : Weight r) :
    ZClosed (posStream T H a) := flow_closed T hc _

theorem posStream_irred [Infinite K] (ht : stable T H) (ha : a ≠ 0) :
    ZIrreducible (posStream T H a) := flow_irred ht _ a (posRay_direction ha)

theorem root_in_posStream [IsAlgClosed K] (hc : ZClosed H)
    {u : K → MatGroup n K} (h : RootMap T H a u) (z : K) : u z ∈ posStream T H a :=
  stream_le_posStream T H a (root_in_stream hc h z)

variable [IsAlgClosed K]

theorem posStream_unipotent (T : TorusChart r G) (H : Subgroup (MatGroup n K)) (ha : a ≠ 0) :
    AllUnipotent (posStream T H a) := flow_unipotent T H _ _ (posRay_zero ha)

theorem tangent_posStream_eq (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) :
    tangent (posStream T H a) = tangent H ⊓ supported T (posRay a) :=
  tangent_flow_eq hi hc ht _ (posRay_zero ha)

theorem occurs_posStream_iff (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) : occurs T (posStream T H a) b ↔ occurs T H b ∧ b ∈ posRay a :=
  occurs_flow_iff hi hc ht _ (posRay_zero ha)

theorem tangent_posStream_of_mem (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (hb : b ∈ posRay a) (hY : Y ∈ tangent H) (hw : weight T b Y) :
    Y ∈ tangent (posStream T H a) := by
  rw [tangent_posStream_eq hi hc ht ha]
  exact ⟨hY,hw.supported hb⟩

theorem tangent_posStream (hi : ZIrreducible H) (hc : ZClosed H) (ht : stable T H)
    (ha : a ≠ 0) (hY : Y ∈ tangent H) (hw : weight T a Y) :
    Y ∈ tangent (posStream T H a) :=
  tangent_posStream_of_mem hi hc ht ha (self_posRay _) hY hw

theorem group_of_posStreams (T : TorusChart r G) (hi : ZIrreducible G)
    (hc : ZClosed G) (hL : H ≤ G) (hiL : ZIrreducible H) (hcL : ZClosed H)
    (ht : T.t.range ≤ H)
    (hr : ∀ a : Weight r, a ≠ 0 → occurs T G a → posStream T G a ≤ H) :
    G ≤ H := group_of_streams T hi hc hL hiL hcL ht
      (fun a ha ho => (stream_le_posStream T G a).trans (hr a ha ho))

end
end FL
end
