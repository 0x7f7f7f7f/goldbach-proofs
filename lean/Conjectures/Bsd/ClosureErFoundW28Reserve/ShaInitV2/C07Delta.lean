import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Graph
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Rank

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/{GraphOver,Delta}.lean.
   For the restricted graph we compute the dimension in both projections. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

namespace Obj
open Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Sub

variable {s : Obs G} {X Y Z : C.Obj}

theorem c07_dim_fst (P : (X.prod Y).Sub) (U : X.Sub) (V : Y.Sub)
    (im : ∀ x : X.El ⊤, (∃ y, P.contains (pairEl x y)) ↔ U.contains x)
    (ker : ∀ y : Y.El ⊤, P.contains (pairEl 0 y) ↔ V.contains y) :
    P.dim = U.dim + V.dim := by
  let F := Knobs.fst X.wire Y.wire
  let S := Knobs.snd X.wire Y.wire
  have proj : C.imageZone P.zone F = U.zone := by
    apply C.ext
    ext p
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hn := (C.repr_prod X.num Y.num z).mp (P.hi ⊤ hz)
      let w := (X.prod Y).view z (P.hi ⊤ hz)
      apply (c07_view (hx := hn.1)).mp
      apply (im _).mp
      exact ⟨pairSnd w, (c07_pair_eta w).symm ▸ (show P.contains w from ⟨z,hz,rfl⟩)⟩
    · intro hp
      obtain ⟨y,hy⟩ := (im (X.view p (U.hi ⊤ hp))).mpr (c07_view.mpr hp)
      obtain ⟨q,hq,rfl⟩ := c07_represent y
      have ht : C.pairPin p q ∈ C.repr ⊤ P.zone := c07_view.mp hy
      exact ⟨_,ht,C.fst_pairPin ..⟩
  let T := C.cutZone P.zone F
  have ek : C.imageZone T S = V.zone := by
    apply C.ext
    ext q
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨hz,hf⟩ := (C.repr_cut _ _ _).mp hz
      have hn := (C.repr_prod X.num Y.num z).mp (P.hi ⊤ hz)
      let w := (X.prod Y).view z (P.hi ⊤ hz)
      have e : pairFst w = 0 := by
        change X.view (C.act F z) _ = 0
        rw [view_eq_zero_iff, hf]
        exact (C.repr ⊤ X.den).zero_mem
      apply (c07_view (hx := hn.2)).mp
      apply (ker (pairSnd w)).mp
      rw [← e, c07_pair_eta]
      exact ⟨_,hz,rfl⟩
    · intro hq
      have hp : (0 : C.Pin ⊤ X.wire) ∈ C.repr ⊤ X.num := (C.repr ⊤ X.num).zero_mem
      have hy := (ker (Y.view q (V.hi ⊤ hq))).mpr (c07_view.mpr hq)
      change P.contains (pairEl (X.view 0 hp) (Y.view q (V.hi ⊤ hq))) at hy
      have ht : C.pairPin (0 : C.Pin ⊤ X.wire) q ∈ C.repr ⊤ P.zone := c07_view.mp hy
      exact ⟨_,(C.repr_cut _ _ _).mpr ⟨ht,C.fst_pairPin ..⟩,C.snd_pairPin ..⟩
  have kt : C.length (C.imageZone T S) = C.length T :=
    C.c07_length_inj S (fun _ hz h =>
      C.c07_pair_ext_zero ((C.repr_cut _ _ _).mp hz).2 h)
  rw [ek] at kt
  have d := C.rank_length P.zone F
  rw [proj, ← kt] at d
  change C.length P.zone - C.length (C.prodZone X.den Y.den) = _
  rw [← d, C.c07_length_prod, Sub.dim, Sub.dim]
  abel

theorem c07_dim_snd (P : (X.prod Y).Sub) (V : Y.Sub) (U : X.Sub)
    (im : ∀ x : Y.El ⊤, (∃ y, P.contains (pairEl y x)) ↔ V.contains x)
    (ker : ∀ y : X.El ⊤, P.contains (pairEl y 0) ↔ U.contains y) :
    P.dim = V.dim + U.dim := by
  let F := Knobs.snd X.wire Y.wire
  let S := Knobs.fst X.wire Y.wire
  have proj : C.imageZone P.zone F = V.zone := by
    apply C.ext
    ext p
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hn := (C.repr_prod X.num Y.num z).mp (P.hi ⊤ hz)
      let w := (X.prod Y).view z (P.hi ⊤ hz)
      apply (c07_view (hx := hn.2)).mp
      apply (im _).mp
      exact ⟨pairFst w, (c07_pair_eta w).symm ▸ (show P.contains w from ⟨z,hz,rfl⟩)⟩
    · intro hp
      obtain ⟨y,hy⟩ := (im (Y.view p (V.hi ⊤ hp))).mpr (c07_view.mpr hp)
      obtain ⟨q,hq,rfl⟩ := c07_represent y
      have ht : C.pairPin q p ∈ C.repr ⊤ P.zone := c07_view.mp hy
      exact ⟨_,ht,C.snd_pairPin ..⟩
  let T := C.cutZone P.zone F
  have ek : C.imageZone T S = U.zone := by
    apply C.ext
    ext q
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨hz,hf⟩ := (C.repr_cut _ _ _).mp hz
      have hn := (C.repr_prod X.num Y.num z).mp (P.hi ⊤ hz)
      let w := (X.prod Y).view z (P.hi ⊤ hz)
      have e : pairSnd w = 0 := by
        change Y.view (C.act F z) _ = 0
        rw [view_eq_zero_iff, hf]
        exact (C.repr ⊤ Y.den).zero_mem
      apply (c07_view (hx := hn.1)).mp
      apply (ker (pairFst w)).mp
      rw [← e, c07_pair_eta]
      exact ⟨_,hz,rfl⟩
    · intro hq
      have hp : (0 : C.Pin ⊤ Y.wire) ∈ C.repr ⊤ Y.num := (C.repr ⊤ Y.num).zero_mem
      have hy := (ker (X.view q (U.hi ⊤ hq))).mpr (c07_view.mpr hq)
      change P.contains (pairEl (X.view q (U.hi ⊤ hq)) (Y.view 0 hp)) at hy
      have ht : C.pairPin q (0 : C.Pin ⊤ Y.wire) ∈ C.repr ⊤ P.zone := c07_view.mp hy
      exact ⟨_,(C.repr_cut _ _ _).mpr ⟨ht,C.snd_pairPin ..⟩,C.fst_pairPin ..⟩
  have kt : C.length (C.imageZone T S) = C.length T :=
    C.c07_length_inj S (fun _ hz h =>
      C.c07_pair_ext_zero h ((C.repr_cut _ _ _).mp hz).2)
  rw [ek] at kt
  have d := C.rank_length P.zone F
  rw [proj, ← kt] at d
  change C.length P.zone - C.length (C.prodZone X.den Y.den) = _
  rw [← d, C.c07_length_prod, Sub.dim, Sub.dim]
  abel

namespace Hom

variable (f : Hom X Y) (U U' : X.Sub) (V V' : Y.Sub)

private theorem c07_rect :
    (f.graph.inf (U.prod V)).dim = (f.stop U V).dim := by
  have h := c07_dim_fst (f.graph.inf (U.prod V)) (f.stop U V) ⊥
  rw [c07_dim_bot, add_zero] at h
  apply h
  · intro x
    rw [mem_stop]
    simp only [c07_contains_inf, c07_contains_prod, mem_graph, c07_fst_pair, c07_snd_pair]
    exact ⟨by rintro ⟨y,he,hx,hy⟩; exact ⟨hx,he.symm ▸ hy⟩, fun e => ⟨_,rfl,e⟩⟩
  · intro y
    rw [c07_contains_inf, c07_contains_prod, mem_graph, c07_fst_pair, c07_snd_pair,
      map_zero, c07_contains_bot]
    constructor
    · exact fun h => h.1.symm
    · rintro rfl
      exact ⟨rfl,c07_bot U ((c07_contains_bot _).mpr rfl),c07_bot V ((c07_contains_bot _).mpr rfl)⟩

@[simp] theorem dim_graphOver : (f.graphOver U).dim = U.dim := by
  have e : f.stop U ⊤ = U :=
    le_antisymm (f.stop_le U _) (fun _ _ hx => mem_stop.mpr ⟨hx,c07_contains_top _⟩)
  exact (f.c07_rect U ⊤).trans (congrArg Sub.dim e)

theorem c07_dim_graph : f.graph.dim = X.dim := by
  have e := f.dim_graphOver ⊤
  rw [graphOver_top] at e
  exact e

private theorem c07_second :
    (f.graph.inf (U.prod V)).dim = ((f.image U).inf V).dim + (f.stop U ⊥).dim := by
  apply c07_dim_snd
  · intro y
    simp only [c07_contains_inf, c07_contains_prod, mem_graph, c07_fst_pair, c07_snd_pair,
      c07_image_iff]
    exact ⟨by rintro ⟨x,he,hx,hy⟩; exact ⟨⟨x,hx,he⟩,hy⟩,
      by rintro ⟨⟨x,hx,he⟩,hy⟩; exact ⟨x,he,hx,hy⟩⟩
  · intro x
    rw [c07_contains_inf, c07_contains_prod, mem_graph, c07_fst_pair, c07_snd_pair,
      mem_stop, c07_contains_bot]
    exact ⟨fun e => ⟨e.2.1,e.1⟩,fun e => ⟨e.2,e.1,c07_bot V ((c07_contains_bot _).mpr rfl)⟩⟩

theorem dim_stop_pass : (f.stop U V).dim + (f.pass U V).dim = U.dim + V.dim := by
  have ht := f.c07_second U ⊤
  change (f.graphOver U).dim = _ at ht
  rw [dim_graphOver, c07_inf_of_le (c07_top _)] at ht
  have he := (f.c07_rect U V).symm.trans (f.c07_second U V)
  unfold pass
  linear_combination he + c07_dim_inf_sup (f.image U) V - ht

theorem leak_stop_pass :
    (f.stop U V).leak (f.stop U' V') + (f.pass U V).leak (f.pass U' V') ≤
      U.leak U' + V.leak V' := by
  have h := c07_dim_mono (c07_le_inf
    (f.stop_mono (c07_inf_left U U') (c07_inf_left V V'))
    (f.stop_mono (c07_inf_right U U') (c07_inf_right V V')))
  have k := c07_dim_mono (c07_le_inf
    (f.pass_mono (c07_inf_left U U') (c07_inf_left V V'))
    (f.pass_mono (c07_inf_right U U') (c07_inf_right V V')))
  unfold Sub.leak
  linarith only [h,k,f.dim_stop_pass (U.inf U') (V.inf V'),f.dim_stop_pass U V]

theorem delta_stop_pass :
    (f.stop U V).delta (f.stop U' V') + (f.pass U V).delta (f.pass U' V') ≤
      U.delta U' + V.delta V' := by
  unfold Sub.delta
  linarith only [f.leak_stop_pass U U' V V', f.leak_stop_pass U' U V' V]

theorem delta_image_le : (f.image U).delta (f.image U') ≤ U.delta U' := by
  have h := f.delta_stop_pass U U' ⊥ ⊥
  rw [pass_bot, pass_bot, delta_self, add_zero] at h
  exact (le_add_of_nonneg_left (delta_nonneg _ _)).trans h

end Hom
namespace Sub

variable (U V W : X.Sub)

theorem delta_eq : U.delta V = (U.sup V).dim - (U.inf V).dim := by
  rw [delta,leak,leak,c07_inf_comm V U]
  linear_combination -(c07_dim_inf_sup U V)

theorem delta_le_dim : U.delta V ≤ X.dim := by
  rw [delta_eq]
  exact (sub_le_self _ (c07_dim_nonneg _)).trans (c07_dim_mono (c07_top _))

private theorem c07_triangle : U.leak W ≤ U.leak V + V.leak W := by
  have h := c07_dim_mono (c07_sup_le (c07_inf_right U V) (c07_inf_left V W))
  have k := c07_dim_mono (c07_le_inf
    (le_trans (c07_inf_left (U.inf V) (V.inf W)) (c07_inf_left _ _))
    (le_trans (c07_inf_right (U.inf V) (V.inf W)) (c07_inf_right _ _)))
  unfold leak
  linarith only [h,k,c07_dim_inf_sup (U.inf V) (V.inf W)]

theorem delta_triangle : U.delta W ≤ U.delta V + V.delta W := by
  unfold delta
  linarith only [c07_triangle U V W,c07_triangle W V U]

end Sub
end Obj
end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys
