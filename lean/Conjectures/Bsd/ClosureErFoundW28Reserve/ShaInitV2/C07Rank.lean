import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/HX/{Basic,Zone,Sub,Leak}.lean.
   Rank identities are proved on zones before passing to a subquotient. -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

variable (C) {A B : κ.Wire}

theorem c07_length_bot (A : κ.Wire) : C.length (C.botZone A) = 0 := by
  have hk : C.cutZone (C.botZone A) (Knobs.id A) = C.botZone A := by
    apply C.ext
    ext x
    rw [C.repr_cut, C.repr_bot, AddSubgroup.mem_bot, C.act_id, and_self]
  have hi : C.imageZone (C.botZone A) (Knobs.id A) = C.botZone A := by
    apply C.ext
    ext x
    simp only [C.repr_image, C.act_id, exists_eq_right]
  have h := C.rank_length (C.botZone A) (Knobs.id A)
  rw [hk, hi] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem c07_length_inj {U : C.Zone A} (f : κ.Arr A B)
    (h : ∀ x ∈ C.repr ⊤ U, C.act f x = 0 → x = 0) :
    C.length (C.imageZone U f) = C.length U := by
  have hk : C.cutZone U f = C.botZone A := by
    apply C.ext
    ext x
    rw [C.repr_cut, C.repr_bot, AddSubgroup.mem_bot]
    exact ⟨fun e => h _ e.1 e.2, by rintro rfl; exact ⟨(C.repr ⊤ U).zero_mem, C.act_zero f⟩⟩
  have he := C.rank_length U f
  rw [hk, C.c07_length_bot, zero_add] at he
  exact he

theorem c07_pair_zero {s : Obs G} : C.pairPin (0 : C.Pin s A) (0 : C.Pin s B) = 0 := by
  rw [pairPin, C.act_zero, C.act_zero, zero_add]

theorem c07_pair_ext_zero {s : Obs G} {z : C.Pin s (Knobs.prod A B)}
    (h : C.act (Knobs.fst A B) z = 0) (k : C.act (Knobs.snd A B) z = 0) : z = 0 :=
  (C.pairPin_fst_snd z).symm.trans (by rw [h, k, C.c07_pair_zero])

theorem c07_length_prod (U : C.Zone A) (V : C.Zone B) :
    C.length (C.prodZone U V) = C.length U + C.length V := by
  let K := C.cutZone (C.prodZone U V) (Knobs.fst A B)
  have fst : C.imageZone (C.prodZone U V) (Knobs.fst A B) = U := by
    apply C.ext
    ext x
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ((C.repr_prod U V _).mp hz).1
    · intro hx
      refine ⟨C.pairPin x (0 : C.Pin ⊤ B), ?_, C.fst_pairPin ..⟩
      rw [C.repr_prod, C.fst_pairPin, C.snd_pairPin]
      exact ⟨hx, (C.repr ⊤ V).zero_mem⟩
  have snd : C.imageZone K (Knobs.snd A B) = V := by
    apply C.ext
    ext y
    rw [C.repr_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ((C.repr_prod U V _).mp ((C.repr_cut _ _ _).mp hz).1).2
    · intro hy
      refine ⟨C.pairPin (0 : C.Pin ⊤ A) y, ?_, C.snd_pairPin ..⟩
      dsimp only [K]
      rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
      exact ⟨⟨(C.repr ⊤ U).zero_mem, hy⟩, rfl⟩
  have hk : C.length (C.imageZone K (Knobs.snd A B)) = C.length K :=
    C.c07_length_inj _ (fun _ hz h => C.c07_pair_ext_zero ((C.repr_cut _ _ _).mp hz).2 h)
  rw [snd] at hk
  have ht := C.rank_length (C.prodZone U V) (Knobs.fst A B)
  rw [fst, ← hk] at ht
  exact ht.symm.trans (add_comm ..)

theorem c07_length_inf_sup (U V : C.Zone A) :
    C.length (C.zoneInf U V) + C.length (C.zoneSup U V) = C.length U + C.length V := by
  have hk : C.length (C.zoneInf U V) =
      C.length (C.cutZone (C.prodZone U V) (Knobs.sub A)) := by
    apply C.c07_length_inj (Knobs.fst A A)
    intro z hz h
    have hsub := ((C.repr_cut _ _ _).mp hz).2
    rw [Knobs.sub, C.act_sub_map] at hsub
    exact C.c07_pair_ext_zero h ((sub_eq_zero.mp hsub).symm.trans h)
  have hs : C.imageZone (C.prodZone U V) (Knobs.sub A) = C.zoneSup U V := by
    apply C.ext
    ext z
    rw [C.repr_image, C.repr_zoneSup]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [C.repr_prod] at hx
      exact ⟨_, hx.1, _, (C.repr ⊤ V).neg_mem hx.2,
        by rw [Knobs.sub, C.act_sub_map, sub_eq_add_neg]⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      refine ⟨C.pairPin x (-y), ?_, ?_⟩
      · rw [C.repr_prod, C.fst_pairPin, C.snd_pairPin]
        exact ⟨hx, (C.repr ⊤ V).neg_mem hy⟩
      · rw [Knobs.sub, C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_neg_eq_add]
  rw [hk, ← hs, C.rank_length, C.c07_length_prod]

namespace Obj.Sub
variable {C} {X Y : C.Obj}

theorem c07_dim_prod (U : X.Sub) (V : Y.Sub) :
    (U.prod V).dim = U.dim + V.dim := by
  change C.length (C.prodZone U.zone V.zone) - C.length (C.prodZone X.den Y.den) = _
  rw [C.c07_length_prod, C.c07_length_prod, dim, dim]
  abel

theorem c07_dim_inf_sup (U V : X.Sub) :
    (U.inf V).dim + (U.sup V).dim = U.dim + V.dim := by
  change C.length (C.zoneInf U.zone V.zone) - C.length X.den +
    (C.length (C.zoneSup U.zone V.zone) - C.length X.den) = _
  unfold dim
  linear_combination C.c07_length_inf_sup U.zone V.zone

end Obj.Sub
end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys
