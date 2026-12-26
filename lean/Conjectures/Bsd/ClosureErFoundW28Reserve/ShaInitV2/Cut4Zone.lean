import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4ObsOrder

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Obs,Pin,Zone,ZoneDim}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

theorem Obs.vanish_iff (s : Obs G) (x : G.R) :
    s.Vanish x ↔ s.q.Tiny (x / s.unit).val := by
  have hu : (0 : W1.Hy ℝ) < s.unit.val := s.pos
  change (¬ W1.Grow s.q.v s.unit.val x.val) ↔
    (¬ W1.Grow s.q.v 1 (x.val / s.unit.val))
  unfold W1.Grow Conjectures.Bsd.ShaAvArenaV2.Growth.Grow
  simp only [abs_div, abs_of_pos hu, abs_one, ← mul_div_assoc, le_div_iff₀ hu, one_mul]

theorem vanish_top {x : G.R} : (⊤ : Obs G).Vanish x ↔ x = 0 := by
  rw [Obs.vanish_iff, Obs.top_q, Obs.top_unit, div_one]
  constructor
  · intro h
    apply Subtype.ext
    exact Classical.byContradiction fun hn => ScaleExt.nontiny_mem x.property hn h
  · rintro rfl
    exact ScaleExt.tiny_iff.mpr fun n => by
      change |(0 : W1.Hy ℝ)| < (G.v ^ n)⁻¹
      rw [abs_zero]
      exact inv_pos.mpr (pow_pos (ScaleExt.v_pos G) n)

theorem Obs.small (s : Obs G) (I : W1.Obj.{0}) (h : s.q.Small I) : G.Small I := by
  refine ⟨h.1, ScaleExt.mod_iff.mpr ?_⟩
  obtain ⟨n, hn⟩ := ScaleExt.mod_iff.mp h.2
  obtain ⟨m, hm⟩ := ScaleExt.mod_iff.mp s.q_mod
  rw [abs_of_pos (ScaleExt.v_pos s.q)] at hm
  exact ⟨m * n, by rw [pow_mul]; exact hn.trans (pow_le_pow_left₀ (ScaleExt.v_pos s.q).le hm n)⟩

namespace HXSys

variable {A B D : kx.Wire}

namespace Pin

abbrev fst (z : C.Pin s (Knobs.prod A B)) := C.act (Knobs.fst A B) z
abbrev snd (z : C.Pin s (Knobs.prod A B)) := C.act (Knobs.snd A B) z
abbrev pair (x : C.Pin s A) (y : C.Pin s B) := C.pairPin x y

variable (x : C.Pin s A) (y : C.Pin s B) (z z' : C.Pin s (Knobs.prod A B))

theorem fst_pair : (pair x y).fst = x := C.fst_pairPin x y
theorem snd_pair : (pair x y).snd = y := C.snd_pairPin x y
theorem eta : pair z.fst z.snd = z := C.pairPin_fst_snd z

theorem ext {z z' : C.Pin s (Knobs.prod A B)} (h : z.fst = z'.fst) (g : z.snd = z'.snd) :
    z = z' := by rw [← z.eta, h, g, eta]

theorem pair_inj {x x' : C.Pin s A} {y y' : C.Pin s B} :
    pair x y = pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro e
    exact ⟨by simpa only [fst_pair] using congrArg fst e,
           by simpa only [snd_pair] using congrArg snd e⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem fst_zero : (0 : C.Pin s (Knobs.prod A B)).fst = 0 := C.act_zero _
theorem snd_zero : (0 : C.Pin s (Knobs.prod A B)).snd = 0 := C.act_zero _
theorem fst_add : (z+z').fst = z.fst + z'.fst := C.act_add _ _ _
theorem snd_add : (z+z').snd = z.snd + z'.snd := C.act_add _ _ _
theorem fst_neg : (-z).fst = -z.fst := C.act_neg _ _
theorem snd_neg : (-z).snd = -z.snd := C.act_neg _ _
theorem fst_sub : (z-z').fst = z.fst - z'.fst := C.act_sub _ _ _
theorem snd_sub : (z-z').snd = z.snd - z'.snd := C.act_sub _ _ _

theorem pair_zero : pair (0 : C.Pin s A) (0 : C.Pin s B) = 0 :=
  ext (by rw [fst_pair, fst_zero]) (by rw [snd_pair, snd_zero])

theorem pair_eq_zero : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pair_zero, pair_inj]

theorem exists_pair {p : C.Pin s (Knobs.prod A B) → Prop} :
    (∃ z, p z) ↔ ∃ a b, p (pair a b) :=
  ⟨fun ⟨a,h⟩ => ⟨a.fst,a.snd,by rwa [eta]⟩, fun ⟨_,_,h⟩ => ⟨_,h⟩⟩

theorem forall_pair {p : C.Pin s (Knobs.prod A B) → Prop} :
    (∀ z, p z) ↔ ∀ a b, p (pair a b) :=
  ⟨fun h _ _ => h _,fun h a => by simpa only [eta] using h a.fst a.snd⟩

end Pin

theorem act_pair (f : kx.Arr D A) (g : kx.Arr D B) (x : C.Pin s D) :
    C.act (Knobs.Arr.pair f g) x = C.pairPin (C.act f x) (C.act g x) := by
  apply Pin.ext
  · unfold Pin.fst
    rw [C.fst_pairPin, ← C.act_comp, kx.coherent.fst_pair]
  · unfold Pin.snd
    rw [C.snd_pairPin, ← C.act_comp, kx.coherent.snd_pair]

namespace Zone

abbrev contains (U : C.Zone A) (x : C.Pin s A) : Prop := x ∈ C.repr s U

variable (U : C.Zone A) {x y : C.Pin s A}

theorem zero_mem : U.contains (0 : C.Pin s A) := (C.repr s U).zero_mem
theorem add_mem (hx : U.contains x) (hy : U.contains y) : U.contains (x+y) :=
  (C.repr s U).add_mem hx hy
theorem neg_mem (hx : U.contains x) : U.contains (-x) := (C.repr s U).neg_mem hx
theorem sub_mem (hx : U.contains x) (hy : U.contains y) : U.contains (x-y) :=
  (C.repr s U).sub_mem hx hy
theorem neg_mem_iff : U.contains (-x) ↔ U.contains x := (C.repr s U).neg_mem_iff

variable {U} {V : C.Zone A}

theorem ext (h : ∀ x : C.Pin ⊤ A, U.contains x ↔ V.contains x) : U = V :=
  C.ext U V (SetLike.ext h)

theorem mem_botRaw : (C.botZone A).contains x ↔ x = 0 := by
  rw [contains, C.repr_bot, AddSubgroup.mem_bot]

instance : OrderBot (C.Zone A) where
  bot := C.botZone A
  bot_le W := by
    intro t z hz
    rw [mem_botRaw.mp hz]
    exact W.zero_mem

theorem mem_bot : (⊥ : C.Zone A).contains x ↔ x = 0 := mem_botRaw

abbrev image (U : C.Zone A) (f : kx.Arr A B) := C.imageZone U f
abbrev ker (U : C.Zone A) (f : kx.Arr A B) := C.cutZone U f
abbrev prod (U : C.Zone A) (V : C.Zone B) := C.prodZone U V
abbrev dim (U : C.Zone A) : G.R := C.length U

theorem mem_image {f : kx.Arr A B} {y : C.Pin s B} :
    (U.image f).contains y ↔ ∃ x, U.contains x ∧ C.act f x = y := C.repr_image U f y

theorem mem_ker {f : kx.Arr A B} :
    (U.ker f).contains x ↔ U.contains x ∧ C.act f x = 0 := C.repr_cut U f x

theorem mem_prod {V : C.Zone B} {z : C.Pin s (Knobs.prod A B)} :
    (U.prod V).contains z ↔ U.contains z.fst ∧ V.contains z.snd := C.repr_prod U V z

instance : Lattice (C.Zone A) where
  sup := C.zoneSup
  inf := C.zoneInf
  inf_le_left := C.zoneInf_le_left
  inf_le_right P Q t z hz := ((C.repr_zoneInf P Q t z).mp hz).2
  le_inf _ _ _ := C.le_zoneInf
  le_sup_left := C.le_zoneSup_left
  le_sup_right := C.le_zoneSup_right
  sup_le _ _ _ := C.zoneSup_le

theorem mem_inf : (U ⊓ V).contains x ↔ U.contains x ∧ V.contains x :=
  C.repr_zoneInf U V s x

theorem mem_sup : (U ⊔ V).contains x ↔
    ∃ y, U.contains y ∧ ∃ z, V.contains z ∧ y + z = x := C.repr_zoneSup U V s x

theorem le_iff : U ≤ V ↔ C.repr ⊤ U ≤ C.repr ⊤ V := by
  refine ⟨fun h => h ⊤, fun h => inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left, fun hx => ⟨hx,h hx⟩⟩

instance : ObsOrder (C.Zone A) G where
  holds t P Q := C.repr t P ≤ C.repr t Q
  holdsTop _ _ := le_iff.symm
  spec t _ _ h := h t
  transitive _ _ _ _ h g := h.trans g

theorem leAt_iff : LeAt s U V ↔ C.repr s U ≤ C.repr s V := Iff.rfl

theorem eqAt_iff : EqAt s U V ↔ ∀ x : C.Pin s A, U.contains x ↔ V.contains x :=
  ⟨fun h _ => ⟨fun hx => h.1 hx, fun hx => h.2 hx⟩,
    fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem eqAt_mem (h : EqAt s U V) : U.contains x ↔ V.contains x := eqAt_iff.mp h x

def whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) : C.Zone A :=
  ((U.prod V).ker (Knobs.Arr.comp f (Knobs.fst A B) - Knobs.snd A B)).image (Knobs.fst A B)

theorem mem_whereIn {V : C.Zone B} {f : kx.Arr A B} :
    (U.whereIn f V).contains x ↔ U.contains x ∧ V.contains (C.act f x) := by
  unfold whereIn
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ker, mem_prod, C.act_sub_map, C.act_comp, sub_eq_zero] at hz
    rw [hz.2]
    exact hz.1
  · rintro ⟨hu,hv⟩
    refine ⟨C.pairPin x (C.act f x), ?_, C.fst_pairPin ..⟩
    rw [mem_ker, mem_prod, C.act_sub_map, C.act_comp, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨by simpa only [Pin.fst, C.fst_pairPin] using hu,
      by simpa only [Pin.snd, C.snd_pairPin] using hv⟩, rfl⟩

def leak (U V : C.Zone A) : G.R := U.dim - (U ⊓ V).dim

theorem leAt_iff_vanish : LeAt s U V ↔ s.Vanish (U.leak V) := by
  refine Iff.trans ?_ (C.detect s (U ⊓ V) U (le_iff.mp inf_le_left))
  constructor
  · intro g x hx
    exact mem_inf.mpr ⟨hx,g hx⟩
  · intro g x hx
    exact (mem_inf.mp (g hx)).2

theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← leAt_iff_vanish, leAt_top]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim := C.length_mono U V (h ⊤)

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (dim_mono h)))

theorem leak_nonneg (U V : C.Zone A) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)

theorem dim_ker_add_image (U : C.Zone A) (f : kx.Arr A B) :
    (U.ker f).dim + (U.image f).dim = U.dim := C.rank_length U f

theorem image_bot (f : kx.Arr A B) : (⊥ : C.Zone A).image f = ⊥ := by
  apply ext
  intro x
  simp only [mem_image, mem_bot, exists_eq_left, C.act_zero, eq_comm]

theorem ker_bot (f : kx.Arr A B) : (⊥ : C.Zone A).ker f = ⊥ :=
  le_antisymm (fun _ _ h => (mem_ker.mp h).1) bot_le

theorem dim_bot : (⊥ : C.Zone A).dim = 0 := by
  have h := dim_ker_add_image (⊥ : C.Zone A) (Knobs.id A)
  rw [ker_bot, image_bot] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem dim_nonneg (U : C.Zone A) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono (bot_le (a := U))

theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_image_le (U : C.Zone A) (f : kx.Arr A B) : (U.image f).dim ≤ U.dim :=
  (le_add_of_nonneg_left (dim_nonneg _)).trans_eq (dim_ker_add_image U f)

theorem image_le_iff {f : kx.Arr A B} {V : C.Zone B} :
    U.image f ≤ V ↔ ∀ ⦃x : C.Pin ⊤ A⦄, U.contains x → V.contains (C.act f x) := by
  rw [le_iff]
  constructor
  · exact fun h x hx => h (mem_image.mpr ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h hx

theorem act_mem_image (f : kx.Arr A B) (hx : U.contains x) :
    (U.image f).contains (C.act f x) := mem_image.mpr ⟨_,hx,rfl⟩

theorem image_mono (f : kx.Arr A B) (h : U ≤ V) : U.image f ≤ V.image f :=
  image_le_iff.mpr fun _ hx => act_mem_image f (h ⊤ hx)

theorem dim_image_of_inj {f : kx.Arr A B}
    (h : ∀ ⦃x : C.Pin ⊤ A⦄, U.contains x → C.act f x = 0 → x = 0) :
    (U.image f).dim = U.dim := by
  have g : U.ker f = ⊥ := by
    refine le_antisymm (le_iff.mpr ?_) bot_le
    intro x hx
    exact mem_bot.mpr (h (mem_ker.mp hx).1 (mem_ker.mp hx).2)
  simpa only [g, dim_bot, zero_add] using dim_ker_add_image U f

theorem dim_eq_of_image (V : C.Zone B) (f : kx.Arr A B)
    (he : U.image f = V)
    (hinj : ∀ ⦃x : C.Pin ⊤ A⦄, U.contains x → C.act f x = 0 → x = 0) :
    U.dim = V.dim := by rw [← he, dim_image_of_inj hinj]

theorem exists_mem (U : C.Zone A) : ∃ x : C.Pin s A, U.contains x := ⟨0,U.zero_mem⟩

theorem prod_image_fst (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.fst ..) = U := by
  apply ext
  intro x
  rw [mem_image]
  refine ⟨?_, fun h => ⟨C.pairPin x 0, ?_, C.fst_pairPin ..⟩⟩
  · rintro ⟨z,hz,rfl⟩; exact (mem_prod.mp hz).1
  · rw [mem_prod, Pin.fst, Pin.snd, C.fst_pairPin, C.snd_pairPin]
    exact ⟨h,V.zero_mem⟩

theorem prod_image_snd (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.snd ..) = V := by
  apply ext
  intro y
  rw [mem_image]
  refine ⟨?_, fun h => ⟨C.pairPin 0 y, ?_, C.snd_pairPin ..⟩⟩
  · rintro ⟨z,hz,rfl⟩; exact (mem_prod.mp hz).2
  · rw [mem_prod, Pin.fst, Pin.snd, C.fst_pairPin, C.snd_pairPin]
    exact ⟨U.zero_mem,h⟩

theorem dim_prod (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).dim = U.dim + V.dim := by
  rw [← dim_ker_add_image _ (Knobs.snd ..), prod_image_snd, add_left_inj]
  apply dim_eq_of_image _ (Knobs.fst ..)
  · apply ext
    intro x
    rw [mem_image]
    refine ⟨?_, fun h => ⟨C.pairPin x 0, ?_, C.fst_pairPin ..⟩⟩
    · rintro ⟨z,hz,rfl⟩; exact (mem_prod.mp (mem_ker.mp hz).1).1
    · rw [mem_ker, mem_prod, Pin.fst, Pin.snd, C.fst_pairPin, C.snd_pairPin]
      exact ⟨⟨h,V.zero_mem⟩,rfl⟩
  · intro z hz e
    exact Pin.ext (e.trans Pin.fst_zero.symm) ((mem_ker.mp hz).2.trans Pin.snd_zero.symm)

theorem dim_inf_add_sup (U V : C.Zone A) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  rw [← dim_prod U V, ← dim_ker_add_image (U.prod V) (Knobs.add _)]
  change _ = _ + (U ⊔ V).dim
  rw [add_left_inj]
  symm
  apply dim_eq_of_image _ (Knobs.fst ..)
  · apply ext
    intro x
    rw [mem_image, mem_inf]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ker, mem_prod, Knobs.add, C.act_add_map, ← neg_eq_iff_add_eq_zero] at hz
      exact ⟨hz.1.1, V.neg_mem_iff.mp (hz.2.symm ▸ hz.1.2 : V.contains (-z.fst))⟩
    · rintro ⟨hu,hv⟩
      refine ⟨C.pairPin x (-x), ?_, C.fst_pairPin ..⟩
      rw [mem_ker, mem_prod, Pin.fst, Pin.snd, Knobs.add, C.act_add_map,
        C.fst_pairPin, C.snd_pairPin, add_neg_cancel]
      exact ⟨⟨hu,V.neg_mem hv⟩,rfl⟩
  · intro z hz e
    have h := (mem_ker.mp hz).2
    rw [Knobs.add, C.act_add_map, e, zero_add] at h
    exact Pin.ext (e.trans Pin.fst_zero.symm) (h.trans Pin.snd_zero.symm)

theorem leak_eq (U V : C.Zone A) : U.leak V = (U ⊔ V).dim - V.dim := by
  unfold leak
  linarith only [dim_inf_add_sup U V]

instance : IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le := by
    intro U V W h t a ha
    obtain ⟨z,g⟩ := mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨_, hx, _, mem_inf.mpr ⟨hy, by simpa using W.sub_mem g (h t hx)⟩, rfl⟩

theorem dim_whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    (U.whereIn f V).dim = U.dim - (U.image f).leak V := by
  have im : (U.whereIn f V).image f = U.image f ⊓ V := by
    apply ext
    intro y
    rw [mem_image,mem_inf,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,(mem_whereIn.mp hx).1,rfl⟩,(mem_whereIn.mp hx).2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,mem_whereIn.mpr ⟨hx,hy⟩,rfl⟩
  have ker : (U.whereIn f V).ker f = U.ker f := by
    apply ext
    intro x
    rw [mem_ker,mem_whereIn,mem_ker]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact V.zero_mem⟩,h.2⟩⟩
  rw [← dim_ker_add_image _ f, im, ker]
  unfold leak
  linarith only [dim_ker_add_image U f]

end Zone
end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
