import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Zone

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Object,Sub}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable {X Y Z : C.Obj}

namespace Obj

variable {p q : C.Pin s X.wire}

theorem El.ind {motive : X.El s → Prop} (x : X.El s)
    (view : ∀ p h, motive (X.view p h)) : motive x :=
  QuotientAddGroup.induction_on x (fun p => view p.1 p.2)

theorem view_eq {h : X.num.contains p} {k : X.num.contains q} :
    X.view p h = X.view q k ↔ X.den.contains (p-q) := view_eq_iff

theorem view_zero (X : C.Obj) : X.view 0 X.num.zero_mem = (0 : X.El s) := rfl

theorem view_eq_zero {h : X.num.contains p} :
    X.view p h = 0 ↔ X.den.contains p := view_eq_zero_iff

theorem add_view {h : X.num.contains p} {k : X.num.contains q} :
    X.view p h + X.view q k = X.view (p+q) (X.num.add_mem h k) := rfl

theorem neg_view {h : X.num.contains p} :
    -X.view p h = X.view (-p) (X.num.neg_mem h) := rfl

theorem sub_view {h : X.num.contains p} {k : X.num.contains q} :
    X.view p h - X.view q k = X.view (p-q) (X.num.sub_mem h k) := rfl

theorem exists_view {P : X.El s → Prop} :
    (∃ x, P x) ↔ ∃ p h, P (X.view p h) := by
  constructor
  · rintro ⟨x,H⟩
    induction x using El.ind
    exact ⟨_,_,H⟩
  · exact fun ⟨_,_,H⟩ => ⟨_,H⟩

theorem forall_view {P : X.El s → Prop} :
    (∀ x, P x) ↔ ∀ p h, P (X.view p h) :=
  ⟨fun H _ _ => H _, fun H x => El.ind x H⟩

def lift {α : Sort*} (g : ∀ p : C.Pin s X.wire, X.num.contains p → α)
    (h : ∀ p q hp hq, X.den.contains (p-q) → g p hp = g q hq) : X.El s → α :=
  Quotient.lift (fun p => g p.1 p.2) (by
    intro p q e
    have hv : X.view p.1 p.2 = X.view q.1 q.2 := Quotient.sound e
    exact h _ _ _ _ (view_eq.mp hv))

namespace Sub

theorem zone_injective : Function.Injective (@zone G kx C X) := by
  rintro ⟨z,_,_⟩ ⟨z',_,_⟩ h
  change z = z' at h
  subst z
  rfl

variable {U V : X.Sub} {x y : X.El s}

theorem zone_inj : U.zone = V.zone ↔ U = V := zone_injective.eq_iff

theorem view_mem {h : X.num.contains p} :
    U.contains (X.view p h) ↔ U.zone.contains p := by
  constructor
  · rintro ⟨q,k,e⟩
    simpa using U.zone.add_mem (U.lo s (view_eq.mp e)) k
  · exact fun hp => ⟨p,hp,rfl⟩

theorem zero_mem (U : X.Sub) : U.contains (0 : X.El s) := ⟨0,U.zone.zero_mem,rfl⟩

theorem add_mem (U : X.Sub) (hx : U.contains x) (hy : U.contains y) : U.contains (x + y) := by
  obtain ⟨p,h,rfl⟩ := hx
  obtain ⟨q,k,rfl⟩ := hy
  exact ⟨_,U.zone.add_mem h k,rfl⟩

theorem neg_mem_iff : U.contains (-x) ↔ U.contains x := by
  induction x using El.ind
  rw [neg_view, view_mem, view_mem, Zone.neg_mem_iff]

theorem neg_mem (U : X.Sub) (hx : U.contains x) : U.contains (-x) := neg_mem_iff.mpr hx

theorem sub_mem (U : X.Sub) (hx : U.contains x) (hy : U.contains y) : U.contains (x-y) := by
  rw [sub_eq_add_neg]
  exact U.add_mem hx (U.neg_mem hy)

theorem exists_mem (U : X.Sub) : ∃ x : X.El s, U.contains x := ⟨0,U.zero_mem⟩

theorem ext (h : ∀ x : X.El ⊤, U.contains x ↔ V.contains x) : U = V := by
  apply zone_injective
  apply Zone.ext
  intro p
  constructor
  · intro hp; exact view_mem.mp ((h (X.view p (U.hi ⊤ hp))).mp (view_mem.mpr hp))
  · intro hp; exact view_mem.mp ((h (X.view p (V.hi ⊤ hp))).mpr (view_mem.mpr hp))

theorem zone_bot : (⊥ : X.Sub).zone = X.den := rfl
theorem zone_top : (⊤ : X.Sub).zone = X.num := rfl

theorem mem_bot : (⊥ : X.Sub).contains x ↔ x = 0 := by
  induction x using El.ind
  rw [view_mem,zone_bot,view_eq_zero]

theorem mem_top : (⊤ : X.Sub).contains x := by
  induction x using El.ind with
  | view p h => exact view_mem.mpr h

theorem zone_le : U.zone ≤ V.zone ↔ U ≤ V := by
  constructor
  · rintro h t _ ⟨p,hp,rfl⟩
    exact view_mem.mpr (h t hp)
  · intro h t p hp
    exact view_mem.mp (h (show U.contains (X.view p (U.hi t hp)) from view_mem.mpr hp))

instance : BoundedOrder X.Sub where
  bot_le U := zone_le.mp U.lo
  le_top U := zone_le.mp U.hi

instance : Lattice X.Sub where
  sup := Sub.sup
  inf := Sub.inf
  inf_le_left _ _ := zone_le.mp (show _ ⊓ _ ≤ _ from inf_le_left)
  inf_le_right _ _ := zone_le.mp (show _ ⊓ _ ≤ _ from inf_le_right)
  le_inf _ _ _ h g := zone_le.mp (le_inf (zone_le.mpr h) (zone_le.mpr g))
  le_sup_left _ _ := zone_le.mp (show _ ≤ _ ⊔ _ from le_sup_left)
  le_sup_right _ _ := zone_le.mp (show _ ≤ _ ⊔ _ from le_sup_right)
  sup_le _ _ _ h g := zone_le.mp (sup_le (zone_le.mpr h) (zone_le.mpr g))

theorem zone_inf (U V : X.Sub) : (U ⊓ V).zone = U.zone ⊓ V.zone := rfl
theorem zone_sup (U V : X.Sub) : (U ⊔ V).zone = U.zone ⊔ V.zone := rfl

theorem mem_inf : (U ⊓ V).contains x ↔ U.contains x ∧ V.contains x := by
  induction x using El.ind
  rw [view_mem, zone_inf, Zone.mem_inf, view_mem, view_mem]

theorem mem_sup : (U ⊔ V).contains x ↔
    ∃ y, U.contains y ∧ ∃ z, V.contains z ∧ y + z = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,hq,r,hr,rfl⟩ := (C.repr_zoneSup U.zone V.zone s p).mp h
    exact ⟨X.view q (U.hi s hq), view_mem.mpr hq,
      X.view r (V.hi s hr), view_mem.mpr hr, rfl⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,_,⟨r,hr,rfl⟩,rfl⟩
    rw [add_view, view_mem, zone_sup]
    exact Zone.mem_sup.mpr ⟨q,hq,r,hr,rfl⟩

theorem le_iff : U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, U.contains x → V.contains x := by
  refine ⟨fun h _ hx => h hx, fun h => inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left,fun hx => ⟨hx,h hx⟩⟩

instance : ObsOrder X.Sub G where
  holds t P Q := ∀ ⦃x : X.El t⦄, P.contains x → Q.contains x
  holdsTop _ _ := le_iff.symm
  spec _ _ _ h := fun _ hx => h hx
  transitive _ _ _ _ h g := fun _ hx => g (h hx)

theorem leAt_iff : LeAt s U V ↔ ∀ ⦃x : X.El s⦄, U.contains x → V.contains x := Iff.rfl

theorem eqAt_iff : EqAt s U V ↔ ∀ x : X.El s, U.contains x ↔ V.contains x :=
  ⟨fun h _ => ⟨fun hx => h.1 hx, fun hx => h.2 hx⟩,
    fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

theorem eqAt_mem (h : EqAt s U V) : U.contains x ↔ V.contains x := eqAt_iff.mp h x

theorem leAt_zone : LeAt s U.zone V.zone ↔ LeAt s U V := by
  constructor
  · rintro h _ ⟨p,hp,rfl⟩
    exact view_mem.mpr (h hp)
  · intro h p hp
    exact view_mem.mp (h (show U.contains (X.view p (U.hi s hp)) from view_mem.mpr hp))

theorem dim_bot : (⊥ : X.Sub).dim = 0 := sub_self _
theorem dim_top : (⊤ : X.Sub).dim = X.dim := rfl

theorem leak_zone (U V : X.Sub) : U.zone.leak V.zone = U.leak V := by
  change U.zone.dim - (U.zone ⊓ V.zone).dim = (U.zone.dim - X.den.dim) -
    ((U.zone ⊓ V.zone).dim - X.den.dim)
  abel

theorem leAt_iff_vanish : LeAt s U V ↔ s.Vanish (U.leak V) := by
  rw [← leAt_zone, Zone.leAt_iff_vanish, leak_zone]

theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← leAt_iff_vanish, leAt_top]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub (Zone.dim_mono (zone_le.mpr h)) le_rfl

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  zone_injective (Zone.eq_of_le_of_dim_ge (zone_le.mpr h) (sub_le_sub_iff_right _ |>.mp d))

theorem leak_nonneg (U V : X.Sub) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (dim_mono (U := U ⊓ V) inf_le_left)

theorem dim_nonneg (U : X.Sub) : 0 ≤ U.dim := sub_nonneg.mpr (Zone.dim_mono U.lo)

theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_inf_add_sup (U V : X.Sub) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  unfold dim
  rw [zone_inf,zone_sup]
  have h := Zone.dim_inf_add_sup U.zone V.zone
  unfold Zone.dim at h
  linarith only [h]

theorem leak_eq (U V : X.Sub) : U.leak V = (U ⊔ V).dim - V.dim := by
  rw [← leak_zone, Zone.leak_eq]
  unfold dim
  rw [zone_sup]
  unfold Zone.dim
  abel

instance : IsModularLattice X.Sub where
  sup_inf_le_assoc_of_le := by
    intro U V W h t a ha
    obtain ⟨z,g⟩ := mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨_, hx, _, mem_inf.mpr ⟨hy, by simpa using W.sub_mem g (h hx)⟩, rfl⟩

end Sub

theorem dim_nonneg (X : C.Obj) : 0 ≤ X.dim := Sub.dim_nonneg _
theorem Sub.dim_le (U : X.Sub) : U.dim ≤ X.dim := Sub.dim_mono (V := ⊤) le_top

def hull (X : C.Obj) (U : C.Zone X.wire) : X.Sub :=
  ⟨U ⊓ X.num ⊔ X.den, le_sup_right, sup_le inf_le_right X.le⟩

theorem mem_hull {U : C.Zone X.wire} {x : X.El s} :
    (X.hull U).contains x ↔ ∃ p, U.contains p ∧ ∃ h, X.view p h = x := by
  constructor
  · rintro ⟨p,h,rfl⟩
    change (U ⊓ X.num ⊔ X.den).contains p at h
    obtain ⟨q,hq,r,hr,rfl⟩ := Zone.mem_sup.mp h
    obtain ⟨hu,hn⟩ := Zone.mem_inf.mp hq
    exact ⟨q, hu, hn, view_eq.mpr (by simpa using X.den.neg_mem hr)⟩
  · rintro ⟨p,h,k,rfl⟩
    rw [Sub.view_mem]
    exact (show U ⊓ X.num ≤ (X.hull U).zone from le_sup_left) s (Zone.mem_inf.mpr ⟨h,k⟩)

end Obj

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
