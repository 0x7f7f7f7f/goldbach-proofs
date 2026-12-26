import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Metric

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/HX/{Object,Sub,Graph,Hom,Factor}.lean and
   Square/WC/{GraphOver,Delta}.lean. No choice of representatives enters the statements. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ}

namespace Obj
open Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Sub

variable {s : Obs G} {X Y Z : C.Obj}

theorem c07_represent (x : X.El s) : ∃ p, ∃ h : p ∈ C.repr s X.num, X.view p h = x :=
  QuotientAddGroup.induction_on x fun p => ⟨p.1, p.2, rfl⟩

theorem c07_rep_sub {x : X.El s} (U : X.Sub) (hx : U.contains x) :
    ∃ p, ∃ h : p ∈ C.repr s X.num, X.view p h = x ∧ p ∈ C.repr s U.zone := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨p, U.hi s hp, rfl, hp⟩

theorem c07_contains_top (x : X.El s) : (⊤ : X.Sub).contains x := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  exact ⟨p, hp, rfl⟩

theorem c07_contains_bot (x : X.El s) : (⊥ : X.Sub).contains x ↔ x = 0 := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  rw [c07_view, view_eq_zero_iff]
  rfl

theorem c07_ext_sub {U V : X.Sub}
    (h : ∀ {s : Obs G} (x : X.El s), U.contains x ↔ V.contains x) : U = V :=
  le_antisymm (fun _ x => (h x).mp) (fun _ x => (h x).mpr)

theorem c07_contains_inf {U V : X.Sub} {x : X.El s} :
    (U.inf V).contains x ↔ U.contains x ∧ V.contains x := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  rw [c07_view, c07_view, c07_view]
  exact C.repr_zoneInf ..

theorem c07_contains_prod {U : X.Sub} {V : Y.Sub} {z : (X.prod Y).El s} :
    (U.prod V).contains z ↔ U.contains (pairFst z) ∧ V.contains (pairSnd z) := by
  obtain ⟨p,hp,rfl⟩ := c07_represent z
  have h := (C.repr_prod X.num Y.num p).mp hp
  change (U.prod V).contains ((X.prod Y).view p hp) ↔
    U.contains (X.view (C.act (Knobs.fst X.wire Y.wire) p) h.1) ∧
    V.contains (Y.view (C.act (Knobs.snd X.wire Y.wire) p) h.2)
  rw [c07_view, c07_view, c07_view]
  exact C.repr_prod ..

theorem c07_fst_pair (x : X.El s) (y : Y.El s) : pairFst (pairEl x y) = x := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  obtain ⟨q,hq,rfl⟩ := c07_represent y
  change X.view (C.act (Knobs.fst X.wire Y.wire) (C.pairPin p q)) _ = _
  rw [view_eq_iff, C.fst_pairPin, sub_self]
  exact (C.repr s X.den).zero_mem

theorem c07_snd_pair (x : X.El s) (y : Y.El s) : pairSnd (pairEl x y) = y := by
  obtain ⟨p,hp,rfl⟩ := c07_represent x
  obtain ⟨q,hq,rfl⟩ := c07_represent y
  change Y.view (C.act (Knobs.snd X.wire Y.wire) (C.pairPin p q)) _ = _
  rw [view_eq_iff, C.snd_pairPin, sub_self]
  exact (C.repr s Y.den).zero_mem

theorem c07_pair_eta (z : (X.prod Y).El s) : pairEl (pairFst z) (pairSnd z) = z := by
  obtain ⟨p,hp,rfl⟩ := c07_represent z
  change (X.prod Y).view (C.pairPin (C.act (Knobs.fst X.wire Y.wire) p)
    (C.act (Knobs.snd X.wire Y.wire) p)) _ = _
  rw [view_eq_iff, C.pairPin_fst_snd, sub_self]
  exact (C.repr s (X.prod Y).den).zero_mem

namespace Hom

variable {f g : Hom X Y} {U : X.Sub} {V : Y.Sub}

theorem c07_graph_injective (h : f.graph = g.graph) : f = g := by
  have he : @f.fn = @g.fn := by
    funext s
    apply AddMonoidHom.ext
    intro x
    have hz := f.mem_graph (pairEl x (g x))
    rw [h, g.mem_graph, c07_fst_pair, c07_snd_pair] at hz
    exact hz.mp rfl
  cases f
  cases g
  cases h
  cases he
  rfl

theorem c07_image_iff {y : Y.El s} :
    (f.image U).contains y ↔ ∃ x, U.contains x ∧ f x = y := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨v, hv, d, hd, rfl⟩ := (C.repr_zoneSup _ _ s q).mp hq
    obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hv
    have hh := (C.repr_zoneInf _ _ s _).mp hp
    let z := (X.prod Y).view p (f.graph.hi s hh.1)
    have hz : f.graph.contains z := ⟨_,hh.1,rfl⟩
    have hu : (U.prod (⊤ : Y.Sub)).contains z := ⟨_,hh.2,rfl⟩
    refine ⟨pairFst z, (c07_contains_prod.mp hu).1, ((f.mem_graph z).mp hz).trans ?_⟩
    change Y.view (C.act (Knobs.snd X.wire Y.wire) p) _ = _
    rw [view_eq_iff, show ∀ a b : C.Pin s Y.wire, a - (a + b) = -b from fun a b => by abel]
    exact (C.repr s Y.den).neg_mem hd
  · rintro ⟨x,hx,rfl⟩
    let z := pairEl x (f x)
    have hz : f.graph.contains z := (f.mem_graph _).mpr
      (by rw [c07_fst_pair, c07_snd_pair])
    have hu : (U.prod (⊤ : Y.Sub)).contains z := c07_contains_prod.mpr
      ⟨by rw [c07_fst_pair]; exact hx, c07_contains_top _⟩
    have e : f x = pairSnd z := (c07_snd_pair _ _).symm
    rw [e]
    obtain ⟨p, hp, he⟩ := c07_represent z
    rw [← he] at hz hu ⊢
    have hh := (C.repr_prod X.num Y.num p).mp hp
    change (f.image U).contains (Y.view (C.act (Knobs.snd X.wire Y.wire) p) hh.2)
    apply c07_view.mpr
    apply C.le_zoneSup_left _ _ s
    exact (C.repr_image _ _ _).mpr ⟨p, (C.repr_zoneInf _ _ s p).mpr
      ⟨c07_view.mp hz, c07_view.mp hu⟩, rfl⟩

theorem c07_preimage_iff {x : X.El s} :
    (f.preimage V).contains x ↔ V.contains (f x) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨v, hv, d, hd, rfl⟩ := (C.repr_zoneSup _ _ s q).mp hq
    obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hv
    have hh := (C.repr_zoneInf _ _ s _).mp hp
    let z := (X.prod Y).view p (f.graph.hi s hh.1)
    have hz : f.graph.contains z := ⟨_,hh.1,rfl⟩
    have hu : ((⊤ : X.Sub).prod V).contains z := ⟨_,hh.2,rfl⟩
    have ey := (f.mem_graph z).mp hz
    have ex : pairFst z = X.view _ ((f.preimage V).hi s hq) := by
      change X.view (C.act (Knobs.fst X.wire Y.wire) p) _ = _
      rw [view_eq_iff, show ∀ a b : C.Pin s X.wire, a - (a + b) = -b from fun a b => by abel]
      exact (C.repr s X.den).neg_mem hd
    rw [← ex]
    change V.contains (f.fn (pairFst z))
    rw [ey]
    exact (c07_contains_prod.mp hu).2
  · intro hy
    let z := pairEl x (f x)
    have hz : f.graph.contains z := (f.mem_graph _).mpr
      (by rw [c07_fst_pair, c07_snd_pair])
    have hu : ((⊤ : X.Sub).prod V).contains z := c07_contains_prod.mpr
      ⟨c07_contains_top _, by rw [c07_snd_pair]; exact hy⟩
    have e : x = pairFst z := (c07_fst_pair _ _).symm
    rw [e]
    obtain ⟨p, hp, he⟩ := c07_represent z
    rw [← he] at hz hu ⊢
    have hh := (C.repr_prod X.num Y.num p).mp hp
    change (f.preimage V).contains (X.view (C.act (Knobs.fst X.wire Y.wire) p) hh.1)
    apply c07_view.mpr
    apply C.le_zoneSup_left _ _ s
    exact (C.repr_image _ _ _).mpr ⟨p, (C.repr_zoneInf _ _ s p).mpr
      ⟨c07_view.mp hz, c07_view.mp hu⟩, rfl⟩

@[simp] theorem mem_graphOver {z : (X.prod Y).El s} :
    (f.graphOver U).contains z ↔ U.contains (pairFst z) ∧ f (pairFst z) = pairSnd z := by
  rw [graphOver, c07_contains_inf, c07_contains_prod, mem_graph]
  exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,c07_contains_top _⟩⟩

theorem graphOver_le (f : Hom X Y) (U : X.Sub) : f.graphOver U ≤ f.graph := c07_inf_left ..

@[simp] theorem graphOver_top (f : Hom X Y) : f.graphOver ⊤ = f.graph := by
  apply c07_ext_sub
  intro s z
  rw [mem_graphOver, mem_graph, and_iff_right (c07_contains_top _)]

@[simp] theorem mem_stop {x : X.El s} :
    (f.stop U V).contains x ↔ U.contains x ∧ V.contains (f x) := by
  rw [stop, c07_contains_inf, c07_preimage_iff]

theorem stop_le (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : f.stop U V ≤ U := c07_inf_left ..
theorem le_pass (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : V ≤ f.pass U V := c07_sup_right ..
theorem image_le_pass (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : f.image U ≤ f.pass U V :=
  c07_sup_left ..

theorem image_stop (f : Hom X Y) (U : X.Sub) (V : Y.Sub) : f.image (f.stop U V) ≤ V := by
  intro s y hy
  obtain ⟨x,hx,rfl⟩ := c07_image_iff.mp hy
  exact (mem_stop.mp hx).2

theorem stop_mono (f : Hom X Y) {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.stop U V ≤ f.stop U' V' :=
  fun _ _ hx => mem_stop.mpr ⟨h (mem_stop.mp hx).1, k (mem_stop.mp hx).2⟩

theorem pass_mono (f : Hom X Y) {U U' : X.Sub} {V V' : Y.Sub} (h : U ≤ U') (k : V ≤ V') :
    f.pass U V ≤ f.pass U' V' := by
  refine c07_sup_le (le_trans ?_ (f.image_le_pass U' V')) (le_trans k (f.le_pass U' V'))
  intro s y hy
  obtain ⟨x,hx,rfl⟩ := c07_image_iff.mp hy
  exact c07_image_iff.mpr ⟨x,h hx,rfl⟩

@[simp] theorem stop_bot (f : Hom X Y) (U : X.Sub) : f.stop U ⊥ = U.inf f.ker := rfl

@[simp] theorem pass_bot (f : Hom X Y) (U : X.Sub) : f.pass U ⊥ = f.image U :=
  le_antisymm (c07_sup_le le_rfl (c07_bot _)) (c07_sup_left ..)

theorem c07_id_image (U : X.Sub) : (id X).image U = U := by
  apply c07_ext_sub
  intro s y
  rw [c07_image_iff]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx, fun h => ⟨y,h,rfl⟩⟩

@[simp] theorem id_stop (U U' : X.Sub) : (id X).stop U U' = U.inf U' :=
  c07_ext_sub (fun _ => mem_stop.trans c07_contains_inf.symm)

@[simp] theorem id_pass (U U' : X.Sub) : (id X).pass U U' = U.sup U' := by
  rw [pass,c07_id_image]

end Hom
end Obj
end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys
