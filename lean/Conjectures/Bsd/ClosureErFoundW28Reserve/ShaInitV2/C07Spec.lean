import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Proj
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Delta
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Bounds

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/HX/{Hom,Graph}.lean.
   Pull back both graphs along the two projections to realize the paired map. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom

variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ} {s : Obs G} {X Y Z : C.Obj}

theorem c07_pair_iff {x : X.El s} {y : Y.El s} {z : (X.prod Y).El s} :
    pairEl x y = z ↔ x = pairFst z ∧ y = pairSnd z := by
  constructor
  · rintro rfl
    rw [c07_fst_pair,c07_snd_pair]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact c07_pair_eta _

theorem c07_paired (x : X.El s) (y : Y.El s) :
    c07_inl X Y x + c07_inr X Y y = pairEl x y := by
  symm
  apply c07_pair_iff.mpr
  have add {A B : C.Obj} (f : Hom A B) (u v : A.El s) : f (u + v) = f u + f v :=
    map_add f.fn u v
  rw [← c07_fst_apply,← c07_snd_apply,add,add,c07_inl_apply,c07_inr_apply]
  rw [c07_fst_apply,c07_fst_apply,c07_snd_apply,c07_snd_apply,c07_fst_pair,c07_fst_pair,
    c07_snd_pair,c07_snd_pair,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

private def liftWire {A B D : κ.Wire} (f : κ.Arr B D) :
    κ.Arr (Knobs.prod A B) (Knobs.prod A D) :=
  Knobs.Arr.comp (Knobs.inl A D) (Knobs.fst A B) +
    Knobs.Arr.comp (Knobs.inr A D) (Knobs.Arr.comp f (Knobs.snd A B))

private theorem liftAct {A B D : κ.Wire} (f : κ.Arr B D) (x : C.Pin s (Knobs.prod A B)) :
    C.act (liftWire f) x = C.pairPin (C.act (Knobs.fst A B) x)
      (C.act f (C.act (Knobs.snd A B) x)) := by
  rw [liftWire,C.act_add_map,C.act_comp,C.act_comp,C.act_comp,pairPin]

private theorem liftMem {A B D : κ.Wire} (U : C.Zone A) (V : C.Zone B) (W : C.Zone D)
    (f : κ.Arr B D) (h : ∀ s, ∀ x ∈ C.repr s V, C.act f x ∈ C.repr s W)
    (s : Obs G) (x : C.Pin s (Knobs.prod A B)) (hx : x ∈ C.repr s (C.prodZone U V)) :
    C.act (liftWire f) x ∈ C.repr s (C.prodZone U W) := by
  rw [C.repr_prod,liftAct,C.fst_pairPin,C.snd_pairPin]
  rw [C.repr_prod] at hx
  exact ⟨hx.1,h s _ hx.2⟩

private def liftHom (X Y Z : C.Obj) (f : κ.Arr Y.wire Z.wire)
    (hn : ∀ s, ∀ x ∈ C.repr s Y.num, C.act f x ∈ C.repr s Z.num)
    (hd : ∀ s, ∀ x ∈ C.repr s Y.den, C.act f x ∈ C.repr s Z.den) :
    Hom (X.prod Y) (X.prod Z) :=
  c07_wire _ _ (liftWire f) (liftMem X.num Y.num Z.num f hn) (liftMem X.den Y.den Z.den f hd)

private theorem liftApply (f : κ.Arr Y.wire Z.wire) (hn hd) (z : (X.prod Y).El s) :
    liftHom X Y Z f hn hd z = pairEl (pairFst z) (c07_wire Y Z f hn hd (pairSnd z)) := by
  obtain ⟨x,hx,rfl⟩ := c07_represent z
  change (X.prod Z).view (C.act (liftWire f) x) _ =
    (X.prod Z).view (C.pairPin (C.act (Knobs.fst X.wire Y.wire) x)
      (C.act f (C.act (Knobs.snd X.wire Y.wire) x))) _
  rw [view_eq_iff,liftAct,sub_self]
  exact (C.repr s (X.prod Z).den).zero_mem

def c07_ab (X Y Z : C.Obj) : Hom (X.prod (Y.prod Z)) (X.prod Y) :=
  liftHom _ _ _ (Knobs.fst Y.wire Z.wire)
    (fun _ x hx => ((C.repr_prod Y.num Z.num x).mp hx).1)
    (fun _ x hx => ((C.repr_prod Y.den Z.den x).mp hx).1)

def c07_ac (X Y Z : C.Obj) : Hom (X.prod (Y.prod Z)) (X.prod Z) :=
  liftHom _ _ _ (Knobs.snd Y.wire Z.wire)
    (fun _ x hx => ((C.repr_prod Y.num Z.num x).mp hx).2)
    (fun _ x hx => ((C.repr_prod Y.den Z.den x).mp hx).2)

theorem c07_ab_apply (z : (X.prod (Y.prod Z)).El s) :
    c07_ab X Y Z z = pairEl (pairFst z) (pairFst (pairSnd z)) := by
  rw [c07_ab,liftApply,← c07_fst_apply (pairSnd z)]
  rfl

theorem c07_ac_apply (z : (X.prod (Y.prod Z)).El s) :
    c07_ac X Y Z z = pairEl (pairFst z) (pairSnd (pairSnd z)) := by
  rw [c07_ac,liftApply,← c07_snd_apply (pairSnd z)]
  rfl

def c07_pair (f : Hom X Y) (g : Hom X Z) : Hom X (Y.prod Z) where
  fn := (c07_inl Y Z).fn.comp f.fn + (c07_inr Y Z).fn.comp g.fn
  graph := ((c07_ab X Y Z).preimage f.graph).inf ((c07_ac X Y Z).preimage g.graph)
  mem_graph := fun {s} z => by
    change _ ↔ c07_inl Y Z (f (pairFst z)) + c07_inr Y Z (g (pairFst z)) = pairSnd z
    rw [c07_paired,c07_pair_iff,c07_contains_inf,c07_preimage_iff,c07_preimage_iff,
      c07_ab_apply,c07_ac_apply,f.mem_graph,g.mem_graph,c07_fst_pair,c07_fst_pair,
      c07_snd_pair,c07_snd_pair]

theorem c07_pair_apply (f : Hom X Y) (g : Hom X Z) (x : X.El s) :
    f.c07_pair g x = pairEl (f x) (g x) := c07_paired _ _

theorem graphOver_eq_image (f : Hom X Y) (U : X.Sub) :
    f.graphOver U = ((id X).c07_pair f).image U := by
  apply c07_ext_sub
  intro s z
  rw [mem_graphOver,c07_image_iff]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨_,h,by rw [c07_pair_apply,e]; exact c07_pair_eta _⟩
  · rintro ⟨x,h,rfl⟩
    rw [c07_pair_apply,c07_fst_pair,c07_snd_pair]
    exact ⟨h,rfl⟩

end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj.Hom

end

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/{Red,Spec,Rebate}.lean.
   The projection morphisms are constructed using the W2 wire action. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX HXSys HXSys.Obj HXSys.Obj.Sub

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}

theorem Spec.unique {f f' g'} (hf : a.Spec b p f f') (hg : a.Spec b p f g') : f' = g' :=
  Hom.c07_graph_injective (hf.graph.symm.trans hg.graph)

variable [W.Sound]

theorem c07_arrow_fst (a : W.Bundle X X') (b : W.Bundle Y Y') :
    (a.prod b).Arrow a (Hom.c07_fst X Y) (fun p => Hom.c07_fst (X' p) (Y' p)) :=
  Sound.arrow_fst a b _ _ (fun z => Hom.c07_fst_apply z) (fun _ {_} z => Hom.c07_fst_apply z)

theorem c07_arrow_snd (a : W.Bundle X X') (b : W.Bundle Y Y') :
    (a.prod b).Arrow b (Hom.c07_snd X Y) (fun p => Hom.c07_snd (X' p) (Y' p)) :=
  Sound.arrow_snd a b _ _ (fun z => Hom.c07_snd_apply z) (fun _ {_} z => Hom.c07_snd_apply z)

theorem c07_arrow_inl (a : W.Bundle X X') (b : W.Bundle Y Y') :
    a.Arrow (a.prod b) (Hom.c07_inl X Y) (fun p => Hom.c07_inl (X' p) (Y' p)) :=
  Sound.arrow_inl a b _ _ (fun x => Hom.c07_inl_apply x) (fun _ {_} x => Hom.c07_inl_apply x)

theorem c07_arrow_inr (a : W.Bundle X X') (b : W.Bundle Y Y') :
    b.Arrow (a.prod b) (Hom.c07_inr X Y) (fun p => Hom.c07_inr (X' p) (Y' p)) :=
  Sound.arrow_inr a b _ _ (fun y => Hom.c07_inr_apply y) (fun _ {_} y => Hom.c07_inr_apply y)

theorem Arrow.c07_pair {f f' g g'} (hf : a.Arrow b f f') (hg : a.Arrow c g g') :
    a.Arrow (b.prod c) (f.c07_pair g) (fun p => (f' p).c07_pair (g' p)) := by
  have hl : a.Arrow (b.prod c) (f.c07_pair (Hom.zero X Z))
      (fun p => (f' p).c07_pair (Hom.zero (X' p) (Z' p))) :=
    Sound.arrow_comp (fun x => by rw [Hom.c07_pair_apply,Hom.c07_inl_apply]; rfl)
      (fun _ {_} x => by rw [Hom.c07_pair_apply,Hom.c07_inl_apply]; rfl)
      (b.c07_arrow_inl c) hf
  have hr : a.Arrow (b.prod c) ((Hom.zero X Y).c07_pair g)
      (fun p => (Hom.zero (X' p) (Y' p)).c07_pair (g' p)) :=
    Sound.arrow_comp (fun x => by rw [Hom.c07_pair_apply,Hom.c07_inr_apply]; rfl)
      (fun _ {_} x => by rw [Hom.c07_pair_apply,Hom.c07_inr_apply]; rfl)
      (b.c07_arrow_inr c) hg
  apply Sound.arrow_add _ _ hl hr
  · intro s x
    rw [Hom.c07_pair_apply,Hom.c07_pair_apply,Hom.c07_pair_apply,← Hom.c07_paired (f x) (g x),
      Hom.c07_inl_apply,Hom.c07_inr_apply]
    rfl
  · intro p s x
    rw [Hom.c07_pair_apply,Hom.c07_pair_apply,Hom.c07_pair_apply,
      ← Hom.c07_paired (f' p x) (g' p x),Hom.c07_inl_apply,Hom.c07_inr_apply]
    rfl

theorem red_prod (a : W.Bundle X X') (b : W.Bundle Y Y') (hp : p ∈ t.primes)
    (U : X.Sub) (V : Y.Sub) :
    (a.prod b).red p (U.prod V) = (a.red p U).prod (b.red p V) := by
  apply c07_eq_of_dim
  · have h₁ : (Hom.c07_fst X Y).image (U.prod V) ≤ U := by
      intro s x hx
      obtain ⟨z,hz,rfl⟩ := Hom.c07_image_iff.mp hx
      rw [Hom.c07_fst_apply]
      exact (c07_contains_prod.mp hz).1
    have h₂ : (Hom.c07_snd X Y).image (U.prod V) ≤ V := by
      intro s y hy
      obtain ⟨z,hz,rfl⟩ := Hom.c07_image_iff.mp hy
      rw [Hom.c07_snd_apply]
      exact (c07_contains_prod.mp hz).2
    intro s x hx
    apply c07_contains_prod.mpr
    constructor
    · apply (a.c07_arrow_fst b).red_maps hp h₁
      exact Hom.c07_image_iff.mpr ⟨x,hx,Hom.c07_fst_apply x⟩
    · apply (a.c07_arrow_snd b).red_maps hp h₂
      exact Hom.c07_image_iff.mpr ⟨x,hx,Hom.c07_snd_apply x⟩
  · rw [c07_dim_prod,Sound.dim_red a hp,Sound.dim_red b hp,Sound.dim_red _ hp,c07_dim_prod,mul_add]

namespace Spec

theorem of_le {f : Hom X Y} {f' : Hom (X' p) (Y' p)} (hp : p ∈ t.primes)
    (h : (a.prod b).red p f.graph ≤ f'.graph) : a.Spec b p f f' :=
  ⟨hp, c07_eq_of_dim h (by rw [Sound.dim_red _ hp, Hom.c07_dim_graph, Hom.c07_dim_graph,
    a.dim_hot hp])⟩

theorem of_ge {f : Hom X Y} {f' : Hom (X' p) (Y' p)} (hp : p ∈ t.primes)
    (h : f'.graph ≤ (a.prod b).red p f.graph) : a.Spec b p f f' :=
  ⟨hp, (c07_eq_of_dim h (by rw [Sound.dim_red _ hp, Hom.c07_dim_graph, Hom.c07_dim_graph,
    a.dim_hot hp])).symm⟩

end Spec

theorem Arrow.spec {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes) :
    a.Spec b p f (f' p) := by
  apply Spec.of_ge hp
  have h := Sound.arrow_red ((Sound.arrow_id a).c07_pair hf) hp ⊤
  rwa [Sound.red_top a hp, ← Hom.graphOver_eq_image, ← Hom.graphOver_eq_image,
    Hom.graphOver_top, Hom.graphOver_top] at h

theorem spec_id (a : W.Bundle X X') (hp : p ∈ t.primes) :
    a.Spec a p (Hom.id X) (Hom.id (X' p)) := (Sound.arrow_id a).spec hp

theorem spec_snd (a : W.Bundle X X') (b : W.Bundle Y Y') (hp : p ∈ t.primes) :
    (a.prod b).Spec b p (Hom.c07_snd X Y) (Hom.c07_snd (X' p) (Y' p)) :=
  (a.c07_arrow_snd b).spec hp

namespace Spec

theorem graphOver {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    (a.prod b).red p (f.graphOver U) = f'.graphOver (a.red p U) := by
  apply c07_eq_of_dim
  · unfold Hom.graphOver
    apply c07_le_inf
    · rw [← hf.graph]
      exact Sound.red_mono _ hf.mem (c07_inf_left ..)
    · rw [← Sound.red_top b hf.mem, ← red_prod _ _ hf.mem]
      exact Sound.red_mono _ hf.mem (c07_inf_right ..)
  · rw [Hom.dim_graphOver,Sound.dim_red _ hf.mem,Sound.dim_red _ hf.mem,Hom.dim_graphOver]

theorem red_image {f f'} (hf : a.Spec b p f f') (U : X.Sub) :
    f'.image (a.red p U) ≤ b.red p (f.image U) := by
  have h := Sound.arrow_red (a.c07_arrow_snd b) hf.mem (f.graphOver U)
  rw [hf.graphOver,Hom.snd_image_graphOver,Hom.snd_image_graphOver] at h
  exact h

theorem red_maps {f f'} (hf : a.Spec b p f f') {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    f'.image (a.red p U) ≤ b.red p V :=
  le_trans (hf.red_image U) (Sound.red_mono b hf.mem h)

variable {f : Hom X Y} {f' : Hom (X' p) (Y' p)} (hf : a.Spec b p f f')
include hf

theorem pass_le (U : X.Sub) (V : Y.Sub) :
    f'.pass (a.red p U) (b.red p V) ≤ b.red p (f.pass U V) :=
  c07_sup_le (hf.red_maps (f.image_le_pass U V)) (Sound.red_mono _ hf.mem (f.le_pass U V))

theorem le_stop (U : X.Sub) (V : Y.Sub) :
    a.red p (f.stop U V) ≤ f'.stop (a.red p U) (b.red p V) := by
  intro s x hx
  exact Hom.mem_stop.mpr ⟨Sound.red_mono _ hf.mem (f.stop_le U V) hx,
    hf.red_maps (f.image_stop U V) (Hom.c07_image_iff.mpr ⟨x,hx,rfl⟩)⟩

end Spec
end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

end

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/Rebate.lean. -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj
variable {G : W1.Scale} {κ : Sig G} {C : HXSys G κ} {X Y : C.Obj}

theorem Sub.c07_leak_eq (U V : X.Sub) : U.leak V = (U.sup V).dim - V.dim := by
  unfold leak
  linarith only [c07_dim_inf_sup U V]

theorem Sub.dim_le_add_leak (U V : X.Sub) : U.dim ≤ V.dim + U.leak V := by
  unfold leak
  linarith only [c07_dim_mono (c07_inf_right U V)]

theorem Hom.c07_pass_loss (f : Hom X Y) (U U' : X.Sub) (V V' : Y.Sub) :
    (f.pass U V).dim - (f.pass U' V').dim ≤ U.leak U' + V.leak V' := by
  linarith only [Sub.dim_le_add_leak (f.pass U V) (f.pass U' V'), f.leak_stop_pass U U' V V',
    Sub.c07_leak_nonneg (f.stop U V) (f.stop U' V')]

end Conjectures.Bsd.ShaInitialV2.W2.HX.HXSys.Obj

namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX HXSys HXSys.Obj HXSys.Obj.Sub

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}


open ScaleExt Conjectures.Bsd.ShaAvArenaV2.NSA

theorem c07_res_nonneg {x : Hy ℝ} (h : 0 ≤ x) : 0 ≤ res G x := by
  by_cases hm : G.Mod x
  · by_contra! hn
    have hn' : (res G x).val < 0 := hn
    apply nontiny_mem (res G x).property hn'.ne
    apply tiny_of_abs_le (y := x - (res G x).val) (res_approx hm)
    change |(res G x).val| ≤ |x - (res G x).val|
    rw [abs_of_neg hn',abs_of_nonneg (sub_nonneg.mpr (hn'.le.trans h))]
    linarith only [h]
  · have e : res G x = 0 := by unfold res; exact dite_eq_right hm
    rw [e]

theorem refund_nonneg (a : W.Bundle X X') (b : W.Bundle Y Y') (f : Hom X Y)
    (U : X.Sub) (V : Y.Sub) (p : HPrime) : 0 ≤ a.refund b f U V p :=
  c07_leak_nonneg ..

variable [W.Sound]
namespace Spec
variable {f : Hom X Y} {f' : Hom (X' p) (Y' p)} (hf : a.Spec b p f f')
include hf

theorem refund_eq (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (b.red p (f.pass U V)).leak (f'.pass (a.red p U) (b.red p V)) := by
  rw [refund,hf.graphOver]
  rfl

theorem refund_eq_pass (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (b.red p (f.pass U V)).dim - (f'.pass (a.red p U) (b.red p V)).dim := by
  rw [hf.refund_eq,leak,c07_inf_comm,c07_inf_of_le (hf.pass_le U V)]

theorem refund_eq_stop (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (f'.stop (a.red p U) (b.red p V)).dim -
      (a.red p (f.stop U V)).dim := by
  have e := f'.dim_stop_pass (a.red p U) (b.red p V)
  rw [Sound.dim_red a hf.mem,Sound.dim_red b hf.mem] at e
  rw [hf.refund_eq_pass,Sound.dim_red a hf.mem,Sound.dim_red b hf.mem]
  linear_combination (res G t.bar) * f.dim_stop_pass U V - e

theorem refund_eq_bar (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = res G t.bar * (f.image U).leak V -
      (f'.image (a.red p U)).leak (b.red p V) := by
  rw [hf.refund_eq_pass,Sound.dim_red b hf.mem,c07_leak_eq,c07_leak_eq,Sound.dim_red b hf.mem]
  unfold Hom.pass
  ring

theorem refund_lip (U U' : X.Sub) (V V' : Y.Sub) :
    a.refund b f U V p - a.refund b f U' V' p ≤
      res G t.bar * (U.delta U' + V.delta V') := by
  rw [hf.refund_eq_pass,hf.refund_eq_pass,Sound.dim_red b hf.mem,Sound.dim_red b hf.mem]
  have e := mul_le_mul_of_nonneg_left (f.c07_pass_loss U U' V V')
    (c07_res_nonneg (G := G) t.bar_bounds.1.le)
  have e' := (f'.c07_pass_loss (a.red p U') (a.red p U) (b.red p V') (b.red p V)).trans
    (add_le_add (a.red_leak hf.mem U' U) (b.red_leak hf.mem V' V))
  unfold delta
  linarith only [e,e']

end Spec
end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle
