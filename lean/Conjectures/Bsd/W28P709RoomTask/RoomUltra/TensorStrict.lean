import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Alias

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Strict/Tensor
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

variable {W : Coh}

theorem Comp.mul {l m n p : W.η.Link} {f g : W.C.Arr}
    (h : Comp l m f) (k : Comp n p g) :
    Comp (l * n) (m * p) (f * g) := by
  have t := h.on
  have s := k.on
  exact ⟨by rw [on_iff,src_mul,tgt_mul,Map.Link.src_mul,Map.Link.src_mul,t.src,t.tgt,s.src,s.tgt]; exact ⟨rfl,rfl⟩, h.iso.mul k.iso, by rw [Map.Link.arr_mul _ _ _ _ t s,
    h.eq,k.eq,Map.Link.tgt_mul,id_mul]⟩

namespace Label

structure Singer (x : Label W) (m n : W.η.Link) (p f : W.C.Arr) : Prop where
  cmp : Comp x.l m f
  on : Arr.On p n.src m.src
  roof : m.src.full ≠ ⊥ → ∃ g,
    Comp x.top.l n g ∧ Arr.comp (f) (x.p) = Arr.comp (p) (g)

theorem sing (x : Label W) : Singer x x.l x.top.l x.p x.l.src.id :=
  ⟨Comp.refl _,x.on,fun _ => ⟨_,Comp.refl _,by rw [id_comp x.on.tgt,comp_id (src_p x)]⟩⟩

variable [Std W]

theorem Singer.unique {x y : Label W} {m n : W.η.Link} {p f g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m n p g) :
    x = y ∧ f = g := by
  apply comp_unique h.cmp k.cmp
  intro nb
  have ne : m.src.full ≠ ⊥ := fun e => nb (Std.of_zero e)
  obtain ⟨a,ha,e⟩ := h.roof ne
  obtain ⟨b,hb,t⟩ := k.roof ne
  obtain ⟨s,rfl⟩ := comp_unique ha hb
    (fun u => (u (ha.bundle.mp x.bundle_top)).elim)
  exact ⟨s,e.trans t.symm⟩

instance : One (Label W) := ⟨(exists_label (W := W) 1).choose⟩

def unit : W.C.Arr := (exists_label (W := W) 1).choose_spec.choose

theorem cmp_unit : Comp (1 : Label W).l 1 unit :=
  (exists_label _).choose_spec.choose_spec

theorem bundle_one : W.Bundle (1 : Label W).l.src :=
  cmp_unit.bundle.mpr (by rw [Map.Link.src_one]; exact W.bundle_one)

theorem sing_one : Singer (1 : Label W) 1 1 1 unit := by
  refine ⟨cmp_unit,by simp [on_iff],fun _ => ⟨unit,?_,?_⟩⟩
  · rw [top_eq bundle_one]
    exact cmp_unit
  · have t := (cmp_unit (W := W)).on
    rw [p_eq bundle_one,comp_id t.src,one_comp (t.tgt.trans (Map.Link.src_one _))]

variable (x y : Label W)

def mulSolution : Solution (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) :=
  solution _ _ _ (by rw [on_iff,src_mul,tgt_mul,Map.Link.src_mul,Map.Link.src_mul,src_p,tgt_p,src_p,tgt_p]; exact ⟨rfl,rfl⟩) (x.epi.mul y.epi) <| by
    rw [Map.Link.src_mul]
    exact x.bundle_top.mul y.bundle_top

instance : Mul (Label W) := ⟨fun x y => (mulSolution x y).x⟩

def split := (mulSolution x y).f

theorem cmp_split : Comp (x * y).l (x.l * y.l) (split x y) :=
  (mulSolution x y).cmp

theorem src_split : (split x y).src = (x * y).l.src := (cmp_split x y).on.src
theorem tgt_split : (split x y).tgt = x.l.src * y.l.src :=
  (cmp_split x y).on.tgt.trans (Map.Link.src_mul ..)

theorem roof_mul (nb : ¬W.Bundle (x * y).l.src) :
    (x * y).top = x.top * y.top ∧
    Arr.comp (split x y) ((x * y).p) = Arr.comp (x.p * y.p) (split x.top y.top) :=
  (mulSolution x y).roof nb _ _ (cmp_split ..)

theorem roof_mul_ne (ne : (x.l.src * y.l.src).full ≠ ⊥) :
    (x * y).top = x.top * y.top ∧
    Arr.comp (split x y) ((x * y).p) = Arr.comp (x.p * y.p) (split x.top y.top) := by
  by_cases b : W.Bundle (x * y).l.src
  · have h := (cmp_split x y).bundle.mp b
    rw [Map.Link.src_mul] at h
    obtain ⟨hx,hy⟩ := Std.of_mul h ne

    rw [top_eq b,top_eq hx,top_eq hy,p_eq b,p_eq hx,p_eq hy,← id_mul,comp_id (src_split ..),id_comp (tgt_split ..)]
    exact ⟨rfl,rfl⟩
  exact roof_mul x y b

theorem sing_split :
    Singer (x * y) (x.l * y.l) (x.top.l * y.top.l) (x.p * y.p) (split x y) := by
  refine ⟨cmp_split ..,by rw [on_iff,src_mul,tgt_mul,Map.Link.src_mul,Map.Link.src_mul,src_p,tgt_p,src_p,tgt_p]; exact ⟨rfl,rfl⟩,fun ne => ?_⟩
  rw [Map.Link.src_mul] at ne
  obtain ⟨e,s⟩ := roof_mul_ne x y ne
  rw [e]
  exact ⟨_,cmp_split ..,s⟩

theorem Singer.mul {x y : Label W} {m n m' n' : W.η.Link} {p f q g : W.C.Arr}
    (h : Singer x m n p f) (k : Singer y m' n' q g) :
    Singer (x * y) (m * m') (n * n') (p * q) (Arr.comp (f * g) (split x y)) := by
  have tp := h.on
  have tq := k.on
  have c := h.cmp.mul k.cmp
  refine ⟨(cmp_split ..).trans c, by rw [on_iff,src_mul,tgt_mul,Map.Link.src_mul,Map.Link.src_mul,tp.src,tq.src,tp.tgt,tq.tgt]; exact ⟨rfl,rfl⟩, fun ne => ?_⟩
  obtain ⟨w,a,s⟩ := (sing_split x y).roof (fun e => ne <|
    bot_of_mono c.inv.on c.inv.iso.mono e)
  rw [Map.Link.src_mul] at ne
  obtain ⟨u,b,t⟩ := h.roof (fun e => ne (full_mul_of_bot_left e _))
  obtain ⟨v,d,r⟩ := k.roof (fun e => ne (full_mul_of_bot_right _ e))

  refine ⟨_,a.trans (b.mul d),?_⟩
  have tf := h.cmp.on
  have tg := k.cmp.on
  have tu := b.on
  have tv := d.on
  rw [comp_assoc, s, ← comp_assoc, ← comp_mul_comp (x.on.tgt.trans tf.src.symm) (y.on.tgt.trans tg.src.symm), t, r, comp_mul_comp (tu.tgt.trans tp.src.symm) (tv.tgt.trans tq.src.symm), comp_assoc]

theorem unit_left :
    1 * x = x ∧ Arr.comp (unit * x.l.src.id) (split 1 x) = x.l.src.id := by
  have h := sing_one.mul (sing x)
  rw [one_mul, one_mul, one_mul] at h
  exact h.unique (sing x)

theorem unit_right :
    x * 1 = x ∧ Arr.comp (x.l.src.id * unit) (split x 1) = x.l.src.id := by
  have h := (sing x).mul sing_one
  rw [mul_one, mul_one, mul_one] at h
  exact h.unique (sing x)

theorem assoc (z : Label W) :
    x * y * z = x * (y * z) ∧
    Arr.comp (split x y * z.l.src.id) (split (x * y) z) =
      Arr.comp (x.l.src.id * split y z) (split x (y * z)) := by
  have h := (sing_split x y).mul (sing z)
  rw [mul_assoc,mul_assoc,mul_assoc] at h
  exact h.unique ((sing x).mul (sing_split y z))

instance : Monoid (Label W) where
  one_mul x := (unit_left x).1
  mul_one x := (unit_right x).1
  mul_assoc x y z := (assoc x y z).1

end Label

namespace New

variable (W) [Std W]

abbrev monoid : Monoid (D W).Ob :=
  inferInstanceAs (Monoid (Label W))

section
local instance : Monoid (D W).Ob := monoid W

def splits : Map.Splits (J W).Dom (J W).ob where
  dom_one := (J W).dom_all _
  dom_mul _ _ := (J W).dom_all _
  unit := Label.unit
  split X Y := Label.split (lab X) (lab Y)
  unit_on := ⟨Label.cmp_unit.on.src,
    Label.cmp_unit.on.tgt.trans (Map.Link.src_one ..)⟩
  split_on X Y := ⟨Label.src_split .., Label.tgt_split ..⟩
  unit_iso := Label.cmp_unit.iso
  split_iso _ _ _ _ := (Label.cmp_split ..).iso
  split_one_mul X _ := (Label.unit_left (lab X)).2
  split_mul_one X _ := (Label.unit_right (lab X)).2
  split_assoc X Y Z _ _ _ := (Label.assoc (lab X) (lab Y) (lab Z)).2

end
end New

end Conjectures.Bsd.SeedC03.Coh.SF
end
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)
variable [F.PP] [F.Sym] [F.Total] [F.Reflects]
include F
theorem reflect_rightExact [D.RightExact] : C.RightExact where
  epi X f ef := by
    focus (rewrite [← Link.epi_arr_iff (F.link f.src * F.link X) (F.link f.tgt * F.link X),
      Link.arr_mul, Link.arr_id_of]; all_goals try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))
    exact RightExact.epi _ (Link.epi_arr _ _ (by simp [on_iff]) ef)
  exact X f g ex e := by
    have m := ex.mid
    focus (rewrite [← Link.exact_arr_iff (F.link f.src * F.link X)
      (F.link f.tgt * F.link X) (F.link g.tgt * F.link X),
      Link.arr_mul, Link.arr_mul, Link.arr_id_of]; all_goals try first | rfl | assumption | exact ⟨rfl,rfl⟩ | exact F.dom_all _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))
    exact RightExact.exact _ (Link.exact_arr _ _ _ (by simp [on_iff]) (by simp [on_iff,m]) ex) (Link.epi_arr _ _ (by simp [on_iff,m]) e)

end Conjectures.Bsd.SeedC03.Sheet.Map

-- C03/Strict/Lift
section
namespace Conjectures.Bsd.SeedC03.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace New

variable (W : Coh) [Std W]

section
local instance : Monoid (D W).Ob := monoid W

instance : (D W).Tensor := (splits W).liftTensor
instance : (J W).Sym := (splits W).liftSym

end

instance : (D W).RightExact := (J W).reflect_rightExact
instance : (D W).Rectangle := (J W).liftRectangle

variable {W}

theorem J_unit : (J W).unit = Label.unit := rfl

variable (X Y : (D W).Ob)

theorem J_split : (J W).split X Y = Label.split (lab X) (lab Y) := rfl

theorem lab_mul : lab (X * Y) = lab X * lab Y := rfl
theorem lab_one : lab (1 : (D W).Ob) = 1 := rfl
theorem obj_mul (x y : Label W) : obj (x * y) = obj x * obj y := rfl

theorem roof_mul (nb : ¬W.Bundle ((J W).ob (X * Y))) :
    roof (X * Y) = roof X * roof Y := by
  rw [J_ob,lab_mul] at nb
  obtain ⟨e,s⟩ := Label.roof_mul _ _ nb
  have : obj (lab (X * Y)).top = obj (lab X).top * obj (lab Y).top := by
    rw [lab_mul,e,obj_mul]
  apply ((J W).arr_injT (f := roof (X*Y)) (g := roof X * roof Y) ⟨by rw [src_roof,this,src_mul,src_roof,src_roof],by rw [tgt_roof,tgt_mul,tgt_roof,tgt_roof]⟩).mp
  apply ((J W).iso_splitT X Y).mono.cancel (by rw [Map.tgt_arr,tgt_roof,(J W).split_on X Y |>.src]) (by rw [Map.tgt_arr,tgt_mul,tgt_roof,tgt_roof,(J W).split_on X Y |>.src])
  rw [← Map.split_nat_tgtT _ (tgt_roof _) (tgt_roof _),J_roof,J_roof,J_roof,J_split,J_split,src_roof,src_roof,
    lab_obj,lab_obj,lab_mul,s]

def bridge : (W.η.comp (J W)).Link where
  src := X
  tgt := (lab X).l.tgt
  dom := (W.η.comp (J W)).dom_all _
  iso := (lab X).l.iso
  iso_on := (lab X).l.iso_on
  isIso := (lab X).l.isIso

theorem bridge_src : (bridge X).src = X := rfl
theorem bridge_tgt : (bridge X).tgt = (lab X).l.tgt := rfl
theorem bridge_iso : (bridge X).iso = (lab X).l.iso := rfl

theorem bridge_arr (f : (D W).Arr) :
    (bridge f.src).arr (bridge f.tgt) f = generic f := rfl

theorem bridge_one : bridge (1 : (D W).Ob) = 1 := by
  refine Map.Link.ext rfl ?_
  rw [bridge_iso,lab_one,Map.Link.iso_one,Map.comp_unit,J_unit,← Map.Link.iso_one]
  exact Label.cmp_unit.iso_sq.symm

theorem bridge_mul : bridge (X * Y) = bridge X * bridge Y := by
  refine Map.Link.ext rfl ?_
  rw [bridge_iso,lab_mul,Map.Link.iso_mul,bridge_iso,bridge_iso,bridge_src,bridge_src,
    Map.comp_split,J_ob,J_ob,J_split,← comp_assoc,← Map.Link.iso_mul]
  exact (Label.cmp_split ..).iso_sq.symm

end New
end Conjectures.Bsd.SeedC03.Coh.SF
end

end
