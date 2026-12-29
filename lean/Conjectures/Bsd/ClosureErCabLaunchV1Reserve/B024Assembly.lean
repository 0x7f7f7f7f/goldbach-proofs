import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B023
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
  data: Env Γ
  holds: (j: Stage) → (Sample → Γ) → Prop
  valid: ∃ j s,Models j data s ∧ holds j s
  move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
  data:= empty
  holds _ _:= True
  valid:= ⟨.first,_,models_empty,trivial⟩
  move _ _:= trivial
private noncomputable abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    {I: Obj.{w₂}} (x: I)
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Sigma F) where
  data:= push _ F _ b.data x
  holds j u:= b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
  valid:= by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdProof {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Prop)
    {p: Prop} (x: p)
    (hr: ∀ j s,b.holds j s → Tr j p (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Subtype F) where
  data:= assumeProof _ F _ b.data x
  holds j u:= b.holds j (fun i => (u i).1)
  valid:= by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,_,k⟩ := reindex_of_eventually ((hr j s h).mp x)
    exact ⟨_,_,models_assumeProof _ F _ _ x _ k (m.reidx r),b.move h r⟩
  move h r:= b.move h r
private noncomputable abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    (f: ∀ u,F u) {I: Obj.{w₂}}
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    I:= read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩ := b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Dice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open NSA ShelfModel Filter
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
def Dice (n: (fixed ℕ)) : Obj:= (readType _ (fun η => Fin η.2 → Bool) (push _ (fun _ => ℕ) _ empty n))
namespace Dice
variable {n: (fixed ℕ)}
private theorem rd {j:Stage} {N:Sample → ℕ} (h:Rep j n N) :
    Rep j (Dice n) (fun i => Fin (N i) → Bool) := by
  have m:=models_push _ (fun _ => ℕ) _ _ n _ N models_empty h
  exact rep_readType _ (fun η => Fin η.2 → Bool) _ _ m
instance: HFinite (Dice n) := by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  exact ⟨(rep_finite (rd h)).mpr (Eventually.of_forall fun _ => inferInstance)⟩
instance: Nonempty (Dice n) := by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  exact (tr_nonempty _ _ (rd h)).mpr (Eventually.of_forall fun _ => inferInstance)
theorem card (n: (fixed ℕ)) : hcard (Dice n) = 2 ^ n:= by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  apply ((rep_hcard (rd h)).eq_iff (Lift.rep_map₂ (fun x y:ℕ => x^y) (rep_std j 2) h)).mpr
  filter_upwards with i
  simp [Nat.card_eq_fintype_card]
def blank: Dice n:= (wdRead (wdPush wdBase (fun _ => ℕ) n (fun j _ _ => rep_std j ℕ)) (fun η => Fin η.2 → Bool) (fun _ => fun _ => false) (fun _ _ h => rd h.2))
def turn (x: Dice n) : Arr (Dice n) (Dice n) :=
  (wdRead (wdPush (wdPush wdBase (fun _ => ℕ) n (fun j _ _ => rep_std j ℕ)) (fun η => Fin η.2 → Bool) x (fun _ _ h => rd h.2)) (fun η => (Fin η.1.2 → Bool) → Fin η.1.2 → Bool) (fun η => fun y i => η.2 i ^^ y i) (fun _ _ h => rep_arr (rd h.1.2) (rd h.1.2)))
@[simp] theorem turn_twice (x y: Dice n) : turn x (turn x y) = y:= by
  refine (ask (ad (ad (ad start n) x) y) _).use ?_; rintro ⟨⟨⟨_,n⟩,x⟩,y⟩
  funext i
  simp
theorem turn_inv (x: Dice n) : Function.Involutive (turn x) := turn_twice x
theorem turn_comm (x y: Dice n) : turn x y = turn y x:= by
  refine (ask (ad (ad (ad start n) x) y) _).use ?_; rintro ⟨⟨⟨_,n⟩,x⟩,y⟩
  funext i
  exact Bool.xor_comm ..
theorem turn_assoc (x y z: Dice n) :
    turn (turn x y) z = turn x (turn y z) := by
  refine (ask (ad (ad (ad (ad start n) x) y) z) _).use ?_; rintro ⟨⟨⟨⟨_,n⟩,x⟩,y⟩,z⟩
  funext i
  exact Bool.xor_assoc ..
@[simp] theorem turn_blank (x: Dice n) : turn blank x = x:= by
  refine (ask (ad (ad start n) x) _).use ?_; rintro ⟨⟨_,n⟩,x⟩; funext i; simp
@[simp] theorem turn_self (x: Dice n) : turn x x = blank:= by
  refine (ask (ad (ad start n) x) _).use ?_; rintro ⟨⟨_,n⟩,x⟩; funext i; simp
def plain (x: Dice n) (k: (fixed ℕ)) : Prop :=
  (readProp _ (fun η => ∀ i: Fin η.1.1.2,i.val = η.2 → η.1.2 i = false) (push _ (fun _ => ℕ) _ (push _ (fun η => Fin η.2 → Bool) _ (push _ (fun _ => ℕ) _ empty n) x) k))
def single (k: (fixed ℕ)) : Dice n:= (wdRead (wdPush (wdPush wdBase (fun _ => ℕ) n (fun j _ _ => rep_std j ℕ)) (fun _ => ℕ) k (fun j _ _ => rep_std j ℕ)) (fun η => Fin η.1.2 → Bool) (fun η => fun i => decide (i.val = η.2)) (fun _ _ h => rd h.1.2))
abbrev switch (k: (fixed ℕ)) := turn (single (n:=n) k)
def fore (x: Dice n) (k: (fixed ℕ)) : Dice n :=
  (wdRead (wdPush (wdPush (wdPush wdBase (fun _ => ℕ) n (fun j _ _ => rep_std j ℕ)) (fun η => Fin η.2 → Bool) x (fun _ _ h => rd h.2)) (fun _ => ℕ) k (fun j _ _ => rep_std j ℕ)) (fun η => Fin η.1.1.2 → Bool) (fun η => fun i => if i.val < η.2 then η.1.2 i else false) (fun _ _ h => rd h.1.1.2))
@[simp] theorem fore_zero (x: Dice n) : fore x 0 = blank:= by
  refine (ask (ad (ad start n) x) _).use ?_; rintro ⟨⟨_,n⟩,x⟩; funext i; simp
@[simp] theorem fore_end (x: Dice n) : fore x n = x:= by
  refine (ask (ad (ad start n) x) _).use ?_; rintro ⟨⟨_,n⟩,x⟩; funext i; simp
theorem fore_plain (x: Dice n) (k: (fixed ℕ)) (h: plain x k) :
    fore x (k+1) = fore x k:= by
  revert h; refine (ask (ad (ad (ad start n) x) k) _).use ?_; rintro ⟨⟨⟨_,n⟩,x⟩,k⟩ h
  change ∀ i:Fin n,i.val=k → x i=false at h
  funext i
  change (if i.val<k+1 then x i else false)=(if i.val<k then x i else false)
  split_ifs <;> first | rfl | omega | exact h i (by omega)
theorem fore_busy (x: Dice n) (k: (fixed ℕ)) (h: ¬ plain x k) :
    fore x (k+1) = switch k (fore x k) := by
  revert h; refine (ask (ad (ad (ad start n) x) k) _).use ?_; rintro ⟨⟨⟨_,n⟩,x⟩,k⟩ h
  change ¬∀ i:Fin n,i.val=k → x i=false at h
  change (fun i:Fin n => if i.val<k+1 then x i else false)=(fun i:Fin n => decide (i.val=k) ^^ (if i.val<k then x i else false))
  push Not at h
  obtain ⟨j,rfl,h⟩ := h
  funext i
  by_cases e: i = j
  · simp [e,h]
  simp only [show (i.val = j.val) = False by exact eq_false (e <| Fin.ext ·)]
  simp [show i.val < j.val + 1 ↔ i.val < j.val by omega]
theorem legal_turn: Legal (@turn n) := legal_fun fun W _ h =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto n W)) h)
theorem legal_fore: Legal (@fore n) := legal_fun fun _ _ h => plot_fun fun W r _ k =>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto n W)) (h.reindex r)) k)
end Dice
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Knuckle
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Growth Obj
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X Y: C.Obj}
  (p: X.End)
def dusk (U: X.Sub) : X.Sub:= U ⊓ p.ker
def gate (U V: X.Sub) : X.Sub:= p.image U ⊔ p.dusk V
theorem legal_dusk: Legal (@dusk G kx C) :=
  legal_fun fun _ _ x => plot_fun fun _ r _ h => plot_fun fun _ t _ a =>
    let z:=(x.reindex r).reindex t
    ((Sub.legal_inf.map z).app a).app (((legal_ker.map z).app z).app (h.reindex t))
theorem legal_gate: Legal (@gate G kx C) :=
  legal_fun fun _ _ x => plot_fun fun _ r _ h => plot_fun fun _ t _ a => plot_fun fun _ u _ b =>
    let z:=((x.reindex r).reindex t).reindex u
    let w:=(h.reindex t).reindex u
    ((Sub.legal_sup.map z).app ((((legal_image.map z).app z).app w).app (a.reindex u))).app
      (((legal_dusk.map z).app w).app b)
theorem save_dim (U: X.Sub) : (p.image U).dim + (p.dusk U).dim = U.dim:= by
  rw [add_comm]
  exact p.dim_inf_ker_add_image U
theorem leak_split_le (q: Y.End) {f: Hom X Y}
    (e: f.comp p = q.comp f) (U: X.Sub) (V: Y.Sub) :
    (f.image (p.image U)).leak (q.image V) + (f.image (p.dusk U)).leak (q.dusk V) ≤
      (f.image U).leak V:= by
  let Z:= U ⊓ f.preimage V
  simp only [leak_image f]
  have l: p.image Z ≤ p.image U ⊓ f.preimage (q.image V) := by
    refine le_inf (p.image_mono inf_le_left) (image_le_iff.mpr fun x hx => ?_)
    rw [mem_preimage,← comp_apply,e,comp_apply]
    exact q.mem_image_of_mem (mem_preimage.mp ((Sub.mem_inf.mp hx).2))
  have d: p.dusk Z ≤ p.dusk U ⊓ f.preimage (q.dusk V) := by
    simp only [dusk,Z,Sub.le_iff,Sub.mem_inf,mem_preimage,mem_ker]
    rintro x ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,c⟩,b,by rw [← comp_apply,← e,comp_apply,c,apply_zero]⟩
  simp only [Sub.leak,sub_add_sub_comm,save_dim]
  exact sub_le_sub le_rfl ((p.save_dim Z).symm.trans_le
    (add_le_add (Sub.dim_mono l) (Sub.dim_mono d)))
variable {p}
namespace Projector
variable (h: p.Projector)
include h
theorem gate_parts (U V: X.Sub) :
    p.image (p.gate U V) = p.image U ∧ p.dusk (p.gate U V) = p.dusk V:= by
  constructor
  · rw [gate,image_sup,h.image_of_le (p.image_le_range _)]
    refine sup_eq_left.mpr (image_le_iff.mpr fun x hx => ?_)
    rw [mem_ker.mp ((Sub.mem_inf.mp hx).2)]
    exact Sub.zero_mem _
  · simp only [dusk,gate]
    apply le_antisymm _ (le_inf le_sup_right inf_le_right)
    simp only [Sub.le_iff,Sub.mem_inf,mem_ker,Sub.mem_sup]
    rintro x ⟨⟨a,ha,b,⟨hb,hb'⟩,rfl⟩,e⟩
    have: a = 0:= by simpa [h.fixed ha,hb'] using e
    exact ⟨by simpa [this],e⟩
theorem gate_dim (U V: X.Sub) :
    (p.gate U V).dim = (p.image U).dim + (p.dusk V).dim:= by
  rw [← save_dim p (p.gate ..),(h.gate_parts ..).1,(h.gate_parts ..).2]
theorem gate_self_dim (U: X.Sub) : (p.gate U U).dim = U.dim:= by
  rw [h.gate_dim,save_dim]
omit h in
theorem gate_self_leak (U: X.Sub) : (p.gate U U).leak U = (p.image U).leak U:= by
  rw [Sub.leak_eq,gate,sup_assoc,sup_eq_right.mpr (show p.dusk U ≤ U from inf_le_left),
    ← Sub.leak_eq]
theorem leak_gate_self (U: X.Sub) : U.leak (p.gate U U) = (p.image U).leak U:= by
  rw [← gate_self_leak,Sub.leak,Sub.leak,h.gate_self_dim,inf_comm]
theorem gate_self {U: X.Sub} (a: p.image U ≤ U) : p.gate U U = U :=
  Sub.eq_of_le_of_dim_ge (sup_le a inf_le_left) (h.gate_self_dim U).ge
theorem dusk_le (U: X.Sub) : p.dusk U ≤ (id X - p).image U:= by
  rw [dusk,← h.range_compl]
  exact h.compl.inf_range U
theorem gate_flip_leak (U V: X.Sub) :
    ((id X - p).gate U V).leak (p.gate V U) ≤ (p.image U).leak U:= by
  rw [gate,gate,sup_comm (p.image _)]
  apply (Sub.leak_sup_le ..).trans
  have d:= h.compl.dusk_le V
  rw [sub_sub_cancel] at d
  rw [Sub.leak_eq_zero.mpr d,add_zero,Sub.leak,inf_eq_right.mpr (h.dusk_le U),h.leak]
  linarith [save_dim p U]
end Projector
end OAI.NumberTheory.RankCircuits.HX.Hom
end
end
-- OAI.NumberTheory.EllipticRank.Arrow.Chime
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G: Scale} {kx: HX.Sig G} {C: HX G kx} {V: C.Obj}
abbrev Du (V: C.Obj) := Obj.prod V V
abbrev Choir (V: C.Obj) := Obj.prod (Du (Du V)) (Du (Du (Du V)))
abbrev Bell (V: C.Obj) := Obj.prod (Du (Du V)) (Du V)
abbrev AW (V W: C.Obj) := kx.Arr V.wire W.wire
structure Chime (V: C.Obj) where
  ua: AW (Du V) V:= 0
  ub: AW (Du V) V:= 0
  uc: AW (Du V) V:= 0
  ac: AW V V:= 0
  x: AW (Du V) (Du V) := 0
  a: AW V (Du V) := 0
  b: AW V (Du V) := 0
  c: AW V (Du V) := 0
  d: AW V (Du V) := 0
namespace Chime
abbrev fst: AW (Du V) V:= Knobs.fst ..
abbrev snd: AW (Du V) V:= Knobs.snd ..
abbrev inl: AW V (Du V) := Knobs.inl ..
abbrev inr: AW V (Du V) := Knobs.inr ..
abbrev matrix (L: Chime V) : AW (Choir V) (Bell V) :=
  let r: AW (Choir V) (Du (Du V)) := Knobs.fst ..
  let s: AW (Choir V) (Du (Du (Du V))) := Knobs.snd ..
  let x:= (fst (V:=Du V)).comp r
  let y:= (snd (V:=Du V)).comp r
  let ab:= (fst (V:=Du (Du V))).comp s
  let cd:= (snd (V:=Du (Du V))).comp s
  let a:= (fst (V:=Du V)).comp ab
  let b:= (snd (V:=Du V)).comp ab
  let c:= (fst (V:=Du V)).comp cd
  let d:= (snd (V:=Du V)).comp cd
  let f:= fst (V:=V)
  let g:= snd (V:=V)
  let sa:= f.comp a - L.ua.comp x
  let sb:= f.comp b - L.ub.comp x
  let sc:= f.comp c - (L.uc.comp x + L.ac.comp (g.comp a))
  let sd:= f.comp d - g.comp b
  ((sa.pair sb).pair (sc.pair sd)).pair <| y + (L.x.comp x + L.a.comp (g.comp a)
    + L.b.comp (g.comp b) + L.c.comp (g.comp c) + L.d.comp (g.comp d))
abbrev lines (X Y: (Du V).Sub) (a b c d: HX.Hom V V) : (Choir V).Sub :=
  (X.prod Y).prod ((a.graph.prod b.graph).prod (c.graph.prod d.graph))
def Echo (L: Chime V) (X Y: (Du V).Sub) (a b c d: HX.Hom V V) : Prop :=
  ((lines X Y a b c d).zone.image L.matrix).dim ≤ 4*V.dim + Y.dim
variable [V.Whole] {s: Obs G}
def response (L: Chime V) (x: (Du V).El s) (a b c d: V.El s) :=
  (Du V).byMap (Du V) L.x x + V.byMap (Du V) L.a a + V.byMap (Du V) L.b b
    + V.byMap (Du V) L.c c + V.byMap (Du V) L.d d
theorem hit (L: Chime V) (x y a b c d: (Du V).El s) :
    (Choir V).byMap (Bell V) L.matrix
      ((x.pair y).pair ((a.pair b).pair (c.pair d))) =
    (El.pair
      (El.pair (a.fst - (Du V).byMap V L.ua x) (b.fst - (Du V).byMap V L.ub x))
      (El.pair (c.fst - ((Du V).byMap V L.uc x + V.byMap V L.ac a.snd)) (d.fst - b.snd))).pair
      (y + L.response x a.snd b.snd c.snd d.snd) := by
  apply El.raw_inj.mp
  simp [matrix,response,fst,snd]
def answer (L: Chime V) (a b c d: HX.Hom V V) (x: (Du V).El s) :=
  let da:= a ((Du V).byMap V L.ua x)
  let db:= b ((Du V).byMap V L.ub x)
  L.response x da db (c ((Du V).byMap V L.uc x + V.byMap V L.ac da)) (d db)
variable {L: Chime V} {a b c d: HX.Hom V V} {X Y: (Du V).Sub}
theorem Echo.mem (h: L.Echo X Y a b c d) (x: (Du V).El s) (hx: X.contains x) :
    Y.contains (L.answer a b c d x):= by
  let f:= (Choir V).byMap (Bell V) L.matrix
  let R:= f.image (lines X Y a b c d)
  have strike {s} {x y: (Du V).El s} (hx: X.contains x) (hy: Y.contains y)
      (i j k l: V.El s) :
      R.contains (f ((x.pair y).pair (((i.pair (a i)).pair (j.pair (b j))).pair
        ((k.pair (c k)).pair (l.pair (d l)))))) :=
    f.mem_image_of_mem (by simp [lines,hx,hy])
  have dR: R.dim ≤ 4*V.dim+Y.dim:= by
    rw [Sub.dim_zone,show R.zone = _ from zone_byMap_image ..]
    exact h
  have dom: R.dom = ⊤ := by
    rw [eq_top_iff]
    intro t z _
    have hz:= strike X.zero_mem Y.zero_mem z.fst.fst z.fst.snd
      (z.snd.fst + V.byMap V L.ac (a z.fst.fst)) (z.snd.snd + b z.fst.snd)
    rw [hit] at hz
    simp only [El.fst_pair,El.snd_pair,Hom.apply_zero,sub_zero,zero_add,add_sub_cancel_right,
      El.eta] at hz
    exact Sub.mem_dom.mpr ⟨_,hz⟩
  have vert: Y = R.vert:= by
    apply Sub.eq_of_le_of_dim_ge
    · intro t y hy
      rw [Sub.mem_vert]
      have hy:= strike X.zero_mem hy 0 0 0 0
      rw [hit] at hy
      simpa [response] using hy
    · have hd: R.dom.dim = 4*V.dim:= by rw [dom]; simp [Du]; ring
      linarith only [dR,hd,R.dim_vert_add_dom]
  rw [vert,Sub.mem_vert]
  let i:= (Du V).byMap V L.ua x
  let j:= (Du V).byMap V L.ub x
  have he:= strike hx Y.zero_mem i j ((Du V).byMap V L.uc x + V.byMap V L.ac (a i)) (b j)
  rw [hit] at he
  simpa [answer,i,j] using he
end Chime
end OAI.NumberTheory.EllipticRank.Arrow
end
end
-- OAI.NumberTheory.EllipticRank.Arrow.Legato
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G: Scale} {kx: HX.Sig G} {C: HX G kx} {X Y Z T: C.Obj}
variable {f: HX.Hom X Y} {g: HX.Hom Y Z} {r: HX.Hom Z T}
variable {a: HX.Hom X X} {b: HX.Hom Y Y} {c: HX.Hom Z Z} {d: HX.Hom T T}
def Links (f: HX.Hom X Y) (a: HX.Hom X X) (b: HX.Hom Y Y) := f.comp a = b.comp f
namespace Links
theorem app (h: f.Links a b) {s} (x: X.El s) : f (a x) = b (f x) := by
  simpa using Hom.congr h x
theorem comp (h: g.Links b c) (k: f.Links a b) : (g.comp f).Links a c:= by
  unfold Links; apply Hom.ext;intro x; simp [h.app,k.app]
theorem of_comp_mono (h: g.Links b c) (hg: g.Injective)
    (k: (g.comp f).Links a c) : f.Links a b:= by
  unfold Links; apply Hom.ext;intro x
  apply hg
  simpa [h.app] using k.app x
theorem prod (h: f.Links a b) (k: r.Links c d) :
    (f.prod r).Links (a.prod c) (b.prod d) := by
  unfold Links; apply Hom.ext;intro x <;> simp [h.app,k.app]
theorem image (h: f.Links a b) {U: X.Sub} (k: a.image U ≤ U) :
    b.image (f.image U) ≤ f.image U:= by
  rw [← Hom.image_comp,← h,Hom.image_comp]
  exact f.image_mono k
theorem preimage (h: f.Links a b) {U: Y.Sub} (k: b.image U ≤ U) :
    a.image (f.preimage U) ≤ f.preimage U:= by
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_preimage,h.app]
  exact k (b.mem_image_of_mem (Hom.mem_preimage.mp hx))
theorem graph (h: f.Links a b) :
    (a.prod b).image f.graph ≤ f.graph:= by
  rw [Hom.image_le_iff]
  simp [El.forall_pair,h.app]
theorem of_graph (h: (a.prod b).image f.graph ≤ f.graph) : f.Links a b:= by
  unfold Links; apply Hom.ext;intro x
  simpa using (image_le_iff.mp h (show f.graph.contains (x.pair (f x)) by simp))
theorem epi_graph (h: f.Links a b) (hf: f.Surjective) :
    (f.prod f).image a.graph = b.graph:= by
  apply Sub.ext;intro t; simp [El.exists_pair,mem_image,h.app,El.ext_iff]
  constructor
  · rintro ⟨x,e,k⟩; rwa [← e]
  · intro k; obtain ⟨x,e⟩ := hf t.fst; exact ⟨x,e,e ▸ k⟩
end Links
theorem byMap_prod [X.Whole] [Y.Whole] [Z.Whole] [T.Whole]
    (i: kx.Arr X.wire Y.wire) (j: kx.Arr Z.wire T.wire) :
    (Obj.prod X Z).byMap (Obj.prod Y T) (i.prod j) = (X.byMap Y i).prod (Z.byMap T j) := by
  apply Hom.ext; intro x; apply El.raw_inj.mp; simp
variable {w: ∀ {A},C.Zone A → G.R}
theorem Links.weight_epi [X.Whole] [Y.Whole] {i: kx.Arr X.wire Y.wire}
    (h: (X.byMap Y i).Links a b) (hf: (X.byMap Y i).Surjective)
    (hw: IsWeight (@w)) :
    w b.graph.zone ≤ w a.graph.zone:= by
  rw [← h.epi_graph hf,← byMap_prod,zone_byMap_image]
  exact hw.image_le ..
theorem weight_byMap [X.Whole] [Y.Whole] (i: kx.Arr X.wire Y.wire) (hw: IsWeight (@w)) :
    w (X.byMap Y i).graph.zone ≤ w X.num:= by
  let g:= X.byMap (Obj.prod X Y) ((Knobs.id _).pair i)
  have e: g = (Hom.id _).pair (X.byMap Y i) := by
    apply Hom.ext; intro; apply El.raw_inj.mp; simp [g]
  have t: g.image ⊤ = (X.byMap Y i).graph:= by
    rw [e]; apply Sub.ext;intro x; rw [mem_image]; simp [El.ext_iff]
  rw [← t,zone_byMap_image]
  exact hw.image_le ..
end OAI.NumberTheory.RankCircuits.HX.Hom
end
end
-- OAI.NumberTheory.EllipticRank.Dense.GridOps
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX NumberField
open scoped Classical
namespace Kit
variable {K L: Type} [Field K] [NumberField K] [Fintype L]
  (k: Kit K)
def table (A: Matrix L L K) : Matrix (L × Arch K) (L × Arch K) ℤ :=
  LinearMap.toMatrix' <| ((((k.coord L).toAddMonoidHom.comp (Track.act A)).comp
    (k.coord L).symm.toAddMonoidHom)).toIntLinearMap
theorem table_coord (A: Matrix L L K) (x) :
    (k.table A).mulVec (k.coord L x) = k.coord L (Track.act A x) := by
  rw [table,LinearMap.toMatrix'_mulVec]
  change k.coord L (Track.act A ((k.coord L).symm _)) = _
  rw [AddEquiv.symm_apply_apply]
theorem table_eq {M} {A: Matrix L L K} (h :
    ∀ x,Matrix.mulVec M (k.coord L x) = k.coord L (Track.act A x)) :
    k.table A = M:= by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩ := (k.coord L).surjective v
  rw [h,table_coord]
theorem table_one: k.table (1: Matrix L L K) = 1:= by
  apply k.table_eq
  intro x
  rw [Matrix.one_mulVec]
  congr
  funext i
  apply Subtype.ext
  have t:= Track.coe_act integral_one x
  rw [Matrix.one_mulVec] at t
  exact congrFun t.symm i
theorem table_add {A B: Matrix L L K} (ha: Integral A) (hb: Integral B) :
    k.table (A+B) = k.table A + k.table B:= by
  apply k.table_eq
  intro x
  rw [Matrix.add_mulVec,table_coord,table_coord,← map_add]
  apply congrArg
  funext i
  apply Subtype.ext
  have t:= Track.coe_act (ha.add hb) x
  rw [Matrix.add_mulVec,← Track.coe_act ha,← Track.coe_act hb] at t
  exact congrFun t.symm i
theorem table_mul {A B: Matrix L L K} (ha: Integral A) (hb: Integral B) :
    k.table (A*B) = k.table A * k.table B:= by
  apply k.table_eq
  intro x
  rw [←Matrix.mulVec_mulVec,table_coord,table_coord]
  apply congrArg
  funext i
  apply Subtype.ext
  have t:= Track.coe_act (ha.mul hb) x
  rw [←Matrix.mulVec_mulVec,← Track.coe_act hb,← Track.coe_act ha] at t
  exact congrFun t.symm i
theorem table_nat {m: ℕ} :
    k.table ((m: K) • (1: Matrix L L K)) = m • (1: Matrix _ _ ℤ) := by
  apply k.table_eq
  intro x
  rw [Matrix.smul_mulVec,Matrix.one_mulVec,← map_nsmul]
  apply congrArg
  funext i
  apply Subtype.ext
  have t:= Track.coe_act (integral_one.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec,Matrix.one_mulVec] at t
  refine Eq.trans ?_ (congrFun t.symm i)
  simp
  change (algebraMap (𝓞 K) K) (m * x i) = _
  rw [map_mul,map_natCast]
private theorem prod24 {A B:Matrix L L K} (v:Fintype (L × Arch K)) (ha:Integral A) (hb:Integral B):
    k.table (A*B) = (letI:=v;k.table A*k.table B):=by
  obtain rfl:=Subsingleton.elim v (instFintypeProd L (Arch K))
  exact k.table_mul ha hb
end Kit
namespace Params
variable (z: Params)
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.ShelfModel Filter NF
private structure Gc24 (z:Params) (j:Stage) where
  K:Sample → StationField
  L:Sample → Type
  k:∀ i,Kit (K i).K
  a:Rep j z.k K
  b:Rep j z.L L
  c:Rep j z.kit k
  e:∀ i,Finite (L i)
variable {z} {j:Stage}
private theorem gc24 (z:Params):∃ j,Nonempty (Gc24 z j):=by
  obtain ⟨j,K,L,a,b⟩:=pair_rep_hy z.k z.L
  obtain ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite b).mp z.finite.out)
  obtain ⟨s,k,c⟩:=(rep_kits (a.reidx r)).exists_rep z.kit
  exact ⟨_,⟨⟨_,_,k,(a.reidx r).reidx s,(b.reidx r).reidx s,c,fun i => e (s i)⟩⟩⟩
private def Gc24.pull (q:Gc24 z j) (r:Reidx j):Gc24 z r.stage:=
  ⟨_,_,_,q.a.reidx r,q.b.reidx r,q.c.reidx r,fun i => q.e (r i)⟩
private abbrev Gc24.D (q:Gc24 z j) (i:Sample):=q.L i × Arch (q.K i).K
private abbrev Gc24.M (q:Gc24 z j) (i:Sample):=Matrix (q.L i) (q.L i) (q.K i).K
private abbrev Gc24.F (q:Gc24 z j) (i:Sample):=Matrix (q.D i) (q.D i) ℤ
private theorem Gc24.coord (q:Gc24 z j):Rep j z.coords q.D:=rep_prod q.b (rep_arch q.a)
private theorem Gc24.grid (q:Gc24 z j):Rep j z.intGrid q.F:=rep_gridAt q.coord
private theorem Gc24.mat (q:Gc24 z j):Rep j z.mat q.M:=rep_mat q.a q.b q.b
variable (z)
def table (A:z.mat):z.intGrid:=
  read _ (fun η => Matrix (η.1.1.1.2 × Arch η.1.1.1.1.2.K) (η.1.1.1.2 × Arch η.1.1.1.1.2.K) ℤ)
    (fun η => letI:=@Fintype.ofFinite _ η.2;η.1.1.2.table η.1.2)
    (assumeProof _ (fun η => Finite η.1.1.2) _
      (push _ (fun η => Matrix η.1.2 η.1.2 η.1.1.2.K) _
        (push _ (fun η => Kit η.1.2.K) _ (push _ (fun _ => Type) _
          (push _ (fun _ => StationField) _ empty z.k) z.L) z.kit) A) z.finite.out) _ (by
      obtain ⟨j,⟨q⟩⟩:=gc24 z
      obtain ⟨r,X,h⟩:=q.mat.exists_rep A
      let p:=q.pull r
      exact Prog.fits _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact p.e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.a) p.b) p.c) h)) p.grid)
variable {z}
private theorem Gc24.tab (q:Gc24 z j) {A:z.mat} {X:∀ i,q.M i} (h:Rep j A X):
    Rep j (z.table A) (fun i => letI:=@Fintype.ofFinite _ (q.e i);(q.k i).table (X i)):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact q.e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) h))
private theorem Gc24.one (q:Gc24 z j):Rep j (1:z.intGrid) (fun i => (1:q.F i)):=by
  have e (a b:∀ i,DecidableEq (q.D i)):a=b:=Subsingleton.elim _ _
  let d:=fun i => (inferInstance:DecidableEq (q.D i))
  have a:Rep j (1:z.intGrid) (fun i => letI:=Classical.typeDecidableEq (q.D i);(1:q.F i)):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord)
  rw [show (fun i => letI:=Classical.typeDecidableEq (q.D i);(1:q.F i)) =
      (fun i => letI:=d i;(1:q.F i)) from
    congrArg (fun b:∀ i,DecidableEq (q.D i) => fun i => letI:=b i;(1:q.F i))
      (e (fun i => Classical.typeDecidableEq (q.D i)) d)] at a
  exact a
private theorem Gc24.add (q:Gc24 z j) {A B:z.intGrid} {X Y:∀ i,q.F i}
    (h:Rep j A X) (l:Rep j B Y):Rep j (A+B) (fun i => X i+Y i):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) h) l)
private theorem Gc24.mul (q:Gc24 z j) {A B:z.intGrid} {X Y:∀ i,q.F i}
    (h:Rep j A X) (l:Rep j B Y) (e:∀ i,Finite (q.D i)):
    Rep j (A*B) (fun i => letI:=@Fintype.ofFinite _ (e i);X i*Y i):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) h) l))
private theorem Gc24.scale (q:Gc24 z j) {A:z.intGrid} {X:∀ i,q.F i} {n:Hy ℕ} {m:Sample → ℕ}
    (l:Rep j n m) (h:Rep j A X):Rep j (n • A) (fun i => m i • X i):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) l) h)
variable (z)
theorem represents_iff {M A} : z.Represents M A ↔ z.OK A ∧ z.table A = M:=by
  obtain ⟨j,⟨p⟩⟩:=gc24 z
  obtain ⟨r,U,h⟩:=p.grid.exists_rep M
  obtain ⟨t,X,g⟩:=(p.pull r).mat.exists_rep A
  let q:=(p.pull r).pull t
  have l:=h.reidx t
  unfold Represents
  apply and_congr_right;intro _
  rw [(q.tab g).eq_iff l]
  refine Iff.trans (tr_readProp _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact q.e) (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.a) q.b) q.c) l) g))) ?_
  apply eventually_congr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  exact ⟨Kit.table_eq _,fun h => by rw [←h];exact Kit.table_coord _ _⟩
theorem table_one:z.table 1=1:=by
  obtain ⟨j,⟨q⟩⟩:=gc24 z
  apply ((q.tab (rep_matrixOne q.a q.b)).eq_iff q.one).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  exact Kit.table_one _
theorem table_add {A B} (ha:z.OK A) (hb:z.OK B):
    z.table (A+B)=z.table A+z.table B:=by
  obtain ⟨j,⟨p⟩⟩:=gc24 z
  obtain ⟨r,U,h⟩:=p.mat.exists_rep A
  obtain ⟨t,X,g⟩:=(p.pull r).mat.exists_rep B
  let q:=(p.pull r).pull t
  have l:=h.reidx t
  have e:∀ i,Finite (q.D i):=fun i => by letI:=q.e i;unfold Gc24.D;infer_instance
  apply ((q.tab (rep_matrixAdd q.a q.b q.b l g)).eq_iff
    (q.add (q.tab l) (q.tab g))).mpr
  filter_upwards [(rep_OK q.a q.b q.b l).mp ha,(rep_OK q.a q.b q.b g).mp hb] with i u v
  letI:=@Fintype.ofFinite _ (q.e i)
  exact Kit.table_add _ u v
theorem table_mul {A B} (ha:z.OK A) (hb:z.OK B):
    z.table (A*B)=z.table A*z.table B:=by
  obtain ⟨j,⟨p⟩⟩:=gc24 z
  obtain ⟨r,U,h⟩:=p.mat.exists_rep A
  obtain ⟨t,X,g⟩:=(p.pull r).mat.exists_rep B
  let q:=(p.pull r).pull t
  have l:=h.reidx t
  have e:∀ i,Finite (q.D i):=fun i => by letI:=q.e i;unfold Gc24.D;infer_instance
  apply ((q.tab (rep_mmul q.a q.b q.b q.b l g z.finite.out q.e)).eq_iff
    (q.mul (q.tab l) (q.tab g) e)).mpr
  filter_upwards [(rep_OK q.a q.b q.b l).mp ha,(rep_OK q.a q.b q.b g).mp hb] with i u v
  letI:=@Fintype.ofFinite _ (q.e i)
  exact Kit.prod24 (q.k i) (@Fintype.ofFinite _ (e i)) u v
theorem table_natMat (d:fixed ℕ):z.table (z.natMat d)=d • (1:z.intGrid):=by
  obtain ⟨j,⟨p⟩⟩:=gc24 z
  obtain ⟨r,D,h⟩:=(rep_std j ℕ).exists_rep d
  let q:=p.pull r
  apply ((q.tab (rep_matrixSMul q.a q.b q.b (rep_nn q.a h) (rep_matrixOne q.a q.b))).eq_iff
    (q.scale h q.one)).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (q.e i)
  exact Kit.table_nat _
end Params
namespace GridMotor
open Params Filter NSA.ShelfModel
variable {z: Chassis} (g: GridMotor z)
theorem legal_slide: Legal g.slide:= legal_fun fun W _ h => g.legal_strut.map
  (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto z.coords W)) h) (legal_auto (1:z.intGrid) W)))
theorem strut_table {A} (ha: z.OK A) : g.strut (z.table A) = z.track A :=
  g.strut_track (z.represents_iff.mpr ⟨ha,rfl⟩)
theorem slide_track (d: (fixed ℕ)) : g.slide d = z.track (z.natMat d) := by
  rw [← g.strut_table (z.ok_natMat d),z.table_natMat]
  rfl
variable {j:Stage}
private theorem z24 (q:Gc24 z.toParams j) : Rep j (0:z.intGrid) (fun i => (0:q.F i)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord)
private theorem s24 (q:Gc24 z.toParams j) {M N:z.intGrid} {A B:∀ i,q.F i}
    (h:Rep j M A) (l:Rep j N B):Rep j (M-N) (fun i => A i-B i):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty q.coord) h) l)
theorem strut_zero: g.strut 0 = 0:= by
  have h:=g.strut_add 0 0
  have t:(0:z.intGrid)+0=0:=by
    obtain ⟨j,⟨q⟩⟩:=gc24 z.toParams
    have p:=z24 (z:=z) q
    apply ((q.add p p).eq_iff p).mpr
    filter_upwards with i
    exact add_zero _
  rw [t] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
theorem strut_sub (M N):g.strut (M-N)=g.strut M-g.strut N:=by
  rw [eq_sub_iff_add_eq,←g.strut_add]
  congr 1
  obtain ⟨j,⟨p⟩⟩:=gc24 z.toParams
  obtain ⟨r,X,h⟩:=p.grid.exists_rep M
  obtain ⟨t,Y,l⟩:=(p.pull r).grid.exists_rep N
  let q:=(p.pull r).pull t
  apply ((q.add (s24 (z:=z) q (h.reidx t) l) l).eq_iff (h.reidx t)).mpr
  filter_upwards with i
  exact sub_add_cancel ..
private theorem scRaw24 {L:Type} [Fintype L] [DecidableEq L] (d:ℕ) (M:Matrix L L ℤ):
    d • M = (d • (1:Matrix L L ℤ))*M ∧ d • M = M*(d • (1:Matrix L L ℤ)):=by
  constructor
  · rw [Matrix.smul_mul,Matrix.one_mul]
  · rw [Matrix.mul_smul,Matrix.mul_one]
private theorem sc24 (d:fixed ℕ) (M:z.intGrid):
    d • M = (d • (1:z.intGrid))*M ∧ d • M = M*(d • (1:z.intGrid)):=by
  obtain ⟨j,⟨p⟩⟩:=gc24 z.toParams
  obtain ⟨r,D,h⟩:=(rep_std j ℕ).exists_rep d
  obtain ⟨t,Y,l⟩:=(p.pull r).grid.exists_rep M
  let q:=(p.pull r).pull t
  have e:∀ i,Finite (q.D i):=fun i => by letI:=q.e i;unfold Gc24.D;infer_instance
  have u:=q.scale (h.reidx t) l
  have v:=q.scale (h.reidx t) q.one
  apply (tr_and _ _ _ _ (u.eq_iff (q.mul v l e)) (u.eq_iff (q.mul l v e))).mpr
  filter_upwards with i
  letI:=@Fintype.ofFinite _ (e i)
  exact scRaw24 (L:=q.D i) (D (t i)) (Y i)
theorem strut_smul (d: fixed ℕ) (M) :
    g.strut (d • M) = (g.slide d).comp (g.strut M) := by
  rw [slide,←g.strut_mul,(sc24 (z:=z) d M).1]
theorem strut_smul' (d: fixed ℕ) (M) :
    g.strut (d • M) = (g.strut M).comp (g.slide d) := by
  rw [slide,←g.strut_mul,(sc24 (z:=z) d M).2]
end GridMotor
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.HX.Biprod
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp.UnionObj
open NSA NSA.ShelfModel
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {I J: Obj.{0}}
def onLeft (z: UnionObj I J) : Prop:= (readProp _ (fun η => η.2.isLeft = true) (push _ (fun η => η.1.2 ⊕ η.2) _ (push _ (fun _ => Type) _ (push _ (fun _ => Type) _ empty I) J) z))
private theorem hu24 {j:Stage} {X Y:Sample → Type} (u:Rep j I X) (v:Rep j J Y):
    Rep j (UnionObj I J) (fun i => X i ⊕ Y i):=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty u) v)
private theorem on24 {j:Stage} {X Y:Sample → Type} {z:UnionObj I J} {Z:∀ i,X i ⊕ Y i}
    (u:Rep j I X) (v:Rep j J Y) (w:Rep j z Z):
    Tr j (onLeft z) (fun i => (Z i).isLeft=true):=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty u) v) w)
def getLeft (z: UnionObj I J) (h: onLeft z) : I:= (wdRead (wdProof (wdPush (wdPush (wdPush wdBase (fun _ => Type) I (fun j _ _ => rep_std j Type)) (fun _ => Type) J (fun j _ _ => rep_std j Type)) (fun η => η.1.2 ⊕ η.2) z (fun _ _ h => hu24 h.1.2 h.2)) (fun η => η.2.isLeft = true) h (fun _ _ h => on24 h.1.1.2 h.1.2 h.2)) (fun η => η.1.1.1.2) (fun η => η.1.2.getLeft η.2) (fun _ _ h => h.1.1.2))
def rightOf {α β: Type} (z: α ⊕ β) (h: z.isLeft ≠ true) : β :=
  z.getRight (by cases z <;> simp_all)
def getRight (z: UnionObj I J) (h: ¬ onLeft z) : J :=
  (wdRead (wdProof (wdPush (wdPush (wdPush wdBase (fun _ => Type) I (fun j _ _ => rep_std j Type)) (fun _ => Type) J (fun j _ _ => rep_std j Type)) (fun η => η.1.2 ⊕ η.2) z (fun _ _ h => hu24 h.1.2 h.2)) (fun η => η.2.isLeft ≠ true) h (fun _ _ h => tr_not _ _ (on24 h.1.1.2 h.1.2 h.2))) (fun η => η.1.1.2) (fun η => rightOf η.1.2 η.2) (fun _ _ h => h.1.2))
open Classical in
def fork {α: Type*} (l: I → α) (r: J → α) (z: UnionObj I J) : α :=
  if h: onLeft z then l (getLeft z h) else r (getRight z h)
set_option maxHeartbeats 310000 in
@[simp] theorem fork_left {α: Type*} (l: I → α) (r: J → α) (i: I) :
    fork l r (left i) = l i:= by
  have h: onLeft (left (J:= J) i) := by refine (ask (ad (ad (ad start I) J) i) _).use ?_; rintro ⟨⟨⟨_,I⟩,J⟩,i⟩; rfl
  have e:getLeft _ h=i:=by
    obtain ⟨d,U,V,b,c⟩:=pair_rep_hy I J
    obtain ⟨r,X,a⟩:=b.exists_rep i
    have u:=b.reidx r
    have v:=c.reidx r
    have w:Rep r.stage (left (J:=J) i)
        (fun k => (Sum.inl (X k):U (r k) ⊕ V (r k))):=
      rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty u) v) a)
    have b:=models_push _ (fun η => η.1.2 ⊕ η.2) _ _ _ _ _
      (models_push _ (fun _ => Type) _ _ J _ _ (models_push _ (fun _ => Type) _ _ I _ _ models_empty u) v) w
    have d:=models_assumeProof _ (fun η => η.2.isLeft = true) _ _ h _ (fun _ => rfl) b
    have m:Rep r.stage (getLeft _ h) X:=by
      unfold getLeft wdRead wdProof wdPush wdBase
      exact rep_read _ _ _ _ _ _ _ d
    exact m.unique a
  rw [fork,dite_eq_left h,e]
set_option maxHeartbeats 310000 in
@[simp] theorem fork_right {α: Type*} (l: I → α) (r: J → α) (j: J) :
    fork l r (right j) = r j:= by
  have h: ¬onLeft (right (I:= I) j) := by refine (ask (ad (ad (ad start I) J) j) _).use ?_; rintro ⟨⟨⟨_,I⟩,J⟩,j⟩; exact Bool.false_ne_true
  have e:getRight _ h=j:=by
    obtain ⟨d,U,V,b,c⟩:=pair_rep_hy I J
    obtain ⟨r,X,a⟩:=c.exists_rep j
    have u:=b.reidx r
    have v:=c.reidx r
    have w:Rep r.stage (right (I:=I) j)
        (fun k => (Sum.inr (X k):U (r k) ⊕ V (r k))):=
      rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty u) v) a)
    have b:=models_push _ (fun η => η.1.2 ⊕ η.2) _ _ _ _ _
      (models_push _ (fun _ => Type) _ _ J _ _ (models_push _ (fun _ => Type) _ _ I _ _ models_empty u) v) w
    have d:=models_assumeProof _ (fun η => η.2.isLeft ≠ true) _ _ h _ (fun _ => Bool.false_ne_true) b
    have m:Rep r.stage (getRight _ h) X:=by
      unfold getRight wdRead wdProof wdPush wdBase
      exact rep_read _ _ _ _ _ _ _ d
    exact m.unique a
  rw [fork,dite_eq_right h,e]
set_option maxHeartbeats 310000 in
theorem plot_fork {T: Probe} {I J: T → Obj.{0}} {α: T → Type*} {S: Space}
    [∀ t,Law (α t) S]
    {l: ∀ t,I t → α t} {r: ∀ t,J t → α t}
    (hI: Plot I) (hJ: Plot J) (hl: Plot l) (hr: Plot r) :
    Plot (fun t => fork (l t) (r t)) :=by
  apply plot_fun;intro W s z a
  have u:=plot_push _ (fun η => η.1.2 ⊕ η.2)
    (plot_push _ (fun _ => Type) (plot_push _ (fun _ => Type) (legal_auto empty W)
      (hI.reindex s)) (hJ.reindex s)) a
  classical
  unfold fork
  apply plot_dite
  · exact plot_readProp _ _ u
  · apply plot_fun;intro V t h _
    apply ((hl.reindex s).reindex t).app
    unfold getLeft wdRead wdProof wdPush wdBase
    have b:=plot_assumeProof _ (fun η => η.2.isLeft = true) (x:=h) (u.reindex t)
    exact plot_read _ _ _ b
  · apply plot_fun;intro V t h _
    apply ((hr.reindex s).reindex t).app
    unfold getRight wdRead wdProof wdPush wdBase
    have b:=plot_assumeProof _ (fun η => η.2.isLeft ≠ true) (x:=h) (u.reindex t)
    exact plot_read _ _ _ b
end OAI.NumberTheory.RankCircuits.Harp.UnionObj
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {kx: Sig G} {C: HX G kx} {s: Obs G} {I J K: NSA.Obj.{0}}
open Harp
namespace Obj
private theorem lk24 {α β:Type*} {A B:Space} [Law α A] [Law β B] [AllLegal β] (b:β):
    Legal (fun _:α => b):=legal_fun fun W _ _ => legal_auto b W
private theorem ev24 [G.Small I] {A:I → C.Obj} (p:Legal A):Legal (Hom.eval A):=
  ((Hom.legal_eval.app (legal_auto I)).app (fun _ => plot_proof fun _ => (inferInstance:G.Small I))).app p
private theorem cu24 {X Y Z:C.Obj} {f:I → Hom Y Z} {g:I → Hom X Y}
    (a:Legal f) (b:Legal g):Legal (fun i => (f i).comp (g i)):=
  legal_fun fun W _ h => (((((Hom.legal_comp W).app (legal_auto X W)).app (legal_auto Y W)).app
    (legal_auto Z W)).app (a.map h)).app (b.map h)
private theorem ul24 [G.Small I] [G.Small J] (X:C.Obj) :
    Legal (fun i:I => Hom.eval (fun _:UnionObj I J => X) (UnionObj.left i)):=
  legal_fun fun W _ h => (ev24 (lk24 X)).map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto J W)) h))
private theorem ur24 [G.Small I] [G.Small J] (X:C.Obj) :
    Legal (fun j:J => Hom.eval (fun _:UnionObj I J => X) (UnionObj.right j)):=
  legal_fun fun W _ h => (ev24 (lk24 X)).map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto I W)) (legal_auto J W)) h))
private theorem uf24 [G.Small I] [G.Small J] (X:C.Obj) :
    Legal (UnionObj.fork
      (fun i:I => (Hom.eval (fun _ => X) i).comp (Hom.fst (X.pow I) (X.pow J)))
      (fun j:J => (Hom.eval (fun _ => X) j).comp (Hom.snd (X.pow I) (X.pow J)))):=
  fun W => UnionObj.plot_fork (legal_auto I W) (legal_auto J W)
    (cu24 (ev24 (lk24 X)) (lk24 _) W) (cu24 (ev24 (lk24 X)) (lk24 _) W)
def powSum (X: C.Obj) (I J: NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Iso (X.pow (UnionObj I J)) (Obj.prod (X.pow I) (X.pow J)) where
  hom:= Hom.pair (Hom.pi fun i => Hom.eval _ (UnionObj.left i)) (Hom.pi fun j => Hom.eval _ (UnionObj.right j))
  bijective:= Hom.bijective_of_inverse (Hom.pi (UnionObj.fork
      (fun i => (Hom.eval _ i).comp (Hom.fst _ _))
      (fun j => (Hom.eval _ j).comp (Hom.snd _ _)))) (by
      intro x
      apply El.pi_ext;intro z
      rw [Hom.eval_pi (lk24 X) (uf24 X)]
      rcases UnionObj.cases z with (⟨i,rfl⟩ | ⟨j,rfl⟩) <;> simp (disch:=first | exact lk24 _ | exact ul24 _ | exact ur24 _ | exact uf24 _)) (by
      intro x
      apply El.ext <;> apply El.pi_ext <;> simp (disch:=first | exact lk24 _ | exact ul24 _ | exact ur24 _ | exact uf24 _))
private theorem iso24 {W:Probe} {X Y:W → C.Obj} {f:∀ t,Iso (X t) (Y t)}
    (h:Plot (fun t => (f t).hom)):Plot f:=h
theorem legal_powSum: Legal (@powSum G kx C) := by
  refine legal_fun fun _ X a => plot_fun fun _ r I b => plot_fun fun _ s J c =>
    plot_fun fun _ t m d => plot_fun fun W u n e => ?_
  let L:=fun v => I (s (t (u v)))
  let R:=fun v => J (t (u v))
  have p:∀ v,G.Small (L v):=fun v => m (u v)
  have q:∀ v,G.Small (R v):=n
  have x:=(((a.reindex r).reindex s).reindex t).reindex u
  have i:Plot L:=((b.reindex s).reindex t).reindex u
  have j:Plot R:=(c.reindex t).reindex u
  have v:Plot (fun v => UnionObj (L v) (R v)):=plot_readType _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) i) j)
  have w:=plot_proof fun v => (inferInstance:G.Small (UnionObj (L v) (R v)))
  have y:=((legal_pow.map x).app v).app w
  have k:Plot (fun v => fun _:UnionObj (L v) (R v) => X (r (s (t (u v))))) :=
    plot_fun fun _ z _ _ => x.reindex z
  have h:=((Hom.legal_eval.map v).app w).app k
  apply iso24
  refine ((((Hom.legal_pair.map y).app (((legal_pow.map x).app i).app (d.reindex u))).app
    (((legal_pow.map x).app j).app e)).app ?_).app ?_
  · refine ((((Hom.legal_pi.map i).app (d.reindex u)).app y).app
      (plot_fun fun _ z _ _ => x.reindex z)).app ?_
    exact plot_fun fun F z _ k => (h.reindex z).app (plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (plot_push _ _ (legal_auto empty F) (i.reindex z)) (j.reindex z)) k))
  · refine ((((Hom.legal_pi.map j).app e).app y).app
      (plot_fun fun _ z _ _ => x.reindex z)).app ?_
    exact plot_fun fun F z _ k => (h.reindex z).app (plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (plot_push _ _ (legal_auto empty F) (i.reindex z)) (j.reindex z)) k))

section
variable [G.Small I] [G.Small J] {X: C.Obj}
@[simp] theorem powSum_left (x: (X.pow (UnionObj I J)).El s) (i: I) :
    ((X.powSum I J) x).fst.eval i = x.eval (UnionObj.left i) := by
  simp (disch:=first | exact lk24 _ | exact ul24 _ | exact ur24 _ | exact uf24 _) [powSum]
@[simp] theorem powSum_right (x: (X.pow (UnionObj I J)).El s) (j: J) :
    ((X.powSum I J) x).snd.eval j = x.eval (UnionObj.right j) := by
  simp (disch:=first | exact lk24 _ | exact ul24 _ | exact ur24 _ | exact uf24 _) [powSum]
@[simp] theorem powSum_symm_left (x: (Obj.prod (X.pow I) (X.pow J)).El s) (i: I) :
    ((X.powSum I J).symm x).eval (UnionObj.left i) = x.fst.eval i:= by
  rw [← powSum_left,Iso.apply_symm_apply]
@[simp] theorem powSum_symm_right (x: (Obj.prod (X.pow I) (X.pow J)).El s) (j: J) :
    ((X.powSum I J).symm x).eval (UnionObj.right j) = x.snd.eval j:= by
  rw [← powSum_right,Iso.apply_symm_apply]
end
private theorem pl24 [G.Small I] [G.Small J] (X:C.Obj) (i:I) :
    Legal (fun j:J => Hom.eval (fun _:ProdObj I J => X) (ipair i j)):=
  legal_fun fun W _ a => (ev24 (lk24 X)).map ((legal_ipair.map (legal_auto i W)).app a)
private theorem pr24 [G.Small I] [G.Small J] (X:C.Obj):
    Legal (fun z:ProdObj I J => (Hom.eval (fun _:J => X) (isnd z)).comp
      (Hom.eval (fun _:I => X.pow J) (ifst z))):=
  cu24 (legal_fun fun _ _ h => (ev24 (lk24 X)).map (legal_isnd.map h))
    (legal_fun fun _ _ h => (ev24 (lk24 (X.pow J))).map (legal_ifst.map h))
private theorem pp24 [G.Small I] [G.Small J] (X:C.Obj):
    Legal (fun i:I => Hom.pi fun j:J => Hom.eval (fun _:ProdObj I J => X) (ipair i j)):=
  legal_fun fun W _ h =>
    ((((Hom.legal_pi.map (legal_auto J W)).app (plot_proof fun _ => (inferInstance:G.Small J))).app
      (legal_auto (X.pow (ProdObj I J)) W)).app (lk24 X W)).app
        (plot_fun fun _ r _ k => (ev24 (lk24 X)).map ((legal_ipair.map (h.reindex r)).app k))
def powProd (X: C.Obj) (I J: NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Iso (X.pow (ProdObj I J)) ((X.pow J).pow I) where
  hom:= Hom.pi fun i => Hom.pi fun j => Hom.eval _ (ipair i j)
  bijective:= Hom.bijective_of_inverse
    (Hom.pi fun z => (Hom.eval (fun _: J => X) (isnd z)).comp (Hom.eval (fun _: I => X.pow J) (ifst z)))
    (by intro;apply El.pi_ext;intro;simp (disch:=first | exact lk24 _ | exact pl24 _ _ | exact pr24 _ | exact pp24 _))
    (by intro;apply El.pi_ext;intro;apply El.pi_ext;intro;simp (disch:=first | exact lk24 _ | exact pl24 _ _ | exact pr24 _ | exact pp24 _))
private theorem zpowProd {W:Probe} {X:W → C.Obj} {L R:W → NSA.Obj.{0}}
    [p:∀ v,G.Small (L v)] [q:∀ v,G.Small (R v)] (x:Plot X) (i:Plot L) (j:Plot R):
    Plot (fun v => powProd (X v) (L v) (R v)):=by
  have u:=plot_proof p
  have e:=plot_proof q
  have v:Plot (fun v => ProdObj (L v) (R v)):=plot_readType _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) i) j)
  have w:=plot_proof fun v => (inferInstance:G.Small (ProdObj (L v) (R v)))
  have y:=((legal_pow.map x).app v).app w
  have k:Plot (fun v => fun _:ProdObj (L v) (R v) => X v) :=
    plot_fun fun _ z _ _ => x.reindex z
  have h:=((Hom.legal_eval.map v).app w).app k
  apply iso24
  have g:=((legal_pow.map x).app j).app e
  refine ((((Hom.legal_pi.map i).app u).app y).app
    (plot_fun fun _ z _ _ => g.reindex z)).app ?_
  refine plot_fun fun W r _ a => ((((Hom.legal_pi.map (j.reindex r)).app (e.reindex r)).app
    (y.reindex r)).app (plot_fun fun _ s _ _ => (x.reindex r).reindex s)).app ?_
  exact plot_fun fun W s _ b => ((h.reindex r).reindex s).app (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    ((i.reindex r).reindex s)) ((j.reindex r).reindex s)) (a.reindex s)) b))
theorem legal_powProd: Legal (@powProd G kx C) := by
  refine legal_fun fun _ X a => plot_fun fun _ r I b => plot_fun fun _ s J c =>
    plot_fun fun _ t m d => plot_fun fun W u n e => ?_
  exact zpowProd (p:=fun v => m (u v)) (q:=n)
    ((((a.reindex r).reindex s).reindex t).reindex u)
    (((b.reindex s).reindex t).reindex u) ((c.reindex t).reindex u)
section
variable [G.Small I] [G.Small J] {X: C.Obj}
@[simp] theorem powProd_eval (x: (X.pow (ProdObj I J)).El s) (i: I) (j: J) :
    (((X.powProd I J) x).eval i).eval j = x.eval (ipair i j) := by
  simp (disch:=first | exact lk24 _ | exact pl24 _ _ | exact pr24 _ | exact pp24 _) [powProd]
@[simp] theorem powProd_symm_eval (x: ((X.pow J).pow I).El s) (z: ProdObj I J) :
    ((X.powProd I J).symm x).eval z = (x.eval (ifst z)).eval (isnd z) := by
  nth_rw 1 [← ipair_eta z]
  rw [← powProd_eval,Iso.apply_symm_apply]
end
section
variable [G.Small I] {J:Arr I (fixed Type)} [b:∀ i,G.Small (J i)] (X:C.Obj)
private theorem sr24:Legal (fun i:I => X.pow (J i)):=legal_fun fun W a h =>
  ((legal_pow.map (legal_auto X W)).app ((legal_ieval_const J).map h)).app (plot_proof fun v => b (a v))
private theorem sm24 (i:I):Legal (fun j:J i => Hom.eval (fun _:ISigma J => X) (ISigma.mk i j)):=
  legal_fun fun W _ h => (ev24 (lk24 X)).map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      (legal_auto I W)) (legal_auto J W)) (legal_auto i W)) h))
private theorem su24:Legal (fun i:I => Hom.pi fun j:J i =>
    Hom.eval (fun _:ISigma J => X) (ISigma.mk i j)):=by
  refine legal_fun fun W a h => ((((Hom.legal_pi.map ((legal_ieval_const J).map h)).app
    (plot_proof fun v => b (a v))).app (legal_auto (X.pow (ISigma J)) W)).app
      (plot_fun fun F _ _ _ => legal_auto X F)).app ?_
  exact plot_fun fun F r _ l => (ev24 (lk24 X)).map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty F)
      (legal_auto I F)) (legal_auto J F)) (h.reindex r)) l))
private theorem sv24:Legal (fun z:ISigma J => (Hom.eval (fun _ => X) (ISigma.snd z)).comp
    (Hom.eval (fun i:I => X.pow (J i)) (ISigma.fst z))):=by
  refine legal_fun fun W a h => ?_
  have p:=plot_push _ (fun η => Sigma η.2) (plot_push _ (fun η => η.2 → Type)
    (plot_push _ (fun _ => Type) (legal_auto empty W) (legal_auto I W)) (legal_auto J W)) h
  have i:Plot (fun v => ISigma.fst (a v)):=plot_read _ _ _ p
  have j:Plot (fun v => ISigma.snd (a v)):=plot_read _ _ _ p
  refine ((((Hom.legal_comp.map (legal_auto (Obj.pi fun i => X.pow (J i)) W)).app
    ((sr24 X).map i)).app (legal_auto X W)).app ?_).app ((ev24 (sr24 X)).map i)
  exact (((Hom.legal_eval.map ((legal_ieval_const J).map i)).app
    (plot_proof fun v => b (ISigma.fst (a v)))).app (plot_fun fun F _ _ _ => legal_auto X F)).app j
end
def powSigma (X: C.Obj) {I: NSA.Obj.{0}} [G.Small I] (J: Arr I (fixed Type))
    [∀ i,G.Small (J i)] :
    Iso (X.pow (ISigma J)) (Obj.pi fun i => X.pow (J i)) where
  hom:= Hom.pi fun i => Hom.pi fun j => Hom.eval _ (ISigma.mk i j)
  bijective:= Hom.bijective_of_inverse
    (Hom.pi fun z: ISigma J => (Hom.eval (fun _ => X) (ISigma.snd z)).comp
      (Hom.eval (fun i: I => X.pow (J i)) (ISigma.fst z)))
    (by intro;apply El.pi_ext;intro;simp (disch:=first | exact lk24 _ | exact sr24 _ | exact sm24 _ _ | exact su24 _ | exact sv24 _))
    (by
      intro x;apply El.pi_ext;intro i;apply El.pi_ext;intro j
      rw [Hom.eval_pi,Hom.eval_pi,Hom.eval_apply,Hom.eval_pi,Hom.comp_apply,
        Hom.eval_apply,Hom.eval_apply]
      exact ISigma.apply_mk (fun i j => (x.eval i).eval j) i j
      all_goals first | exact lk24 _ | exact sr24 _ | exact sm24 _ _ | exact su24 _ | exact sv24 _)
theorem legal_powSigma: Legal (@powSigma G kx C) :=by
  refine legal_fun fun _ X a => plot_fun fun _ r I b => plot_fun fun _ s m c =>
    plot_fun fun _ t J d => plot_fun fun W u n e => ?_
  let L:=fun v => I (s (t (u v)))
  let R:=fun v => J (u v)
  have p:∀ v,G.Small (L v):=fun v => m (t (u v))
  have q:∀ v,∀ i,G.Small (R v i):=n
  have x:=(((a.reindex r).reindex s).reindex t).reindex u
  have i:Plot L:=((b.reindex s).reindex t).reindex u
  have j:Plot R:=d.reindex u
  have v:Plot (fun v => ISigma (R v)):=plot_readType _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) i) j)
  have w:=plot_proof fun v => (inferInstance:G.Small (ISigma (R v)))
  have y:=((legal_pow.map x).app v).app w
  have k:Plot (fun v => fun _:ISigma (R v) => X (r (s (t (u v))))) :=
    plot_fun fun _ z _ _ => x.reindex z
  have h:=((Hom.legal_eval.map v).app w).app k
  have l:=((legal_ieval.map i).app (legal_auto (fixed Type) W)).app j
  apply iso24
  refine ((((Hom.legal_pi.map i).app ((c.reindex t).reindex u)).app y).app ?_).app ?_
  · exact plot_fun fun F z p g => ((legal_pow.map (x.reindex z)).app
      ((l.reindex z).app g)).app (plot_proof fun v => n (z v) (p v))
  refine plot_fun fun W r p a => ((((Hom.legal_pi.map ((l.reindex r).app a)).app
    (plot_proof fun v => n (r v) (p v))).app (y.reindex r)).app
    (plot_fun fun _ s _ _ => (x.reindex r).reindex s)).app ?_
  exact plot_fun fun W s _ b => ((h.reindex r).reindex s).app (plot_read _ _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
      ((i.reindex r).reindex s)) ((j.reindex r).reindex s)) (a.reindex s)) b))
section
variable [G.Small I] {J: Arr I (fixed Type)} [∀ i,G.Small (J i)] {X: C.Obj}
@[simp] theorem powSigma_eval (x: (X.pow (ISigma J)).El s) (i: I) (j: J i) :
    (((X.powSigma J) x).eval i).eval j = x.eval (ISigma.mk i j) := by
  simp (disch:=first | exact lk24 _ | exact sr24 _ | exact sm24 _ _ | exact su24 _ | exact sv24 _) [powSigma]
@[simp] theorem powSigma_symm_eval_mk (x: (Obj.pi fun i => X.pow (J i)).El s) (i: I) (j: J i) :
    ((X.powSigma J).symm x).eval (ISigma.mk i j) = (x.eval i).eval j:= by
  rw [← powSigma_eval,Iso.apply_symm_apply]
theorem powSigma_symm_eval (x: (Obj.pi fun i => X.pow (J i)).El s) (z: ISigma J) :
    ((X.powSigma J).symm x).eval z = (x.eval (ISigma.fst z)).eval (ISigma.snd z) := by
  nth_rw 1 [← ISigma.eta z]
  rw [powSigma_symm_eval_mk]
end
private theorem pd24 [G.Small I] (X Y:C.Obj) :
    Legal (fun i:I => (Hom.eval (fun _ => X) i).prod (Hom.eval (fun _ => Y) i)):=
  legal_fun fun W _ a => (((((Hom.legal_prod.map (legal_auto (X.pow I) W)).app
    (legal_auto X W)).app (legal_auto (Y.pow I) W)).app (legal_auto Y W)).app
      ((ev24 (lk24 X)).map a)).app ((ev24 (lk24 Y)).map a)
def prodPow (X Y: C.Obj) (I: NSA.Obj.{0}) [G.Small I] :
    Iso ((Obj.prod X Y).pow I) (Obj.prod (X.pow I) (Y.pow I)) where
  hom:= ((Hom.fst X Y).pow I).pair ((Hom.snd X Y).pow I)
  bijective:= Hom.bijective_of_inverse
    (Hom.pi fun i => (Hom.eval (fun _ => X) i).prod (Hom.eval (fun _ => Y) i))
    (by intro; apply El.pi_ext; simp (disch:=first | exact lk24 _ | exact pd24 _ _))
    (by intro; apply El.ext <;> apply El.pi_ext <;> simp (disch:=first | exact lk24 _ | exact pd24 _ _))
theorem legal_prodPow: Legal (@prodPow G kx C) := legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => 
  let a:=(((a.reindex r2).reindex r3).reindex r4)
  let b:=((b.reindex r3).reindex r4)
  let c:=(c.reindex r4)
  let z:=(legal_prod.map a).app b
  iso24 ( ((((Hom.legal_pair.map (((legal_pow.map z).app c).app d)).app
    (((legal_pow.map a).app c).app d)).app (((legal_pow.map b).app c).app d)).app
      (((((Hom.legal_pow.map z).app a).app ((Hom.legal_fst.map a).app b)).app c).app d)).app
        (((((Hom.legal_pow.map z).app b).app ((Hom.legal_snd.map a).app b)).app c).app d))
section
variable [G.Small I] {X Y: C.Obj}
@[simp] theorem prodPow_fst (z: ((Obj.prod X Y).pow I).El s) (i: I) :
    ((prodPow X Y I) z).fst.eval i = (z.eval i).fst:= by simp [prodPow]
@[simp] theorem prodPow_snd (z: ((Obj.prod X Y).pow I).El s) (i: I) :
    ((prodPow X Y I) z).snd.eval i = (z.eval i).snd:= by simp [prodPow]
@[simp] theorem prodPow_symm_eval (z: (Obj.prod (X.pow I) (Y.pow I)).El s) (i: I) :
    ((prodPow X Y I).symm z).eval i = (z.fst.eval i).pair (z.snd.eval i) := by
  apply El.ext
  · rw [← prodPow_fst,Iso.apply_symm_apply,El.fst_pair]
  · rw [← prodPow_snd,Iso.apply_symm_apply,El.snd_pair]
end
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private theorem re24 [G.Small I] [G.Small J] (X:C.Obj) (e:HEquiv I J):
    Legal (fun i:I => Hom.eval (fun _:J => X) (e i)):=
  legal_fun fun W _ a => (ev24 (lk24 X)).map (plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto I W))
      (legal_auto J W)) (legal_auto e W)) a))
def repow (X: C.Obj) {I J: NSA.Obj.{0}} [G.Small I] [G.Small J] (e: HEquiv I J) :
    Iso (X.pow I) (X.pow J) where
  hom:= Hom.pi fun j => Hom.eval _ (hsymm e j)
  bijective:= Hom.bijective_of_inverse (Hom.pi fun i => Hom.eval _ (e i))
    (by intro; apply El.pi_ext;intro; simp (disch:=first | exact lk24 _ | exact re24 _ _))
    (by intro; apply El.pi_ext;intro; simp (disch:=first | exact lk24 _ | exact re24 _ _))
theorem legal_repow: Legal (@repow G kx C) :=by
  refine legal_fun fun _ X a => plot_fun fun _ r I b => plot_fun fun _ s J c =>
    plot_fun fun _ t m d => plot_fun fun _ u n e => plot_fun fun W v _ f => ?_
  have i:=(((b.reindex s).reindex t).reindex u).reindex v
  have j:=((c.reindex t).reindex u).reindex v
  have x:=((((a.reindex r).reindex s).reindex t).reindex u).reindex v
  have h:=(d.reindex u).reindex v
  have k:Plot (fun w => fun _:I (s (t (u (v w)))) => X (r (s (t (u (v w)))))) :=
    plot_fun fun _ z _ _ => x.reindex z
  have y:=((Hom.legal_eval.map i).app h).app k
  apply iso24
  refine ((((Hom.legal_pi.map j).app (e.reindex v)).app (((legal_pow.map x).app i).app h)).app
    (plot_fun fun _ r _ _ => x.reindex r)).app ?_
  refine plot_fun fun W r _ k => (y.reindex r).app ?_
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto empty W) (j.reindex r)) (i.reindex r)) (plot_read _ _ _
      (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
        (i.reindex r)) (j.reindex r)) (f.reindex r)))) k)
section
variable [G.Small I] [G.Small J] {X: C.Obj}
@[simp] theorem repow_eval (x: (X.pow I).El s) (e: HEquiv I J) (j: J) :
    ((X.repow e) x).eval j = x.eval (hsymm e j) := by simp (disch:=first | exact lk24 _ | exact re24 _ _) [repow]
@[simp] theorem repow_symm (e: HEquiv I J) : (X.repow e).symm = X.repow (hsymm e) := by
  apply Iso.ext; intro x
  apply (X.repow e).injective
  rw [Iso.apply_symm_apply]
  apply El.pi_ext;intro;simp
@[simp] theorem repow_trans [G.Small K] (e: HEquiv I J) (f: HEquiv J K) :
    (X.repow e).trans (X.repow f) = X.repow (hetrans e f) := by
  apply Iso.ext;intro x;apply El.pi_ext;intro k
  have: hsymm (hetrans e f) k = hsymm e (hsymm f k) := by refine (ask (ad (ad (ad (ad (ad (ad start I) J) K) e) f) k) _).use ?_; rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,e⟩,f⟩,k⟩;rfl
  simp [this]
end
def turn (I J: NSA.Obj.{0}) : HEquiv (ProdObj I J) (ProdObj J I) :=
  wdRead (wdPush (wdPush wdBase (fun _ => Type) I (fun j _ _ => rep_std j Type))
    (fun _ => Type) J (fun j _ _ => rep_std j Type))
    (fun η => (η.1.2 × η.2) ≃ (η.2 × η.1.2)) (fun η => Equiv.prodComm _ _)
    (fun _ _ h => rep_equiv (rep_prod h.1.2 h.2) (rep_prod h.2 h.1.2))
def powSwap (X: C.Obj) (I J: NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Iso ((X.pow I).pow J) ((X.pow J).pow I) :=
  (X.powProd J I).symm.trans <| (X.repow (turn J I)).trans <| X.powProd I J
private theorem zpowSwap {W:Probe} {X:W → C.Obj} {L R:W → NSA.Obj.{0}}
    [p:∀ v,G.Small (L v)] [q:∀ v,G.Small (R v)] (x:Plot X) (i:Plot L) (j:Plot R):
    Plot (fun v => powSwap (X v) (L v) (R v)):=by
  have u:=plot_proof p
  have e:=plot_proof q
  have s:Plot (fun v => ProdObj (R v) (L v)):=plot_readType _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) j) i)
  have t:Plot (fun v => ProdObj (L v) (R v)):=plot_readType _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty W) i) j)
  have m:=plot_proof fun v => (inferInstance:G.Small (ProdObj (R v) (L v)))
  have n:=plot_proof fun v => (inferInstance:G.Small (ProdObj (L v) (R v)))
  let a:=((legal_pow.map x).app i).app u
  let b:=((legal_pow.map x).app j).app e
  let y:=((legal_pow.map a).app j).app e
  let z:=((legal_pow.map b).app i).app u
  let d:=((legal_pow.map x).app s).app m
  let f:=((legal_pow.map x).app t).app n
  let g:=((((legal_powProd.map x).app j).app i).app e).app u
  let h:=((((legal_powProd.map x).app i).app j).app u).app e
  have f0:Plot (fun v => turn (R v) (L v)):=plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W) j) i)
  let l:=(((((legal_repow.map x).app s).app t).app m).app n).app f0
  exact ((((Iso.legal_trans.map y).app d).app z).app (((Iso.legal_symm.map d).app y).app g)).app
    (((((Iso.legal_trans.map d).app f).app z).app l).app h)
theorem legal_powSwap: Legal (@powSwap G kx C) := by
  refine legal_fun fun _ X a => plot_fun fun _ r I b => plot_fun fun _ s J c =>
    plot_fun fun _ t m d => plot_fun fun W u n e => ?_
  exact zpowSwap (p:=fun v => m (u v)) (q:=n)
    ((((a.reindex r).reindex s).reindex t).reindex u)
    (((b.reindex s).reindex t).reindex u) ((c.reindex t).reindex u)
section
variable [G.Small I] [G.Small J] {X: C.Obj}
@[simp] theorem powSwap_eval (x: ((X.pow I).pow J).El s) (i: I) (j: J) :
    (((X.powSwap I J) x).eval i).eval j = (x.eval j).eval i:= by
  have: hsymm (turn J I) (ipair i j) = ipair j i:= by refine (ask (ad (ad (ad (ad start I) J) i) j) _).use ?_; rintro ⟨⟨⟨⟨_,I⟩,J⟩,i⟩,j⟩;rfl
  simp [powSwap,this]
@[simp] theorem powSwap_symm: (X.powSwap I J).symm = X.powSwap J I:= by
  apply Iso.ext; intro x
  apply (X.powSwap I J).injective
  rw [Iso.apply_symm_apply]
  apply El.pi_ext;intro;apply El.pi_ext;intro;simp
end
def powUnit (X: C.Obj) : Iso (X.pow (fixed Unit)) X where
  hom:= Hom.eval _ (std ())
  bijective:= Hom.bijective_of_inverse (Hom.diag _ _) (by
    intro x;apply El.pi_ext;intro i
    have: i = std () := by refine (ask (ad start i) _).use ?_; rintro ⟨_,i⟩;rfl
    subst i; simp) (by intro; simp)
theorem legal_powUnit: Legal (@powUnit G kx C) :=legal_fun fun W _ x => iso24 <|
  (((Hom.legal_eval.map (legal_auto (fixed Unit) W)).app (plot_proof fun _ => (inferInstance:G.Small (fixed Unit)))).app
    (plot_fun fun _ r _ _ => x.reindex r)).app (legal_auto (std ()) W)
@[simp] theorem powUnit_apply {X: C.Obj} (x: (X.pow (fixed Unit)).El s) :
    X.powUnit x = x.eval (std ()) := rfl
@[simp] theorem powUnit_symm_eval {X: C.Obj} (x: X.El s) (i: fixed Unit) :
    (X.powUnit.symm x).eval i = x:= by
  have: i = std () := by refine (ask (ad start i) _).use ?_; rintro ⟨_,i⟩;rfl
  rw [this,← powUnit_apply,Iso.apply_symm_apply]
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.EllipticRank.HX.MatrixZ
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
structure MatZ (G: Scale) (I J: Obj.{0}) [G.Small I] [G.Small J] where
  entry: I → J → G.Integer
  legal: Legal entry
theorem MatZ.ext {G: Scale} {I J: Obj.{0}} [G.Small I] [G.Small J] {x y: MatZ G I J}
    (h0: x.entry = y.entry) : x = y:= by
  cases x
  cases y
  cases h0
  rfl
namespace MatZ
variable {G: Scale} {I J K: Obj.{0}} [G.Small I] [G.Small J] [G.Small K]
instance: CoeFun (G.MatZ I J) (fun _ => I → J → G.Integer) := ⟨entry⟩
def raw (A: G.MatZ I J) : Arr I (Arr J (fixed ℤ)) :=
  ipack fun i => ipack fun j => (A i j: (fixed ℤ))
instance: Law (G.MatZ I J) (internalSpace Dyn.{0}) := Law.pull raw
instance: AllLegal (G.MatZ I J) := ⟨fun A => legal_all A.raw⟩
theorem legal_raw: Legal (@raw G) := legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => e
private theorem ar24 {W:Probe} {J:W → Obj.{0}} (h:Plot J):
    Plot (fun t => Arr (J t) (fixed ℤ)):=plot_readType _ _ (plot_push _ _
      (plot_push _ _ (legal_auto empty W) h) (legal_auto (fixed ℤ) W))
private theorem mk24 {W:Probe} {I J:W → Obj.{0}} [m:∀ t,G.Small (I t)] [n:∀ t,G.Small (J t)]
    {f:∀ t,I t → J t → G.Integer} (x:Plot I) (y:Plot J) (l:Plot f) (p:∀ t,Legal (f t)):
    Plot (fun t => MatZ.mk (f t) (p t)):=by
  have : ∀ t,Testable (I t):=fun _ => Small.testable G _
  change Plot (fun t => ipack fun i => ipack fun j => (f t i j:fixed ℤ))
  apply plot_ipack x (ar24 y)
  apply plot_fun;intro U r i a
  have : ∀ t,Testable (J (r t)):=fun t => @Small.testable G _ (n (r t))
  exact plot_ipack (y.reindex r) (legal_auto _ U) (plot_fun fun _ s _ b =>
    plot_val ((((l.reindex r).app a).reindex s).app b))
theorem legal_mk: Legal (@MatZ.mk G) := legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => plot_fun fun W r6 _ f => mk24 (((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6) ((((b.reindex r3).reindex r4).reindex r5).reindex r6) (e.reindex r6) _
theorem raw_apply (A: G.MatZ I J) (i j) : A.raw i j = A i j:= by
  unfold raw
  have:=Small.testable G I
  have:=Small.testable G J
  have h (i:I):Legal (fun j => (A i j:fixed ℤ)):=legal_fun fun W _ a =>
    plot_val (((A.legal W).app (legal_auto i W)).app a)
  rw [ipack_apply _ i,ipack_apply (h i)]
  exact legal_fun fun W _ a => plot_ipack (legal_auto J W) (legal_auto _ W)
    (plot_fun fun _ r _ b => plot_val ((A.legal.map (a.reindex r)).app b))
private theorem en24 {W:Probe} {I J:W → Obj.{0}} [m:∀ t,G.Small (I t)] [n:∀ t,G.Small (J t)]
    {A:∀ t,G.MatZ (I t) (J t)} (x:Plot I) (y:Plot J) (h:Plot A):Plot (fun t => (A t).entry):=by
  apply plot_fun;intro U r i a;apply plot_fun;intro T s j b
  change Plot (fun t => (A (r (s t)) (i (s t)) (j t):fixed ℤ))
  simp_rw [←raw_apply]
  have l:Plot (fun t => (A t).raw):=h
  have k:=((legal_ieval.map x).app (ar24 y)).app l
  exact (((legal_ieval.map ((y.reindex r).reindex s)).app (legal_auto _ T)).app
    (((k.reindex r).app a).reindex s)).app b
theorem legal_entry: Legal (@entry G) := legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => en24 ((((a.reindex r2).reindex r3).reindex r4).reindex r5) (((b.reindex r3).reindex r4).reindex r5) e
instance: Zero (G.MatZ I J) := ⟨⟨fun _ _ => 0,legal_fun fun W _ a => plot_fun fun W r2 _ b => legal_auto (0:G.Integer) W⟩⟩
instance: Add (G.MatZ I J) := ⟨fun A B => ⟨fun i j => A i j + B i j,legal_fun fun W _ a => plot_fun fun W r2 _ b => ((Integer.legal_add W).app ((A.legal.map (a.reindex r2)).app b)).app ((B.legal.map (a.reindex r2)).app b)⟩⟩
instance: Neg (G.MatZ I J) := ⟨fun A => ⟨fun i j => -A i j,legal_fun fun W _ a => plot_fun fun W r2 _ b => Integer.legal_neg.map ((A.legal.map (a.reindex r2)).app b)⟩⟩
private theorem me24 {W:Probe} {I J:W → Obj.{0}} [m:∀ t,G.Small (I t)] [n:∀ t,G.Small (J t)]
    {A:∀ t,G.MatZ (I t) (J t)} (x:Plot I) (y:Plot J) (h:Plot (fun t => (A t).entry)):Plot A:=
  mk24 x y h (fun t => (A t).legal)
theorem legal_zero: Legal
    (fun I J [G.Small I] [G.Small J] => (0: G.MatZ I J)) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => ?_
  have u:=(((a.reindex r2).reindex r3).reindex r4)
  have v:=((b.reindex r3).reindex r4)
  refine me24 u v ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact legal_auto (0:G.Integer) W
theorem legal_add: Legal
    (fun I J [G.Small I] [G.Small J] (A B: G.MatZ I J) => A+B) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => plot_fun fun W r6 _ f => ?_
  have u:=(((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
  have v:=((((b.reindex r3).reindex r4).reindex r5).reindex r6)
  have L:=en24 u v (e.reindex r6)
  have R:=en24 u v f
  refine me24 u v ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact (Integer.legal_add.map ((((L.reindex r).app i).reindex t).app j)).app ((((R.reindex r).app i).reindex t).app j)
theorem legal_neg: Legal
    (fun I J [G.Small I] [G.Small J] (A: G.MatZ I J) => -A) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => ?_
  have u:=((((a.reindex r2).reindex r3).reindex r4).reindex r5)
  have v:=(((b.reindex r3).reindex r4).reindex r5)
  have L:=en24 u v e
  refine me24 u v ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact Integer.legal_neg.map ((((L.reindex r).app i).reindex t).app j)
@[simp] theorem zero_entry (i j) : (0: G.MatZ I J) i j = 0:= rfl
@[simp] theorem add_entry (A B: G.MatZ I J) (i j) : (A+B) i j = A i j + B i j:= rfl
@[simp] theorem neg_entry (A: G.MatZ I J) (i j) : (-A) i j = -A i j:= rfl
theorem eq_of_entries {A B: G.MatZ I J} (h: ∀ i j,A i j = B i j) : A = B :=
  MatZ.ext (funext fun i => funext fun j => h i j)
instance: AddCommGroup (G.MatZ I J) := { add_assoc _ _ _:= eq_of_entries fun _ _ => add_assoc _ _ _,add_comm _ _:= eq_of_entries fun _ _ => add_comm _ _,add_zero _:= eq_of_entries fun _ _ => add_zero _,zero_add _:= eq_of_entries fun _ _ => zero_add _,neg_add_cancel _:= eq_of_entries fun _ _ => neg_add_cancel _,nsmul:= nsmulRec,zsmul:= zsmulRec }
theorem legal_sub: Legal
    (fun I J [G.Small I] [G.Small J] (A B: G.MatZ I J) => A-B) := by
  simp only [sub_eq_add_neg]; exact legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => plot_fun fun W r6 _ f => (((((((legal_add W).app (((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((b.reindex r3).reindex r4).reindex r5).reindex r6)).app (((c.reindex r4).reindex r5).reindex r6)).app ((d.reindex r5).reindex r6)).app (e.reindex r6)).app ((((((legal_neg W).app (((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((b.reindex r3).reindex r4).reindex r5).reindex r6)).app (((c.reindex r4).reindex r5).reindex r6)).app ((d.reindex r5).reindex r6)).app f))
@[simp] theorem sub_entry (A B: G.MatZ I J) (i j) : (A-B) i j = A i j - B i j:= by
  rw [sub_eq_add_neg,sub_eq_add_neg]; rfl
def comp (A: G.MatZ I J) (B: G.MatZ J K) : G.MatZ I K :=
  ⟨fun i k => Integer.sum (fun j => A i j * B j k),legal_fun fun _ _ a => plot_fun fun W r _ b =>
    (((Integer.legal_sum W).app (legal_auto J W)).app (plot_proof fun _ => (inferInstance:G.Small J))).app
      (plot_fun fun U s _ c => ((Integer.legal_mul U).app
        ((A.legal.map ((a.reindex r).reindex s)).app c)).app ((B.legal.map c).app (b.reindex s)))⟩
theorem comp_entry (A: G.MatZ I J) (B: G.MatZ J K) (i k) :
    A.comp B i k = Integer.sum (fun j => A i j * B j k) := rfl
theorem legal_comp: Legal (@comp G) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => plot_fun fun W r6 _ f => plot_fun fun W r7 _ g => plot_fun fun W r8 _ h => ?_
  have u:=(((((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
  have v:=((((((b.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
  have w:=(((((c.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8)
  have L:=en24 u v (g.reindex r8)
  have R:=en24 v w h
  refine me24 u w ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact ((Integer.legal_sum.map ((v.reindex r).reindex t)).app
    (((((e.reindex r6).reindex r7).reindex r8).reindex r).reindex t)).app (plot_fun fun _ s _ k =>
      (Integer.legal_mul.map (((((L.reindex r).app i).reindex t).reindex s).app k)).app
        (((((R.reindex r).reindex t).reindex s).app k).app (j.reindex s)))
open Classical in
def pick (G: Scale) {I J: Obj.{0}} [G.Small I] [G.Small J]
    (p: I → J) (hp: Legal p:= by assumption) : G.MatZ I J :=
  ⟨fun i j => if p i = j then 1 else 0,legal_fun fun _ _ a => plot_fun fun W r _ b =>
    plot_ite ((((legal_internal_eq W).app (legal_auto J W)).app (hp.map (a.reindex r))).app b)
      (legal_auto (1:G.Integer) W) (legal_auto (0:G.Integer) W)⟩
open Classical in
theorem legal_pick: Legal (@pick G) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => plot_fun fun W r6 _ f => ?_
  have u:=(((((a.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
  have v:=((((b.reindex r3).reindex r4).reindex r5).reindex r6)
  refine me24 u v ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact plot_ite (((legal_internal_eq.map ((v.reindex r).reindex t)).app
    ((((e.reindex r6).reindex r).app i).reindex t)).app j) (legal_auto (1:G.Integer) W) (legal_auto 0 W)
open Classical in
@[simp] theorem pick_entry (p: I → J) (hp: Legal p) (i j) :
    pick G p hp i j = if p i = j then 1 else 0:= rfl
@[simp] theorem pick_comp_entry (p: I → J) (hp: Legal p) (B: G.MatZ J K) (i k) :
    (pick G p hp).comp B i k = B (p i) k:= by
  rw [comp_entry,Integer.sum_eq_single (p i) _ _ _]
  · rw [pick_entry,ite_eq_left rfl,one_mul]
  · intro j h; rw [pick_entry,ite_eq_right (Ne.symm h),zero_mul]
  · exact legal_fun fun W _ a => ((Integer.legal_mul W).app
      ((((pick G p hp).legal W).app (legal_auto i W)).app a)).app ((B.legal.map a).app (legal_auto k W))
def transpose (A: G.MatZ I J) : G.MatZ J I :=
  ⟨fun j i => A i j,legal_fun fun _ _ a => plot_fun fun _ r _ b => (A.legal.map b).app (a.reindex r)⟩
theorem legal_transpose: Legal (@transpose G) := by
  refine legal_fun fun W _ a => plot_fun fun W r2 _ b => plot_fun fun W r3 _ c => plot_fun fun W r4 _ d => plot_fun fun W r5 _ e => ?_
  have u:=((((a.reindex r2).reindex r3).reindex r4).reindex r5)
  have v:=(((b.reindex r3).reindex r4).reindex r5)
  have L:=en24 u v e
  refine me24 v u ?_
  refine plot_fun fun _ r _ i => plot_fun fun W t _ j => ?_
  exact (((L.reindex r).reindex t).app j).app (i.reindex t)
@[simp] theorem transpose_entry (A: G.MatZ I J) (j i) : A.transpose j i = A i j:= rfl
@[simp] theorem comp_pick_transpose_entry (A: G.MatZ I J) (p: K → J) (hp: Legal p) (i k) :
    A.comp (pick G p hp).transpose i k = A i (p k) := by
  rw [comp_entry,Integer.sum_eq_single (p k) _ _ _]
  · rw [transpose_entry,pick_entry,ite_eq_left rfl,mul_one]
  · intro j h; rw [transpose_entry,pick_entry,ite_eq_right (Ne.symm h),mul_zero]
  · exact legal_fun fun W _ a => ((Integer.legal_mul W).app
      (((A.legal W).app (legal_auto i W)).app a)).app (((pick G p hp).transpose.legal.map a).app (legal_auto k W))
def id (G: Scale) (I: Obj.{0}) [G.Small I] : G.MatZ I I :=
  pick G (fun i => i) (legal_fun fun _ _ h => h)
open Classical in
theorem legal_id: Legal (@id G) := by
  refine legal_fun fun _ _ a => plot_fun fun W r _ _ => ?_
  have u:=a.reindex r
  refine me24 u u ?_
  refine plot_fun fun _ s _ i => plot_fun fun T t _ j => ?_
  exact plot_ite (((legal_internal_eq.map ((u.reindex s).reindex t)).app (i.reindex t)).app j)
    (legal_auto (1:G.Integer) T) (legal_auto (0:G.Integer) T)
open Classical in
@[simp] theorem id_entry (i j: I) : id G I i j = if i = j then 1 else 0:= rfl
end MatZ
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
end
-- OAI.NumberTheory.EllipticRank.HX.Scalar
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G: Scale} {kx: Sig G} {C: HX G kx} {s: Obs G} {I J K: NSA.Obj.{0}}
open Scale
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private theorem lc24 {α β:Type*} {A B:Space} [Law α A] [Law β B] [AllLegal β] (b:β):
    Legal (fun _:α => b):=legal_fun fun W _ _ => legal_auto b W
namespace Hom
variable {X Y: C.Obj}
theorem integer_constant (u: G.Integer → (HX.Hom X Y))
    (step: ∀ a,u (a+1) = u a) (a: G.Integer) (hu: Legal u:= by assumption) :
    u a = u 0:= by
  have bump (x z: G.Integer) :
      u (x+Integer.sum (fun _: HFin (Integer.pos z) => 1)) = u x:= by
    have p:Legal (fun _:HFin (Integer.pos z) => (1:G.Integer)):=lc24 _
    have k:= ipred_constant
      (fun p: IPred (HFin (Integer.pos z)) => u (x+Integer.partSum (fun _ => 1) p))
      (fun p i hi => by rw [Integer.partSum_plus _ hi,add_comm 1,←add_assoc,step])
      (legal_fun fun W _ a => hu.map (((Integer.legal_add W).app (legal_auto x W)).app
        ((((Integer.legal_partSum W).app (legal_auto (HFin (Integer.pos z)) W)).app
          (plot_proof fun t => (inferInstance:G.Small (HFin (Integer.pos z))))).app (p W) |>.app a)))
    rw [Integer.partSum_fullP,Integer.partSum_emptyP,add_zero] at k; exact k
  rw [←bump a (-a),←bump 0 a,zero_add,
    ← eq_add_of_sub_eq (Integer.pos_sub_neg a)]
variable (X)
def copies (n: (fixed ℕ)) [G.Small (HFin n)] : HX.Hom X X:= sum (fun _:HFin n => id X)
theorem legal_copies: Legal (@copies G kx C) :=
  legal_fun fun _ _ x => plot_fun fun _ r _ n => plot_fun fun W t _ h =>
    let a:=(x.reindex r).reindex t
    ((((legal_sum.map (plot_readType _ _ (plot_push _ _ (legal_auto empty W)
      (n.reindex t)))).app h).app a).app a).app
        (plot_fun fun _ u _ _ => legal_id.map (a.reindex u))
theorem copies_congr {m n: (fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin n)] (e: m = n) :
    copies X m = copies X n:= by cases e; rfl
theorem copies_step {m n: (fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin n)] (e: m = n+1) :
    copies X m = copies X n + id X:= by
  classical
  obtain ⟨r,a,inj,cover⟩ :
      ∃ (r: Arr (HFin n) (HFin m)) (a: HFin m),
        (∀ i j,r i = r j → i = j) ∧ ∀ j,j ≠ a ↔ ∃ i,r i = j:= by
    rw [e]
    let r:Arr (HFin n) (HFin (n+1)):=by
      refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact Fin.succ
    let a:HFin (n+1):=by
      refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact 0
    refine ⟨r,a,?_,?_⟩
    · intro i j
      refine (ask (ad (ad (ad start n) i) j) _).use ?_; rintro ⟨⟨⟨_,n⟩,i⟩,j⟩
      exact fun h => Fin.succ_injective n h
    · intro j
      refine (ask (ad (ad start n) j) _).use ?_; rintro ⟨⟨_,n⟩,j⟩
      change j ≠ (0:Fin (n+1)) ↔ ∃ i:Fin n,i.succ=j
      exact Fin.cases (by simp) (fun _ => by simp) j
  have one (j: HFin m) :
      sum (fun i => if r i = j then id X else 0) + (if a = j then id X else 0) = id X:= by
    by_cases h: j = a
    · subst j
      have nr i: r i ≠ a:= fun hi => (cover _).mpr ⟨i,hi⟩ rfl
      simp [nr]
    rw [ite_eq_right (Ne.symm h),add_zero]
    obtain ⟨i,rfl⟩ := (cover j).mp h
    rw [sum_eq_single i,ite_eq_left rfl]
    intro i' h'; rw [ite_eq_right (mt (inj i' i) h')]
  have A:Legal (fun j i => if r i=j then id X else 0):=
    legal_fun fun _ _ a => plot_fun fun W s _ b => plot_ite
      ((((legal_internal_eq W).app (legal_auto _ W)).app ((legal_ieval_const r).map b)).app (a.reindex s))
      (legal_auto _ W) (legal_auto _ W)
  have B:Legal (fun j => if a=j then id X else 0):=legal_fun fun W _ b => plot_ite
    ((((legal_internal_eq W).app (legal_auto _ W)).app (legal_auto a W)).app b)
    (legal_auto _ W) (legal_auto _ W)
  have D:Legal (fun j => sum (fun i => if r i=j then id X else 0)):=legal_fun fun W _ b =>
    ((((legal_sum.map (legal_auto (HFin n) W)).app (plot_proof fun t => (inferInstance:G.Small (HFin n)))).app
      (legal_auto X W)).app (legal_auto X W)).app (A.map b)
  unfold copies
  rw [←sum_congr one,sum_add D B,sum_comm A]
  simp
def scalar (a: G.Integer) : HX.Hom X X:= copies X a.pos - copies X (Integer.pos (-a))
theorem legal_scalar: Legal (@scalar G kx C) :=
  legal_fun fun _ _ x => plot_fun fun W r z a =>
    let y:=x.reindex r
    (((legal_sub.map y).app y).app
      (((legal_copies.map y).app (Integer.legal_pos.map a)).app (plot_proof fun t => (inferInstance:G.Small (HFin (Integer.pos (z t))))))).app
        (((legal_copies.map y).app (Integer.legal_pos.map (Integer.legal_neg.map a))).app
          (plot_proof fun t => (inferInstance:G.Small (HFin (Integer.pos (-(z t)))))))
private theorem sl24:Legal (scalar X):=legal_fun fun W _ a => (legal_scalar.map (legal_auto X W)).app a
@[simp] theorem scalar_zero: scalar X 0 = 0:= by
  unfold scalar; apply sub_eq_zero.mpr; apply copies_congr; rw [neg_zero]
theorem scalar_step (a: G.Integer) : scalar X (a+1) = scalar X a + id X:= by
  have h :
      Integer.pos (a+1) = a.pos+1 ∧ Integer.pos (-(a+1)) = Integer.pos (-a) ∨
      Integer.pos (a+1) = a.pos ∧ Integer.pos (-a) = Integer.pos (-(a+1))+1:= by
    simp only [Integer.pos,Subring.coe_add,Subring.coe_neg,Subring.coe_one]
    generalize (a: (fixed ℤ)) = z
    refine (ask (ad start z) _).use ?_; rintro ⟨_,z⟩; dsimp only; omega
  unfold scalar
  rcases h with h|h
  · rw [copies_step X h.1,copies_congr X h.2,add_sub_right_comm]
  · rw [copies_congr X h.1,copies_step X h.2,←sub_sub,sub_add_cancel]
@[simp] theorem scalar_one: scalar X 1 = id X:= by
  have h:= scalar_step X 0
  rw [zero_add,scalar_zero,zero_add] at h
  exact h
variable (a b: G.Integer)
@[simp] theorem scalar_add: scalar X (a+b) = scalar X a + scalar X b:= by
  have h:= integer_constant (fun z => scalar X (a+z) - scalar X z)
    (fun z => by rw [←add_assoc,scalar_step,scalar_step,add_sub_add_right_eq_sub]) b
    (legal_fun fun W _ h => (((legal_sub.map (legal_auto X W)).app (legal_auto X W)).app
      ((sl24 X).map (((Integer.legal_add W).app (legal_auto a W)).app h))).app ((sl24 X).map h))
  rw [add_zero,scalar_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h
@[simp] theorem scalar_neg: scalar X (-a) = -scalar X a :=
  eq_neg_of_add_eq_zero_left (by rw [←scalar_add,neg_add_cancel,scalar_zero])
@[simp] theorem scalar_sub: scalar X (a-b) = scalar X a - scalar X b:= by
  rw [sub_eq_add_neg,scalar_add,scalar_neg,sub_eq_add_neg]
@[simp] theorem scalar_mul: scalar X (a*b) = (scalar X a).comp (scalar X b) := by
  apply sub_eq_zero.mp
  rw [integer_constant (fun z => scalar X (a*z) - (scalar X a).comp (scalar X z)) (by
    intro z; rw [mul_add,mul_one,scalar_add,scalar_step]; apply Hom.ext; intro; simp) b
      (legal_fun fun W _ h =>
        let x:=legal_auto X W
        (((legal_sub.map x).app x).app
          ((sl24 X).map (((Integer.legal_mul W).app (legal_auto a W)).app h))).app
            (((((legal_comp.map x).app x).app x).app (legal_auto (scalar X a) W)).app ((sl24 X).map h)))]
  rw [mul_zero]; apply Hom.ext;intro;simp
theorem scalar_natural {X: C.Obj} (f: HX.Hom X Y) (a: G.Integer) :
    f.comp (scalar X a) = (scalar Y a).comp f:= by
  apply sub_eq_zero.mp
  rw [integer_constant (fun z => f.comp (scalar X z) - (scalar Y z).comp f)
    (fun z => by rw [scalar_step,scalar_step]; apply Hom.ext;intro;simp) a
    (legal_fun fun W _ h =>
      let x:=legal_auto X W
      let y:=legal_auto Y W
      (((legal_sub.map x).app y).app
        (((((legal_comp.map x).app x).app y).app (legal_auto f W)).app ((sl24 X).map h))).app
          (((((legal_comp.map x).app y).app y).app ((sl24 Y).map h)).app (legal_auto f W)))]
  apply Hom.ext;intro;simp
theorem scalar_natural_apply {X: C.Obj} (f: HX.Hom X Y) (a: G.Integer) (x: X.El s) :
    f (scalar X a x) = scalar Y a (f x) := by
  rw [←comp_apply,scalar_natural,comp_apply]
theorem scalar_widen_sum {H: Scale} (h: H ≤ G)
    [H.Small I] [G.Small I] {u: I → H.Integer}
    (hu: Legal u:= by assumption) :
    scalar X ((Integer.sum u).widen h) = sum (fun i => scalar X ((u i).widen h) ) := by
  have e:= sum_of_steps
    (fun p => scalar X ((Integer.partSum u p).widen h))
    (fun i => scalar X ((u i).widen h))
    (fun p i hi => by rw [Integer.partSum_plus u hi,←scalar_add]; rfl)
    (legal_fun fun W _ a => (sl24 X).map (((Integer.legal_widen W).app (plot_proof fun _ => h)).app
      ((((Integer.legal_partSum.map (legal_auto I W)).app (plot_proof fun t => (inferInstance:H.Small (I)))).app
        (hu W)).app a)))
    (legal_fun fun W _ a => (sl24 X).map (((Integer.legal_widen W).app (plot_proof fun _ => h)).app (hu.map a)))
  rw [Integer.partSum_emptyP,Integer.partSum_fullP,
    show Integer.widen h 0 = 0 from rfl,scalar_zero,add_zero] at e
  exact e
theorem scalar_sum [G.Small I] {u: I → G.Integer}
    (hu: Legal u:= by assumption) :
    scalar X (Integer.sum u) = sum (fun i => scalar X (u i) ) :=
  scalar_widen_sum X (le_refl G) hu
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Share
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace HFinset
open Growth
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {I: Obj} {G: Scale}
def Separate (s t: HFinset I) := (readProp _ (fun η => Disjoint η.1.2 η.2) (push _ (fun η => Finset η.1.2) _ (push _ (fun η => Finset η.2) _ (push _ (fun _ => Type) _ empty I) s) t))
def share (s: HFinset I) : (fixed ℝ) := card s / (hcard I: (fixed ℝ))
theorem share_union {s t: HFinset I} (h: Separate s t) :
    share (s ∪ t) = share s + share t:= by
  classical
  revert h; refine (ask (ad (ad (ad start I) s) t) _).use ?_; rintro ⟨⟨⟨_,I⟩,s⟩,t⟩ h; dsimp only at h ⊢
  rw [Finset.card_union_of_disjoint h,Nat.cast_add,add_div]
variable [fi: HFinite I]
theorem share_bounds (s: HFinset I) : 0 ≤ share s ∧ share s ≤ 1:= by
  let c:=ad (ad start I) s
  refine (ask ((ask c _).keep fi.out) _).use ?_;rintro ⟨⟨⟨_,I⟩,s⟩,fi⟩
  change Finite I at fi;try dsimp only
  let:= Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ s)
    (by positivity)⟩
private lemma rotate (s: HFinset I) :
    ∃ r: Arr (fixed ℕ) (HFinset I),∀ n,
      (∃ t,card t = card s ∧ Separate (r n) t ∧ r (n+1) = r n ∪ t) ∨
      (∃ t,Separate (r n) t ∧ r n ∪ t = univ I ∧ Separate (r (n+1)) t ∧
        card (r (n+1) ∪ t) = card s) := by
  classical
  have all:∀ i:I,i ∈ univ I:=fun i => mem_univ _
  generalize univ I=T at all ⊢
  revert all
  refine (ask (ad (ad (ad start I) s) T) _).use ?_; rintro ⟨⟨⟨_,I⟩,s⟩,T⟩ all
  change ∀ i:I,i ∈ T at all
  letI:Finite I:=Finite.of_injective (fun i => (⟨i,all i⟩:↥T)) (by intro x y h;exact congrArg Subtype.val h)
  letI:=Fintype.ofFinite I
  have eT:T=Finset.univ:=Finset.eq_univ_of_forall all
  try dsimp only
  have step (x: Finset I) : ∃ y,
      (∃ t: Finset I,t.card = s.card ∧ Disjoint x t ∧ y = x ∪ t) ∨
      (∃ t: Finset I,Disjoint x t ∧ x ∪ t = T ∧ Disjoint y t ∧
        (y ∪ t).card = s.card) := by
    rcases le_total s.card xᶜ.card with h | h
    · obtain ⟨t,q,e⟩ := Finset.exists_subset_card_eq h
      exact ⟨_,.inl ⟨t,e,disjoint_compl_right.mono_right q,rfl⟩⟩
    · have h' : s.card - xᶜ.card ≤ x.card:= by
        rw [Finset.card_compl]
        have : s.card ≤ Fintype.card I:= s.card_le_univ
        omega
      obtain ⟨y,q,e⟩ := Finset.exists_subset_card_eq h'
      have d: Disjoint y xᶜ:= disjoint_compl_right.mono_left q
      exact ⟨y,.inr ⟨xᶜ,disjoint_compl_right,(Finset.union_compl _).trans eT.symm,d,by
        rw [Finset.card_union_of_disjoint d,e,Nat.sub_add_cancel h]⟩⟩
  choose f h using step
  let r: ℕ → Finset I:= Nat.rec ∅ (fun _ => f)
  exact ⟨r,fun n => h (r n)⟩
variable [ne: Nonempty I]
@[simp] theorem share_univ: share (univ I) = 1:= by
  let c:=ad start I
  refine (ask ((ask c _).keep fi.out) (Nonempty I → share (univ I) = 1)).use ?_ ne
  rintro ⟨⟨_,I⟩,fi⟩ ne;change Finite I at fi;change Nonempty I at ne;try dsimp only
  let:= Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,Finset.card_univ,div_self]
  positivity
theorem uniform {f: HFinset I → G.R} (l: Legal f)
    {B: G.R} (b: ∀ s,|f s| ≤ B)
    (symm: ∀ s t,card s = card t → f s = f t)
    (add: ∀ s t,Separate s t → f (s ∪ t) = f s + f t)
    (s: HFinset I) :
    f s = G.res (share s) * f (univ I) := by
  let d:= fun x => f x - G.res (share x) * f (univ I)
  have m (t:HFinset I):G.Mod (share t):=Scale.Mod.of_between G.mod_one (share_bounds t).1 (share_bounds t).2
  have legal_d: Legal d:= by
    have: Legal (fun x: HFinset I => G.res (share x)) :=
      Scale.legal_res_of_mod (legal_fun fun W _ a => Lift.plot_map₂ (fun x y:ℝ => x/y)
        (Lift.plot_map (fun n:ℕ => (n:ℝ)) (plot_read _ _ _ (plot_push _ _
          (plot_push _ _ (legal_auto empty W) (legal_auto I W)) a)))
        (legal_auto (hcard I:Hy ℝ) W)) m
    exact legal_fun fun W _ a => (Scale.legal_sub.map (l.map a)).app
      ((Scale.legal_mul.map (this.map a)).app (legal_auto (f (univ I)) W))
  have one: d (univ I) = 0:= by simp [d]
  have sym x y (h: card x = card y) : d x = d y:= by
    unfold d share; rw [symm x y h,h]
  have a x y (h: Separate x y) : d (x ∪ y) = d x + d y:= by
    unfold d
    rw [add x y h,share_union h,Scale.res_add (m x) (m y)]
    ring
  obtain ⟨r,hr⟩ := rotate s
  apply sub_eq_zero.mp
  change d s = 0
  refine Legal.drift_eq_zero (f:= fun n => d (r n)) (legal_fun fun _ _ h => legal_d.map ((legal_ieval_const r).map h)) (B:= B + B) ?_ ?_
  · intro n
    refine (abs_sub ..).trans (add_le_add (b _) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
       rw [←Scale.res_abs (m _),abs_of_nonneg (share_bounds _).1,←G.res_one]
       exact (Scale.res_le_iff (m _) G.mod_one).mpr (B35.le (share_bounds _).2))).trans (b _)
  · intro n
    rcases hr n with ⟨t,c,h,e⟩ | ⟨t,h,e,g,c⟩
    · rw [e,a _ _ h,sym _ _ c]; ring
    · have p:= a _ _ h
      rw [e,one] at p
      rw [← sym _ _ c,a _ _ g]
      linear_combination p
end HFinset
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Swatch
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X Y: C.Obj}
  {I: NSA.Obj.{0}}
abbrev Swatch (I: NSA.Obj.{0}) (X: C.Obj) := {x: I → X.Sub // Legal x}
namespace Swatch
section
variable (A B D: Swatch I X)
abbrev Lane (I: NSA.Obj.{0}) (X Y: C.Obj) := {f: I → (HX.Hom X Y) // Legal f}
def flat (I: NSA.Obj.{0}) (U: X.Sub) : Swatch I X:= ⟨fun _ => U,legal_fun fun W _ _ => legal_auto U W⟩
def roll (π: Arr I I) : Swatch I X:= ⟨fun i => A.val (π i),legal_fun fun _ _ a => A.2.map ((legal_ieval_const π).map a)⟩
def map (f: Lane I X Y) : Swatch I Y:= ⟨fun i => (f.val i).image (A.val i),legal_fun fun W _ a => (((Hom.legal_image.map (legal_auto X W)).app (legal_auto Y W)).app (f.2.map a)).app (A.2.map a)⟩
def act (f: HX.Hom X Y) : Swatch I Y:= A.map ⟨fun _ => f,legal_fun fun W _ _ => legal_auto f W⟩
theorem legal_flat: Legal (flat (X:=X) I) := legal_fun fun _ _ a => plot_fun fun _ r _ _ => a.reindex r
theorem legal_roll: Legal (roll (X:=X) (I:=I)) := legal_fun fun _ _ h => plot_fun fun _ r _ p =>
  plot_fun fun W t _ a => ((plot_val ((h.reindex r).reindex t)).app
    ((((legal_ieval W).app (legal_auto I W)).app (legal_auto I W) |>.app (p.reindex t)).app a))
theorem legal_map: Legal (map (X:=X) (Y:=Y) (I:=I)) := legal_fun fun _ _ h => plot_fun fun _ r _ p =>
  plot_fun fun W t _ a => (((Hom.legal_image.map (legal_auto X W)).app (legal_auto Y W)).app
    ((plot_val (p.reindex t)).app a)).app ((plot_val ((h.reindex r).reindex t)).app a)
theorem legal_act: Legal (act (X:=X) (Y:=Y) (I:=I)) := legal_fun fun _ _ h => plot_fun fun _ r _ p =>
  (legal_map.map (h.reindex r)).app (plot_fun fun _ t _ _ => p.reindex t)
theorem ext {A B: Swatch I X} (e: ∀ i,A.val i = B.val i) : A = B :=
  Subtype.ext (funext e)
@[simp] theorem flat_val (U: X.Sub) (i: I) : (flat I U).val i = U:= rfl
@[simp] theorem roll_val (π: Arr I I) (i) : (A.roll π).val i = A.val (π i) := rfl
@[simp] theorem map_val (f: Lane I X Y) (i) : (A.map f).val i = (f.val i).image (A.val i) := rfl
@[simp] theorem act_val (f: HX.Hom X Y) (i) : (A.act f).val i = f.image (A.val i) := rfl
theorem act_id: A.act (Hom.id _) = A:= by
  refine ext fun i => ?_
  apply Sub.ext;intro
  simp [Hom.mem_image]
end
variable [HFinite I] [Nonempty I] (A B D: Swatch I X)
def loss: G.R:= ravg fun i => (A.val i).leak (B.val i)
def vol: G.R:= ravg fun i => (A.val i).dim
def Like: Prop:= A.loss B = 0 ∧ B.loss A = 0
def Soft (p: X.End) : Prop:= (A.act p).loss A = 0
variable [Testable I]
private theorem la24:Legal (fun i => (A.val i).leak (B.val i)):=
  legal_fun fun W _ a => ((Sub.legal_leak.map (legal_auto X W)).app (A.2.map a)).app (B.2.map a)
private theorem va24:Legal (fun i => (A.val i).dim):=
  legal_fun fun W _ a => (Sub.legal_dim.map (legal_auto X W)).app (A.2.map a)
private theorem av24:Legal (@ravg G I _ _):=
  (((legal_ravg.app (legal_auto I)).app (fun _ => plot_proof fun _ => (inferInstance:Testable I))).app
    (fun _ => plot_proof fun _ => (inferInstance:HFinite I))).app (fun _ => plot_proof fun _ => (inferInstance:Nonempty I))
theorem legal_loss: Legal (loss (X:=X) (I:=I)) :=legal_fun fun _ _ a => plot_fun fun _ r _ b =>
  av24.map (plot_fun fun W t _ i => ((Sub.legal_leak.map (legal_auto X W)).app
    ((plot_val ((a.reindex r).reindex t)).app i)).app ((plot_val (b.reindex t)).app i))
theorem legal_vol: Legal (vol (X:=X) (I:=I)) :=legal_fun fun _ _ a =>
  av24.map (plot_fun fun W r _ i => (Sub.legal_dim.map (legal_auto X W)).app ((plot_val (a.reindex r)).app i))
theorem lift_avg_le {f g: I → G.R}
    (e: ∀ i,f i ≤ g i) (hf: Legal f:= by assumption) (hg: Legal g:= by assumption) :
    ravg f ≤ ravg g :=
  ravg_mono hf hg e
theorem loss_nonneg: 0 ≤ A.loss B:= by
  unfold loss
  rw [← ravg_const (I:=I) 0]
  exact lift_avg_le (fun _ => Sub.leak_nonneg ..) (legal_fun fun W _ _ => legal_auto 0 W) (la24 A B)
@[simp] theorem loss_self: A.loss A = 0:= by simp [loss]
theorem triangle: A.loss D ≤ A.loss B + B.loss D:= by
  unfold loss
  rw [← ravg_add (la24 A B) (la24 B D)]
  exact lift_avg_le (fun _ => Sub.leak_triangle ..) (la24 A D)
    (legal_fun fun _ _ a => (Scale.legal_add.map ((la24 A B).map a)).app ((la24 B D).map a))
theorem volume_balance: A.loss B + B.vol = B.loss A + A.vol:= by
  unfold loss vol
  rw [← ravg_add (la24 A B) (va24 B),← ravg_add (la24 B A) (va24 A)]
  congr 1
  funext i
  rw [Sub.leak,Sub.leak,inf_comm]
  abel
@[simp] theorem flat_loss (U V: X.Sub) : (flat I U).loss (flat I V) = U.leak V:= by simp [loss]
@[simp] theorem flat_vol (U: X.Sub) : (flat I U).vol = U.dim:= by simp [vol]
@[simp] theorem flat_like {U V: X.Sub} : (flat I U).Like (flat I V) ↔ U = V:= by
  rw [Like,flat_loss,flat_loss,Sub.leak_eq_zero,Sub.leak_eq_zero]
  exact le_antisymm_iff.symm
theorem roll_loss {π: Arr I I} (bij: Function.Bijective π) :
    (A.roll π).loss (B.roll π) = A.loss B:= by
  simp only [loss,roll_val]
  exact ravg_reindex (I:=I) (J:=I) (g:=G) π (f:=fun i => (A.val i).leak (B.val i)) (legal_ieval_const π) bij (la24 A B)
theorem roll_vol {π: Arr I I} (bij: Function.Bijective π) :
    (A.roll π).vol = A.vol:= by
  simp only [vol,roll_val]
  exact ravg_reindex (I:=I) (J:=I) (g:=G) π (f:=fun i => (A.val i).dim) (legal_ieval_const π) bij (va24 A)
theorem map_loss_le (f: Lane I X Y) : (A.map f).loss (B.map f) ≤ A.loss B:= by
  simp only [loss,map_val]
  exact lift_avg_le (fun _ => Hom.leak_image_le ..) (la24 (A.map f) (B.map f)) (la24 A B)
theorem like_refl: A.Like A:= ⟨A.loss_self,A.loss_self⟩
variable {A B D}
theorem zero_trans (l: A.loss B = 0) (r: B.loss D = 0) : A.loss D = 0 :=
  le_antisymm ((triangle A B D).trans_eq (by rw [l,r,add_zero])) (loss_nonneg ..)
namespace Like
omit [Testable I] in
theorem symm (h: A.Like B) : B.Like A:= ⟨h.2,h.1⟩
theorem trans (l: A.Like B) (r: B.Like D) : A.Like D :=
  ⟨zero_trans l.1 r.1,zero_trans r.2 l.2⟩
theorem vol (h: A.Like B) : A.vol = B.vol:= by
  simpa [h.1,h.2] using volume_balance B A
theorem loss {A' B' : Swatch I X} (a: A.Like A') (b: B.Like B') : A.loss B = A'.loss B' := by
  apply le_antisymm
  · simpa [a.1,b.2] using (triangle A A' B).trans (add_le_add le_rfl (triangle A' B' B))
  · simpa [a.2,b.1] using (triangle A' A B').trans (add_le_add le_rfl (triangle A B B'))
theorem map (h: A.Like B) (f: Lane I X Y) : (A.map f).Like (B.map f) :=
  ⟨le_antisymm ((map_loss_le ..).trans_eq h.1) (loss_nonneg ..),
   le_antisymm ((map_loss_le ..).trans_eq h.2) (loss_nonneg ..)⟩
theorem act (h: A.Like B) (f: HX.Hom X Y) : (A.act f).Like (B.act f) :=
  h.map _
theorem roll (h: A.Like B) {π: Arr I I} (bij: Function.Bijective π) :
    (A.roll π).Like (B.roll π) := by simp only [Like,roll_loss _ _ bij]; exact h
end Like
theorem soft_of_all {p: X.End} (h: ∀ i,p.image (A.val i) ≤ A.val i) : A.Soft p:= by
  simp only [Soft,loss,act_val,fun i => Sub.leak_eq_zero.mpr (h i),ravg_const]
end Swatch
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Buckle
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Swatch
open NSA Growth Obj
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X Y: C.Obj}
  {I: NSA.Obj.{0}}
def flap (A: Swatch I X) (p: X.End) (π: Arr I I) : Swatch I X :=
  ⟨fun i => p.gate (A.val i) (A.val (π i)),legal_fun fun W _ h =>
    (((Hom.legal_gate.map (legal_auto X W)).app (legal_auto p W)).app (A.2.map h)).app
      (A.2.map ((legal_ieval_const π).map h))⟩
@[simp] theorem flap_val (A: Swatch I X) (p: X.End) (π: Arr I I) (i) :
    (A.flap p π).val i = p.gate (A.val i) (A.val (π i)) := rfl
theorem legal_flap: Legal (flap (I:=I) (X:=X)) :=legal_fun fun _ _ a =>
  plot_fun fun _ r _ b => plot_fun fun _ s _ c => plot_fun fun W t _ h =>
    let l:=plot_val (((a.reindex r).reindex s).reindex t)
    let x:=legal_auto I W
    (((Hom.legal_gate.map (legal_auto X W)).app ((b.reindex s).reindex t)).app (l.app h)).app
      (l.app ((((legal_ieval.map x).app x).app (c.reindex t)).app h))
private def ls24 (A:Swatch I X) (p:X.End):Swatch I X:=A.act p
private def ds24 (A:Swatch I X) (p:X.End):Swatch I X:=
  ⟨fun i => p.dusk (A.val i),legal_fun fun W _ h =>
    ((Hom.legal_dusk.map (legal_auto X W)).app (legal_auto p W)).app (A.2.map h)⟩
private theorem plus24 {f g:I → G.R} (a:Legal f) (b:Legal g):Legal (fun i => f i+g i):=
  legal_fun fun W _ h => ((Scale.legal_add W).app (a.map h)).app (b.map h)
variable [HFinite I] [Nonempty I] [Testable I]
theorem spin {π: Arr I I} (bij: Function.Bijective π) (f g: I → G.R)
    (a: Legal f:= by assumption) (b: Legal g:= by assumption) :
    ravg (fun i => f i + g (π i)) = ravg (fun i => f i + g i) := by
  have c:Legal (fun i => g (π i)):=legal_fun fun _ _ h => b.map ((legal_ieval_const π).map h)
  rw [ravg_add a c,ravg_reindex π (legal_ieval_const π) bij b,ravg_add a b]
theorem flap_vol (A: Swatch I X) {p: X.End} (hp: p.Projector)
    {π: Arr I I} (bij: Function.Bijective π) :
    (A.flap p π).vol = A.vol:= by
  simp only [vol,flap_val,hp.gate_dim]
  rw [spin bij (fun i => (p.image (A.val i)).dim) (fun i => (p.dusk (A.val i)).dim) (va24 (A.act p)) (va24 (ds24 A p))]
  simp only [Hom.save_dim]
omit [HFinite I] [Nonempty I] [Testable I] in
private theorem mirror {p: X.End} {f g: HX.Hom X Y} (e: g.comp p = f.comp p)
    {U: X.Sub} (h: ∀ {x: X.El ⊤},U.contains x → p x = x) :
    g.image U ≤ f.image U:= by
  refine Hom.image_le_iff.mpr fun x hx => Hom.mem_image.mpr ⟨x,hx,?_⟩
  rw [← h hx,← Hom.comp_apply,← e,Hom.comp_apply]
variable {p: X.End} {q: Y.End} {π: Arr I I}
theorem map_flap (A: Swatch I X) (B: Swatch I Y)
    (hp: p.Projector) (bij: Function.Bijective π)
    (f g: Lane I X Y)
    (comm: ∀ i,(f.val i).comp p = q.comp (f.val i))
    (lo: ∀ i,(g.val i).comp p = (f.val i).comp p)
    (hi: ∀ i,(g.val i).comp (Hom.id X - p) = (f.val (π i)).comp (Hom.id X - p)) :
    ((A.flap p π).map g).loss (B.flap q π) ≤ (A.map f).loss B:= by
  let l i:= ((f.val i).image (p.image (A.val i))).leak (q.image (B.val i))
  let d i:= ((f.val i).image (p.dusk (A.val i))).leak (q.dusk (B.val i))
  have hl:Legal l:=la24 ((A.act p).map f) (B.act q)
  have hd:Legal d:=la24 ((ds24 A p).map f) (ds24 B q)
  have k:Legal (fun i => d (π i)):=legal_fun fun _ _ a => hd.map ((legal_ieval_const π).map a)
  simp only [loss,map_val,flap_val]
  calc
    _ ≤ ravg (fun i => l i + d (π i)) := by
        refine lift_avg_le (fun i => ?_) (la24 ((A.flap p π).map g) (B.flap q π)) (plus24 hl k)
        rw [Hom.gate,Hom.image_sup,Hom.gate]
        apply (Sub.leak_sup_le ..).trans
        exact add_le_add (Sub.leak_mono_left (mirror (lo i) (fun h => hp.fixed h)) _)
          (Sub.leak_mono_left (mirror (hi i)
            (fun h => hp.compl.fixed (hp.dusk_le _ h))) _)
    _ = ravg (fun i => l i + d i) := spin bij l d hl hd
    _ ≤ _:= lift_avg_le (fun i => Hom.leak_split_le p q (comm i) _ _) (plus24 hl hd) (la24 (A.map f) B)
theorem act_flap (A: Swatch I X) (B: Swatch I Y)
    (hp: p.Projector) (bij: Function.Bijective π) {f: HX.Hom X Y}
    (comm: f.comp p = q.comp f) :
    ((A.flap p π).act f).loss (B.flap q π) ≤ (A.act f).loss B :=
  map_flap A B hp bij _ _ (fun _ => comm) (fun _ => rfl) (fun _ => rfl)
theorem flap_loss_le (A B: Swatch I X) (hp: p.Projector) (bij: Function.Bijective π) :
    (A.flap p π).loss (B.flap p π) ≤ A.loss B:= by
  simpa only [act_id] using act_flap A B hp bij (q:=p) (f:=Hom.id X)
    (by rw [Hom.id_comp,Hom.comp_id])
omit [Testable I] in
theorem Soft.twice {A: Swatch I X} (s: A.Soft p) (hp: p.Projector)
    (inv: Function.Involutive π) : ((A.flap p π).flap p π).Like A:= by
  have e (i) : ((A.flap p π).flap p π).val i = p.gate (A.val i) (A.val i) := by
    rw [flap_val,flap_val,flap_val,inv,Hom.gate,(hp.gate_parts ..).1,(hp.gate_parts ..).2]
    rfl
  simp only [Like,loss,e,hp.leak_gate_self,Hom.Projector.gate_self_leak]
  exact ⟨s,s⟩
theorem flap_loss {A B: Swatch I X} (a: A.Soft p) (b: B.Soft p)
    (hp: p.Projector) (inv: Function.Involutive π) :
    (A.flap p π).loss (B.flap p π) = A.loss B:= by
  refine le_antisymm (flap_loss_le A B hp inv.bijective) ?_
  exact ((a.twice hp inv).loss (b.twice hp inv)).symm.trans_le
    (flap_loss_le _ _ hp inv.bijective)
theorem Soft.flip {A: Swatch I X} (s: A.Soft p) (hp: p.Projector)
    (inv: Function.Involutive π) :
    (A.flap (Hom.id X - p) π).loss ((A.flap p π).roll π) = 0:= by
  apply le_antisymm _ (loss_nonneg ..)
  unfold Soft at s
  rw [← s]
  simp only [loss,roll_val,flap_val,act_val]
  refine lift_avg_le (fun i => ?_) (la24 (A.flap (Hom.id X - p) π) ((A.flap p π).roll π)) (la24 (A.act p) A)
  rw [inv]
  exact hp.gate_flip_leak ..
theorem act_flap_flip (A: Swatch I X) {B: Swatch I Y} (s: B.Soft q)
    (hp: p.Projector) (hq: q.Projector) (inv: Function.Involutive π)
    {f: HX.Hom X Y} (comm: f.comp p = (Hom.id Y - q).comp f) :
    ((A.flap p π).act f).loss ((B.flap q π).roll π) ≤ (A.act f).loss B:= by
  apply (triangle _ (B.flap (Hom.id Y - q) π) _).trans
  rw [s.flip hq inv,add_zero]
  exact act_flap A B hp inv.bijective comm
end OAI.NumberTheory.RankCircuits.HX.Swatch
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Pliable
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj Swatch
variable {G: Scale} {kx ky: Sig G} {C: HX G kx} {D: HX G ky}
  {X: C.Obj} {Y: D.Obj}
namespace Hom.Projector
variable {p: X.End}
theorem dusk_eq (h: p.Projector) {U} (a: p.image U ≤ U) :
    p.dusk U = (id X - p).image U:= by
  refine le_antisymm (h.dusk_le _) (le_inf (image_le_iff.mpr fun _ e => ?_) ?_)
  · rw [Hom.sub_apply,id_apply]; exact U.sub_mem e (a (p.mem_image_of_mem e))
  · rw [← h.range_compl]; exact image_le_range ..
theorem locks_gate (h: p.Projector) (U V) : p.image (p.gate U V) ≤ p.gate U V:= by
  rw [(h.gate_parts ..).1]; exact le_sup_left
end Hom.Projector
namespace CutMap
variable (f: CutMap X Y)
def Posts (p: X.End) (q: Y.End) :=
  ∀ U,q.image (f U) ≤ f (p.image U)
structure Sync (p: X.End) (q: Y.End) : Prop where
  cold: p.Projector
  hot: q.Projector
  positive: f.Posts p q
  negative: f.Posts (Hom.id X - p) (Hom.id Y - q)
def Gentle:= ∃ b: G.R,∀ U V,(f U).leak (f V) ≤ b * U.leak V
namespace Sync
variable {f} {p: X.End} {q: Y.End}
    (k: f.Sync p q)
include k
theorem complement: f.Sync (Hom.id X - p) (Hom.id Y - q) :=
  ⟨k.cold.compl,k.hot.compl,k.negative,by rw [sub_sub_cancel,sub_sub_cancel]; exact k.positive⟩
theorem hot_lock {U} (a: p.image U ≤ U) : q.image (f U) ≤ f U :=
  (k.positive _).trans (f.mono a)
theorem image {U} (a: p.image U ≤ U) : q.image (f U) = f (p.image U) := by
  refine le_antisymm (k.positive _) ((le_inf (f.mono a) ?_).trans (k.hot.inf_range _))
  rw [← k.hot.ker_compl]
  have d: (Hom.id X - p).image (p.image U) = ⊥ :=
    bot_unique (Hom.image_le_iff.mpr fun x h => Sub.mem_bot.mpr (by simp [k.cold.fixed h]))
  intro _ x h
  have t:= k.negative (p.image U)
  rw [d,f.bot] at t
  exact Hom.mem_ker.mpr (Sub.mem_bot.mp (t (Hom.mem_image_of_mem _ h)))
theorem dusk {U} (a: p.image U ≤ U) : q.dusk (f U) = f (p.dusk U) := by
  rw [k.hot.dusk_eq (k.hot_lock a),k.cold.dusk_eq a]
  exact k.complement.image (by rw [← k.cold.dusk_eq a]; exact inf_le_left)
theorem gate {U V} (a: p.image U ≤ U) (b: p.image V ≤ V) :
    f (p.gate U V) = q.gate (f U) (f V) := by
  have h:= k.cold.locks_gate U V
  rw [← k.hot.gate_self (k.hot_lock h),Hom.gate,k.image h,k.dusk h,
    (k.cold.gate_parts ..).1,(k.cold.gate_parts ..).2,Hom.gate,k.image a,k.dusk b]
end Sync
variable {I: NSA.Obj.{0}}
def forward (A: Swatch I X) : Swatch I Y:= ⟨fun i => f (A.val i),legal_fun fun _ _ h => f.legal.map (A.2.map h)⟩
theorem legal_forward: Legal (f.forward (I:=I)) :=legal_fun fun _ _ a =>
  plot_fun fun _ s _ i => f.legal.map ((plot_val (a.reindex s)).app i)
variable [HFinite I] [Nonempty I] [Testable I]
    {f} {A B: Swatch I X} {p: X.End} {q: Y.End}
theorem Gentle.zero (g: f.Gentle) (h: A.loss B = 0) :
    (f.forward A).loss (f.forward B) = 0:= by
  obtain ⟨b,k⟩ := g
  refine le_antisymm ?_ (loss_nonneg ..)
  calc
    _ ≤ ravg (fun i => b * (A.val i).leak (B.val i)) :=
      lift_avg_le (fun _ => k ..) (la24 (f.forward A) (f.forward B))
        (legal_fun fun W _ i => ((Scale.legal_mul W).app (legal_auto b W)).app ((la24 A B).map i))
    _ = _:= by rw [ravg_mul _ (la24 A B),← loss,h,mul_zero]
theorem Gentle.like (g: f.Gentle) (h: A.Like B) :
    (f.forward A).Like (f.forward B) := ⟨g.zero h.1,g.zero h.2⟩
variable {π: Arr I I}
private theorem flap_like (h: A.Like B) (hp: p.Projector) (s: Function.Involutive π) :
    (A.flap p π).Like (B.flap p π) :=
  ⟨le_antisymm ((flap_loss_le _ _ hp s.bijective).trans_eq h.1) (loss_nonneg ..),
   le_antisymm ((flap_loss_le _ _ hp s.bijective).trans_eq h.2) (loss_nonneg ..)⟩
theorem Sync.flap (k: f.Sync p q) (g: f.Gentle) (a: A.Soft p) (s: Function.Involutive π) :
    (f.forward (A.flap p π)).Like ((f.forward A).flap q π) := by
  let B:= (A.flap p π).flap p π
  have h: B.Like A:= a.twice k.cold s
  have e: f.forward (B.flap p π) = (f.forward B).flap q π :=
    Swatch.ext fun _ => k.gate (k.cold.locks_gate ..) (k.cold.locks_gate ..)
  refine (g.like (flap_like h.symm k.cold s)).trans ?_
  rw [e]
  exact flap_like (g.like h) k.hot s
end CutMap
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Rig
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open NSA Growth HX HX.Obj HX.Swatch Dice
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X: C.Obj} {n: (fixed ℕ)}
structure Rig (n: (fixed ℕ)) (X: C.Obj) where
  short: G.Mod n
  mask: (fixed ℕ) → X.End
  xorLane: Dice n → X.Aut
  legal_mask: Legal mask
  legal_lane: Legal xorLane
  proj k: (mask k).Projector
  comm k l: (mask k).comp (mask l) = (mask l).comp (mask k)
  xor_mul x y: xorLane (turn x y) = xorLane x * xorLane y
  bright x k: plain x k →
    (xorLane x).hom.comp (mask k) = (mask k).comp (xorLane x)
  dark x k: ¬ plain x k →
    (xorLane x).hom.comp (mask k) = (Hom.id X - mask k).comp (xorLane x)
namespace Rig
variable (r: Rig n X)
structure Walks (a: (fixed ℕ) → (Swatch (Dice n) X)) : Prop where
  nice: Legal a
  step (k) : k < n → a (k+1) = (a k).flap (r.mask k) (switch k)
def fixup (A: (Swatch (Dice n) X)) : (Swatch (Dice n) X) := A.map ⟨fun x => (r.xorLane x).hom,r.legal_lane⟩
theorem legal_fixup: Legal r.fixup:=legal_fun fun W _ h =>
  (legal_map.map h).app (r.legal_lane W)
@[simp] theorem fixup_val (A: (Swatch (Dice n) X)) (x) :
    (r.fixup A).val x = (r.xorLane x).image (A.val x) := rfl
@[simp] theorem fixup_loss (A B: (Swatch (Dice n) X)) : (r.fixup A).loss (r.fixup B) = A.loss B:= by
  simp [loss]
@[simp] theorem fixup_vol (A: (Swatch (Dice n) X)) : (r.fixup A).vol = A.vol:= by simp [vol]
@[simp] theorem xor_blank: r.xorLane blank = 1:= by
  have e:= (r.xor_mul blank blank).symm
  rw [turn_self] at e
  exact mul_right_cancel (e.trans (one_mul _).symm)
def Shaded (A: (Swatch (Dice n) X)) := ∀ j,A.Soft (r.mask j)
variable {r}
variable {a b: (fixed ℕ) → Swatch (Dice n) X}
theorem flap_turn (A: (Swatch (Dice n) X)) (x: Dice n) (p: X.End) (k: (fixed ℕ)) :
    (A.flap p (switch k)).roll (turn x) = (A.roll (turn x)).flap p (switch k) := by
  refine Swatch.ext fun i => ?_
  simp only [roll_val,flap_val,switch]
  rw [← turn_assoc,← turn_assoc,turn_comm x (single k)]
theorem Walks.roll (h: r.Walks a) (x: Dice n) : r.Walks (fun k => (a k).roll (turn x)) where
  nice:= by
    have j: Legal a:= h.nice
    exact legal_fun fun W _ i => (legal_roll.map (j.map i)).app (legal_auto _ W)
  step k l:= by rw [h.step k l,flap_turn]
private theorem telescope {f: (fixed ℕ) → G.R} (g: G.Mod n) (l: Legal f)
    (e: ∀ i < n,f (i+1) = f i) : f n = f 0 :=
  le_antisymm (l.descend g (fun i h => (e i h).le)) (l.ascend g (fun i h => (e i h).ge))
variable [Testable (Dice n)]
theorem Walks.volume (h: r.Walks a) : (a n).vol = (a 0).vol:= by
  have j: Legal a:= h.nice
  exact telescope (f:=fun i => (a i).vol) r.short (legal_fun fun _ _ i => legal_vol.map (j.map i))
    fun i l => by rw [h.step i l,flap_vol _ (r.proj _) (turn_inv _).bijective]
theorem Walks.shaded (h: r.Walks a) (s: r.Shaded (a 0)) {k} (hk: k ≤ n) :
    r.Shaded (a k) := by
  intro p
  have j: Legal a:= h.nice
  unfold Soft
  refine le_antisymm (le_trans ?_ (s p).le) (loss_nonneg ..)
  refine Legal.descend (f:=fun i => ((a i).act (r.mask p)).loss (a i))
    (legal_fun fun W _ i => (legal_loss.map ((Swatch.legal_act.map (j.map i)).app
      (legal_auto _ W))).app (j.map i)) (n:=k)
    (r.short.of_between (trop_hnatCast _) (hnatCast_le.mpr hk)) fun i l => ?_
  rw [h.step i (l.trans_le hk)]
  exact act_flap _ _ (r.proj _) (turn_inv _).bijective (r.comm ..)
theorem Walks.loss_eq (h: r.Walks a) (g: r.Walks b)
    (s: r.Shaded (a 0)) (t: r.Shaded (b 0)) :
    (a n).loss (b n) = (a 0).loss (b 0) := by
  have j: Legal a:= h.nice
  have k: Legal b:= g.nice
  refine telescope (f:=fun i => (a i).loss (b i)) r.short (legal_fun fun _ _ i =>
    (legal_loss.map (j.map i)).app (k.map i)) fun i l => ?_
  rw [h.step i l,g.step i l]
  exact flap_loss (h.shaded s l.le _) (g.shaded t l.le _) (r.proj _) (turn_inv _)
theorem Shaded.roll {A} (h: r.Shaded A) (x) : r.Shaded (A.roll (turn x)) := by
  intro j
  change ((A.act _).roll _).loss _ = _
  rw [roll_loss _ _ (turn_inv _).bijective]
  exact h j
theorem Walks.offset (h: r.Walks a) (s: r.Shaded (a 0)) (x)
    (lit: (a 0).Soft (r.xorLane x)) :
    ((a n).act (r.xorLane x)).loss ((a n).roll (turn x)) = 0:= by
  let p:= r.xorLane x
  have j: Legal a:= h.nice
  have w:Legal (fun k => ((a k).act p).loss ((a k).roll (turn (fore x k)))):=
    (legal_fun fun W _ i => (legal_loss.map ((Swatch.legal_act.map (j.map i)).app
      (legal_auto p.hom W))).app ((legal_roll.map (j.map i)).app
      (legal_turn.map ((legal_fore.map (legal_auto x W)).app i))))
  have e:=w.descend r.short fun k l => by
      rw [h.step k l]
      by_cases g: plain x k
      · rw [fore_plain _ _ g,flap_turn]
        exact act_flap (a k) ((a k).roll (turn (fore x k))) (r.proj k) (turn_inv (single k)).bijective (r.bright x k g)
      · have w (Z: (Swatch (Dice n) X)) : Z.roll (turn (fore x (k+1))) =
            (Z.roll (turn (fore x k))).roll (switch k) := by
          refine Swatch.ext fun i => ?_
          simp only [roll_val,fore_busy _ _ g,switch]
          rw [turn_comm (single k) (fore x k),turn_assoc]
        rw [w,flap_turn]
        exact act_flap_flip (a k) ((h.shaded s l.le).roll (fore x k) k) (r.proj k) (r.proj k) (turn_inv (single k))
          (r.dark x k g)
  rw [fore_zero,fore_end,
    show (a 0).roll (turn blank) = a 0 from Swatch.ext fun _ => by simp] at e
  exact le_antisymm (e.trans_eq lit) (loss_nonneg ..)
omit [Testable (Dice n)] in
theorem fixup_roll (A: (Swatch (Dice n) X)) (x) :
    r.fixup (A.roll (turn x)) = ((r.fixup A).act (r.xorLane x)).roll (turn x) := by
  refine Swatch.ext fun i => ?_
  simp only [roll_val,act_val,fixup_val]
  rw [← Iso.image_mul,← r.xor_mul,turn_twice]
theorem Walks.coherent (h: r.Walks a) (s: r.Shaded (a 0)) (x)
    (lit: (a 0).Soft (r.xorLane x)) :
    (r.fixup (a n)).loss ((r.fixup (a n)).roll (turn x)) = 0:= by
  convert h.offset s x lit using 1
  simp only [loss,fixup_val,roll_val,act_val]
  congr 1
  funext i
  rw [← Iso.leak_image (r.xorLane (turn x i)) ((r.xorLane x).image _) _,
    ← Iso.image_mul,← r.xor_mul,turn_comm _ x,turn_twice]
end Rig
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
