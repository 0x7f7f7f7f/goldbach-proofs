import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P072
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Mask Flag IPred
namespace Mask
variable {A:NSA.Obj.{0}} (x:(Arr A (fixed ℕ)))
def wall (k:(fixed ℕ)):IPred A:=(by refine (im (ad (ad (ad start A) k) x) _).pick ?_;exact (fun ρ a=>ρ.1.2≤ρ.2 a))
@[simp] theorem mem_wall (a:A) (k):a∈wall x k↔k≤x a:=by (refine (ask (ad (ad (ad (ad start A) k) x) a) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,k⟩,x⟩,a⟩);rfl
lemma lic_invS:Legal (Mask.inv (A:=A)) :=
  legal_fun fun T _ h=>plot_read _ _ _ (plot_push _ _ (legal_auto _ T) h)
lemma lic_wallS:Legal (wall x):=by
  refine legal_fun fun T _ h => ?_
  dsimp only [wall,Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start,Pin21.im]
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ T) h) (legal_auto x T))
lemma lic_levelS {n:fixed ℕ}:Legal (fun i:HFin n=>wall x (hval i+1)) :=
  legal_fun fun T _ h=>(lic_wallS x).map
    (Lift.plot_map₂ (· + ·) (legal_hval.map h) (legal_auto (1:fixed ℕ) T))
lemma stepS {v w:fixed ℕ}:v<w→v+1≤w:=by
  refine (ask (ad (ad start v) w) _).use ?_
  rintro ⟨⟨_,v⟩,w⟩
  exact id
end Mask
lemma pair_tick (F X:V.Flag) (U:V.Sub) (a:(fixed ℝ)) (m:G.Mod a)
    (h:∀ t,a<t→t≤a+1→X.cut t=U) :
    F.pair (X⊓V.const (a+1) (m.add G.mod_one)) - F.pair (X⊓V.const a)=F.moment U:=by
  have p:=Piece.integral_pulse a (a+1) m (m.add G.mod_one) (F.moment U)
  rw [Scale.res_add m G.mod_one] at p
  simp at p
  rw [←p,pair_comm F,pair_comm F,pair,pair]
  have lm:Legal F.moment:=(legal_moment.app (legal_auto V)).app (legal_auto F)
  rw [lift_layer _ _ lm,lift_layer _ _ lm,← Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext;intro t
  simp only [Piece.sub_val,density_val,Piece.pulse_val]
  rw [cut_inf,cut_inf,cut_const,cut_const,sub_sub_sub_cancel_right]
  split_ifs with s e
    <;> simp
    <;> grind
variable {A:NSA.Obj.{0}} {s:Screen A V} {X:V.Flag}
namespace Screen.Paint
variable (F:V.Flag) (x:(Arr A (fixed ℕ))) (n:(fixed ℕ)) [G.Small (HFin n)]
set_option maxHeartbeats 550000 in
private lemma unit_wall (h:s.Paint (fun a=>x a) X) (l:∀ a,x a≤n) :
    F.pair X=Scale.sum (fun i:HFin n=>F.moment (s.atSet (wall x (hval i+1)))):=by
  have m:G.Mod n:=by simpa using G.small_mod (HFin n)
  have a:=s.paint_const 0 G.mod_zero
  have b:=s.paint_const n m
  let f (i:(fixed ℕ)):=F.pair (X⊓V.const ((min i n:(fixed ℕ)):(fixed ℝ)) (by
    exact Scale.Mod.of_between m (trop_hnatCast _) (hnatCast_le.mpr (min_le_right ..))))
  have lf:Legal f:=by
    unfold f
    refine legal_fun fun T i h=>(((legal_pair T).app (legal_auto V T)).app (legal_auto F T)).app ?_
    refine (((legal_inf T).app (legal_auto V T)).app (legal_auto X T)).app ?_
    exact (((legal_const T).app (legal_auto V T)).app
      (Lift.plot_map (fun j:ℕ=>(j:ℝ)) (Lift.plot_map₂ min h (legal_auto n T)))).app (plot_proof _)
  rw [show F.pair X=f n - f 0 by
    unfold f
    simp only [min_self,min_eq_left (show 0≤n by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);omega),hnatCast_zero]
    rw [inf_of_le_left (h.mono b (fun a=>hnatCast_le.mpr (l a))),
      inf_of_le_right (a.mono h (fun a=>trop_hnatCast _)),const_zero,pair_zero,sub_zero],
    ←lf.sum_step n]
  congr 1;funext i
  have r:hval i<n:=by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact i.isLt
  have p:G.Mod (hval i):=Scale.Mod.of_between m (trop_hnatCast _) (hnatCast_le.mpr r.le)
  unfold f
  simp only [min_eq_left r.le,min_eq_left (stepS r),
    hnatCast_add,hnatCast_one]
  refine pair_tick _ _ _ _ p fun t lo hi=>h.slice ?_
  simp;intro a
  constructor
  · intro h;apply hi.trans;rw [← hnatCast_one,← hnatCast_add];exact hnatCast_le.mpr h
  · exact fun h=>stepS (hnatCast_lt.mp (lo.trans_le h))
variable {u:(fixed ℝ)}
lemma rise (h:s.Paint (fun a=>u*x a) X) (l:∀ a,x a≤n)
    (p:0≤u) (m:G.Mod u) :
    F.pair X =
    G.res u*Scale.sum (fun i:HFin n=>F.moment (s.atSet (wall x (hval i+1)))):=by
  have k:=s.paint_ink n x l 1 (by simpa using G.small_mod (HFin n)) G.mod_one
  simp only [one_mul] at k
  rw [←unit_wall F x n k l,h.eq (k.scale p m) (by simp),pair_comm F,scale_pair,pair_comm F,
    max_eq_left (by simpa using (Scale.res_le_iff G.mod_zero m).mpr (.of_le p))]
set_option maxHeartbeats 550000 in
lemma fall (h:s.Paint (fun a => -u*x a) X) (l:∀ a,x a≤n)
    (p:0≤u) (m:G.Mod u) :
    F.pair X=G.res u*Scale.sum (fun i:HFin n =>
      F.moment (s.atSet (Mask.inv (wall x (hval i+1)))) - F.tr):=by
  have mn:G.Mod n:=by simpa using G.small_mod (HFin n)
  let y:(Arr A (fixed ℕ)):=(by refine (im (ad (ad (ad start A) n) x) _).pick ?_;exact (fun ρ a=>ρ.1.2 - ρ.2 a))
  have k:=rise F y n ((h.shift (u*n) (m.mul mn)).congr (by
    intro a;(revert l;refine (ask (ad (ad (ad (ad (ad start A) x) n) u) a) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,x⟩,n⟩,u⟩,a⟩ l);rw [Nat.cast_sub (l a)];ring))
    (by (refine (ask (ad (ad (ad start A) n) x) _).use ?_;rintro ⟨⟨⟨_,A⟩,n⟩,x⟩);simp) p m
  rw [pair_comm F,shift_pair,pair_comm _ F,Scale.res_mul m mn] at k
  let f:(Arr (HFin n) (HFin n)):=(by refine (im (ad start n) _).pick ?_;exact (fun ρ=>Fin.rev))
  have hl:Legal (fun i:HFin n=>F.moment (s.atSet (Mask.inv (wall x (hval i+1))))) :=
    legal_fun fun T i h=>((legal_moment.app (legal_auto V)).app (legal_auto F)).map
      ((s.legal_atSet).map (lic_invS.map ((lic_levelS x).map h)))
  rw [Scale.sum_sub hl (legalK F.tr),Scale.sum_const,hcard_hFin,mul_sub,
    ←mul_assoc]
  rw [eq_sub_iff_add_eq,k]
  congr 1
  have hf:Function.Involutive (fun i=>f i):=by intro x;(refine (ask (ad (ad start n) x) _).use ?_;rintro ⟨⟨_,n⟩,x⟩);simp
  apply Scale.sum_bij (fun i=>f i) (legal_ieval_const f) hf.bijective hl
  intro i
  congr 2
  apply ipred_ext
  simp;intro a
  (refine (ask (ad (ad (ad (ad (ad start n) i) A) x) a) _).use ?_;rintro ⟨⟨⟨⟨⟨_,n⟩,i⟩,A⟩,x⟩,a⟩)
  simp only [Fin.val_rev]
  omega
end Screen.Paint
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Mask IPred Flag
open scoped Classical
variable {A I:NSA.Obj.{0}}
namespace Screen
def mass (s:Screen A V) (F:V.Flag) (p:IPred A):=F.moment (s.atSet p)
lemma legal_mass (s:Screen A V):Legal s.mass:=by unfold mass;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (legal_moment w5) (legal_auto V w5)) (w4.reindex w6)) (Plot.app (legal_atSet s w5) w8)))))))
variable (s:Screen A V)
variable {F:V.Flag} {p q:IPred A}
lemma mass_mono (h:F.Within 0 1) (l:∀ a,a∈p→a∈q) :
    s.mass F p ≤ s.mass F q:=moment_mono h (s.mono l)
lemma mass_none (F) (l:∀ a,a∉p):s.mass F p=0:=by
  rw [mass,s.none l,moment_bot]
lemma mass_nonneg (h:F.Within 0 1) (p):0 ≤ s.mass F p:=moment_nonneg h _
lemma mass_all (F) (l:∀ a,a∈p):s.mass F p=F.tr:=by
  rw [mass,s.all l,moment_top]
def count (e:(Arr I (IPred A))) (t:IPred I):(Arr A (fixed ℕ)) :=
  (by refine (im (ad (ad (ad (ad start A) I) t) e) _).pick ?_;exact (fun ρ a=>Nat.card { i // ρ.1.2 i∧ρ.2 i a }))
variable [G.Small I]
set_option maxHeartbeats 300000 in
lemma overlap (h:F.Within 0 1) (e:(Arr I (IPred A))) (p:IPred A)
    (b:(fixed ℝ)) (z:0≤b) (m:G.Mod b)
    (bound:∀ a,(count e fullP a:(fixed ℝ)) ≤ if a∈p then b else 0) :
    Scale.sum (fun i=>s.mass F (e i))≤G.res b*s.mass F p:=by
  have:=G.small_hFinite I
  let X t:=s.ink (hcard I) (count e t)
    (fun a=>by (revert this;refine (ask (ad (ad (ad (ad (ad start I) A) t) e) a) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,A⟩,t⟩,e⟩,a⟩ this);exact Nat.card_le_card_of_injective _ Subtype.val_injective)
    1 (G.small_mod I) G.mod_one
  have w t:s.Paint (fun a=>count e t a) (X t) :=
    (s.paint_ink ..).congr fun _=>one_mul _
  have r:X emptyP=0:=(w _).eq s.paint_zero (by (refine (ask (ad (ad (ad start A) I) e) _).use ?_;rintro ⟨⟨⟨_,A⟩,I⟩,e⟩);simp)
  have lc:Legal (fun t:IPred I=>count e t):=by
    refine legal_fun fun T _ ht => ?_
    dsimp only [count,Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start,Pin21.im]
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ T) ht) (legal_auto e T))
  have lx:Legal X:=by
    unfold X
    exact legal_fun fun T _ ht=>((((((s.legal_ink T).app (legal_auto (hcard I) T)).app (lc.map ht)).app
      (plot_proof _)).app (legal_auto _ T)).app (plot_proof _)).app (plot_proof _)
  have lp:Legal fun t=>(X t).pair F :=
    legal_fun fun T _ ht=>(((legal_pair T).app (legal_auto V T)).app (lx.map ht)).app (legal_auto F T)
  have ll:Legal (fun i=>s.mass F (e i)) :=
    legal_fun fun T _ hi=>((s.legal_mass T).app (legal_auto F T)).app ((legal_ieval_const e T).app hi)
  have k:=ipred_ge_sum (fun t=>(X t).pair F) (fun i=>s.mass F (e i))
    (fun t i l=>by
      rw [mass, ←Sub.pair_flag]
      apply (pair_superadd ..).trans
      apply le_of_eq;congr 1
      refine ((w _).add (s.paint_flag _)).eq (w _) ?_
      intro a
      split_ifs with ha
      · have hi:HFinite I:=G.small_hFinite I
        (revert hi;revert ha;revert l;refine (ask (ad (ad (ad (ad (ad (ad start A) I) e) i) a) t) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,A⟩,I⟩,e⟩,i⟩,a⟩,t⟩ l ha hi)
        let:=Fintype.ofFinite I
        simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
        have q:Finset.univ.filter (fun j=>(j=i∨t j)∧e j a) =
            insert i (Finset.univ.filter (fun j=>t j∧e j a)):=by
          ext;simp;grind
        change ¬t i at l
        rw [q,Finset.card_insert_of_notMem (by simp [l])]
        simp
      · (revert ha;refine (ask (ad (ad (ad (ad (ad (ad start A) I) e) i) a) t) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,A⟩,I⟩,e⟩,i⟩,a⟩,t⟩ ha)
        simp only [add_zero]
        have q:(fun j=>(j=i∨t j)∧e j a)=(fun j=>t j∧e j a):=by
          funext;grind
        rw [q])
  rw [r,zero_pair,zero_add] at k
  apply k.trans
  rw [mass,←Sub.pair_flag,show G.res b=max (G.res b) 0 from (max_eq_left (by simpa using (Scale.res_le_iff G.mod_zero m).mpr (.of_le z))).symm,
    ←scale_pair _ _ _ m,pair_comm _ F,pair_comm _ F]
  exact pair_mono h ((w _).mono ((s.paint_flag p).scale z m)
    (fun a=>by simpa using bound a))
lemma packing (h:F.Within 0 1) (e:I→IPred A) (p:IPred A)
    (keep:∀ i a,a∈e i→a∈p)
    (disj:∀ i j a,a∈e i→a∈e j→i=j)
    (l:Legal e:=by assumption) :
    Scale.sum (fun i=>s.mass F (e i)) ≤ s.mass F p:=by
  letI:=Scale.Small.testable G I
  obtain ⟨e,rfl⟩:=l.internal
  suffices _≤G.res 1*s.mass F p by simpa using this
  refine s.overlap h e p _ zero_le_one G.mod_one fun a => ?_
  have nocount (v:∀ i,a∉e i):(count e fullP a:fixed ℝ)=0:=by
    revert v
    refine (ask (ad (ad (ad (ad start I) A) e) a) _).use ?_
    rintro ⟨⟨⟨⟨_,I⟩,A⟩,e⟩,a⟩ h
    change ∀ i, ¬e i a at h
    simp [h]
  split_ifs with ha
  · by_cases hm:∃ i,a∈e i
    · obtain ⟨i,hi⟩:=hm
      have hfin:=G.small_hFinite I
      have dj:∀ j,a∈e j→j∈IPred.plus i emptyP :=
        fun j hj=>mem_plus.mpr (.inl (disj j i a hj hi))
      revert hfin;revert dj
      refine (ask (ad (ad (ad (ad (ad start I) A) e) a) i) _).use ?_
      rintro ⟨⟨⟨⟨⟨_,I⟩,A⟩,e⟩,a⟩,i⟩ dj hfin
      have key:∀ j,e j a→j=i:=fun j hj=>(show j=i∨False from dj j hj).resolve_right id
      let:=Fintype.ofFinite I
      simp
      exact Fintype.card_le_one_iff_subsingleton.mpr (by
        refine ⟨fun j k => ?_⟩
        exact Subtype.ext ((key j j.property).trans (key k k.property).symm))
    · rw [nocount (fun i hi=>hm ⟨i,hi⟩)]
      exact zero_le_one
  · exact (nocount (fun i v=>ha (keep i a v))).le
set_option maxHeartbeats 280000 in
lemma blackouts [HFinite I] [Nonempty I] (h:F.Within 0 1) (e:(Arr I (IPred A))) (p:IPred A)
    (b:(fixed ℝ)) (z:0≤b) (m:b≤1)
    (cover:∀ a,a∈p→b≤Rig.freq e a) :
    ravg (fun i=>s.mass F (Mask.cap p (Mask.inv (e i))))≤(1-G.res b)*s.mass F p:=by
  have mcard:=G.small_mod I
  have mb:=Scale.Mod.of_between G.mod_one z m
  have:=G.small_hFinite I
  letI testI:Testable I:=Scale.Small.testable G I
  have lw:Legal (fun i=>Mask.cap p (Mask.inv (e i))):=by
    unfold Mask.cap Mask.inv
    exact legal_fun fun T _ hi=>plot_read _ _ _ (plot_push _ _ (legal_auto _ T)
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ T) ((legal_ieval_const e T).app hi))))
  have lm:Legal (fun i=>s.mass F (Mask.cap p (Mask.inv (e i)))) :=
    legal_fun fun T _ hi=>((s.legal_mass T).app (legal_auto F T)).app (lw.map hi)
  rw [ravg,rexpect_unif lm,div_le_iff₀' (Scale.small_card_pos G I)]
  rw [←mul_assoc,show G.res (hcard I)*(1-G.res b)=G.res ((hcard I:(fixed ℝ))*(1-b)) by
    rw [Scale.res_mul mcard (G.mod_one.sub mb),Scale.res_sub G.mod_one mb,Scale.res_one]]
  let w:(Arr I (IPred A)):=(by refine (im (ad (ad (ad (ad start I) A) p) e) _).pick ?_;exact (fun ρ i a=>ρ.1.2 a ∧ ¬ρ.2 i a))
  have ew:∀ i,Mask.cap p (Mask.inv (e i))=w i:=by
    intro i;apply ipred_ext;intro a
    simp only [Mask.mem_cap,Mask.mem_inv]
    (refine (ask (ad (ad (ad (ad (ad (ad start I) A) p) e) i) a) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,A⟩,p⟩,e⟩,i⟩,a⟩);rfl
  simp only [ew]
  refine s.overlap h w p _ (mul_nonneg (trop_hnatCast _) (sub_nonneg.mpr m))
    (mcard.mul (G.mod_one.sub mb)) fun a => ?_
  have n:=(inferInstance:Nonempty I)
  split_ifs with ha
  · specialize cover a ha
    (revert ha;revert cover;revert n;revert this;refine (ask (ad (ad (ad (ad (ad (ad start b) I) A) e) a) p) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,b⟩,I⟩,A⟩,e⟩,a⟩,p⟩ this n cover ha)
    have ptrue:p a=True:=eq_true ha
    let:=Fintype.ofFinite I
    rw [le_div_iff₀ (by exact_mod_cast Nat.card_pos (α:=I))] at cover
    simp [ptrue,Fintype.card_subtype_compl] at cover ⊢
    rw [Nat.cast_sub (Fintype.card_subtype_le _)]
    linarith
  · (revert ha;refine (ask (ad (ad (ad (ad (ad start A) p) a) I) e) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,p⟩,a⟩,I⟩,e⟩ ha)
    change ¬p a at ha
    simp [ha]
end Screen
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma Clock.modS (c:Clock G):G.Mod c.S:=Grow.of_not_flip c.S_trigger.1
lemma Clock.modQ (c:Clock G):G.Mod c.q:=Grow.of_not_flip c.q_trigger.1
lemma Clock.dQ (c:Clock G):Grow (c.q:fixed ℝ) c.d.val 1 :=
  ((Scale.res_approx c.modQ).shrink c.modQ).grow (Grow.selfBound _)
lemma Clock.Qd (c:Clock G):Grow c.d.val (c.q:fixed ℝ) 1 :=
  ((Scale.res_approx c.modQ).symm.shrink c.d.mod).grow (Grow.selfBound _)
lemma Clock.tinyRes (c:Clock G) {x:fixed ℝ} (h:Much (c.q:fixed ℝ) x 1) :
    Much c.d (G.res x) 1:=by
  have m:G.Mod x:=h.grow.expand c.modQ
  have d:Much c.d.val ((G.res x).val - x) 1:=(Scale.res_approx m).symm.shrink c.d.mod
  change Much c.d.val (G.res x).val 1
  simpa only [sub_add_cancel] using d.add (h.shrink c.dQ)
lemma Clock.bigRes (c:Clock G) {x:fixed ℝ} (mx:G.Mod x) (h:Much (c.q:fixed ℝ) 1 x) :
    Much c.d 1 (G.res x):=by
  intro y
  change Grow c.d.val (G.res x).val 1 at y
  exact h (((Scale.res_approx mx).shrink c.d.mod).bounded y |>.expand c.dQ)
lemma Clock.posResS (c:Clock G):0≤G.res c.S:=by
  simpa using (Scale.res_le_iff G.mod_zero c.modS).mpr (.of_le (trop_hnatCast _))
namespace Keys
open Flag Mask
def delay (c:Clock G) (i:(fixed ℕ)):=c.M - (i+1)
lemma delay_bound (c:Clock G) (i):delay c i≤c.M:=by (refine (ask (ad (ad start c.M) i) _).use ?_;rintro ⟨⟨_,pc0⟩,i⟩);omega
variable (c:Clock G) (X:C.Obj) {k:(fixed ℕ)} [G.Small (HFin k)]
def note:(Arr (HFin k) (fixed ℕ)):=(by refine (im (ad (ad start k) c.M) _).pick ?_;exact (fun ρ j=>ρ.2 - (↑j+1)))
omit [G.Small (HFin k)] in
@[simp] theorem note_eq (j:HFin k):note c j=delay c (hval j):=by (refine (ask (ad (ad (ad start k) c.M) j) _).use ?_;rintro ⟨⟨⟨_,k⟩,pc1⟩,j⟩);rfl
omit [G.Small (HFin k)] in
lemma note_bound (j:HFin k):note c j≤c.M:=by rw [note_eq];exact delay_bound ..
def up:(Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) c.S c.modM c.modS
def down:(Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) (- (c.S:(fixed ℝ))) c.modM c.modS.neg
lemma pitch:(board X).Paint (fun j:HFin k=>(c.S:(fixed ℝ))*note c j) (up c X) :=
  (board X).paint_ink ..
lemma bass:(board X).Paint (fun j:HFin k => - (c.S:(fixed ℝ))*note c j) (down c X) :=
  (board X).paint_ink ..
lemma axis:Axis (up c X (k:=k)) (down c X):=(pitch c X).axis (bass c X) (by simp)
variable {X} (F:(Stage X k).Flag)
def strum:=ringBack (up c X) (down c X) F
lemma legal_strum:Legal (strum (k:=k) (X:=X) c):=by unfold strum;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_ringBack w1) (legal_auto _ w1)) (legal_auto _ w1)) (legal_auto _ w1)) w4))))
lemma improves (p) :
    F.moment ((board X).atSet p)≤(strum c F).moment ((board X).atSet p):=by
  rw [←pair_marker,←pair_marker]
  exact (pitch c X).improves (bass c X) (by simp) ((board X).paint_flag p) F
def cost (p) :=
  (strum c F).tr - (strum c F).moment ((board X).atSet (Mask.inv p)) -
    F.moment ((board X).atSet p)
lemma cost_nonneg (p):0≤cost c F p:=by
  let s:=board X (k:=k)
  have h:=(strum c F).supermodular_moment (s.atSet p) (s.atSet (Mask.inv p))
  rw [←s.cap (t:=IPred.emptyP) (by simp),s.empty,moment_bot,
      ←s.cup (t:=IPred.fullP) (by simp;grind),s.full,moment_top] at h
  unfold cost
  linarith only [h,improves c F p]
set_option maxHeartbeats 550000 in
lemma cost_low (f:F.Within 0 1) (vol:(Grow c.d ((Stage X k).dim) 1))
    (len:k<c.M) (j:Stop k):(AlmostLE c.d (cost c F (early j)) 0):=by
  obtain ⟨t,et⟩:∃ t:HFin c.M,wall (note c) (hval t+1)=early j:=by
    have enoughSteps (k m:ℕ) (j:Fin (k+1)) (h:k < m) :
        ∃ t:Fin m,(fun i:Fin k=>t.val+1 ≤ m-(i.val+1))=(fun i=>i.val<j.val):=by
      refine ⟨⟨m-j.val-1,by omega⟩,?_⟩
      funext i;apply propext;dsimp;omega
    (revert len;refine (ask (ad (ad (ad start k) c.M) j) _).use ?_;rintro ⟨⟨⟨_,k⟩,pc1⟩,j⟩ len)
    exact enoughSteps k pc1 j len
  have:G.Small (HFin c.M):=Scale.small_hFin c.modM
  let W:=fun t:HFin c.M=>wall (note c (k:=k)) (hval t+1)
  have lw:Legal W:=lic_levelS _
  have la:Legal (fun t=>F.moment ((board X).atSet (W t))) :=
    legal_fun fun J _ ht=>((legal_moment.app (legal_auto _)).app (legal_auto F)).map
      ((Screen.legal_atSet _).map (lw.map ht))
  have lb:Legal (fun t=>(strum c F).moment ((board X).atSet (Mask.inv (W t)))) :=
    legal_fun fun J _ ht=>((legal_moment.app (legal_auto _)).app (legal_auto (strum c F))).map
      ((Screen.legal_atSet _).map (lic_invS.map (lw.map ht)))
  have lc:Legal fun t=>cost c F (W t):=legal_bin Scale.legal_sub
    (legal_bin Scale.legal_sub (legalK _) lb) la
  have s:=Scale.single_le_sum (f:=fun t=>cost c F (W t)) lc (fun t=>cost_nonneg ..) t
  dsimp only [W] at s
  rw [et] at s
  have b:G.res c.S*cost c F (early j) ≤
      - F.pair (up c X) - (strum c F).pair (down c X):=by
    apply (mul_le_mul_of_nonneg_left s c.posResS).trans
    rw [(pitch c X).rise F _ _ (note_bound c) (trop_hnatCast _) c.modS,
      (bass c X).fall _ _ _ (note_bound c) (trop_hnatCast _) c.modS]
    unfold cost
    rw [Scale.sum_sub (legal_bin Scale.legal_sub (legalK _) lb) la,Scale.sum_sub (legalK _) lb,
      Scale.sum_sub lb (legalK _)]
    exact le_of_eq (by ring)
  have l:G.res c.S*cost c F (early j)≤(Stage X k).dim/2 :=
    b.trans (by
      unfold strum
      linarith only [(axis c X).rebate F,norm_unit f,
        sq_nonneg (ringBack (up c X) (down c X) F).norm])
  have hcost:=cost_nonneg c F (early j)
  by_cases e:cost c F (early j)=0
  · exact .of_le e.le
  have big:=(c.bigRes c.modS c.S_trigger.2).mul_cancel_right e
  rw [one_mul] at big
  exact AlmostLE.relax (big.trans_grow
    ((Grow.of_nonneg_le (mul_nonneg c.posResS hcost) l).trans (vol.divOne (by norm_num))))
      hcost (by simp)
set_option maxHeartbeats 370000 in
lemma finds (f:F.Within 0 1) (vol:(Grow c.d ((Stage X k).dim) 1))
    (len:k<c.M) (i j:Stop k) :
    (AlmostLE c.d (F.moment (left X i) - F.moment (left X j)) ((strum c F).moment (band X j i))):=by
  have l:F.moment (left X i) - F.moment (left X j) ≤
      (strum c F).moment (band X j i)+cost c F (early j):=by
    have s:=(strum c F).supermodular_moment (left X i) (right X j)
    have m:(strum c F).moment (left X i⊔right X j)≤(strum c F).moment ⊤ :=
      moment_mono ((axis c X).within f) le_top
    rw [moment_top] at m
    unfold cost band
    unfold left right at s m ⊢
    linarith only [s,m,improves c F (early i)]
  exact (AlmostLE.of_le l).trans (by simpa only [add_zero] using
    (AlmostLE.refl ((strum c F).moment (band X j i))).add (cost_low c F f vol len j))
end Keys
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable {I:NSA.Obj.{0}} [G.Small I]
variable {c:Clock G} {X Z:C.Obj} {u:Beat c X} {v:Beat c Z}
structure Beat.Oak (u:Beat c X) (F:X.Flag):Prop where
  within:F.Within 0 1
  via (a):F.Via (u.w a) F
lemma Beat.Oak.stable {F:X.Flag} (h:u.Oak F) (t):u.Stable (F.cut t) :=
  fun a=>h.via a t
namespace Convolution
private lemma licIm {Y:C.Obj} (f:Hom X Y):Legal (fun U=>(f.image U).dim) :=
  legal_fun fun P _ h=>((Sub.legal_dim P).app (legal_auto Y P)).app
    (((((Hom.legal_image P).app (legal_auto X P)).app (legal_auto Y P)).app
      (legal_auto f P)).app h)
private def charge {Y:C.Obj} (f:Hom X Y) (F:X.Flag) :=
  F.density (fun U=>(f.image U).dim) (licIm f)
private lemma fillI {Y:C.Obj} (f:Hom X Y) (F:X.Flag) :
    fill f F=(charge f F).integral:=(fill_lift f F).trans (lift_layer _ _ (licIm f))
private lemma charge_val {Y:C.Obj} (f:Hom X Y) (F:X.Flag) (t) :
    charge f F t=(f.image (F.cut t)).dim - (f.image ((0:X.Flag).cut t)).dim:=rfl
private lemma charge_legal {Y:C.Obj} {f:I→Hom X Y} (l:Legal f) (F:X.Flag) :
    Legal (fun i=>charge (f i) F):=by
  refine legal_fun fun P _ i=>((((legal_density P).app (legal_auto X P)).app
    (legal_auto F P)).app ?_).app (plot_proof _)
  exact plot_fun fun Q r _ h=>((Sub.legal_dim Q).app (legal_auto Y Q)).app
    (((((Hom.legal_image Q).app (legal_auto X Q)).app (legal_auto Y Q)).app
      ((l.map i).reindex r)).app h)
variable {d:I→(fixed ℕ)} {f:I→(Hom X Z)}
lemma Good.lift_low (g:Good c d f u v) {F} (h:F.Within 0 1) :
    G.res c.T*fill (Hom.sum f) F≤fill (conv c d f) (Flag.pi (fun _=>F) (legalK _) (legalK _)):=by
  rw [fillI,fillI,← Piece.integral_smul]
  apply Piece.integral_le;intro t
  rw [Piece.smul_val,charge_val,charge_val]
  simp only [cut_pi,cut_zero]
  split
  · rw [h.low ‹_›,Sub.pi_top (legalK _)];simp [Scale.sum_const]
  · simpa using g.augment (F.cut t)
lemma Good.lift_high (g:Good c d f u v) {F} (h:u.Oak F) :
    fill (conv c d f) (Flag.pi (fun _=>F) (legalK _) (legalK _))≤Scale.sum fun z=>fill (tuned c v d f z) F:=by
  have ld:=g.ld
  have lf:=g.lf
  have l:=((legal_tuned (X:=X) (I:=I) c v).app ld).app lf
  let μ:=HMeasure.count (HFinset.univ c.Time)
  have m:HMeasure.SlimSupport μ:=G.count_slim _
  have lc:=charge_legal l F
  simp only [fillI]
  refine le_trans ?_ (Piece.integral_mix μ _ lc).le
  apply Piece.integral_le;intro t
  rw [charge_val,Piece.Layer.mix_val]
  change _≤Scale.sum (fun z=>charge (tuned c v d f z) F t)
  simp only [charge_val]
  simp only [cut_pi,cut_zero]
  split
  · rw [h.within.low ‹_›,Sub.pi_top (legalK _)];simp [Scale.sum_const]
  · simpa using g.bound_dim _ (h.stable t)
variable {n:(fixed ℕ)} [G.Small (HFin n)] {k:(fixed ℝ)} (mk':G.Mod k) {p m:X.Flag}
private lemma paceMod (mk:G.Mod k) (t:HFin n):G.Mod (k*hval t):=by
  have l:(hval t:(fixed ℝ))<n:=by (refine (ask (ad (ad start n) t) _).use ?_;rintro ⟨⟨_,n⟩,t⟩);exact_mod_cast t.isLt
  have e:=G.small_mod (HFin n)
  rw [hcard_hFin] at e
  exact mk.mul (Scale.Mod.of_between e (trop_hnatCast _) l.le)
private def wave (n:(fixed ℕ)) [G.Small (HFin n)] (mk:G.Mod k) (p:X.Flag) :
    (Stage X n).Flag :=
  Flag.pi (fun t=>p.shift _ (paceMod mk t)) (legalK _)
    (legal_fun fun P _ h=>((((legal_shift P).app (legal_auto X P)).app
      (legal_auto p P)).app (Lift.plot_map₂ (· * ·) (legal_auto k P)
        (Lift.plot_map (fun i:ℕ=>(i:ℝ)) (legal_hval.map h)))).app (plot_proof _))
private lemma wave_axis (a:Axis p m):Axis (wave n mk' p) (wave n mk'.neg m):=by
  apply Axis.pi;intro
  simp only [Axis,neg_mul,cancel_shift,a.add]
private lemma wave_return (F:X.Flag) :
    ringBack (wave n mk' p) (wave n mk'.neg m) (Flag.pi (fun _=>F) (legalK _) (legalK _)) =
      Flag.pi (fun _=>ringBack p m F) (legalK _) (legalK _):=by
  rw [ringBack,wave,wave,plus_pi,plus_pi]
  simp only [neg_mul, ←ringBack.eq_1,cancel_ring]
def Sees (d:I→(fixed ℕ)) (f:I→(Hom X Z))
    (p:X.Flag) (q:Z.Flag) (k e:(fixed ℝ)) :=
  ∀ i t,(f i).image (p.cut t)≤q.cut (t - k*d i - e)
variable {e:(fixed ℝ)} {q s:Z.Flag}
set_option maxHeartbeats 500000 in
private lemma Good.wave_fee (g:Good c d f u v)
    (see:Sees d f p q k e) (en:0≤e) (em:G.Mod e) :
    (wave c.T mk' p).leak (conv c d f) (wave c.N mk' q) ≤
      G.res e*(G.res c.T*X.dim):=by
  have ld:=g.ld
  have lf:=g.lf
  have dim:(Stage X c.T).dim=G.res c.T*X.dim:=by
    rw [Obj.dim_pi _ (legalK _),Scale.sum_const,hcard_hFin]
  rw [←dim]
  refine leak_fee (m:=em) ?_ en
  unfold wave conv
  rw [shift_pi]
  refine via_copi ?_ (((legal_ray (I:=I) (X:=X) (Z:=Z) c).app ld).app lf);intro t
  have ls:Legal (fun i=>(Hom.single (fun _:c.Time=>Z) (c.encode (hval t+d i))).comp (f i)):=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto _ P))
      (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single P) (legal_auto _ P)) (plot_proof _)) (plot_fun (fun Q _ _ _=>legal_auto Z Q)))
        (Plot.app (Clock.legal_encode c P) (Lift.plot_map₂ (· + ·) (legal_auto _ P) (Plot.app (g.ld P) hi))))) (Plot.app (g.lf P) hi)
  refine via_sum ?_ ls;intro i
  refine Via.comp ?_ (via_single _)
  intro b
  rw [cut_shift,cut_shift,cut_shift]
  apply (see i _).trans
  rw [c.val_encode (c.lane_bound _ (g.bound i)),hnatCast_add]
  exact le_of_eq (congrArg q.cut (by ring))
lemma Good.twist (g:Good c d f u v) (ap:Axis p m) (aq:Axis q s)
    (mk:G.Mod k) (en:0≤e) (tiny:(Much ((c.q:(fixed ℝ))) e 1))
    (plus:Sees d f p q k e) (minus:Sees d f m s (-k) e)
    (vol:(Grow c.d X.dim 1)) {F} (oak:u.Oak F) :
    (AlmostLE c.d (fill (Hom.sum f) (ringBack p m F)) (ravg fun z=>fill (tuned c v d f z) F)):=by
  have em:G.Mod e:=tiny.grow.expand c.modQ
  have w:=ap.within oak.within
  have lo:=g.lift_low w
  have hi:=g.lift_high oak
  have ld:=g.ld
  have lf:=g.lf
  rw [fill_leak _ (within_pi fun _=>w),←wave_return mk,
    ←(wave_axis mk aq).return_zero] at lo
  have lsum:Legal (fun z=>fill (tuned c v d f z) F):=legal_fun fun P _ hz =>
    ((((legal_fill P).app (legal_auto X P)).app (legal_auto Z P)).app
      ((((legal_tuned (X:=X) (I:=I) c v).app ld).app lf).map hz)).app (legal_auto F P)
  rw [fill_leak _ (within_pi fun _=>oak.within),
    sum_eq_mul_ravg _ lsum,hcard_hFin] at hi
  have main:=lo.trans <| (leak_add_add ..).trans <|
    (add_le_add ((leak_add_add ..).trans (add_le_add hi (g.wave_fee mk plus en em)))
      (g.wave_fee mk.neg minus en em))
  let debt:=fill (Hom.sum f) (ringBack p m F)
  let fee:=2*(G.res e*X.dim)
  have fee':Much c.d fee 1:=by
    unfold fee;rw [mul_comm]
    exact ((c.tinyRes tiny).mul_bounded vol).mul_bounded (Grow.twoBound _)
  have debt':(Grow c.d debt 1):=by
    have l:0≤debt:=fill_nonneg _ w
    have r:debt≤X.dim:=fill_le _ w
    exact (Grow.of_nonneg_le l r).trans vol
  have toss:AlmostLE c.d debt (debt - fee):=by
    apply AlmostEq.le;unfold AlmostEq;rwa [sub_sub_cancel]
  apply toss.trans
  apply Clock.lost _ (debt'.subOne fee'.grow)
  unfold debt fee
  linarith only [main]
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Hom Keys
variable {X Z:C.Obj} {I D:NSA.Obj.{0}} {c:Clock G}
variable {m k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
namespace Beat
variable {u:Beat c X} {v:Beat c Z} {f:Hom X Z}
lemma stable_top (u:Beat c X):u.Stable ⊤ := fun _=>le_top
lemma Stable.inf {U W} (a:u.Stable U) (b:u.Stable W):u.Stable (U⊓W) :=
  fun t=>le_inf ((image_mono _ inf_le_left).trans (a t))
    ((image_mono _ inf_le_right).trans (b t))
lemma Stable.preimage {W} (b:v.Stable W) (l:u.Locks v f) :
    u.Stable (f.preimage W):=by
  intro t
  rw [←image_le,←image_comp,l,image_comp]
  exact (image_mono _ (image_le.mpr le_rfl)).trans (b t)
lemma Locks.ker (l:u.Locks v f):u.Stable f.ker :=
  Stable.preimage (W:=⊥) (fun _=>by simp) l
lemma Locks.comp {b:Beat c V} {g:Hom Z V} (j:v.Locks b g) (l:u.Locks v f) :
    u.Locks b (g.comp f):=by
  intro;rw [Hom.comp_assoc,l,←Hom.comp_assoc,j,Hom.comp_assoc]
variable (u)
def pack (k:(fixed ℕ)) [G.Small (HFin k)]:Beat c (Stage X k) where
  w a:=block fun _=>u.w a
  legal_w:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_block w1) (legal_auto _ w1)) (plot_proof _)) (plot_fun (fun w5 _ w7 _=>(legal_auto X w5)))) (plot_fun (fun w5 _ w7 _=>(legal_auto X w5)))) (plot_fun (fun w5 w6 w7 _=>(Plot.app (legal_w u w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5))))))))))
  zero:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [u.zero]
  add _ _:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [u.add]
  period _:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [u.period]
  half:=by apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [u.half]
  two_ker:=by
    rw [show Hom.id (Stage X k)+Hom.id _=block (fun _=>Hom.id X+Hom.id X) by
      apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _),ker_block (legalK _) (legalK _) (legalK _)]
    simp [u.two_ker]
lemma eval_lock (j:HFin k):(u.pack k).Locks u (eval _ j):=by
  intro;apply Hom.ext;intro x
  simp (disch:=exact legalK _) [pack]
lemma key_lock (j:HFin k):u.Locks (u.pack k) (key X j):=by
  classical
  intro;apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=exact legalK _) [key,pack,eval_single,apply_ite];split <;> simp [*]
lemma stable_board (p):(u.pack k).Stable ((board X).atSet p):=by
  intro
  simp only [pack,board]
  classical
  have hp:Legal (fun i:HFin k=>if i∈p then (⊤ : X.Sub) else ⊥):=by
    classical
    exact legal_fun fun Q _ hi=>plot_ite ((legal_truth Q).app ((legal_ieval_const p Q).app hi))
      (legal_auto _ Q) (legal_auto _ Q)
  rw [image_block_pi (legalK _) (legalK _) (legalK _) hp]
  exact Sub.pi_mono (fun i=>by split <;> simp) (legalK _) hp
lemma stable_left (i):(u.pack k).Stable (left X i):=u.stable_board _
variable {u}
lemma strum_oak {F} (oak:(u.pack k).Oak F):(u.pack k).Oak (strum c F):=by
  refine ⟨(axis c X).within oak.within,fun a=>((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩:=(pitch c X (k:=k)).cut t
    rw [e];exact u.stable_board p a
  · intro t
    obtain ⟨p,e,-⟩:=(bass c X (k:=k)).cut t
    rw [e];exact u.stable_board p a
end Beat
lemma chord_ext {f g:Hom (Stage X k) (Stage Z m)}
    (eq:∀ i j,(eval _ i).comp (f.comp (key X j))=(eval _ i).comp (g.comp (key X j))) :
    f=g :=
  pi_left_ext (fun j=>pi_ext fun i=>eq i j) (legalK _)
namespace Rig
variable (r:Rig I D c X Z) (M:Choir I D m)
lemma entry (i) (j:HFin k) :
    (Hom.eval _ i).comp ((r.run k M).comp (key X j))=r.eval (M i (hval j)):=by
  have lr:Legal (fun i=>Hom.copi fun j:HFin k=>r.eval (M i (hval j))) :=
    legal_fun fun P _ hi =>
      (((((Hom.legal_copi P).app (legal_auto _ P)).app (plot_proof _)).app
        (legal_auto _ P)).app (legalK X P)).app
          (plot_fun fun Q u _ hj=>(r.legal_eval Q).app
            (((((legal_ieval Q).app (legal_auto _ Q)).app (legal_auto _ Q)).app
              ((legal_ieval_const M Q).app (hi.reindex u))).app
                (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hj))))
  have lc:Legal (fun j:HFin k=>r.eval (M i (hval j))):=legal_fun fun P _ hj =>
    (r.legal_eval P).app ((legal_ieval_const (M i) P).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hj)))
  rw [←Hom.comp_assoc,run,eval_comp_pi (legalK _) lr,key,copi_comp_single (legalK _) lc]
lemma eval_lock (a):r.u.Locks r.v (r.eval a):=r.lock _ _ _
lemma run_lock:(r.u.pack k).Locks (r.v.pack m) (r.run k M):=by
  intro a
  refine chord_ext fun i j => ?_
  rw [Hom.comp_assoc, ←r.u.key_lock,←Hom.comp_assoc (r.run ..),←Hom.comp_assoc,entry,
      Hom.comp_assoc, ←Hom.comp_assoc,r.v.eval_lock,Hom.comp_assoc,entry,eval_lock]
end Rig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Keys Hom Convolution
variable {X Z:C.Obj} {I D:NSA.Obj.{0}} {c:Clock G}
variable {m:(fixed ℕ)}
abbrev RowS (I D:NSA.Obj.{0}):=Arr (fixed ℕ) (Play I D)
private def tuneS (I D:NSA.Obj.{0}) (n:fixed ℕ) :
    Arr (fixed ℤ) (Arr (RowS I D) (RowS I D)) :=
  (by refine (im (ad (ad (ad start I) D) n) _).pick ?_
      exact (fun ρ z a j=>((a j).1,fun y=>(a j).2 y+z*((ρ.2-(j+1):ℕ):ℤ))))
def toneS (I D:NSA.Obj.{0}) (z:fixed ℤ) (n:fixed ℕ):Arr (RowS I D) (RowS I D) :=
  tuneS I D n z
set_option maxHeartbeats 550000 in
private lemma toneS_eq (I D:NSA.Obj.{0}) (z:fixed ℤ) (n:fixed ℕ) (a:RowS I D) (j:fixed ℕ) :
    ifst (toneS I D z n a j)=ifst (a j) ∧
      ∀ y,isnd (toneS I D z n a j) y=isnd (a j) y+z*((n-(j+1):fixed ℕ):fixed ℤ):=by
  refine (ask (ad (ad (ad (ad (ad (ad start I) D) z) n) a) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,D⟩,z⟩,n⟩,a⟩,j⟩
  exact ⟨rfl,fun _=>rfl⟩
def tremolo (M:Choir I D m) (z:c.Time):Choir I D m :=
  icomp (toneS I D (zval z) c.M) M
lemma legal_tremolo (M:Choir I D m):Legal (fun z:c.Time=>tremolo M z):=by
  have lt:Legal (fun a:fixed ℤ=>toneS I D a c.M):=legal_ieval_const _
  refine legal_fun fun T _ h => ?_
  unfold tremolo icomp
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ T)
    (lt.map (Lift.plot_map (fun j:ℕ=>(j:ℤ)) (legal_hval.map h)))) (legal_auto M T))
namespace Rig
variable (r:Rig I D c X Z) (M:Choir I D m)
set_option maxHeartbeats 310000 in
lemma tremolo_eval (z:c.Time) (i j) :
    r.eval (tremolo M z i j) =
      (r.v.w (zval z*delay c j)).comp (r.eval (M i j)):=by
  have st:=toneS_eq I D (zval z) c.M (M i) j
  rw [tremolo,icomp_apply,eval,eval,st.1]
  apply r.phase;intro b _
  simp only [icomp_apply,st.2,delay]
variable {k:(fixed ℕ)} [G.Small (HFin m)] [G.Small (HFin k)]
def slot (j:HFin k):Hom (Stage X k) (Stage Z m) :=
  (r.run k M).comp ((key X j).comp (Hom.eval _ j))
lemma legal_slot:Legal (r.slot (k:=k) M):=by unfold slot;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w1) (legal_auto _ w1)) (legal_auto _ w1)) (legal_auto _ w1)) (legal_auto _ w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w1) (legal_auto _ w1)) (legal_auto X w1)) (legal_auto _ w1)) (Plot.app (legal_key X w1) w4)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w1) (legal_auto _ w1)) (plot_proof _)) (plot_fun (fun w5 _ _ _=>(legal_auto X w5)))) w4))))))
lemma sum_slot:(Hom.sum (r.slot M))=r.run k M:=by
  have l:Legal (fun j:HFin k=>(key X j).comp (Hom.eval _ j)) :=
    legal_fun fun P _ hj=>(((((Hom.legal_comp P).app (legal_auto _ P)).app (legal_auto X P)).app
      (legal_auto _ P)).app ((legal_key X P).app hj)).app
        (((((Hom.legal_eval P).app (legal_auto _ P)).app (plot_proof _)).app (legalK X P)).app hj)
  unfold slot
  rw [←comp_sum _ l]
  unfold key
  rw [Hom.sum_single_eval _ (legalK _),comp_id]
lemma tuned_slot (z) :
    tuned c (r.v.pack m) (fun j=>note c j) (r.slot M) z=r.run k (tremolo M z):=by
  rw [←sum_slot]
  apply Hom.sum_congr;intro j
  rw [slot,slot, ←Hom.comp_assoc (r.run k M),←Hom.comp_assoc,
      ←Hom.comp_assoc (r.run k (tremolo M z))]
  congr 1
  refine pi_ext fun i => ?_
  rw [entry,←Hom.comp_assoc,r.v.eval_lock,Hom.comp_assoc,entry,tremolo_eval];simp
lemma good_slot:Good c (fun j=>note c j) (r.slot M) (r.u.pack k) (r.v.pack m) :=
  ⟨fun j=>(note_bound c j).trans (by (refine (ask (ad start c.M) _).use ?_;rintro ⟨_,m⟩);exact Nat.le_self_pow (by decide) m),
    fun j=>(r.run_lock M).comp ((r.u.key_lock j).comp (r.u.eval_lock j)),
    by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (legal_ieval_const _ w1) w4)))),r.legal_slot M⟩
lemma sees_slot {P} {kappa:(fixed ℝ)}
    (paint:(board X (k:=k)).Paint (fun j=>kappa*note c j) P) :
    Sees (fun j=>note c j) (r.slot M) P 0 kappa 0:=by
  intro j t
  rw [sub_zero,Flag.cut_zero];split
  · exact le_top
  · next h =>
      obtain ⟨p,e,hp⟩:=paint.cut t
      have:j∉p:=fun m=>h (sub_nonpos.mpr ((hp j).mp m))
      rw [slot,image_comp,image_comp,e,image_eval,ite_eq_right this];simp
lemma tremolo_fill (vol:(Grow c.d ((Stage X k).dim) 1)) {F} (oak:(r.u.pack k).Oak F) :
    (AlmostLE c.d (fill (r.run k M) (strum c F)) (ravg fun z:c.Time=>fill (r.run k (tremolo M z)) F)):=by
  have t:=(r.good_slot M).twist (Keys.axis c X) (Flag.zero_plus _) c.modS le_rfl (Much.zero_one _)
    (r.sees_slot M (pitch c X)) (r.sees_slot M (bass c X)) vol oak
  simpa only [tuned_slot,sum_slot,strum] using t
end Rig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open IPred Mask Convolution
variable {I D J:NSA.Obj.{0}} {X Z:C.Obj} {c:Clock G}
private def revS (a:Play I D) (w:Meter I) (z:fixed ℤ):Play I D :=
  (by refine (im (ad (ad (ad (ad (ad start D) I) a) w) z) _).pick ?_
      exact (fun ρ=>(ρ.1.1.2.1,fun y=>ρ.1.1.2.2 y+ρ.2*(ρ.1.2 y:ℤ))))
private lemma revS_eq (a:Play I D) (w:Meter I) (z:fixed ℤ) :
    ifst (revS a w z)=ifst a ∧ ∀ y,isnd (revS a w z) y=isnd a y+z*w y:=by
  refine (ask (ad (ad (ad (ad (ad start D) I) a) w) z) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,D⟩,I⟩,a⟩,w⟩,z⟩
  exact ⟨rfl,fun _=>rfl⟩
def reverb (a:Play I D) (w:Ray I) (z:c.Time):Play I D :=
  revS a (isnd w) (zval z)
namespace Rig
variable (r:Rig I D c X Z)
def block (a:Play I D):=r.shift (ifst a) (icomp (isnd a) r.y)
lemma legal_block:Legal r.block:=by unfold block;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (legal_shift r w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))) (legal_auto _ w1)))))))
lemma block_add (a) {p q t:IPred r.B}
    (e:∀ b,b∈t↔b∈p∨b∈q) (d:∀ b,b∈p→b∈q→False) :
    r.block a t=r.block a p+r.block a q :=
  r.plus _ _ e d
lemma block_empty (a):r.block a emptyP=0:=by
  have h:=r.block_add a (p:=emptyP) (q:=emptyP) (t:=emptyP) (by simp) (by simp)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
def voice (a:Play I D) (w:(Arr r.B J)) (i:J):=r.block a (fiber w i)
lemma legal_voice:Legal (r.voice (J:=J)):=by unfold voice;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (legal_block r w9) ((w4.reindex w6).reindex w10)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w9) (w8.reindex w10)) w12))))))))))
def pull (w:(Arr I J)) (s:IPred J):IPred I:=(by refine (im (ad (ad (ad (ad start I) J) s) w) _).pick ?_;exact (fun ρ i=>ρ.1.2 (ρ.2 i)))
@[simp] theorem mem_pull {w:(Arr I J)} {s:IPred J} {i:I} :
    i∈pull w s↔w i∈s:=by (refine (ask (ad (ad (ad (ad (ad start I) J) s) w) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,s⟩,w⟩,i⟩);rfl
lemma sum_voice [G.Small J] (a:Play I D) (w:(Arr r.B J)) :
    (Hom.sum (r.voice a w))=r.eval a:=by
  have h:=Hom.sum_of_steps (fun s=>r.block a (pull w s)) (r.voice a w)
    (fun s i hi=>r.block_add a (p:=fiber w i) (by simp) (by simp;grind))
    (by
      refine legal_fun fun T _ hs=>((r.legal_block T).app (legal_auto a T)).app ?_
      dsimp only [pull,Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start,Pin21.im]
      exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ T) hs) (legal_auto w T)))
    ((r.legal_voice.app (legal_auto a)).app (legal_auto w))
  rw [show pull w fullP=fullP by apply ipred_ext;simp,
      show pull w emptyP=emptyP by apply ipred_ext;simp,block_empty,add_zero] at h
  exact h.symm
set_option maxHeartbeats 480000 in
lemma reverb_eval [G.Small J] (a:Play I D) (w:Ray I) (n:(Arr r.B J))
    (d:J→(fixed ℕ)) (eq:∀ b,d (n b)=isnd w (r.y b)) (z:c.Time) :
    r.eval (reverb a w z)=tuned c r.v d (r.voice a n) z:=by
  rw [←r.sum_voice _ n]
  apply Hom.sum_congr;intro i
  have st:=revS_eq a (isnd w) (zval z)
  rw [voice,voice,block,block,reverb,st.1]
  apply r.phase
  intro b h
  rw [←mem_fiber.mp h,eq]
  simp only [icomp_apply,st.2]
abbrev Height (c:Clock G):=HFin (c.M^2+1)
namespace Laser
variable {r} {P p B:(fixed ℝ)} {h:G.R}
variable (L:r.Laser P p h) {w:Ray I} (pose:Pose c P B w)
include L
lemma page_y (b):fits P (r.y b):=fits_iff.mpr (L.bound_y b)
lemma page_z (z):fits P (r.z z):=fits_iff.mpr (L.bound_z z)
include pose
private lemma sees (a:Play I D) (n:(Arr r.B (Height c)))
    (eq:∀ b,hval (n b)=isnd w (r.y b)) {k:(fixed ℝ)}
    (abs : |k| = unit c)
    {F:X.Flag} {H:Z.Flag}
    (x:r.sx.Paint (fun i=>k*r.read w i) F)
    (z:r.sz.Paint (fun i=>k*icomp (isnd w) r.z i) H) :
    Sees hval (r.voice a n) F H k (unit c*B):=by
  intro i t
  obtain ⟨p,xp,hp⟩:=x.cut t
  obtain ⟨q,zq,hq⟩:=z.cut (t - k*hval i - unit c*B)
  rw [xp,zq]
  apply r.momentum
  intro α hα β hβ γ fits
  apply (hq γ).mpr
  rw [←mem_fiber.mp hβ,eq,icomp_apply]
  have a:=(hp α).mp hα
  rw [read_eq] at a
  have law:=pose.law (L.page α) (L.page_y β) (L.page_z γ) fits
  have e:=mul_le_mul_of_nonneg_left law (abs_nonneg k)
  rw [←abs_mul,abs] at e
  linarith only [(abs_le.mp e).2,a]
lemma pay (room:Room c B) (vol:(Grow c.d X.dim 1))
    {F} (oak:r.u.Oak F) (a:Play I D) :
    (AlmostLE c.d (fill (r.eval a) (r.spin w F)) (ravg fun z:c.Time=>fill (r.eval (reverb a w z)) F)):=by
  have:G.Small (Height c):=Scale.small_hFin (by rw [hnatCast_add,hnatCast_one];exact c.modM2.add G.mod_one)
  obtain ⟨n,eq⟩:∃ n:(Arr r.B (Height c)), ∀ b,hval (n b)=isnd w (r.y b):=by
    suffices hh:∀ g:Arr r.B (fixed ℕ),(∀ b,g b≤c.M^2) →
        ∃ n:Arr r.B (Height c), ∀ b,hval (n b)=g b by
      simpa only [icomp_apply] using hh (icomp (isnd w) r.y) (fun b=>by
        rw [icomp_apply];exact room.cap (pose.right (L.page_y b)))
    intro g h
    let m:Arr r.B (Height c):=by
      refine (im (ad (ad (ad start r.B) g) c.M) _).pick ?_
      exact fun ρ b=>⟨min (ρ.1.2 b) (ρ.2^2),Nat.lt_succ_of_le (min_le_right ..)⟩
    refine ⟨m,fun b => ?_⟩
    have hg:=h b
    revert hg
    refine (ask (ad (ad (ad (ad start r.B) g) c.M) b) _).use ?_
    rintro ⟨⟨⟨⟨_,B⟩,g⟩,M⟩,b⟩ hg
    exact min_eq_left hg
  rw [←r.sum_voice _ n]
  simp only [r.reverb_eval _ _ n hval eq]
  have g:Good c hval (r.voice a n) r.u r.v :=
    ⟨by (refine (ask (ad start c.M) _).use ?_;rintro ⟨_,pc0⟩);exact fun i=>Nat.lt_succ_iff.mp i.isLt,
      fun _=>r.lock _ _ _,legal_hval,(r.legal_voice.app (legal_auto a)).app (legal_auto n)⟩
  have bound (i):(icomp (isnd w) r.z i:(fixed ℝ))≤B*c.M:=by
    rw [icomp_apply];exact pose.right (L.page_z i)
  have pos:0<unit c:=inv_pos.mpr c.posM
  have tiny:=c.M_trigger.2.mul_cancel_right pos.ne'
  rw [one_mul,unit,mul_inv_cancel₀ c.posM.ne'] at tiny
  exact g.twist (r.axis w) (r.sz.axis_heat ..) c.modUnit
    (mul_nonneg pos.le (zero_le_one.trans room.low))
    ((tiny.mul_bounded room.mod).shrink (Grow.of_not_flip c.S_trigger.2))
    (L.sees pose a n eq (abs_of_pos pos) (L.warm room pose) (r.sz.warm_paint room bound))
    (L.sees pose a n eq (by rw [abs_neg,abs_of_pos pos]) (L.cold room pose) (r.sz.cold_paint room bound))
    vol oak
lemma spin_oak (room:Room c B) {F} (oak:r.u.Oak F) :
    r.u.Oak (r.spin w F):=by
  refine ⟨(r.axis w).within oak.within,fun a=>((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩:=(L.warm room pose).cut t
    rw [e];exact r.stable_x p a
  · intro t
    obtain ⟨p,e,-⟩:=(L.cold room pose).cut t
    rw [e];exact r.stable_x p a
end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Mask IPred Flag
variable {A I:NSA.Obj.{0}}
lemma swap_sum [G.Small I] [G.Small A] (f:I→A→G.R) (l:Legal f) :
    Scale.sum (fun i=>Scale.sum (fun a=>f i a)) =
      Scale.sum (fun a=>Scale.sum (fun i=>f i a)):=by
  have:=G.small_hFinite I
  have:=G.small_hFinite A
  let μ:=HMeasure.count (HFinset.univ I)
  let ν:=HMeasure.count (HFinset.univ A)
  have lμ:HMeasure.SlimSupport μ:=G.count_slim _
  have lν:HMeasure.SlimSupport ν:=G.count_slim _
  exact reval_comm μ ν l
private lemma licStep {f:fixed ℕ→G.R} (l:Legal f) (n k:fixed ℕ) :
    Legal (fun i:HFin n=>f (hval i+1-k) - f (hval i+1)) :=
  legal_fun fun P _ h =>
    ((Scale.legal_sub P).app ((l P).app (Lift.plot_map₂ (· - ·)
      (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) h))
        (legal_auto _ P)) (legal_auto _ P)))).app
      ((l P).app (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) h))
        (legal_auto _ P)))
lemma slide_sum (f:(fixed ℕ)→G.R) (n k:(fixed ℕ)) [G.Small (HFin n)] [G.Small (HFin k)]
    (hf:∀ i,i+k>n→f i=0)
    (l:Legal f) :
    Scale.sum (fun i:HFin n=>f (hval i+1-k) - f (hval i+1)) =
      G.res k*f 0:=by
  calc
    _=Scale.sum (fun i:HFin n=>Scale.sum (fun j:HFin k =>
        f (hval i-hval j) - f (hval i+1-hval j))):=by
      apply congrArg Scale.sum;funext i
      have h:=(show Legal (fun j=>f (hval i+1-j)) from legal_fun fun T _ h =>
        l.map (Lift.plot_map₂ (· - ·) (legal_auto (hval i+1) T) h)).sum_step k
      simp only [show hval i+1-0=hval i+1 by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);omega] at h
      rw [←h];apply congrArg Scale.sum;funext j;rw [show hval i+1-(hval j+1)=hval i-hval j by (refine (ask (ad (ad (ad (ad start n) i) k) j) _).use ?_;rintro ⟨⟨⟨⟨_,n⟩,i⟩,k⟩,j⟩);omega]
    _=_:=by
      rw [show (k:(fixed ℝ))=hcard (HFin k) by simp]
      rw [←Scale.sum_const]
      have ls:Legal (fun i:HFin n=>fun j:HFin k =>
          f (hval i-hval j) - f (hval i+1-hval j)):=by
        refine legal_fun fun P _ hi=>plot_fun fun Q r _ hj => ?_
        have hi':=hi.reindex r
        exact ((Scale.legal_sub Q).app ((l Q).app (Lift.plot_map₂ (· - ·)
          (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hi'))
          (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hj))))).app
            ((l Q).app (Lift.plot_map₂ (· - ·)
              (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hi'))
                (legal_auto _ Q))
              (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q) hj))))
      rw [swap_sum _ ls]
      apply congrArg Scale.sum;funext j
      have h:=(show Legal (fun i => -f (i-hval j)) by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Scale.legal_neg w1) (Plot.app (l w1) (Lift.plot_map₂ (· - ·) w4 (legal_auto _ w1)))))))).sum_step n
      have hv:n - hval j+k>n:=by
        refine (ask (ad (ad (ad start n) k) j) _).use ?_
        rintro ⟨⟨⟨_,n⟩,k⟩,j⟩
        exact (show ∀ n k:ℕ, ∀ j:Fin k,n - j.val+k>n from by intros;omega) n k j
      simp only [show 0-hval j=0 by (refine (ask (ad (ad start k) j) _).use ?_;rintro ⟨⟨_,k⟩,j⟩);exact Nat.zero_sub _,hf (n-hval j) hv,
        neg_zero,neg_sub_neg,zero_sub,neg_neg] at h
      exact h
namespace Screen
variable (s:Screen A V) (F:V.Flag)
lemma sort (p q) :
    s.mass F p+s.mass F q ≤ s.mass F (Mask.cap p q)+s.mass F (Mask.cup p q):=by
  unfold mass
  rw [s.cap (fun _=>mem_cap),s.cup (fun _=>mem_cup)]
  exact F.supermodular_moment ..
lemma split (p q):s.mass F (Mask.cap p q)+s.mass F (Mask.cap p (Mask.inv q)) ≤ s.mass F p:=by
  apply (s.sort ..).trans
  rw [s.mass_none _ (by simp;grind),zero_add]
  apply le_of_eq;congr 1
  exact ipred_ext (by simp;grind)
def crossing (p:IPred A):=F.tr - s.mass F p - s.mass F (Mask.inv p)
lemma legal_crossing:Legal s.crossing:=by unfold crossing;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Scale.legal_sub w5) (Plot.app (Plot.app (Scale.legal_sub w5) (Plot.app (Plot.app (legal_tr w5) (legal_auto V w5)) (w4.reindex w6))) (Plot.app (Plot.app (legal_mass s w5) (w4.reindex w6)) w8))) (Plot.app (Plot.app (legal_mass s w5) (w4.reindex w6)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) w8)))))))))
lemma split_fee (p q) :
    s.mass F p ≤ s.mass F (Mask.cap p q)+s.mass F (Mask.cap p (Mask.inv q))+s.crossing F q:=by
  have t:=s.sort F (Mask.cup p q) (Mask.inv q)
  rw [show Mask.cap (Mask.cup p q) (Mask.inv q)=Mask.cap p (Mask.inv q) from ipred_ext (by simp;grind),
    s.mass_all _ (p:=Mask.cup (Mask.cup p q) (Mask.inv q)) (by simp;grind)] at t
  unfold crossing
  linarith only [t,s.sort F p q]
variable [G.Small I]
def toll (y:(Arr A I)) (p:IPred A) :=
  s.mass F p - Scale.sum (fun i=>s.mass F (Mask.cap p (fiber y i)))
omit [G.Small I] in
lemma legal_toll:Legal (s.toll (I:=I)):=by unfold toll;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ _=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Plot.app (legal_mass s w13) (((w4.reindex w6).reindex w10).reindex w14)) w16)) (Plot.app (Plot.app (Plot.app (Scale.legal_sum w13) (legal_auto I w13)) (plot_proof _)) (plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (legal_mass s w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) (w16.reindex w18)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w17) ((w12.reindex w14).reindex w18)) w20))))))))))))))))))
variable (y:(Arr A I))
lemma licFiber (p:IPred A):Legal (fun i=>Mask.cap p (fiber y i)) :=
  legal_fun fun P _ hi=>plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
    (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (legal_auto y P)) hi)))
private lemma licMass (p:IPred A):Legal (fun i=>s.mass F (Mask.cap p (fiber y i))) :=
  legal_fun fun P _ hi=>((s.legal_mass P).app (legal_auto F P)).app ((licFiber y p P).app hi)
lemma toll_nonneg (h:F.Within 0 1) (p):0 ≤ s.toll F y p :=
  sub_nonneg.mpr (s.packing h _ p (by simp;grind) (by simp;grind) (licFiber y p))
lemma toll_split (p q) :
    s.toll F y p ≤ s.toll F y (Mask.cap p q)+s.toll F y (Mask.cap p (Mask.inv q))+s.crossing F q:=by
  unfold toll
  apply (sub_le_sub_right (s.split_fee F p q) _).trans
  rw [sub_add_sub_comm,sub_add_eq_add_sub]
  apply sub_le_sub le_rfl
  rw [← Scale.sum_add (s.licMass F y _) (s.licMass F y _)]
  apply Scale.sum_mono (legal_bin Scale.legal_add (s.licMass F y _) (s.licMass F y _)) (s.licMass F y _)
  intro i
  have swap r:Mask.cap (Mask.cap p r) (fiber y i)=Mask.cap (Mask.cap p (fiber y i)) r :=
    ipred_ext (by simp;grind)
  rw [swap,swap (Mask.inv q)]
  exact s.split ..
lemma toll_constant (h:F.Within 0 1) (p:IPred A)
    (c:∀ a,a∈p → ∀ b,b∈p→y a=y b):s.toll F y p=0:=by
  apply le_antisymm _ (s.toll_nonneg F y h p)
  apply sub_nonpos.mpr
  by_cases e:∃ a,a∈p
  · obtain ⟨a,ha⟩:=e
    apply le_trans _ (Scale.single_le_sum (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_mass s w1) (legal_auto F w1)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))))) (fun _=>s.mass_nonneg h _) (y a))
    exact s.mass_mono h (by simp;exact fun b hb=>⟨hb,c b hb a ha⟩)
  · push Not at e
    rw [s.mass_none _ e]
    exact Scale.sum_nonneg (s.licMass F y p) (fun _=>s.mass_nonneg h _)
lemma toll_comp {J:NSA.Obj.{0}} [G.Small J] (z:(Arr A J)) (h:F.Within 0 1) (p) :
    s.toll F z p ≤
      s.toll F y p+Scale.sum (fun i=>s.toll F z (Mask.cap p (fiber y i))):=by
  unfold toll
  rw [Scale.sum_sub (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (legal_mass s w1) (legal_auto F w1)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))))) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Scale.legal_sum w1) (legal_auto J w1)) (plot_proof _)) (plot_fun (fun w5 w6 w7 w8=>(Plot.app (Plot.app (legal_mass s w5) (legal_auto F w5)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) w8)))))))))))), ←add_sub_assoc,sub_add_cancel]
  apply sub_le_sub le_rfl
  have lp:Legal (fun i j=>s.mass F (Mask.cap (Mask.cap p (fiber y i)) (fiber z j))) :=
    (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_fun (fun w5 w6 w7 w8=>(Plot.app (Plot.app (legal_mass s w5) (legal_auto F w5)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) w8))))))))))
  rw [swap_sum _ lp]
  have ll:Legal (fun j=>Scale.sum (fun i=>s.mass F
      (Mask.cap (Mask.cap p (fiber y i)) (fiber z j)))):=by
    refine legal_fun fun P _ hj=>(((Scale.legal_sum P).app (legal_auto _ P)).app (plot_proof _)).app ?_
    exact plot_fun fun Q r _ hi=>(((lp Q).app hi).app (hj.reindex r))
  apply Scale.sum_mono ll (s.licMass F z p)
  intro j
  exact s.packing h _ _ (by simp;grind) (by simp;grind)
    (legal_fun fun P _ hi=>plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (legal_auto _ P) ((licFiber y p P).app hi)) (legal_auto _ P)))
lemma terminal (h:F.Within 0 1) (p q:IPred A)
    (e:∀ a,a∈p → ∀ b,b∈p→y a=y b→a∈q→b∈q) :
    s.mass F p ≤ s.mass F (Mask.cap p q)+s.mass F (Mask.cap p (Mask.inv q))+s.toll F y p:=by
  suffices g:Scale.sum (fun i=>s.mass F (Mask.cap p (fiber y i))) ≤
      s.mass F (Mask.cap p q)+s.mass F (Mask.cap p (Mask.inv q)) by
    unfold toll;linarith only [g]
  apply le_trans _ (add_le_add
    (sub_nonneg.mp (s.toll_nonneg F y h (Mask.cap p q)))
    (sub_nonneg.mp (s.toll_nonneg F y h (Mask.cap p (Mask.inv q)))))
  rw [← Scale.sum_add (s.licMass F y _) (s.licMass F y _)]
  apply Scale.sum_mono (s.licMass F y p) (legal_bin Scale.legal_add (s.licMass F y _) (s.licMass F y _))
  intro i
  by_cases w:∃ a,a∈p∧a∈q∧y a=i
  · apply le_trans _ (le_add_of_nonneg_right (s.mass_nonneg h _))
    exact s.mass_mono h (by simp;grind)
  · apply le_trans _ (le_add_of_nonneg_left (s.mass_nonneg h _))
    exact s.mass_mono h (by simp;grind)
lemma price_toll (h:F.Within 0 1) (p:IPred A) (x:(Arr A (fixed ℕ)))
    {n k:(fixed ℕ)} (mn:G.Mod n) (mk:G.Mod k)
    (b:∀ a,x a≤n)
    (locality:∀ a,a∈p → ∀ b,b∈p→x a≤x b+k→x b≤x a+k→y a=y b)
    {u:(fixed ℝ)} {P M:V.Flag} (pos:0≤u) (m:G.Mod u)
    (w:s.Paint (fun a=>u*x a) P)
    (v:s.Paint (fun a => -u*x a) M) :
    G.res u*G.res k*s.toll F y p≤width P M F:=by
  have:=Scale.small_hFin mk
  have:G.Small (HFin (n+k)):=Scale.small_hFin (by rw [hnatCast_add];exact mn.add mk)
  have b':∀ a,x a≤n+k:=by (revert b;refine (ask (ad (ad (ad (ad start A) x) n) k) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,x⟩,n⟩,k⟩ b);intro a;exact (b a).trans (by omega)
  rw [width,w.rise F x (n+k) b' pos m,v.fall F x (n+k) b' pos m,
    ←mul_neg, ←mul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by simpa using (Scale.res_le_iff G.mod_zero m).mpr (.of_le pos))
  let f i:=s.toll F y (Mask.cap p (wall x i))
  have z:∀ i,i+k>n+k→f i=0:=by
    intro i l
    apply s.toll_constant F y h
    intro a ha
    simp at ha;have r:=ha.2
    have r':=b a
    exfalso
    (revert l r r';refine (ask (ad (ad (ad (ad (ad (ad start n) k) i) A) x) a) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,n⟩,k⟩,i⟩,A⟩,x⟩,a⟩ l r r');omega
  have e:f 0=s.toll F y p:=by
    unfold f;congr 1
    exact ipred_ext (by (refine (ask (ad (ad (ad start A) p) x) _).use ?_;rintro ⟨⟨⟨_,A⟩,p⟩,x⟩);simp)
  have lf:Legal f:=legal_fun fun P _ hi =>
    ((((s.legal_toll P).app (legal_auto F P)).app (plot_proof _)).app (legal_auto y P)).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
        ((lic_wallS x).map hi)))
  rw [←e, ←slide_sum f (n+k) k z lf]
  have lw:Legal (fun i:HFin (n+k)=>wall x (hval i+1)) :=
    lic_levelS x
  have la:Legal (fun i:HFin (n+k)=>s.mass F (wall x (hval i+1))) :=
    legal_fun fun P _ hi=>((s.legal_mass P).app (legal_auto _ P)).app (lw.map hi)
  have lb:Legal (fun i:HFin (n+k)=>s.mass F (Mask.inv (wall x (hval i+1)))) :=
    legal_fun fun P _ hi=>((s.legal_mass P).app (legal_auto _ P)).app
      (lic_invS.map (lw.map hi))
  unfold mass at la lb
  rw [Scale.sum_sub lb (legalK F.tr),show ∀ a b d:G.R, -a - (b-d)=d-b-a from
      fun a b d=>by ring,
    ← Scale.sum_sub (legalK F.tr) lb,
    ← Scale.sum_sub (legal_bin Scale.legal_sub (legalK F.tr) lb) la]
  apply Scale.sum_mono (licStep lf (n+k) k)
    (legal_bin Scale.legal_sub (legal_bin Scale.legal_sub (legalK F.tr) lb) la)
  intro i
  generalize hval i+1=t
  let q:=Mask.cap p (wall x (t-k))
  have r:=s.toll_split F y q (wall x t)
  have e1:Mask.cap q (wall x t)=Mask.cap p (wall x t) :=
    ipred_ext (by (refine (ask (ad (ad (ad (ad (ad start A) p) t) k) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,p⟩,t⟩,k⟩,x⟩);intro a;dsimp;grind)
  have e2:s.toll F y (Mask.cap q (Mask.inv (wall x t)))=0:=by
    apply s.toll_constant F y h
    unfold q;simp only [mem_cap,mem_inv,mem_wall]
    rintro a ⟨⟨ha,la⟩,ra⟩ b ⟨⟨hb,lb⟩,rb⟩
    have hkey (i j k t:fixed ℕ) (l:¬ t ≤ i) (r:t-k≤j):i≤j+k:=by
      revert l r
      refine (ask (ad (ad (ad (ad start i) j) k) t) _).use ?_
      rintro ⟨⟨⟨⟨_,i⟩,j⟩,k⟩,t⟩
      exact (show ∀ i j k t:ℕ,(¬ t ≤ i)→t-k≤j→i≤j+k from by intros;omega) i j k t
    exact locality a ha b hb (hkey _ _ _ _ ra lb) (hkey _ _ _ _ rb la)
  rw [e1,e2,crossing,mass,mass] at r
  unfold f;unfold q at r
  linarith only [r]
end Screen
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Mask IPred Flag
lemma Clock.resMod (c:Clock G) {x:fixed ℝ} (m:Grow (c.q:fixed ℝ) x 1) :
    Grow c.d (G.res x) 1 :=
  ((Scale.res_approx (m.expand c.modQ)).shrink c.d.mod).grow (m.expand c.Qd)
lemma Clock.tenMod (x:fixed ℝ):Grow x 10 1:=by
  have e:=Grow.twoBound x
  convert (e.powOne 3).add e using 1
  norm_num
variable {c:Clock G} {I D:NSA.Obj.{0}} {X Z:C.Obj}
variable {P p:(fixed ℝ)} {h:G.R} {r:Rig I D c X Z} {F:X.Flag}
lemma legal_bare:Legal r.bare:=by unfold Rig.bare;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Rig.legal_shift r w1) w4) (legal_auto _ w1)) (legal_auto _ w1)))))
private lemma next_pay (v:OK c P) (L:r.Laser P p h)
    (f:F.Within 0 1) {A:NSA.Obj.{0}} [G.Small A]
    (y:(Arr r.A A)) (p:IPred r.A) (i:I)
    (hy:∀ a,a∈p → ∀ b,b∈p → |r.x a i - r.x b i| ≤ P⁻¹→y a=y b) :
    r.sx.toll F y p≤r.fee (seedRay c P i) F:=by
  have room:=v.initial_room
  have pose:=v.pose i
  have b:=r.sx.price_toll F y f p (r.read (seedRay c P i))
    (n:=c.M^2) c.modM2 (k:=c.M) c.modM
    (fun _=>room.cap (L.safe pose _))
    (fun a ha b hb hw hz=>hy a ha b hb (by
      simp only [Rig.read_eq] at hw hz
      exact abs_sub_le_iff.mpr
        ⟨v.resolution i (L.page a) (L.page b) hw,v.resolution i (L.page b) (L.page a) hz⟩))
    (inv_pos.mpr c.posM).le c.modUnit
    (L.warm room pose) (L.cold room pose)
  rw [show G.res ((c.M:fixed ℝ)⁻¹)*G.res c.M=1 by
      change G.res (unit c)*G.res c.M=1
      rw [←Scale.res_mul c.modUnit c.modM,unit,inv_mul_cancel₀ c.posM.ne',Scale.res_one],
    one_mul] at b
  exact b
private lemma reads_pay (v:OK c P) (L:r.Laser P p h)
    (f:F.Within 0 1) (d:D) (q:G.R) (qn:0≤q)
    (bound:∀ i,r.fee (seedRay c P i) F≤q) :
    r.sx.mass F L.good≤r.sx.mass F (Mask.cap L.good (L.θ d)) +
      r.sx.mass F (Mask.cap L.good (Mask.inv (L.θ d)))+G.res P^2*q:=by
  obtain ⟨A,_,s,n,ac,nc,initStep,step,last⟩:=L.reads d
  have ma:=Scale.Mod.of_between v.modG (trop_hnatCast _) ac
  have mn:=Scale.Mod.of_between v.modG (trop_hnatCast _) nc
  have:G.Small A:=⟨inferInstance,ma⟩
  have:G.Small (HFin n):=Scale.small_hFin mn
  apply (r.sx.terminal F (s n) f _ _ last).trans
  refine add_le_add le_rfl ?_
  rw [pow_two,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show G.res (hcard (HFin n))≤G.res P by
    rw [hcard_hFin];exact (Scale.res_le_iff mn v.modG).mpr (.of_le nc))
    (mul_nonneg (le_trans (by norm_num) v.res.1) qn))
  have l:=(show Legal (fun i=>r.sx.toll F (s i) L.good) by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Screen.legal_toll _ w1) (legal_auto F w1)) (plot_proof _)) (Plot.app (legal_ieval_const s w1) w4)) (legal_auto _ w1))))))
  have t:=l.sum_step n
  rw [r.sx.toll_constant _ _ f _ initStep,sub_zero] at t
  rw [←t, ←Scale.sum_const]
  have ls:Legal (fun i:HFin n=>r.sx.toll F (s (hval i+1)) L.good - r.sx.toll F (s (hval i)) L.good) :=
    legal_fun fun J _ hi=>((Scale.legal_sub J).app ((l J).app
      (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ J) hi))
        (legal_auto _ J)))).app ((l J).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ J) hi)))
  apply Scale.sum_mono ls (legalK _);intro i
  rw [sub_le_iff_le_add']
  apply (r.sx.toll_comp F (s (hval i)) _ f _).trans
  refine add_le_add le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show G.res (hcard A)≤G.res P from (Scale.res_le_iff ma v.modG).mpr (.of_le ac)) qn)
  rw [←Scale.sum_const]
  apply Scale.sum_mono (legal_fun fun J _ hj =>
    ((((r.sx.legal_toll J).app (legal_auto F J)).app (plot_proof _)).app (legal_auto _ J)).app
      ((Screen.licFiber (s (hval i)) L.good J).app hj)) (legalK _)
  intro j
  obtain ⟨k,hk⟩:=step (hval i) (by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact i.isLt) j
  apply (next_pay v L f _ _ k ?_).trans (bound k)
  simp only [mem_cap,mem_fiber]
  exact fun a ha b hb=>hk _ ha.1 _ hb.1 ha.2 hb.2
variable [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D]
lemma laser_fee (v:OK c P) (L:r.Laser P p h) (f:F.Within 0 1) :
    G.res p*F.tr - ravg (fun d=>fill (r.bare d) F) ≤
      h+(G.res P^2*G.res (hcard I))*ravg (fun i=>r.fee (seedRay c P i) F):=by
  have:Testable D:=Scale.Small.testable G D
  have lf:Legal (fun i=>r.fee (seedRay c P i) F) :=
    legal_fun fun J _ hi=>((r.legal_fee J).app ((legal_ieval_const (seedRay c P) J).app hi)).app (legal_auto F J)
  rw [mul_assoc,←sum_eq_mul_ravg _ lf]
  let q:=Scale.sum (fun i=>r.fee (seedRay c P i) F)
  have qn:0≤q:=Scale.sum_nonneg (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Rig.legal_fee r w1) (Plot.app (legal_ieval_const _ w1) w4)) (legal_auto F w1)))))) (fun i=>r.fee_nonneg _ _)
  let z:=r.sx.mass F L.good
  let k:=X.dim - (r.sx.atSet L.good).dim
  let a d:=r.sx.mass F (Mask.cap L.good (Mask.inv (L.θ d)))
  have e:z≤ravg (fun d=>fill (r.bare d) F)+(h-k)+ravg a+G.res P^2*q:=by
    have lfill:Legal (fun d=>fill (r.bare d) F) :=
      legal_fun fun J _ hd=>((((legal_fill J).app (legal_auto _ J)).app (legal_auto _ J)).app
        ((legal_bare (r:=r) J).app hd)).app (legal_auto F J)
    have la:Legal a:=legal_fun fun J _ hd=>((r.sx.legal_mass J).app (legal_auto F J)).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ J) (plot_read _ _ _
        (plot_push _ _ (legal_auto _ J) ((legal_ieval_const L.θ J).app hd)))))
    have lb:=legal_bin Scale.legal_add lfill (legalK (h-k))
    have lc:=legal_bin Scale.legal_add lb la
    have g:∀ d,z≤(fill (r.bare d) F+(h-k))+a d+G.res P^2*q:=by
      intro d
      apply (reads_pay v L f d q qn (fun i=>Scale.single_le_sum (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Rig.legal_fee r w1) (Plot.app (legal_ieval_const _ w1) w4)) (legal_auto F w1))))))
        (fun _=>r.fee_nonneg _ _) i)).trans
      refine add_le_add (add_le_add ?_ le_rfl) le_rfl
      apply (r.sx.mass_mono f (q:=L.θ d) (by simp)).trans
      apply (pay_marker (r.bare d) _ f).trans
      unfold k;linarith only [L.loss d]
    have e:=ravg_mono (legalK z) (legal_bin Scale.legal_add lc (legalK (G.res P^2*q))) g
    rwa [ravg_const,ravg_add lc (legalK _),ravg_add lb la,ravg_add lfill (legalK _),ravg_const,ravg_const] at e
  have b:ravg a≤(1-G.res p)*z :=
    r.sx.blackouts f L.θ L.good p L.nonneg L.le_one L.coverage
  have t:G.res p*(F.tr-z)≤k:=by
    have n:0≤F.tr-z:=by rw [←moment_top];exact sub_nonneg.mpr (moment_mono f le_top)
    have mp:=Scale.Mod.of_between G.mod_one L.nonneg L.le_one
    apply (mul_le_of_le_one_left n (show G.res p≤1 by
      simpa using (Scale.res_le_iff mp G.mod_one).mpr (.of_le L.le_one))).trans
    simpa [k,z,Screen.mass] using moment_slope f (le_top (a:=r.sx.atSet L.good))
  change _≤h+G.res P^2*q
  linarith only [e,t,b]
def headFactor (I:NSA.Obj.{0}) (P:(fixed ℝ)) (ε:G.R) :=
  (G.res P^2*G.res (hcard I) *
    (G.res (initial P)^2*G.res P+G.res P+2))^2/ε
omit [G.Small I] [HFinite I] [Nonempty I] in
lemma headFactor_props (v:OK c P) (sz:(Grow ((c.q:(fixed ℝ))) ((hcard I:(fixed ℝ))) 1))
    {ε:G.R} (pe:0<ε) (lo:(Grow c.d 1 ε)) :
    0≤headFactor I P ε∧(Grow c.d (headFactor I P ε) 1):=by
  unfold headFactor
  have ip:Grow (c.q:fixed ℝ) (initial P) 1:=(Clock.tenMod _).mulOne (v.mod.powOne 2)
  let u:=(c.resMod ip).powOne 2
  let a:=v.res.2
  constructor
  · exact div_nonneg (sq_nonneg _) pe.le
  · rw [div_eq_mul_inv]
    exact ((((a.powOne 2).mulOne (c.resMod sz)).mulOne
      (((u.mulOne a).add a).add (Grow.twoBound _))).powOne 2).mulOne lo.invBound
omit [G.Small I] [G.Small D] [HFinite I] [HFinite D] [Nonempty I] [Nonempty D] in
private lemma absorb (x y ε:G.R) (pe:0<ε) :
    x*y≤ε+(x^2/ε)*y^2:=by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ pe]
  linarith only [sq_nonneg (x*y-ε/2),sq_nonneg ε]
lemma dawn (v:OK c P) (L:r.Laser P p h) (f:F.Within 0 1)
    {ε:G.R} (pe:0<ε) :
    G.res p*F.tr - ravg (fun d=>fill (r.bare d) F) ≤
      (h+ε)+headFactor I P ε*ravg (fun i=>r.work (seedRay c P i) F):=by
  apply (laser_fee v L f).trans
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have:Testable I:=Scale.Small.testable G I
  have lf:Legal (fun i=>r.fee (seedRay c P i) F) :=
    legal_fun fun J _ hi=>((r.legal_fee J).app ((legal_ieval_const (seedRay c P) J).app hi)).app (legal_auto F J)
  have lw:Legal (fun i=>r.work (seedRay c P i) F) :=
    legal_fun fun J _ hi=>((r.legal_work J).app ((legal_ieval_const (seedRay c P) J).app hi)).app (legal_auto F J)
  let a:=G.res P^2*G.res (hcard I)
  let b:=headFactor I P ε
  have g:∀ i,a*r.fee (seedRay c P i) F≤ε+b*r.work (seedRay c P i) F:=by
    unfold a b;intro i
    let w:=seedRay c P i
    unfold headFactor
    change _≤ε+_*F.d (r.spin w F)^2
    apply le_trans _ (absorb _ _ _ pe)
    rw [mul_assoc _ _ (F.d (r.spin w F)),mul_comm _ (F.d (r.spin w F))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (G.small_card_pos I).le)
    apply ((r.axis _).width_le F).trans
    refine mul_le_mul_of_nonneg_left ?_ (d_nonneg ..)
    have b:(r.warm w).norm^2≤G.res (initial P)^2*G.res P :=
      L.warm_norm v.initial_room (v.pose i)
    change (r.warm w).norm+_≤_
    linarith only [b,(norm_unit f).trans L.dim_x,sq_nonneg (F.norm-1/2),
      sq_nonneg ((r.warm w).norm-1/2)]
  have e:=ravg_mono (legal_bin Scale.legal_mul (legalK a) lf)
    (legal_bin Scale.legal_add (legalK ε) (legal_bin Scale.legal_mul (legalK b) lw)) g
  rwa [ravg_mul _ lf,ravg_add (legalK _) (legal_bin Scale.legal_mul (legalK b) lw),
    ravg_const,ravg_mul _ lw] at e
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I J K:NSA.Obj.{0}} [Testable I] [Nonempty I] [Testable J] [Nonempty J]
variable [Testable K] [Nonempty K]
lemma avgNear {d:G.R} {f g:I→G.R} (lf:Legal f) (lg:Legal g)
    (h:∀ i,AlmostEq d (f i) (g i)):AlmostEq d (ravg f) (ravg g):=by
  have ls:=legal_bin Scale.legal_sub lf lg
  have la:Legal (fun i => |f i - g i|):=legal_fun fun _ _ hi=>Scale.legal_abs.map (ls.map hi)
  obtain ⟨j,m⟩:=la.exists_max
  let b := |f j-g j|
  have ub:=ravg_mono ls (legalK b) (fun i=>(le_abs_self _).trans (m i))
  have lb:=ravg_mono (legalK (-b)) ls (fun i=>(abs_le.mp (m i)).1)
  rw [ravg_sub lf lg,ravg_const] at ub lb
  exact (Grow.of_abs_le (abs_le.mpr ⟨lb,ub⟩)).trans_much (h j)
lemma avgPairBound {f g h:I→G.R} {a b:G.R} (lf:Legal f) (lg:Legal g) (lh:Legal h)
    (e:∀ i,f i≤a*g i+b*h i):ravg f≤a*ravg g+b*ravg h:=by
  have x:=legal_bin Scale.legal_mul (legalK a) lg
  have y:=legal_bin Scale.legal_mul (legalK b) lh
  have z:=ravg_mono lf (legal_bin Scale.legal_add x y) e
  rwa [ravg_add x y,ravg_mul _ lg,ravg_mul _ lh] at z
lemma lEdgeD (p:Net I J) {F:I→V.Flag} (l:Legal F) :
    Legal (fun j i=>(F i).d (F (p j i))^2) :=
  legal_fun fun _ _ hj=>plot_fun fun Q r _ hi =>
    (Scale.legal_pow 2).map ((((Flag.legal_d Q).app (legal_auto V Q)).app
      (l.map hi)).app (l.map (plot_read _ _ _ (plot_push _ _
        (plot_push _ _ (legal_auto _ Q) ((legal_ieval_const p Q).app (hj.reindex r))) hi))))
lemma lPermF (e:HPerm I) {F:I→V.Flag} (l:Legal F) :
    Legal (fun i=>F (e i)):=legal_fun fun _ _ hi=>l.map ((legalPerm e).map hi)
lemma variance_reindex {p:(Arr J I)} (h:Balanced p)
    (F:I→V.Flag) (l:Legal F:=by assumption) :
    variance (fun j=>F (p j))=variance F:=by
  unfold variance;symm
  rw [← h.reindex _ (lavg (ldSq2 l l))]
  apply congrArg ravg;funext j;rw [← h.reindex _ ((ldSq2 l l).app (legal_auto (p j)))]
lemma variance_equiv (e:HEquiv J I) (F:I→V.Flag) (l:Legal F:=by assumption) :
    variance (fun j=>F (e j))=variance F:=by
  unfold variance;symm
  rw [← ravg_equiv e _ (lavg (ldSq2 l l))]
  apply congrArg ravg;funext j;rw [← ravg_equiv e _ ((ldSq2 l l).app (legal_auto (e j)))]
lemma edge_reseed {g:(Arr K J)} (h:Balanced g)
    (p:Net I J) (q:Net I K) (eq:∀ k,q k=p (g k))
    (F:I→V.Flag) (l:Legal F:=by assumption) :
    edge q F=edge p F:=by
  unfold edge;symm;rw [← h.reindex _ (lavg (lEdgeD p l))]
  simp_rw [eq]
lemma edge_equiv (e:HEquiv J I)
    (p:Net I K) (q:Net J K) (eq:∀ k j,p k (e j)=e (q k j))
    (F:I→V.Flag) (l:Legal F:=by assumption) :
    edge q (fun j=>F (e j))=edge p F:=by
  unfold edge;apply congrArg ravg;funext k;symm;rw [← ravg_equiv e _ ((lEdgeD p l).app (legal_auto k))];simp_rw [eq]
lemma variance_pair (F:((ProdObj I J))→V.Flag) (l:Legal F:=by assumption) :
    variance F ≤
      2*ravg (fun i=>variance fun j=>F (ipair i j)) +
      2*ravg (fun j=>variance fun i=>F (ipair i j)):=by
  let B (u v:ProdObj I J):=F (ipair (ifst v) (isnd u))
  have lb:Legal B:=legal_fun fun _ _ hu=>plot_fun fun Q r _ hv =>
    l.map ((legal_ipair.map (legal_ifst.map hv)).app (legal_isnd.map (hu.reindex r)))
  let L u:=gap (fun _=>F u) (B u)
  let R u:=gap (B u) F
  have ll:Legal L:=legal_fun fun P _ hu =>
    ((((((legal_gap P).app (legal_auto V P)).app (legal_auto _ P)).app (plot_proof _)).app
      (plot_proof _)).app (plot_fun fun _ r _ _=>(l.map hu).reindex r)).app (lb.map hu)
  have lr:Legal R:=legal_fun fun P _ hu =>
    ((((((legal_gap P).app (legal_auto V P)).app (legal_auto _ P)).app (plot_proof _)).app
      (plot_proof _)).app (lb.map hu)).app (l P)
  have left:ravg L=ravg (fun j=>variance fun i=>F (ipair i j)):=by
    rw [ravg_pair _ ll]
    have lp:Legal (fun i j=>L (ipair i j)):=legal_fun fun _ _ hi =>
      plot_fun fun _ r _ hj=>ll.map ((legal_ipair.map (hi.reindex r)).app hj)
    rw [ravg_swap _ lp]
    apply congrArg ravg;funext j
    unfold variance
    apply congrArg ravg;funext i
    unfold L gap
    rw [ravg_pair _ (ldSq (legalK _) (lb.app (legal_auto _)))]
    simp [B]
  have right:ravg R=ravg (fun i=>variance fun j=>F (ipair i j)):=by
    rw [ravg_pair _ lr]
    have rep:∀ i j,R (ipair i j)=ravg (fun k =>
        ravg fun s=>(F (ipair k j)).d (F (ipair k s))^2):=by
      intro i j
      unfold R gap
      rw [ravg_pair _ (ldSq (lb.app (legal_auto _)) l)]
      simp [B]
    simp only [rep,ravg_const]
    have lp:Legal (fun j k=>ravg fun s=>(F (ipair k j)).d (F (ipair k s))^2) :=
      legal_fun fun _ _ hj=>plot_fun fun P r _ hk =>
        (((((legal_ravg P).app (legal_auto J P)).app (plot_proof fun _ => ‹Testable J›)).app (plot_proof fun _=>(inferInstance:HFinite J))).app
          (plot_proof fun _ => ‹Nonempty J›)).app (plot_fun fun Q t _ hs =>
            (Scale.legal_pow 2).map ((((Flag.legal_d Q).app (legal_auto V Q)).app
              (l.map ((legal_ipair.map (hk.reindex t)).app ((hj.reindex r).reindex t)))).app
                (l.map ((legal_ipair.map (hk.reindex t)).app hs))))
    exact ravg_swap _ lp
  have h:variance F≤2*ravg L+2*ravg R :=
    avgPairBound (lavg (ldSq2 l l)) ll lr (fun u =>
      gap_tri (fun _=>F u) (B u) F (legalK _) (lb.app (legal_auto u)) l)
  rwa [left,right,add_comm] at h
lemma edge_nonneg (p:Net I J) (F:I→V.Flag) (l:Legal F:=by assumption) :
    0≤edge p F:=by
  exact avgNoneg (lavg (lEdgeD p l)) fun j =>
    avgNoneg ((lEdgeD p l).app (legal_auto j)) fun _=>sq_nonneg _
def price (p:Net I J) (F:I→V.Flag):=variance F - 100*edge p F
set_option synthInstance.maxSize 2048 in
lemma legal_price:Legal (@price G kx C):=by unfold price;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ _=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ _=>(plot_fun (fun _ w26 _ _=>(plot_fun (fun _ w30 _ w32=>(plot_fun (fun w33 w34 _ w36=>(Plot.app (Plot.app (Scale.legal_sub w33) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance w33) ((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (plot_proof _)) (plot_proof _)) w36)) (Plot.app (Plot.app (Scale.legal_mul w33) (legal_auto _ w33)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_edge w33) ((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) ((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34)) (plot_proof _)) (plot_proof _)) (plot_proof _)) (plot_proof _)) (w32.reindex w34)) w36))))))))))))))))))))))
variable {d:G.R}
lemma d_sq_near {X Y A B:V.Flag}
    (x:(Much d (X.d Y^2) 1)) (a:(Much d (A.d B^2) 1))
    (m:(Grow d (X.d A^2) 1)) :
    (AlmostEq d (X.d A^2) (Y.d B^2)):=by
  have hx:Much d (X.d Y) 1:=fun r=>x (by simpa using r.pow 2)
  have ha:Much d (A.d B) 1:=fun r=>a (by simpa using r.pow 2)
  have b:Grow d (X.d A) 1 :=
    (Grow.of_nonneg_le (X.d_nonneg A)
      (show X.d A≤X.d A^2+1 by nlinarith [sq_nonneg (X.d A-1/2)])).trans (m.add (Grow.refl _))
  have h:AlmostEq d (X.d A) (Y.d B):=by
    apply Grow.trans_much _ (hx.add ha)
    apply Grow.of_abs_le
    rw [abs_of_nonneg (add_nonneg (X.d_nonneg Y) (A.d_nonneg B))]
    apply abs_le.mpr
    constructor <;> linarith only [X.d_triangle Y A,Y.d_triangle B A,Y.d_triangle X B,
      X.d_triangle A B,X.d_comm Y,A.d_comm B]
  exact h.pow b 2
lemma price_near (p:Net I J) (F A:I→V.Flag)
    (x:∀ i,(Much d ((F i).d (A i)^2) 1)) (v:∀ i,(F i).Within 0 1)
    (m:(Grow d V.dim 1))
    (lF:Legal F:=by assumption) (lA:Legal A:=by assumption) :
    (AlmostEq d (price p F) (price p A)):=by
  have k i j:=d_sq_near (x i) (x j)
    ((Grow.of_nonneg_le (sq_nonneg _) (d_sq_unit (v i) (v j))).trans m)
  have ev:(AlmostEq d (variance F) (variance A)):=by
    exact avgNear (lavg (ldSq2 lF lF)) (lavg (ldSq2 lA lA)) fun i =>
      avgNear ((ldSq2 lF lF).app (legal_auto i)) ((ldSq2 lA lA).app (legal_auto i)) (k i)
  have ee:(AlmostEq d (edge p F) (edge p A)):=by
    exact avgNear (lavg (lEdgeD p lF)) (lavg (lEdgeD p lA)) fun j =>
      avgNear ((lEdgeD p lF).app (legal_auto j)) ((lEdgeD p lA).app (legal_auto j)) (fun i=>k i (p j i))
  have h100:Grow d 100 1:=by
    exact (Grow.of_nonneg_le (by norm_num) (show (100:G.R)≤2^7 by norm_num)).trans ((Grow.twoBound d).powOne 7)
  exact ev.congrSub (ee.mul_left h100)
lemma gap_shift (e:HPerm I) (A B:I→V.Flag) (lA:Legal A) (lB:Legal B) :
    gap A (fun z=>A (e z))≤6*gap A B+4*gap B (fun z=>B (e z)):=by
  let X z:=A (e z);let Y z:=B (e z)
  have h:gap X Y=gap A B:=ravg_equiv e (fun z=>(A z).d (B z)^2) (ldSq lA lB)
  change gap A X≤_+4*gap B Y
  have lx:Legal X:=lPermF e lA
  have ly:Legal Y:=lPermF e lB
  linarith only [gap_tri A B X,gap_tri B Y X,gap_comm Y X,h]
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I J:NSA.Obj.{0}} {n:(fixed ℕ)}
abbrev Hop (J:NSA.Obj.{0}):=(ProdObj J Bit)
abbrev Trail (n:(fixed ℕ)) (J:NSA.Obj.{0}):=Deck n (Hop J)
namespace Path
open Deck
def follow {I J:Type} {n:ℕ} (p:J→Equiv.Perm I) (x:Fin n→J):ℕ→Equiv.Perm I
  | 0 => .refl _
  | t+1 =>
    let g:=follow p x t
    if h:t<n then g.trans (p (x ⟨t,h⟩)) else g
def route (p:Net I J) (x:Deck n J) (t:(fixed ℕ)):HPerm I :=
  (by refine (im (ad (ad (ad (ad (ad (ad start I) J) n) p) x) t) _).pick ?_;exact (fun ρ=>follow ρ.1.1.2 ρ.1.2 ρ.2))
variable (p:Net I J)
@[simp] theorem route_zero (x:Deck n J) (i:I):route p x 0 i=i:=by (refine (ask (ad (ad (ad (ad (ad (ad start I) J) n) p) x) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,n⟩,p⟩,x⟩,i⟩);rfl
private lemma repRoute {b:NSA.ShelfModel.Stage}
    {A B:Sample→Type} {m v:Sample→ℕ} {w:∀ i,B i→Equiv.Perm (A i)}
    {a:∀ i,Fin (m i)→B i} {p:Net I J} {x:Deck n J} {t:fixed ℕ}
    (hI:Rep b I A) (hJ:Rep b J B) (hn:Rep b n m) (hp:Rep b p w)
    (hx:Rep b x a) (ht:Rep b t v) :
    Rep b (route p x t) (fun i=>follow (w i) (a i) (v i)):=by
  dsimp only [route,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk hI) hJ) hn) hp) hx) ht)
lemma route_write (x:Deck n J) (s:(fixed ℕ)) (j:J) {t} (h:t ≤ s) :
    route p (write x s j) t=route p x t:=by
  suffices std:∀ {I J:Type} {n:ℕ} (p:J→Equiv.Perm I) (x:Fin n→J)
      (s:ℕ) (j:J) {t:ℕ},t ≤ s →
      follow p (fun k=>if k.val=s then j else x k) t=follow p x t by
    refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ s) _ n) _ J) _ I)) fun _ => ?_
    refine zx I (zs Type) fun _ hI => ?_
    refine zx J (zs Type) fun _ hJ => ?_
    refine zx n (zs ℕ) fun _ hn => ?_
    refine zx s (zs ℕ) fun _ hs => ?_
    refine zx t (zs ℕ) fun _ ht => ?_
    refine zp h (ple ht hs) fun r l => ?_
    refine zd p (rep_arr (hJ.reidx r) (rep_equiv (hI.reidx r) (hI.reidx r))) fun u _ hp => ?_
    refine zd x (rep_arr (rep_hfin ((hn.reidx r).reidx u)) ((hJ.reidx r).reidx u)) fun v _ hx => ?_
    refine zd j (((hJ.reidx r).reidx u).reidx v) fun w _ hj => ?_
    have a:=(((hI.reidx r).reidx u).reidx v).reidx w
    have b:=(((hJ.reidx r).reidx u).reidx v).reidx w
    have m:=(((hn.reidx r).reidx u).reidx v).reidx w
    have y:=(((hs.reidx r).reidx u).reidx v).reidx w
    have z:=(((ht.reidx r).reidx u).reidx v).reidx w
    have e:=(hp.reidx v).reidx w
    have f:=hx.reidx w
    exact zb (zf (ze (repRoute a b m e (rep_write m b y hj f) z)
      (repRoute a b m e f z)) (fun i=>std _ _ _ _ (l (u (v (w i))))))
  intro I J n p x s j t h
  induction t with
  | zero=>rfl
  | succ t ih =>
    rw [follow,follow,ih (by omega)]
    have:t≠s:=by omega
    simp [this]
lemma route_step (x:Deck n J) (t:(fixed ℕ)) (h:t<n) (j:J) (i:I) :
    route p (write x t j) (t+1) i=p j (route p x t i):=by
  rw [←route_write p x t j (le_refl t)]
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ n) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zp h (plt ht hn) fun r l => ?_
  refine zd p (rep_arr (hJ.reidx r) (rep_equiv (hI.reidx r) (hI.reidx r))) fun u _ hp => ?_
  refine zd x (rep_arr (rep_hfin ((hn.reidx r).reidx u)) ((hJ.reidx r).reidx u)) fun v _ hx => ?_
  refine zd j (((hJ.reidx r).reidx u).reidx v) fun w _ hj => ?_
  refine zd i ((((hI.reidx r).reidx u).reidx v).reidx w) fun d _ hi => ?_
  have a:=((((hI.reidx r).reidx u).reidx v).reidx w).reidx d
  have b:=((((hJ.reidx r).reidx u).reidx v).reidx w).reidx d
  have m:=((((hn.reidx r).reidx u).reidx v).reidx w).reidx d
  have z:=((((ht.reidx r).reidx u).reidx v).reidx w).reidx d
  have e:=((hp.reidx v).reidx w).reidx d
  have f:=(hx.reidx w).reidx d
  have j':=hj.reidx d
  have x':=rep_write m b z j' f
  refine zb (zf (ze (rep_hevalEq a a (repRoute a b m e x' (pa z (po _))) hi)
    (rep_hevalEq a a (rep_ieval b (rep_equiv a a) e j')
      (rep_hevalEq a a (repRoute a b m e x' z) hi))) ?_)
  intro k
  simp only [follow,dif_pos (l (u (v (w (d k))))),if_pos rfl]
  rfl
def stepK {I J:Type} (p:J→Equiv.Perm I) (j:J×Bool):Equiv.Perm I :=
  if j.2 then p j.1 else .refl _
def stay:Net I (Hop J):=(by refine (im (ad (ad (ad start I) J) p) _).pick ?_;exact (fun ρ=>stepK ρ.2))
@[simp] theorem stay_false (j:J) (i:I):stay p (ipair j (std false)) i=i:=by
  (refine (ask (ad (ad (ad (ad (ad start I) J) p) j) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,p⟩,j⟩,i⟩);rfl
@[simp] theorem stay_true (j:J):stay p (ipair j (std true))=p j:=by
  (refine (ask (ad (ad (ad (ad start I) J) p) j) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,J⟩,p⟩,j⟩);rfl
end Path
open OAI.NumberTheory.EllipticRank.SAM.Path
def walk (p:Net I J) (x:Trail n J) (t:(fixed ℕ)):HPerm I :=
  route (stay p) x t
@[simp] theorem walk_zero (p:Net I J) (x:Trail n J) (i:I) :
    walk p x 0 i=i:=route_zero _ _ _
private lemma legalWalk {n:fixed ℕ} (p:Net I J) (i:I) :
    Legal (fun (x:Trail n J) (t:fixed ℕ)=>walk p x t i):=by
  dsimp only [walk,route,Image.pick,ad,extend,start,im,HEquiv.eval]
  exact legal_fun fun _ _ hx=>plot_fun fun P r _ ht =>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (hx.reindex r)) ht)))
      (legal_auto i P))
lemma licWalk (p:Net I J) (t:fixed ℕ) (i:I) :
    Legal (fun x:Trail n J=>walk p x t i) :=
  legal_fun fun P _ hx=>((legalWalk p i).map hx).app (legal_auto t P)
lemma walk_step [Testable J] [Nonempty J] [Testable (Trail n J)]
    (p:Net I J) (i:I) (f:I→G.R) {t:(fixed ℕ)} (h:t<n) (lf:Legal f:=by assumption) :
    ravg (fun x:Trail n J=>f (walk p x (t+1) i)) =
      ravg fun x:Trail n J=>ravg fun j =>
        (f (walk p x t i)+f (p j (walk p x t i)))/2:=by
  have l:Legal (fun x:Trail n J=>f (walk p x (t+1) i)) :=
    legal_fun fun _ _ hx=>lf.map ((licWalk (n:=n) p (t+1) i).map hx)
  rw [Deck.refresh t _ l]
  apply congrArg ravg;funext x
  have lw:Legal (fun j=>f (walk p (Deck.write x t j) (t+1) i)) :=
    legal_fun fun P _ hj=>l.map (plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (legal_auto _ P) hj) (legal_auto x P)))
  rw [ravg_pair _ lw]
  apply congrArg ravg;funext j
  have lb:Legal (fun b=>f (walk p (Deck.write x t (ipair j b)) (t+1) i)) :=
    legal_fun fun P _ hb=>lw.map ((legal_ipair.map (legal_auto j P)).app hb)
  rw [ravg_bit _ lb]
  unfold walk
  rw [route_step _ _ _ h,route_step _ _ _ h]
  simp
variable [Testable J] [Nonempty J] [Testable I] [Nonempty I]
variable {D:NSA.Obj.{0}} [Testable D] [Nonempty D]
lemma lVariance:Legal (variance (I:=I) (V:=V)):=fun P =>
  ((((legal_variance P).app (legal_auto V P)).app (legal_auto I P)).app (plot_proof _)).app
    (plot_proof _)
set_option synthInstance.maxSize 2048 in
lemma lEdge (p:Net I J):Legal (edge (V:=V) p):=fun P =>
  ((((((((legal_edge P).app (legal_auto V P)).app (legal_auto I P)).app
    (legal_auto J P)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app
      (plot_proof _)).app (legal_auto p P)
lemma lGap:Legal (gap (I:=I) (V:=V)):=fun P =>
  ((((legal_gap P).app (legal_auto V P)).app (legal_auto I P)).app (plot_proof _)).app
    (plot_proof _)
lemma avgSubHalf {f g h:I→G.R} (lf:Legal f) (lg:Legal g) (lh:Legal h)
    (e:∀ i,f i≤g i - h i/2):ravg f≤ravg g - ravg h/2:=by
  let b:=(2:G.R)⁻¹
  have u:=legal_bin Scale.legal_mul (legalK b) lh
  have z:=ravg_mono lf (legal_bin Scale.legal_sub lg u) (fun i=>by
    rw [mul_comm];exact (e i).trans (le_of_eq (by rw [div_eq_mul_inv])))
  rw [ravg_sub lg u,ravg_mul _ lh] at z
  rw [div_eq_mul_inv,mul_comm (ravg h)];exact z
omit [Testable I] [Nonempty I] in
lemma licLaw {Y:fixed ℕ→D→I→V.Flag} (p:Net I J) (ly:Legal Y)
    (t:fixed ℕ) {q:(I→V.Flag)→(I→V.Flag)→G.R} (lq:Legal q) :
    Legal (fun d=>ravg fun j=>q (Y 0 d) (gossip (p j) (Y t d))):=by
  apply lavg
  exact legal_fun fun _ _ hd=>plot_fun fun P r _ hj =>
    (lq.map (((ly P).app (legal_auto _ P)).app (hd.reindex r))).app
      (((((legal_gossip P).app (legal_auto V P)).app (legal_auto I P)).app
        ((legal_ieval_const p P).app hj)).app (((ly P).app (legal_auto _ P)).app (hd.reindex r)))
structure Wind (p:Net I J) (Y:(fixed ℕ)→D→I→V.Flag) (n:(fixed ℕ)):Prop where
  lic:Legal Y
  law (t:(fixed ℕ)) (tn:t<n) (q:(I→V.Flag)→(I→V.Flag)→G.R)
      (lq:Legal q) :
    ravg (fun d=>q (Y 0 d) (Y (t+1) d)) =
      ravg fun d=>ravg fun j=>q (Y 0 d) (gossip (p j) (Y t d))
namespace Wind
variable {p:Net I J} {Y:(fixed ℕ)→D→I→V.Flag} (w:Wind p Y n)
include w
lemma drop {t:(fixed ℕ)} (tn:t<n) :
    ravg (fun d=>variance (Y (t+1) d)) ≤
      ravg (fun d=>variance (Y t d)) - ravg (fun d=>edge p (Y t d))/2:=by
  have ly:Legal Y:=w.lic
  have lv:Legal (fun _:I→V.Flag=>fun f:I→V.Flag=>variance f) :=
    legal_fun fun P _ _=>(lVariance (I:=I) (V:=V) P)
  rw [w.law t tn (fun _ y=>variance y) lv]
  have ly':=ly.app (legal_auto t)
  have lx:=licLaw (q:=fun _ y=>variance y) p ly t lv
  have lyv:Legal (fun d=>variance (Y t d)) :=
    legal_fun fun _ _ h=>(lVariance (V:=V) (I:=I)).map (ly'.map h)
  have lye:Legal (fun d=>edge p (Y t d)) :=
    legal_fun fun _ _ h=>(lEdge (V:=V) p).map (ly'.map h)
  refine avgSubHalf lx lyv lye ?_
  intro d;unfold edge
  have ld:=ly'.app (legal_auto d)
  have lg:Legal (fun j=>variance (gossip (p j) (Y t d))) :=
    legal_fun fun P _ hj=>lVariance.map
      (((((legal_gossip P).app (legal_auto V P)).app (legal_auto I P)).app
        ((legal_ieval_const p P).app hj)).app (ld P))
  have u:=avgSubHalf lg (legalK (variance (Y t d))) (lavg (lEdgeD p ld))
    (fun j=>variance_gossip (p j) (Y t d) ld)
  rwa [ravg_const] at u
omit [Testable I] [Nonempty I] in
set_option synthInstance.maxSize 2048 in
lemma compare [Testable (Trail n J)]
    (i:I) (Cst:(I→V.Flag)→V.Flag→G.R) (l:Legal Cst)
    (cv:∀ x y z,Cst x (y.mid z)≤(Cst x y+Cst x z)/2)
    (k:(fixed ℕ)) (kn:k≤n) (mk:G.Mod k) :
    ravg (fun d=>Cst (Y 0 d) (Y k d i)) ≤
      ravg fun d=>ravg fun x:Trail n J=>Cst (Y 0 d) (Y 0 d (walk p x k i)):=by
  have ly:Legal Y:=w.lic
  let f t:=ravg fun d=>ravg fun x:Trail n J=>Cst (Y 0 d) (Y t d (walk p x (k-t) i))
  have lf:Legal f:=by
    have sub:Legal (fun y:fixed ℕ=>k-y) :=
      legal_fun fun R _ h=>Lift.plot_map₂ (fun x y:ℕ=>x-y) (legal_auto k R) h
    refine lavg (legal_fun fun _ _ ht=>plot_fun fun P r _ hd => ?_)
    refine (((((legal_ravg P).app (legal_auto (Trail n J) P)).app
      (plot_proof fun _ => ‹Testable (Trail n J)›)).app
      (plot_proof fun _=>(inferInstance:HFinite (Trail n J)))).app
      (plot_proof fun _=>(inferInstance:Nonempty (Trail n J)))).app
      (plot_fun fun Q s _ hx => ?_)
    exact (l.map ((ly.map (legal_auto 0 Q)).app (hd.reindex s))).app
      (((ly.map ((ht.reindex r).reindex s)).app (hd.reindex s)).app
        (((legalWalk (n:=n) p i).map hx).app (sub.map ((ht.reindex r).reindex s))))
  suffices f k≤f 0 by
    simpa [f,show k-k=0 by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);simp,
      show k-0=k by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);simp]
  apply lf.descend mk;intro t tk
  have u:k-(t+1)<n:=by
    revert tk kn;refine (ask (ad (ad (ad start k) t) n) _).use ?_;rintro ⟨⟨⟨_,k⟩,t⟩,n⟩ tk kn;omega
  unfold f
  let q (b a:I→V.Flag):=ravg fun x:Trail n J=>Cst b (a (walk p x (k-(t+1)) i))
  have lq:Legal q:=by
    exact legal_fun fun _ _ hb=>plot_fun fun P r _ ha =>
      (((((legal_ravg P).app (legal_auto (Trail n J) P)).app (plot_proof fun _ => ‹Testable (Trail n J)›)).app
        (plot_proof fun _=>(inferInstance:HFinite (Trail n J)))).app
        (plot_proof fun _=>(inferInstance:Nonempty (Trail n J)))).app (plot_fun fun Q s _ hx =>
          (l.map ((hb.reindex r).reindex s)).app ((ha.reindex s).app
            ((licWalk (n:=n) p (k-(t+1)) i).map hx)))
  rw [w.law t (tk.trans_le kn) q lq]
  have lawR:=licLaw (q:=q) p ly t lq
  apply ravg_mono lawR
    (lavg (legal_fun fun _ _ hd=>plot_fun fun P r _ hx =>
      (l.map (((ly P).app (legal_auto _ P)).app (hd.reindex r))).app
        ((((ly P).app (legal_auto _ P)).app (hd.reindex r)).app
          ((licWalk (n:=n) p (k-t) i).map hx))))
  intro d
  have l0:=(ly.app (legal_auto 0)).app (legal_auto d)
  have lt:=(ly.app (legal_auto t)).app (legal_auto d)
  have lb:Legal (fun b=>Cst (Y 0 d) (Y t d b)) :=
    legal_fun fun P _ hb=>((l P).app (l0 P)).app (lt.map hb)
  unfold q
  rw [show k-t=k-(t+1)+1 by
        revert tk;refine (ask (ad (ad start k) t) _).use ?_;rintro ⟨⟨_,k⟩,t⟩ tk;omega,
    walk_step p i (fun b=>Cst (Y 0 d) (Y t d b)) u lb]
  let u':=fun x:Trail n J=>walk p x (k-(t+1)) i
  have lu:Legal u':=licWalk _ _ _
  have la:Legal (fun j x=>Cst (Y 0 d) (gossip (p j) (Y t d) (u' x))) :=
    legal_fun fun _ _ hj=>plot_fun fun Q r _ hx =>
      ((l Q).app (l0 Q)).app ((((((legal_gossip Q).app (legal_auto V Q)).app
        (legal_auto I Q)).app ((legal_ieval_const p Q).app (hj.reindex r))).app (lt Q)).app
          (lu.map hx))
  have lc:Legal (fun x j=>(Cst (Y 0 d) (Y t d (u' x))+Cst (Y 0 d) (Y t d (p j (u' x))))/2) :=
    legal_fun fun _ _ hx=>plot_fun fun Q r _ hj=>(Scale.legal_div_const _).map
      (((Scale.legal_add Q).app (lb.map (lu.map (hx.reindex r)))).app
        (lb.map (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ Q)
          ((legal_ieval_const p Q).app hj)) (lu.map (hx.reindex r))))))
  rw [ravg_swap _ la]
  have la':Legal (fun x j=>Cst (Y 0 d) (gossip (p j) (Y t d) (u' x))) :=
    legal_fun fun _ _ hx=>plot_fun fun _ r _ hj=>(la.map hj).app (hx.reindex r)
  exact ravg_mono (lavg la') (lavg lc) fun x =>
    ravg_mono (la'.app (legal_auto x)) (lc.app (legal_auto x)) fun j=>cv ..
lemma range_drop [G.Small (HFin n)] [Nonempty (HFin n)] (pos:0<G.res n) :
    G.res n*ravg (fun t:HFin n=>ravg fun d=>edge p (Y (hval t) d)) ≤
      2*ravg (fun d=>variance (Y 0 d)):=by
  have ly:Legal Y:=w.lic
  let f i:=(-2:G.R)*ravg (fun d=>variance (Y i d))
  have lf:Legal f:=by exact fun I_1=>plot_fun fun J r x a=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (-2) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto D J)) (plot_proof fun i => ‹Testable D›)) (plot_proof fun i=>instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El D)›)) (plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_1) (legal_auto V J_1)) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))
  have:Testable (HFin n):=Scale.Small.testable G _
  have le:Legal (fun i:HFin n=>fun d=>edge p (Y (hval i) d)) :=
    legal_fun fun _ _ hi=>plot_fun fun Q r _ hd =>
      (lEdge p).map (((ly Q).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q)
        (hi.reindex r)))).app hd)
  have ls:=sum_eq_mul_ravg _ (lavg le)
  rw [hcard_hFin] at ls
  rw [←ls]
  apply le_trans (b:=f n - f 0)
  · rw [←lf.sum_step]
    have l:Legal (fun i:HFin n=>f (hval i+1) - f (hval i)) :=
      legal_fun fun P _ hi=>((Scale.legal_sub P).app
        (lf.map (Lift.plot_map₂ (· + ·) (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))
          (legal_auto _ P)))).app (lf.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi)))
    refine Scale.sum_mono (lavg le) l ?_;intro i
    have h:=w.drop (t:=hval i) (by
      refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩;exact i.isLt)
    unfold f;linarith only [h]
  have l:=ly.app (legal_auto n)
  have h:=avgNoneg (legal_fun fun _ _ hd=>lVariance.map (l.map hd)) (fun d =>
    variance_nonneg (Y n d) (l.app (legal_auto d)))
  unfold f;linarith only [h]
end Wind
abbrev TimeTrail (n:(fixed ℕ)) (J:NSA.Obj.{0}):=(ProdObj (HFin n) (Trail n J))
def stroll (n:(fixed ℕ)) (p:Net I J):Net I (TimeTrail n J) :=
  (by refine (im (ad (ad (ad (ad start n) J) I) p) _).pick ?_;exact (fun ρ z=>follow (stepK ρ.2) z.2 ↑z.1))
omit [Testable J] [Nonempty J] [Testable I] [Nonempty I] in
@[simp] theorem stroll_apply (p:Net I J) (i:HFin n) (x:Trail n J) :
    stroll n p (ipair i x)=walk p x (hval i):=by
  refine (ask (ad (ad (ad (ad (ad (ad start n) i) I) J) p) x) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,n⟩,i⟩,I⟩,J⟩,p⟩,x⟩;rfl
lemma lFlip {A B:NSA.Obj.{0}} {f:A→B→G.R} (l:Legal f) :
    Legal (fun b a=>f a b) :=
  legal_fun fun _ _ hb=>plot_fun fun _ r _ ha=>(l.map ha).app (hb.reindex r)
lemma lAvgTail {A B C:NSA.Obj.{0}} [Testable C] [Nonempty C]
    {f:A→B→C→G.R} (l:Legal f) :
    Legal (fun a b=>ravg (f a b)) :=
  legal_fun fun _ _ ha=>plot_fun fun P r _ hb =>
    (((((legal_ravg P).app (legal_auto C P)).app (plot_proof fun _ => ‹Testable C›)).app (plot_proof fun _=>(inferInstance:HFinite C))).app
      (plot_proof fun _ => ‹Nonempty C›)).app ((l.map (ha.reindex r)).app hb)
lemma lAvgTail₂ {A B C D:NSA.Obj.{0}} [Testable D] [Nonempty D]
    {f:A→B→C→D→G.R} (l:Legal f) :
    Legal (fun a b c=>ravg (f a b c)) :=
  legal_fun fun _ _ ha=>plot_fun fun _ r _ hb=>plot_fun fun P s _ hc =>
    (((((legal_ravg P).app (legal_auto D P)).app (plot_proof fun _ => ‹Testable D›)).app (plot_proof fun _=>(inferInstance:HFinite D))).app
      (plot_proof fun _ => ‹Nonempty D›)).app (((l.map ((ha.reindex r).reindex s)).app (hb.reindex s)).app hc)
set_option synthInstance.maxSize 2048 in
lemma Wind.range_gap {p:Net I J} {Y:(fixed ℕ)→D→I→V.Flag}
    (w:Wind p Y n)
    [G.Small (HFin n)] [Nonempty (HFin n)] [Testable (Trail n J)] [Testable (HFin n)] :
    ravg (fun t:HFin n=>ravg fun d=>gap (Y (hval t) d) (Y 0 d)) ≤
      ravg (fun d=>edge (stroll n p) (Y 0 d)):=by
  have ly:Legal Y:=w.lic
  let a (t:HFin n) (d:D) (i:I):=(Y 0 d i).d (Y (hval t) d i)^2
  let b (d:D) (t:HFin n) (x:Trail n J) (i:I) :=
    (Y 0 d i).d (Y 0 d (stroll n p (ipair t x) i))^2
  have la:Legal a:=legal_fun fun _ _ ht=>plot_fun fun _ r _ hd =>
    plot_fun fun P s _ hi=>(Scale.legal_pow 2).map
      ((((Flag.legal_d P).app (legal_auto V P)).app
        ((((ly P).app (legal_auto _ P)).app (hd.reindex s)).app hi)).app
          ((((ly P).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
            ((ht.reindex r).reindex s)))).app (hd.reindex s)).app hi))
  have lb:Legal b:=legal_fun fun _ _ hd=>plot_fun fun _ r _ ht =>
    plot_fun fun _ s _ hx=>plot_fun fun P u _ hi=>(Scale.legal_pow 2).map
      ((((Flag.legal_d P).app (legal_auto V P)).app
        ((((ly P).app (legal_auto _ P)).app (((hd.reindex r).reindex s).reindex u)).app hi)).app
          ((((ly P).app (legal_auto _ P)).app (((hd.reindex r).reindex s).reindex u)).app
            (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
              ((legal_ieval_const (stroll n p) P).app ((legal_ipair.map
                ((ht.reindex s).reindex u)).app (hx.reindex u)))) hi))))
  simp_rw [gap_comm _ (Y 0 _)]
  change ravg (fun t=>ravg (fun d=>ravg (a t d)))≤ravg (fun d=>edge (stroll n p) (Y 0 d))
  have e:∀ d,edge (stroll n p) (Y 0 d) =
      ravg (fun t=>ravg (fun x=>ravg (b d t x))) :=
    fun d=>ravg_pair _ (lavg (lEdgeD (stroll n p) ((ly.app (legal_auto _)).app (legal_auto d))))
  simp_rw [e]
  have lc:=lAvgTail (lAvgTail₂ lb)
  rw [ravg_swap _ lc]
  refine ravg_mono (lavg (lAvgTail la)) (lavg (lFlip lc)) ?_
  intro t
  have lt:=la.app (legal_auto t)
  have li:Legal (fun d i x=>b d t x i) :=
    legal_fun fun _ _ hd=>plot_fun fun _ r _ hi=>plot_fun fun P s _ hx =>
      ((((lb P).app ((hd.reindex r).reindex s)).app (legal_auto t P)).app hx).app (hi.reindex s)
  have e':∀ d,ravg (fun x=>ravg (b d t x)) =
      ravg (fun i=>ravg fun x=>b d t x i) :=
    fun d=>ravg_swap _ ((lb.app (legal_auto d)).app (legal_auto t))
  simp_rw [e']
  rw [ravg_swap _ lt,ravg_swap _ (lAvgTail li)]
  refine ravg_mono (lavg (lFlip lt)) (lavg (lFlip (lAvgTail li))) ?_
  intro i
  unfold a b
  simp only [stroll_apply]
  apply w.compare i (fun a y=>(a i).d y^2) (by exact fun I_1=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Scale.legal_pow 2 J_1) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))) (legal_auto i J_1))) ‹Plot x_1›))
  · intro x y z
    simp only [Flag.d_comm (x i)]
    exact (y.d_mid_sq z _).trans (sub_le_self _ (by positivity))
  · refine (ask (ad (ad start n) t) _).use ?_;rintro ⟨⟨_,n⟩,t⟩;exact t.isLt.le
  have r:=G.small_mod (HFin n)
  rw [hcard_hFin] at r
  have u:(hval t:(fixed ℝ))≤n:=by (refine (ask (ad (ad start n) t) _).use ?_;rintro ⟨⟨_,n⟩,t⟩);exact_mod_cast t.isLt.le
  exact Scale.Mod.of_between r (trop_hnatCast _) u
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma avgAle {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {d:G.R}
    {f g:I→G.R} (lf:Legal f) (lg:Legal g) (h:∀ i,AlmostLE d (f i) (g i)) :
    AlmostLE d (ravg f) (ravg g):=by
  have l:=legal_bin Scale.legal_sub lf lg
  obtain ⟨i,b⟩:=l.exists_max
  have u:=ravg_mono l (legalK (f i-g i)) b
  rw [ravg_sub lf lg,ravg_const] at u
  exact AlmostLE.relax (h i) (le_max_right ..) (u.trans (le_max_left ..))
lemma scaledAle {d x y u v a:G.R} (h:AlmostLE d x y)
    (ha:0≤a) (ma:Grow d a 1) (b:u-v≤a*(x-y)):AlmostLE d u v:=by
  have t:=(h.mul_left_nonneg ha ma).add (AlmostLE.refl (v-a*y))
  rw [show a*y+(v-a*y)=v by ring] at t
  exact (AlmostLE.of_le (by linarith only [b]:u≤a*x+(v-a*y))).trans t
lemma avgNN2 {I J:NSA.Obj.{0}} [Testable I] [Nonempty I] [Testable J] [Nonempty J]
    {f:I→J→G.R} (l:Legal f) (h:∀ i j,0≤f i j) :
    0≤ravg (fun i=>ravg (f i)) :=
  avgNoneg (lavg l) fun i=>avgNoneg (l.app (legal_auto i)) (h i)
lemma avgMul {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {f:I→G.R} (l:Legal f)
    (b:G.R):Legal (fun i=>b*f i):=legal_bin Scale.legal_mul (legalK _) l
lemma priceAvg {I:NSA.Obj.{0}} [Testable I] [Nonempty I]
    {f g:I→G.R} (l:Legal f) (r:Legal g) (b:G.R) :
    ravg (fun i=>f i - b*g i)=ravg f - b*ravg g:=by
  rw [ravg_sub l (avgMul r b),ravg_mul b r]
namespace Zig
abbrev Tile (U I:NSA.Obj.{0}):=(ProdObj U (((ProdObj I I))))
abbrev Key (J:NSA.Obj.{0}):=(ProdObj J (((ProdObj Bit Bit))))
namespace Std
variable {U I J:Type}
def turn (p:U→Equiv.Perm I):Equiv.Perm (U×I×I) where
  toFun x:=(x.1,x.2.1,p x.1 x.2.2)
  invFun x:=(x.1,x.2.1,(p x.1).symm x.2.2)
  left_inv x:=by simp
  right_inv x:=by simp
def move (p:U→Equiv.Perm I) (c:J→Equiv.Perm U) (k:J×Bool×Bool) :
    Equiv.Perm (U×I×I) :=
  if k.2.1 then turn p
  else if k.2.2 then (Equiv.refl U).prodCongr (.prodComm ..)
  else (c k.1).prodCongr (.refl _)
end Std
variable {U I J:NSA.Obj.{0}}
def move (p:Net I U) (c:Net U J):Net (Tile U I) (Key J) :=
  (by refine (im (ad (ad (ad (ad (ad start U) I) J) p) c) _).pick ?_;exact (fun ρ=>Std.move ρ.1.2 ρ.2))
def point (u:U) (i j:I):Tile U I:=ipair u (ipair i j)
private lemma moveCost (p:Net I U) (c:Net U J) (s:J) (u:U) (i j:I) (b:Bit) :
    move p c (ipair s (ipair (std false) (std false))) (point u i j)=point (c s u) i j ∧
    move p c (ipair s (ipair (std false) (std true))) (point u i j)=point u j i ∧
    move p c (ipair s (ipair (std true) b)) (point u i j)=point u i (p u j):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ b) _ J) _ I) _ U)) fun _ => ?_
  refine zx U (zs Type) fun _ hU => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx b (zs Bool) fun _ hb => ?_
  refine zd p (rep_arr hU (rep_equiv hI hI)) fun r0 rp hp => ?_
  refine zd c (rep_arr (hJ.reidx r0) (rep_equiv (hU.reidx r0) (hU.reidx r0))) fun r1 rc hc => ?_
  refine zd s ((hJ.reidx r0).reidx r1) fun r2 _ hs => ?_
  refine zd u (((hU.reidx r0).reidx r1).reidx r2) fun r3 _ hu => ?_
  refine zd i ((((hI.reidx r0).reidx r1).reidx r2).reidx r3) fun r4 _ hi => ?_
  refine zd j (((((hI.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4) fun r5 _ hj => ?_
  have vU:=((((((hU.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vI:=((((((hI.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vJ:=((((((hJ.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vb:=((((((hb.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vp:=(((((hp.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vc:=((((hc.reidx r2).reidx r3).reidx r4).reidx r5)
  have vs:=(((hs.reidx r3).reidx r4).reidx r5)
  have vu:=((hu.reidx r4).reidx r5)
  have vi:=(hi.reidx r5)
  have vj:=hj
  have tileR:=rep_prod vU (rep_prod vI vI)
  have bitR:=zs Bool (j:=r5.stage)
  have keyR:=rep_prod vJ (rep_prod bitR bitR)
  have pR:=rep_ipair vU (rep_prod vI vI) vu (rep_ipair vI vI vi vj)
  have moveR:Rep r5.stage (move p c) (fun a=>Std.move (rp (r1 (r2 (r3 (r4 (r5 a)))))) (rc (r2 (r3 (r4 (r5 a)))))):=by
    dsimp only [move,Image.pick,ad,extend,start,im]
    exact zr (zm (zm (zm (zm (zm zk vU) vI) vJ) vp) vc)
  have f:=rep_std (j:=r5.stage) false
  have t:=rep_std (j:=r5.stage) true
  have k₁:=rep_ipair vJ (rep_prod bitR bitR) vs (rep_ipair bitR bitR f f)
  have k₂:=rep_ipair vJ (rep_prod bitR bitR) vs (rep_ipair bitR bitR f t)
  have k₃:=rep_ipair vJ (rep_prod bitR bitR) vs (rep_ipair bitR bitR t vb)
  have m₁:=rep_hevalEq tileR tileR (rep_ieval keyR (rep_equiv tileR tileR) moveR k₁) pR
  have m₂:=rep_hevalEq tileR tileR (rep_ieval keyR (rep_equiv tileR tileR) moveR k₂) pR
  have m₃:=rep_hevalEq tileR tileR (rep_ieval keyR (rep_equiv tileR tileR) moveR k₃) pR
  have e₁:=rep_hevalEq vU vU (rep_ieval vJ (rep_equiv vU vU) vc vs) vu
  have e₃:=rep_hevalEq vI vI (rep_ieval vU (rep_equiv vI vI) vp vu) vj
  refine zb ⟨zf (ze m₁ (rep_ipair vU (rep_prod vI vI) e₁ (rep_ipair vI vI vi vj))) (fun _=>rfl), ?_, ?_⟩
  · exact zf (ze m₂ (rep_ipair vU (rep_prod vI vI) vu (rep_ipair vI vI vj vi))) (fun _=>rfl)
  · exact zf (ze m₃ (rep_ipair vU (rep_prod vI vI) vu (rep_ipair vI vI vi e₃))) (fun _=>rfl)
variable [Testable U] [Nonempty U] [Testable I] [Nonempty I] [Testable J] [Nonempty J]
variable (F:Tile U I→V.Flag)
def air:=ravg fun i=>ravg fun j=>variance fun u=>F (point u i j)
def land:=ravg fun u=>ravg fun i=>variance fun j=>F (point u i j)
def swap:=ravg fun u=>ravg fun i =>
  gap (fun j=>F (point u j i)) (fun j=>F (point u i j))
def turn (p:Net I U):=ravg fun u=>ravg fun i=>ravg fun j =>
  (F (point u i j)).d (F (point u i (p u j)))^2
def sky (c:Net U J):=ravg fun i=>ravg fun j=>edge c fun u=>F (point u i j)
lemma fu (l:Legal F):Legal (fun u i j=>F (point u i j)) :=
  legal_fun fun _ _ hu=>plot_fun fun _ s _ hi=>plot_fun fun _ r _ hj =>
    l.map ((legal_ipair.map ((hu.reindex s).reindex r)).app
      ((legal_ipair.map (hi.reindex r)).app hj))
lemma fi (l:Legal F):Legal (fun i j u=>F (point u i j)) :=
  legal_fun fun _ _ hi=>plot_fun fun _ s _ hj=>plot_fun fun _ r _ hu =>
    l.map ((legal_ipair.map hu).app
      ((legal_ipair.map ((hi.reindex s).reindex r)).app (hj.reindex r)))
lemma fs (l:Legal F):Legal (fun u i j=>F (point u j i)) :=
  legal_fun fun _ _ hu=>plot_fun fun _ s _ hi=>plot_fun fun _ r _ hj =>
    l.map ((legal_ipair.map ((hu.reindex s).reindex r)).app
      ((legal_ipair.map hj).app (hi.reindex r)))
lemma ft (l:Legal F) (p:Net I U) :
    Legal (fun u i j=>F (point u i (p u j))) :=
  legal_fun fun _ _ hu=>plot_fun fun _ s _ hi=>plot_fun fun P r _ hj =>
    (((fu F l).map ((hu.reindex s).reindex r)).app (hi.reindex r)).app
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
        ((legal_ieval_const p P).app ((hu.reindex s).reindex r))) hj))
lemma lv2 {A B C:NSA.Obj.{0}} [Testable C] [Nonempty C]
    {f:A→B→C→V.Flag} (l:Legal f) :
    Legal (fun a b=>variance (f a b)) :=
  legal_fun fun _ _ ha=>plot_fun fun _ r _ hb =>
    lVariance.map ((l.map (ha.reindex r)).app hb)
lemma le2 {A B C:NSA.Obj.{0}} [Testable C] [Nonempty C]
    {f:A→B→C→V.Flag} (l:Legal f) (p:Net C J) :
    Legal (fun a b=>edge p (f a b)) :=
  legal_fun fun _ _ ha=>plot_fun fun _ r _ hb =>
    (lEdge p).map ((l.map (ha.reindex r)).app hb)
lemma lg2 {A B C:NSA.Obj.{0}} [Testable C] [Nonempty C]
    {f g:A→B→C→V.Flag} (l:Legal f) (m:Legal g) :
    Legal (fun a b=>gap (f a b) (g a b)) :=
  legal_fun fun _ _ ha=>plot_fun fun _ r _ hb =>
    (lGap.map ((l.map (ha.reindex r)).app hb)).app ((m.map (ha.reindex r)).app hb)
lemma split (l:Legal F) :
    variance F≤12*land F+64*swap F+2*air F:=by
  apply (variance_pair F).trans
  apply add_le_add
  · have ly:=fu F l
    have ls:=fs F l
    have lv:=lv2 ly
    have lg:=lg2 ls ly
    have ll:Legal (fun u=>variance fun z=>F (ipair u z)) :=
      legal_fun fun P _ hu=>lVariance.map (plot_fun fun _ r _ hz =>
        l.map ((legal_ipair.map (hu.reindex r)).app hz))
    unfold land swap
    rw [← ravg_mul _ ll]
    refine avgPairBound (avgMul ll _) (lavg lv) (lavg lg) ?_;intro u
    let g (z:(ProdObj I I)):=F (ipair u z)
    have lg':Legal g:=legal_fun fun P _ hz =>
      l.map ((legal_ipair.map (legal_auto u P)).app hz)
    apply le_trans (mul_le_mul_of_nonneg_left (variance_pair g lg') (by norm_num))
    have lv':=lv.app (legal_auto u)
    have ls':=(lv2 ls).app (legal_auto u)
    have lg'':=lg.app (legal_auto u)
    have r:ravg (fun i=>variance (fun j=>F (point u j i))) ≤
        2*ravg (fun i=>variance (fun j=>F (point u i j))) +
        16*ravg (fun i=>gap (fun j=>F (point u j i)) (fun j=>F (point u i j))):=by
      refine avgPairBound ls' lv' lg'' ?_
      intro i
      have h:=variance_slack (fun j=>F (point u j i)) (fun j=>F (point u i j))
        (a:=1/2) (by norm_num) ((ls.app (legal_auto u)).app (legal_auto i)) ((ly.app (legal_auto u)).app (legal_auto i))
      norm_num at h;linarith only [h]
    unfold g point at *
    linarith only [r]
  · have lm:Legal (fun z:ProdObj I I=>variance fun u=>F (ipair u z)) :=
      legal_fun fun _ _ hz=>lVariance.map (plot_fun fun _ r _ hu =>
        l.map ((legal_ipair.map hu).app (hz.reindex r)))
    rw [ravg_pair _ lm];exact le_rfl
variable (p:Net I U) (c:Net U J) (l:Legal F)
lemma sky_cost (l:Legal F) :
    Legal (fun i j s u=>(F (point u i j)).d (F (point (c s u) i j))^2) :=
  legal_fun fun _ _ hi=>plot_fun fun _ r _ hj=>plot_fun fun _ t _ hs =>
    plot_fun fun P w _ hu=>(Scale.legal_pow 2).map
      ((((Flag.legal_d P).app (legal_auto _ P)).app
        ((((fi F l P).app (((hi.reindex r).reindex t).reindex w)).app
          ((hj.reindex t).reindex w)).app hu)).app
        ((((fi F l P).app (((hi.reindex r).reindex t).reindex w)).app
          ((hj.reindex t).reindex w)).app (plot_read _ _ _
            (plot_push _ _ (plot_push _ _ (legal_auto _ P)
              ((legal_ieval_const c P).app (hs.reindex w))) hu))))
lemma sky_eq (l:Legal F):sky F c =
    ravg fun s=>ravg fun u=>ravg fun i=>ravg fun j =>
      (F (point u i j)).d (F (point (c s u) i j))^2:=by
  unfold sky edge
  exact ravg_blocks _ (sky_cost F c l)
include l
lemma cost:4*edge (move p c) F=sky F c+swap F+2*turn F p:=by
  unfold edge
  have lm:=lavg (lEdgeD (move p c) l)
  have ls:Legal (fun s=>ravg fun u=>ravg fun i=>ravg fun j =>
      (F (point u i j)).d (F (point (c s u) i j))^2):=by
    have lx:=sky_cost F c l
    have ly:Legal (fun s u i j=>(F (point u i j)).d (F (point (c s u) i j))^2) :=
      legal_fun fun _ _ hs=>plot_fun fun _ t _ hu=>plot_fun fun _ r _ hi =>
        plot_fun fun _ w _ hj=>(((lx.map (hi.reindex w)).app hj).app
          (((hs.reindex t).reindex r).reindex w)).app ((hu.reindex r).reindex w)
    exact lavg (lAvgTail (lAvgTail₂ ly))
  rw [sky_eq F c l,ravg_pair _ lm]
  have lk:Legal (fun s z=>ravg (fun y=>(F y).d (F (move p c (ipair s z) y))^2)) :=
    legal_fun fun _ _ hs=>plot_fun fun _ r _ hz=>lm.map ((legal_ipair.map (hs.reindex r)).app hz)
  rw [←ravg_mul _ (lavg lk),←ravg_const (I:=J) (swap F),
    ←ravg_add ls (legalK _),←ravg_const (I:=J) (2*turn F p),
    ←ravg_add (legal_bin Scale.legal_add ls (legalK _)) (legalK _)]
  apply congrArg ravg;funext s
  have lk':=lk.app (legal_auto s)
  have le:Legal (fun a b=>ravg (fun y=>(F y).d (F (move p c (ipair s (ipair a b)) y))^2)) :=
    legal_fun fun _ _ ha=>plot_fun fun _ r _ hb=>lk'.map ((legal_ipair.map (ha.reindex r)).app hb)
  rw [ravg_pair _ lk',ravg_bit _ (lavg le),ravg_bit _ (le.app (legal_auto (std false))),
    ravg_bit _ (le.app (legal_auto (std true)))]
  have trip (g:HPerm (Tile U I)) :
      ravg (fun z=>(F z).d (F (g z))^2) =
        ravg fun u=>ravg fun i=>ravg fun j =>
          (F (point u i j)).d (F (g (point u i j)))^2:=by
    have ld:=ldSq l (lPermF g l)
    rw [ravg_pair _ ld];apply congrArg ravg;funext u
    exact ravg_pair _ (legal_fun fun P _ h=>ld.map ((legal_ipair.map (legal_auto u P)).app h))
  rw [trip,trip,trip,trip]
  have A u i j:move p c (ipair s (ipair (std false) (std false))) (point u i j) =
      point (c s u) i j:=(moveCost p c s u i j (std false)).1
  have B u i j:move p c (ipair s (ipair (std false) (std true))) (point u i j) =
      point u j i:=(moveCost p c s u i j (std false)).2.1
  have C (b) u i j:move p c (ipair s (ipair (std true) b)) (point u i j) =
      point u i (p u j):=(moveCost p c s u i j b).2.2
  simp only [A,B,C]
  have flip:∀ u i j,(F (point u i j)).d (F (point u j i)) =
      (F (point u j i)).d (F (point u i j)):=fun _ _ _=>Flag.d_comm ..
  unfold swap gap turn
  rw [show (fun u=>ravg (fun i=>ravg fun j=>(F (point u i j)).d (F (point u j i))^2)) =
      (fun u=>ravg (fun i=>ravg fun j=>(F (point u j i)).d (F (point u i j))^2)) from
    funext fun u=>congrArg ravg (funext fun i=>congrArg ravg (funext fun j=>congrArg (· ^ 2) (flip u i j)))]
  ring
set_option synthInstance.maxSize 2048 in
lemma leak :
    ravg (fun u=>ravg fun i=>edge p (fun j=>F (point u i j))) ≤
      6*air F+4*turn F p:=by
  let D (u:U) (i:I) (v:U) (j:I) :=
    (F (point u i j)).d (F (point u i (p v j)))^2
  let E (i j:I) (v u:U):=(F (point v i j)).d (F (point u i j))^2
  have ld:Legal D :=
    legal_fun fun _ _ hu=>plot_fun fun _ r _ hi=>plot_fun fun _ t _ hv =>
      plot_fun fun P w _ hj=>(Scale.legal_pow 2).map
        ((((Flag.legal_d P).app (legal_auto _ P)).app
          ((((fu F l P).app (((hu.reindex r).reindex t).reindex w)).app
            ((hi.reindex t).reindex w)).app hj)).app
          ((((fu F l P).app (((hu.reindex r).reindex t).reindex w)).app
            ((hi.reindex t).reindex w)).app (plot_read _ _ _
              (plot_push _ _ (plot_push _ _ (legal_auto _ P)
                ((legal_ieval_const p P).app (hv.reindex w))) hj))))
  have le:Legal E :=
    legal_fun fun _ _ hi=>plot_fun fun _ r _ hj=>plot_fun fun _ t _ hv =>
      plot_fun fun P w _ hu=>(Scale.legal_pow 2).map
        ((((Flag.legal_d P).app (legal_auto _ P)).app
          ((((fi F l P).app (((hi.reindex r).reindex t).reindex w)).app
            ((hj.reindex t).reindex w)).app (hv.reindex w))).app
          ((((fi F l P).app (((hi.reindex r).reindex t).reindex w)).app
            ((hj.reindex t).reindex w)).app hu))
  have ld':Legal (fun v u i=>ravg (D u i v)) :=
    legal_fun fun _ _ hv=>plot_fun fun _ r _ hu=>plot_fun fun _ t _ hi =>
      (((lAvgTail₂ ld).map (hu.reindex t)).app hi).app ((hv.reindex r).reindex t)
  have le':Legal (fun v u i j=>E i j v u) :=
    legal_fun fun _ _ hv=>plot_fun fun _ r _ hu=>plot_fun fun _ t _ hi =>
      plot_fun fun _ w _ hj=>(((le.map (hi.reindex w)).app hj).app
        (((hv.reindex r).reindex t).reindex w)).app ((hu.reindex t).reindex w)
  have lt:=lg2 (fu F l) (ft F l p)
  unfold edge air variance turn
  rw [ravg_first _ (lAvgTail₂ ld),ravg_blocks _ le]
  refine avgPairBound (lavg (lAvgTail ld')) (lavg (lAvgTail (lAvgTail₂ le'))) (lavg lt) ?_
  intro v
  have ldv:=ld'.app (legal_auto v)
  have lev:=(lAvgTail₂ le').app (legal_auto v)
  rw [ravg_swap _ ldv,ravg_swap _ lev]
  refine avgPairBound (lavg (lFlip ldv)) (lavg (lFlip lev)) (lt.app (legal_auto v)) ?_
  intro i
  let f u j:=F (point u i j)
  let g u j:=f u (p v j)
  change ravg (fun u=>gap (f u) (g u)) ≤
    6*ravg (fun u=>gap (f v) (f u))+4*gap (f v) (g v)
  have lo:=(lFlip ldv).app (legal_auto i)
  have hi:=(lFlip lev).app (legal_auto i)
  have lc:Legal (fun u=>gap (f u) (g u)):=lo
  have lh:Legal (fun u=>gap (f v) (f u)):=hi
  nth_rw 1 [←ravg_const (I:=U) (gap (f v) (g v))]
  refine avgPairBound lc lh (legalK _) ?_
  intro u
  rw [gap_comm (f v)]
  exact gap_shift (p v) (f u) (f v)
    (((fu F l).app (legal_auto u)).app (legal_auto i))
    (((fu F l).app (legal_auto v)).app (legal_auto i))
lemma bound {d:G.R} (ex:Expands d V c) (b:∀ z,(F z).Within 0 1) :
    (AlmostLE d (variance F) (12*ravg (fun u=>ravg fun i=>price p (fun j=>F (point u i j))) +
      4000000*edge (move p c) F)):=by
  have ly:=fu F l
  have lx:=fi F l
  have lv:=lv2 ly
  have le:=le2 ly p
  have la:=lv2 lx
  have lsky:=le2 lx c
  have a:(AlmostLE d (air F) (100*sky F c)):=by
    unfold air sky
    rw [← ravg_mul _ (lavg lsky)]
    refine avgAle (lavg la) (avgMul (lavg lsky) _) ?_
    intro i
    have ly':=lsky.app (legal_auto i)
    rw [← ravg_mul _ ly']
    refine avgAle (la.app (legal_auto i)) (avgMul ly' _) ?_
    intro j
    exact ex _ ((lx.app (legal_auto i)).app (legal_auto j)) (fun _=>b _)
  have s:0 ≤ swap F:=by
    exact avgNN2 (lg2 (fs F l) ly) fun u i=>gap_nonneg _ _
      (((fs F l).app (legal_auto u)).app (legal_auto i))
      ((ly.app (legal_auto u)).app (legal_auto i))
  have t:0≤turn F p:=by
    exact avgNN2 (lg2 ly (ft F l p)) fun u i=>gap_nonneg _ _
      ((ly.app (legal_auto u)).app (legal_auto i))
      (((ft F l p).app (legal_auto u)).app (legal_auto i))
  have u:0 ≤ sky F c:=by
    exact avgNN2 lsky fun i j=>edge_nonneg _ _ ((lx.app (legal_auto i)).app (legal_auto j))
  have eq :
      ravg (fun u=>ravg fun i=>price p (fun j=>F (point u i j))) =
        land F - 100*ravg (fun u=>ravg fun i=>edge p (fun j=>F (point u i j))):=by
    unfold price land
    rw [←priceAvg (lavg lv) (lavg le)]
    apply congrArg ravg;funext u
    exact priceAvg (lv.app (legal_auto u)) (le.app (legal_auto u)) _
  rw [eq]
  have m:Grow d 7202 1:=(Grow.of_nonneg_le (by norm_num)
    (show (7202:G.R)≤2^13 by norm_num)).trans ((Grow.twoBound d).powOne 13)
  apply scaledAle a (by norm_num) m
  linarith only [s,t,u,leak F p l,cost F p c l,split F l]
end Zig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I J D:NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable D] [Nonempty I] [Nonempty J] [Nonempty D]
lemma avgAleTri {d:G.R} {f g h u:I→G.R} {a b e:G.R}
    (lf:Legal f) (lg:Legal g) (lh:Legal h) (lu:Legal u)
    (r:∀ i,AlmostLE d (f i) (a*g i+b*h i+e*u i)) :
    AlmostLE d (ravg f) (a*ravg g+b*ravg h+e*ravg u):=by
  have x:=avgMul lg a
  have y:=avgMul lh b
  have z:=avgMul lu e
  have s:=legal_bin Scale.legal_add x y
  have t:=avgAle lf (legal_bin Scale.legal_add s z) r
  rwa [ravg_add s z,ravg_add x y,ravg_mul a lg,ravg_mul b lh,ravg_mul e lu] at t
lemma lPrice (p:Net I J):Legal (price (V:=V) p) :=
  legal_fun fun P _ h=>((Scale.legal_sub P).app (lVariance.map h)).app
    (((Scale.legal_mul P).app (legal_auto _ P)).app ((lEdge p).map h))
lemma Wind.discount {k:(fixed ℕ)} {d:G.R}
    {p:Net I J} {Y:(fixed ℕ)→D→I→V.Flag}
    [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k J)] [Testable (HFin k)]
    (large:32000000≤G.res k)
    (w:Wind p Y k)
    (F:HFin k→D→G.R) (lF:Legal F)
    (h:∀ i x,(AlmostLE d (variance (Y (hval i) x)) (12*F i x+4000000*edge p (Y (hval i) x)))) :
    (AlmostLE d ((1/48)*ravg (fun x=>price (stroll k p) (Y 0 x))) (ravg (fun x=>ravg fun i=>F i x))):=by
  have lY:Legal Y:=w.lic
  have l0:=lY.app (legal_auto 0)
  have ly:Legal (fun (i:HFin k) x=>Y (hval i) x) :=
    legal_fun fun P _ hi=>lY.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))
  have lE:Legal (fun (i:HFin k) x=>edge p (Y (hval i) x)) :=
    Zig.le2 ly p
  have lG:Legal (fun (i:HFin k) x=>gap (Y (hval i) x) (Y 0 x)) :=
    Zig.lg2 ly (legal_fun fun P _ _=>l0 P)
  have lV:Legal (fun x=>variance (Y 0 x)):=legal_fun fun _ _ hx=>lVariance.map (l0.map hx)
  have b :
      (AlmostLE d (ravg (fun _:HFin k=>ravg fun x=>variance (Y 0 x))) (24*ravg (fun i=>ravg fun x=>F i x) +
      8000000*ravg (fun i:HFin k=>ravg fun x=>edge p (Y (hval i) x)) +
      16*ravg (fun i:HFin k=>ravg fun x=>gap (Y (hval i) x) (Y 0 x)))):=by
    refine avgAleTri (legalK _) (lavg lF) (lavg lE) (lavg lG) ?_;intro i
    refine avgAleTri lV (lF.app (legal_auto i)) (lE.app (legal_auto i)) (lG.app (legal_auto i)) ?_
    intro x
    have u:=variance_slack (Y 0 x) (Y (hval i) x) (a:=1/2) (by norm_num)
      (l0.app (legal_auto x)) ((ly.app (legal_auto i)).app (legal_auto x))
    rw [gap_comm (Y 0 x)] at u
    norm_num at u
    exact scaledAle (h i x) zero_le_two (Grow.twoBound _) (by linarith only [u])
  rw [ravg_const] at b
  have z :
      32000000*ravg (fun i:HFin k=>ravg fun x=>edge p (Y (hval i) x)) ≤
      2*ravg (fun x=>variance (Y 0 x)):=by
    apply le_trans _ (w.range_drop ((show (0:G.R)<32000000 by norm_num).trans_le large))
    apply mul_le_mul_of_nonneg_right large
    exact avgNN2 lE (fun i x=>edge_nonneg _ _ ((ly.app (legal_auto i)).app (legal_auto x)))
  have ls:Legal (fun x=>edge (stroll k p) (Y 0 x)) :=
    legal_fun fun _ _ hx=>(lEdge _).map (l0.map hx)
  have nn:0≤ravg (fun x=>edge (stroll k p) (Y 0 x)):=by
    exact avgNoneg ls (fun x=>edge_nonneg _ _ (l0.app (legal_auto x)))
  unfold price
  rw [ravg_swap _ (lFlip lF),priceAvg lV ls]
  exact scaledAle b (show (0:G.R)≤1/24 by norm_num)
    (Grow.of_nonneg_le (by norm_num) (by norm_num)) (by linarith only [z,w.range_gap,nn])
namespace Zig
variable {U:NSA.Obj.{0}} [Testable U] [Nonempty U]
variable {n k:(fixed ℕ)} [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (HFin k)]
variable [Testable (Deck n D)] [Testable (Trail k (Key J))]
variable (p:Net I U) (c:Net U J)
abbrev Seat (k:(fixed ℕ)) (U I:NSA.Obj.{0}):=(ProdObj (HFin k) (((ProdObj U I))))
def seatVal (Y:(fixed ℕ)→Deck n D→Tile U I→V.Flag) (x:Deck n D)
    (s:Seat k U I) (j:I) :=
  Y (hval (ifst s)) x (point (ifst (isnd s)) (isnd (isnd s)) j)
lemma lSeat {Y:fixed ℕ→Deck n D→Tile U I→V.Flag} (l:Legal Y) (x:Deck n D) :
    Legal (seatVal (k:=k) Y x) :=
  legal_fun fun _ _ hs=>plot_fun fun P r _ hj =>
    (((l P).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ P)
      (legal_ifst.map (hs.reindex r))))).app (legal_auto x P)).app
        ((legal_ipair.map (legal_ifst.map (legal_isnd.map (hs.reindex r)))).app
          ((legal_ipair.map (legal_isnd.map (legal_isnd.map (hs.reindex r)))).app hj))
structure Block (k:(fixed ℕ))
    (Y:(fixed ℕ)→Deck n D→Tile U I→V.Flag)
    (Z:Deck n D→I→V.Flag):Prop where
  lY:Legal Y
  lZ:Legal Z
  within (t x i):(Y t x i).Within 0 1
  kick (t):t<k →
    ∃ a, ∃ g:(Arr D (Key J)),Balanced g ∧
      ∀ x s,Y 0 (Deck.write x a s)=Y 0 x ∧
        Y (t+1) (Deck.write x a s)=gossip (move p c (g s)) (Y t x)
  pick:∃ a, ∃ g:(Arr D (Seat k U I)),Balanced g ∧
    ∀ x s,Z (Deck.write x a s)=seatVal Y x (g s)
variable {p c}
lemma block_discount {d:G.R} (ex:Expands d V c)
    (large:32000000≤G.res k)
    {Y:(fixed ℕ)→Deck n D→Tile U I→V.Flag} {Z:Deck n D→I→V.Flag}
    (b:Block p c k Y Z) :
    (AlmostLE d ((1/48)*ravg (fun x=>price (stroll k (move p c)) (Y 0 x))) (ravg (fun x=>price p (Z x)))):=by
  have ly:Legal Y:=b.lY
  have lz:Legal Z:=b.lZ
  have w:Wind (move p c) Y k:=by
    refine ⟨ly,?_⟩
    intro t tn q lq
    obtain ⟨a,g,r,h⟩:=b.kick t tn
    have l:Legal (fun x=>q (Y 0 x) (Y (t+1) x)) :=
      legal_fun fun P _ hx=>((lq P).app (((ly P).app (legal_auto _ P)).app hx)).app
        (((ly P).app (legal_auto _ P)).app hx)
    rw [Deck.refresh a _ l];apply congrArg ravg;funext x
    have lm:Legal (fun j=>q (Y 0 x) (gossip (move p c j) (Y t x))) :=
      legal_fun fun P _ hj=>((lq P).app (((ly P).app (legal_auto _ P)).app
        (legal_auto x P))).app (((((legal_gossip P).app (legal_auto V P)).app
          (legal_auto _ P)).app ((legal_ieval_const (move p c) P).app hj)).app
            (((ly P).app (legal_auto _ P)).app (legal_auto x P)))
    symm;rw [← r.reindex _ lm];apply congrArg ravg;funext s
    rw [(h x s).1,(h x s).2]
  let F (t:HFin k) x:=ravg (fun u=>ravg fun i=>price p
    (fun j=>Y (hval t) x (point u i j)))
  have eq:ravg (fun x=>price p (Z x)) =
      ravg (fun x=>ravg fun i=>F i x):=by
    obtain ⟨a,g,r,h⟩:=b.pick
    have l:Legal (fun x=>price p (Z x)) :=
      legal_fun fun _ _ hx=>(lPrice p).map (lz.map hx)
    rw [Deck.refresh a _ l];apply congrArg ravg;funext x
    simp_rw [h]
    have lp:Legal (fun s=>price p (seatVal (k:=k) Y x s)) :=
      legal_fun fun _ _ hs=>(lPrice p).map ((lSeat (k:=k) ly x).map hs)
    rw [r.reindex _ lp,ravg_pair _ lp]
    apply congrArg ravg;funext t
    have lt:Legal (fun z=>price p (seatVal Y x (ipair t z))) :=
      legal_fun fun P _ hz=>lp.map ((legal_ipair.map (legal_auto t P)).app hz)
    rw [ravg_pair _ lt];unfold seatVal F;simp
  rw [eq]
  have l:Legal F:=by
    have l':Legal (fun (t:HFin k) (x:Deck n D) u i =>
        price p (fun j=>Y (hval t) x (point u i j))) :=
      legal_fun fun _ _ ht=>plot_fun fun _ r _ hx=>plot_fun fun _ s _ hu =>
        plot_fun fun P w _ hi=>(lPrice p).map (plot_fun fun Q z _ hj =>
          (((ly Q).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ Q)
            ((((ht.reindex r).reindex s).reindex w).reindex z)))).app
              (((hx.reindex s).reindex w).reindex z)).app
                ((legal_ipair.map ((hu.reindex w).reindex z)).app
                  ((legal_ipair.map (hi.reindex z)).app hj)))
    exact lAvgTail (lAvgTail₂ l')
  apply w.discount large F l
  intro t x
  exact bound _ p c (by exact (fun w0=>(Plot.app (Plot.app (ly w0) (legal_auto _ w0)) (legal_auto x w0)))) ex (b.within _ x)
end Zig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open XTR Flux
variable {G G':Scale} {k:Sig G} {k':Sig G'} {C:HX G k} {C':HX G' k'}
variable {V:C.Obj} {W:C'.Obj}
abbrev receipt:=SlackS 600000000
structure Forwards {N:Type} (x:N→V.Sub) (y:N→W.Sub):Prop where
  bot {i}:x i = ⊥ → y i = ⊥
  top {i}:x i = ⊤ → y i = ⊤
  mono {i j}:x i≤x j→y i≤y j
  dim (i j) :
    (AlmostEq receipt.v (((y i⊓y j).dim/W.dim).val) (((x i⊓x j).dim/V.dim).val))
def Reads (p:Concert) (t:Template C) :=
  ∀ {V:C.Obj} (u:t.N→V.Sub),Legal u→1≤V.dim→t.penalty u≤V.dim/100 →
  ∀ {k':Sig receipt} {C':HX receipt k'} {W:C'.Obj} (y:t.N→W.Sub),
    Legal y→W.dim=1→Forwards (t.emit u) y →
    ∃ (book:p.Book W) (sel:Temp p.I→Lane p.I lanes→(fixed ℝ)→t.N),
      Legal sel ∧
      ∀ v l a,y (sel v l a)=(book.flag v l).cut a
def SheetMusic :=
  ∀ {G:Scale},receipt≤G → ∀ {k:Sig G} (C:HX G k) (p:Concert),
    ∃ t:Template C,Reads p t
end OAI.NumberTheory.EllipticRank.Desk
end
