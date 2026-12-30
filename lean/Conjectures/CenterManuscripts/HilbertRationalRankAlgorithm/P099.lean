import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P095
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] (S:FinSum D) (B:S.tape.Hist) (s:S.menu)
 (p:Fee.Probe D)
lemma good_clipped (w) {X} :
  (S.clipped B s p w).Good X↔(S.slot s).Good X :=
 (Bundle.good_modify _).trans ((S.slot s).good_can w)
lemma pot_shift {X} (h:S.Fine X) (k:S.tape.Sp X) (a) :
  S.pot B s p X=S.prong B s p X (a+s.val.width) -
   (1 - p.keep S.menu s.val)*s.val.nu*(S.tape.deg B X+a*len X):=by
 have hx:=(S.mask_probe s p).inf (.view h)
 unfold pot prong
 rw [S.price_view_width h.good s (h.good_view s) s.val.width (a+_)]
 unfold clipped
 rw [(S.slot s).price_width_modify hx.cal hx.good s.val.width (a+_),
  h.good.len_probe_inf_view s p k,S.tie.len_view s h.good, <- s.val.rate_mul]
 ring
namespace Valid
variable {S B} {X Y:S.tape.Cut} {a b:ℝ}
lemma integral_clipped (h:S.Valid B) (w) :
  (S.clipped B s p w).Integral (S.charged B s w) (S.slot s).obj.id :=
 (S.charged B s w).integral_shrink (S.clips B s p)
  (((S.clips_fin B s p).and (S.bases_fin B s)).mono (λ _ h=>h.1.trans h.2.symm))
  (h.clips_le s p)
lemma prong_mono (h:S.Valid B) (hx:S.Fine X) (hy:S.Fine Y) (oy:S.tape.Opt B b Y)
  (le:X<=Y) {w} (hw:b+s.val.width<=w) :
  S.prong B s p X w<=S.prong B s p Y w:=by
 have q:=h.quote hy oy s hw
 have k:=(h.integral_clipped s p w).grade (S.probe s p⊓S.view s Y) (S.view s X)
 have e:=(S.tie.view_le_view s hx.good hy.good).mpr le
 have gx:=(S.good_charged B s w).mpr (hx.good_view s)
 have px:=(S.good_clipped B s p w).mpr ((S.good_probe s p).inf (hx.good_view s))
 have py:=(S.good_clipped B s p w).mpr ((S.good_probe s p).inf (hy.good_view s))
 have gz:=(S.good_charged B s w).mpr
  (((S.good_probe s p).inf (hy.good_view s)).sup (hx.good_view s))
 erw [Stage.Obj.Hom.id_comap,Stage.Obj.Hom.id_map,inf_assoc,inf_eq_right.mpr e,py.price,gx.price,
  px.price,gz.price,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at k
 unfold prong
 linarith only [k,q.le_zero (sup_le inf_le_right e) gz]
lemma pot_mono (h:S.Valid B) (k:B.On S.tape.Sp)
  (hx:S.Fine X) (kx:S.tape.Sp X) (ox:S.tape.Opt B a X)
  (hy:S.Fine Y) (ky:S.tape.Sp Y) (oy:S.tape.Opt B b Y)
  (le:X<=Y) (ab:a<=b) :
  S.pot B s p X<=S.pot B s p Y:=by
 refine telescope (λZ=>S.Fine Z/\S.tape.Sp Z)
  (λw=>⟨h.fine_hn w,S.tape.sp_hn k w⟩) _
  ((1 - p.keep S.menu s.val)*s.val.nu) ?_ ox oy ⟨hx,kx⟩ ⟨hy,ky⟩ le ab
 intro a b x y ox oy px py le _
 rw [S.pot_shift B s p px.1 px.2 b,S.pot_shift B s p py.1 py.2 b]
 linear_combination h.prong_mono s p px.1 py.1 oy le le_rfl +
  mul_le_mul_of_nonneg_left (ox.bound py.1.small)
   (mul_nonneg (sub_nonneg.mpr (p.keep_le_one S.menu s.val)) s.val.nu_pos.le)
lemma phi_mono (h:S.Valid B) (k:B.On S.tape.Sp)
  (hx:S.Fine X) (kx:S.tape.Sp X) (ox:S.tape.Opt B a X)
  (hy:S.Fine Y) (ky:S.tape.Sp Y) (oy:S.tape.Opt B b Y)
  (le:X<=Y) (ab:a<=b) (f) :
  S.phi B f X<=S.phi B f Y:=by
 unfold phi
 split
 · exact h.pot_mono _ _ k hx kx ox hy ky oy le ab
 · exact le_rfl
end Valid
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FQ.Mill
open OAI.NumberTheory.RankCircuits NSA Growth
open HX Obj
variable {z:Input} (m:Mill z)
variable {a b:z.Reg} {x:z.Ore a} {f:z.Map a b}
lemma dim_image_le (hx:z.Fine x) {c:z.G.R}
  (h:∀ w,z.Good w->(AlmostLE z.G.v (z.feeMap x f w) c.val)) :
  ((m.ingot x).image f).dim<=c:=by
 have hh:=z.eval_le Oracle.master (z.feeMap_bounded x f) h
 exact Scale.R.le_iff.mpr ((m.fee_ingot hx f).symm.le.trans hh)
lemma qMV (hx:z.Fine x) {c:z.G.R}
  (h:∀ w,z.Good w->(AlmostLE z.G.v c.val (z.feeMap x f w))) :
  c<=((m.ingot x).image f).dim:=by
 have hh:=z.le_eval Oracle.master (z.feeMap_bounded x f) h
 exact Scale.R.le_iff.mpr (hh.trans (m.fee_ingot hx f).le)
end EllipticRank.FQ.Mill
namespace RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open scoped Classical
abbrev Mask:=HFinset Col
abbrev World:=(ProdObj Vertex Vertex)
def pad (S:Mask):(Arr World Vertex) :=
 (by refine (im (ad (ad (ad (ad start chunks) height) cols) S) _).pick ?_;exact (λρ z r i=>if i∈ρ.2 then (z.1) r i else (z.2) r (DFunLike.coe (Core.slot ρ.2) i)))
lemma AO {A B:NSA.Obj.{0}}:Legal (@ieval A B) :=
 (legal_ieval.app (legal_auto A)).app (legal_auto B)
lemma legal_pad:Legal pad:=by
 refine legal_fun λQ _ hs => ?_
 let A:=(_:(_:(_:Unit)×ℕ)×ℕ)×ℕ
 let B:=(ρ:A)×(Finset (Fin ρ.2))
 exact Transfer.Prog.plot_read B (λρ=>(Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool)×(Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool)->(Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool))
  (λρ z r i=>if i∈ρ.2 then (z.1) r i else (z.2) r (DFunLike.coe (Core.slot ρ.2) i))
  (Transfer.Prog.plot_push A (λρ=>Finset (Fin ρ.2))
   (legal_auto _ Q) hs)
lemma legal_union:Legal (λs t:Mask=>s ∪ t):=by
 refine legal_fun λ _ _ hs=>plot_fun λQ u _ ht => ?_
 let A:=(_:Unit)×Type
 let B:=(ρ:A)×(Finset ρ.2)
 let C:=(ρ:B)×(Finset ρ.1.2)
 exact Transfer.Prog.plot_read C (λρ=>Finset ρ.1.1.2)
  (λρ=>ρ.1.2 ∪ ρ.2)
  (Transfer.Prog.plot_push B (λρ=>Finset ρ.1.2)
   (Transfer.Prog.plot_push A (λρ=>Finset ρ.2)
   (legal_auto _ Q) (hs.reindex u)) ht)
private lemma qp2 {n:ℕ} {R:Type} (S:Finset (Fin n)) :
  Std.Balanced (λz:(R->Fin n->Bool)×(R->Fin n->Bool) =>
    λr i=>if i∈S then z.1 r i else z.2 r (Core.slot S i)):=by
 let A:=R->Fin n->Bool
 let l:A×A ≃ A×A :=
  ⟨λz=>(z.1,λr i=>z.2 r (Core.slot S i)),
   λz=>(z.1,λr i=>z.2 r ((Core.slot S).symm i)),
   by intro;simp,by intro;simp⟩
 let k:=Function.Involutive.toPerm (α:=A×A) (λz =>
  (λr i=>if i∈S then z.1 r i else z.2 r i,
   λr i=>if i∈S then z.2 r i else z.1 r i)) (by
     intro;dsimp;ext r i <;> by_cases u:i∈S <;> simp [u])
 exact ⟨_,l.trans k,by intro;rfl⟩
lemma AV (S:Mask):Balanced (pad S):=by
 (refine (ask (ad (ad (ad (ad start chunks) height) cols) S) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,S⟩);exact qp2 _
def act (g:HPerm Vertex):HPerm World :=
 (by refine (im (ad (ad (ad (ad start chunks) height) cols) g) _).pick ?_;exact (λρ=>Equiv.prodCongr ρ.2 (Equiv.refl (Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool))))
lemma legal_act:Legal act:=by
 refine legal_fun λQ _ hg => ?_
 let A:=(_:(_:(_:Unit)×ℕ)×ℕ)×ℕ
 let B:=(ρ:A)×(Equiv.Perm (Fin ρ.1.1.2×Fin ρ.1.2->Fin ρ.2->Bool))
 exact Transfer.Prog.plot_read B (λρ=>Equiv.Perm ((Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool)×(Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool)))
  (λρ=>Equiv.prodCongr ρ.2 (Equiv.refl (Fin ρ.1.1.1.2×Fin ρ.1.1.2->Fin ρ.1.2->Bool)))
  (Transfer.Prog.plot_push A (λρ=>Equiv.Perm (Fin ρ.1.1.2×Fin ρ.1.2->Fin ρ.2->Bool))
   (legal_auto _ Q) hg)
def PJ (S:Mask):HPerm Col :=
 (by refine (im (ad (ad start cols) S) _).pick ?_;exact λρ=>Core.slot ρ.2)
lemma zbK (S:Mask) (z:World) (r:Row) (i:Col) :
  i∈S->pad S z r i=ifst z r i:=by
 refine (ask (ad (ad (ad (ad (ad (ad (ad start chunks) height) cols) S) z) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,j⟩,h⟩,n⟩,S⟩,z⟩,r⟩,i⟩ m
 exact if_pos m
private lemma zbQ (S:Mask) (z:World) (r:Row) (i:Col) :
  i∉S->pad S z r i=isnd z r (PJ S i):=by
 refine (ask (ad (ad (ad (ad (ad (ad (ad start chunks) height) cols) S) z) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,j⟩,h⟩,n⟩,S⟩,z⟩,r⟩,i⟩ m
 exact if_neg m
lemma J6 (S:Mask) (z:World) (r:Row) (i:Col) :
  (i∈S->pad S z r i=ifst z r i) ∧
  (i∉S->pad S z r i=isnd z r (PJ S i)):=by
 exact ⟨zbK S z r i,zbQ S z r i⟩
lemma D2 (g:HPerm Vertex) (z:World) :
  ifst (act g z)=g (ifst z)/\isnd (act g z)=isnd z:=by
 refine (ask (ad (ad (ad (ad (ad start chunks) height) cols) g) z) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,j⟩,h⟩,n⟩,g⟩,z⟩
 exact ⟨rfl,rfl⟩
lemma OR {U R:NSA.Obj.{0}} (g:HPerm (Packet U)) (x:Tape U R) (r:R) :
  align g x r=g (x r):=by
 refine (ask (ad (ad (ad (ad (ad start R) U) g) x) r) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,g⟩,x⟩,r⟩
 rfl
private lemma zo7 {U R:NSA.Obj.{0}} (p:HPerm U) (x:Tape U R) (r:R) (i:U) :
  ren p x r i=x r (p⁻¹ i):=by
 rw [ren,OR]
 generalize x r=v
 refine (ask (ad (ad (ad (ad start U) p) v) i) _).use ?_
 rintro ⟨⟨⟨⟨_,U⟩,p⟩,v⟩,i⟩
 rfl
private def CG {n:ℕ} (p:Equiv.Perm (Fin n)) (S T:Finset (Fin n)):Equiv.Perm (Fin n) :=
 if h:S.map p.toEmbedding ⊆ T then (Core.relabel S T p h).choose else 1
private lemma qSu {n:ℕ} (p:Equiv.Perm (Fin n)) (S T:Finset (Fin n))
  (i:Fin n) (h:S.map p.toEmbedding ⊆ T) (hi:i∈S.map p.toEmbedding) :
  CG p S T i∈S/\CG p S T i=p.symm i:=by
 rw [CG,dif_pos h]
 obtain ⟨j,b,w⟩:=Finset.mem_map.mp hi
 change p j=i at w
 subst i
 rw [(Core.relabel S T p h).choose_spec.1 j b,p.symm_apply_apply]
 exact ⟨b,rfl⟩
private lemma qSw {n:ℕ} (p:Equiv.Perm (Fin n)) (S T:Finset (Fin n))
  (i:Fin n) (h:S.map p.toEmbedding ⊆ T) (hi:i∉T) :
  CG p S T i∉S/\Core.slot S (CG p S T i)=Core.slot T i:=by
 rw [CG,dif_pos h]
 exact (Core.relabel S T p h).choose_spec.2 i hi
private def linked (p:HPerm Col) (S T:Mask):HPerm Col :=
 (by refine (im (ad (ad (ad (ad start cols) p) S) T) _).pick ?_
     exact λρ=>CG ρ.1.1.2 ρ.1.2 ρ.2)
private lemma qSt {S T:Mask} (p:HPerm Col) (h:himage p S ⊆ T)
  (i:Col) (hi:i∈himage p S) :
  linked p S T i∈S/\linked p S T i=p⁻¹ i:=by
 revert h hi
 refine (ask (ad (ad (ad (ad (ad start cols) p) S) T) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,n⟩,p⟩,S⟩,T⟩,i⟩ h hi
 exact qSu p S T i h hi
private lemma qSv {S T:Mask} (p:HPerm Col) (h:himage p S ⊆ T)
  (i:Col) (hi:i∉T) :
  linked p S T i∉S/\PJ S (linked p S T i)=PJ T i:=by
 revert h hi
 refine (ask (ad (ad (ad (ad (ad start cols) p) S) T) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,n⟩,p⟩,S⟩,T⟩,i⟩ h hi
 exact qSw p S T i h hi
private lemma zz0 {S T:Mask} (p:HPerm Col) (h:himage p S ⊆ T) :
  ∃ q:HPerm Col,(∀ i,i∈himage p S->q i∈S/\q i=p⁻¹ i) ∧
   ∀ i,i∉T->q i∉S/\PJ S (q i)=PJ T i:=by
 exact ⟨linked p S T,qSt p h,qSv p h⟩
lemma zb0 {S T:Mask} (p:HPerm Col) (h:himage p S ⊆ T) :
   ∃ q:HPerm Col, ∀ z r i,i∉T \ himage p S →
    ren q (pad S z) r i=pad T (act (ren p) z) r i:=by
 obtain ⟨q,m,k⟩:=zz0 p h
 refine ⟨q⁻¹,λz r i e => ?_⟩
 rw [zo7,inv_inv]
 by_cases a:i∈T
 · have hi:i∈himage p S:=by
    by_contra u
    exact e (HFinset.mem_sdiff.mpr ⟨a,u⟩)
   rw [(J6 ..).1 (m i hi).1,(J6 ..).1 a,(D2 ..).1,zo7,(m i hi).2]
 · rw [(J6 ..).2 (k i a).1,(J6 ..).2 a,(D2 ..).2,(k i a).2]
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open scoped Classical
lemma zbX (S:Mask) (g:HPerm (Packet Col)) (h:Pure g S) :
   (∀ z,pad S (act (align g) z)=pad S z) ∨
   (∀ z,pad S (act (align g) z)=align g (pad S z)):=by
 rcases h with ⟨pres,q|q⟩
 · left
   intro z
   apply arr_ext
   intro r
   apply arr_ext
   intro i
   by_cases hi:i∈S
   · rw [(J6 ..).1 hi,(J6 ..).1 hi,(D2 ..).1,OR,q _ _ hi]
   · rw [(J6 ..).2 hi,(J6 ..).2 hi,(D2 ..).2]
 · right
   intro z
   apply arr_ext
   intro r
   apply arr_ext
   intro i
   rw [OR]
   by_cases hi:i∈S
   · rw [(J6 ..).1 hi,(D2 ..).1,OR]
     exact (pres _ _).mpr (λj hj=>((J6 ..).1 hj).symm) i hi
   · rw [q _ i hi,(J6 ..).2 hi,(J6 ..).2 hi,(D2 ..).2]
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open scoped Classical
variable {f:File} {X:Vertex->V.Flag} {r:G.R} (h:Charge f X r)
abbrev cap (G:Scale) (S:Mask):=G.res (HFinset.card S)
lemma S7 {U R:NSA.Obj.{0}} (S:HFinset U) (x:Tape U R) (r:R) (i:U) :
  (i∈S->mask S x r i=x r i)/\(i∉S->mask S x r i=std false):=by
 refine (ask (ad (ad (ad (ad (ad (ad start R) U) S) x) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,S⟩,x⟩,r⟩,i⟩
 exact ⟨λe=>if_pos e,λe=>if_neg e⟩
lemma gG {U R:NSA.Obj.{0}} (a x:Tape U R) (r:R) (i:U) :
  Current.flip a x r i=Lift.map₂ xor (x r i) (a r i):=by
 refine (ask (ad (ad (ad (ad (ad (ad start R) U) a) x) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,a⟩,x⟩,r⟩,i⟩
 rfl
private lemma zOE (x y a:Bit) :
  Lift.map₂ xor x a=Lift.map₂ xor y (Lift.map₂ xor a (Lift.map₂ xor y x)):=by
 refine (ask (ad (ad (ad start x) y) a) _).use ?_
 rintro ⟨⟨⟨_,x⟩,y⟩,a⟩
 cases x <;> cases y <;> cases a <;> rfl
private lemma qBX (S:Mask) (x y:Vertex) (agree:∀ r i,i∉S->x r i=y r i) :
   ∃ p:HPerm Vertex, ∀ a,flipIn S a x=flipIn S (p a) y:=by
 refine ⟨Current.flip (Current.flip x y),λa => ?_⟩
 rw [flipIn_apply,flipIn_apply]
 apply arr_ext
 intro r
 apply arr_ext
 intro i
 rw [gG,gG]
 by_cases e:i∈S
 · rw [(S7 ..).1 e,(S7 ..).1 e,gG,gG]
   exact zOE ..
 · rw [(S7 ..).2 e,(S7 ..).2 e,agree r i e]
private lemma joint (S:Mask) (x y:Vertex)
  (agree:∀ r i,i∉S->x r i=y r i) (lx:Legal X) :
  e (X x) (X y)<=2*ravg (λa=>e (X x) (X (flipIn S a x))) +
   2*ravg (λa=>e (X y) (X (flipIn S a y))):=by
 obtain ⟨p,h⟩:=qBX S x y agree
 have my:Legal (λa=>e (X y) (X (flipIn S a y))) :=
  legal_fun λQ _ ha=>((legal_e.map (legal_auto V Q)).app (legal_auto (X y) Q)).app
   (lx.map ((permAt.map ((flipInLeg S).map ha)).app (legal_auto y Q)))
 conv_rhs=>rhs;rw [← ravg_equiv p _ my]
 have l:Legal (λa=>e (X x) (X (flipIn S a x))) :=
  legal_fun λQ _ ha=>((legal_e.map (legal_auto V Q)).app (legal_auto (X x) Q)).app
   (lx.map ((permAt.map ((flipInLeg S).map ha)).app (legal_auto x Q)))
 have m:Legal (λa=>e (X y) (X (flipIn S (p a) y))) :=
  legal_fun λQ _ ha=>((legal_e.map (legal_auto V Q)).app (legal_auto (X y) Q)).app
   (lx.map ((permAt.map ((flipInLeg S).map ((permAt.map (legal_auto p Q)).app ha))).app (legal_auto y Q)))
 refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ l)) (Sums.mul_left _ _ (Sums.self _ _ m))) True.intro ?_;intro a
 rw [← h,e_comm (X y)]
 exact e_via ..
private lemma qLj {A B:NSA.Obj.{0}} [Testable A] [Testable B] [Nonempty A] [Nonempty B]
  {f:Arr A B} (hf:Balanced f) (p:HPerm B) (b:B->G.R) (lb:Legal b) :
  ravg b=ravg (λz=>b (p (f z))):=by
 have l:Legal (λj=>b (p j)) :=
  legal_fun λQ _ hi=>lb.map ((permAt.map (legal_auto p Q)).app hi)
 exact (ravg_equiv p b lb).symm.trans (hf.reindex _ l).symm
private lemma qLh {A B:NSA.Obj.{0}} [Testable A] [Testable B] [Nonempty A] [Nonempty B]
  {f:Arr A B} (hf:Balanced f) (p:HPerm A) (b:B->G.R) (lb:Legal b) :
  ravg b=ravg (λz=>b (f (p z))):=by
 have l:Legal (λj=>b (f j)) :=
  legal_fun λ _ _ hi=>lb.map ((legal_ieval_const f).map hi)
 exact (hf.reindex _ lb).symm.trans (ravg_equiv p _ l).symm
include h
private lemma tariff (S:Mask) :
  ravg (λx=>ravg (λa=>e (X x) (X (flipIn S a x))))<=cap G S*(2^80*r):=by
 have:Breeze G:=⟨root_le_ledger.trans h.coarse⟩
 have:=lift_small G Col
 have lx:Legal X:=h.lx
 have ht:Legal (λx a=>e (X x) (X (flipIn S a x))) :=
  legal_fun λ _ _ hx=>plot_fun λQ u _ ha =>
   (((legal_e Q).app (legal_auto V Q)).app (lx.map (hx.reindex u))).app
    (lx.map ((permAt.map ((flipInLeg S).map ha)).app (hx.reindex u)))
 rw [ravg_swap _ ht]
 have lf:Legal (λa x=>e (X x) (X (flipIn S a x))) :=
  legal_fun λ _ _ ha=>plot_fun λQ u _ hx =>
   (((legal_e Q).app (legal_auto V Q)).app (lx.map hx)).app
    (lx.map ((permAt.map ((flipInLeg S).map (ha.reindex u))).app hx))
 refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg lf)) (Display.probability _ _ _ rfl) True.intro ?_;intro
 exact cost_mask lx S _ (λ _ _=>h.refresh _)
lemma zbU {S T:Mask} (p:HPerm Col) (m:himage p S ⊆ T) :
   d2 (λz=>X (pad S z)) (λz=>X (pad T (act (ren p) z))) ≤
    2*(r/(G.res cols)^8)+8*(cap G (T \ himage p S)*(2^80*r)):=by
 have lx:Legal X:=h.lx
 obtain ⟨q,k⟩:=zb0 p m
 let σ:HPerm World:=act (ren p)
 let b (x:Vertex):=ravg (λa=>e (X x) (X (flipIn (T \ himage p S) a x)))
 have lb:Legal b:=curAvgLeg (A:=Vertex)
   (f:=λx a=>e (X x) (X (flipIn (T \ himage p S) a x)))
   (legal_fun λ _ _ hx=>plot_fun λQ u _ ha =>
    (((legal_e Q).app (legal_auto V Q)).app (lx.map (hx.reindex u))).app
     (lx.map ((permAt.map ((flipInLeg (T \ himage p S)).map ha)).app (hx.reindex u))))
 let u z:=ren q (pad S z)
 let v z:=pad T (σ z)
 have lu:Legal u:=legal_fun λQ _ hz =>
   (permAt.map (legal_auto (ren (R:=Row) q) Q)).app ((legal_ieval_const (pad S)).map hz)
 have lv:Legal v:=legal_fun λQ _ hz =>
   (legal_ieval_const (pad T)).map ((permAt.map (legal_auto σ Q)).app hz)
 have t:d2 (λz=>X (u z)) (λz=>X (v z))<=2*ravg b+2*ravg b:=by
   conv_rhs =>
    lhs;rw [qLj (AV S) (ren (R:=Row) q) b lb]
   conv_rhs =>
    rhs;rw [qLh (AV T) σ b lb]
   unfold d2
   have xu:Legal (λz=>X (u z)):=legal_fun λ _ _ hz=>lx.map (lu.map hz)
   have xv:Legal (λz=>X (v z)):=legal_fun λ _ _ hz=>lx.map (lv.map hz)
   refine Sums.pointwise _ _ false (Sums.self _ _ (legE xu xv)) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (legal_fun λ _ _ hz=>lb.map (lu.map hz)))) (Sums.mul_left _ _ (Sums.self _ _ (legal_fun λ _ _ hz=>lb.map (lv.map hz))))) True.intro ?_;intro z
   exact joint _ _ _ (k z) lx
 refine (via _ (λz=>X (u z)) (λz=>X (v z))
   (legal_fun λ _ _ hz=>lx.map ((legal_ieval_const (pad S)).map hz))
   (legal_fun λ _ _ hz=>lx.map (lu.map hz))
   (legal_fun λ _ _ hz=>lx.map (lv.map hz))).trans (add_le_add ?_ ?_)
 · gcongr
   unfold d2 u
   rw [(AV S).reindex (λx=>e (X x) (X (ren q x)))
    (legE lx (legal_fun λQ _ hi=>lx.map ((permAt.map (legal_auto (ren (R:=Row) q) Q)).app hi)))]
   exact h.rename q
 · unfold b at t
   linarith only [t,tariff h (T \ himage p S)]
lemma zbV (S:Mask) (c:Col) (m:Pure (f c) S) :
    cost (λz=>X (pad S z)) (act (align (f c)))<=r/(G.res cols)^8:=by
  have lx:Legal X:=h.lx
  unfold cost
  rcases zbX S _ m with n | n
  · simp [n]
    have p:=h.pos;positivity
  · simp_rw [n]
    rw [(AV S).reindex (λx=>e (X x) (X (align (f c) x)))
      (legE lx (legal_fun λQ _ hi=>lx.map ((permAt.map (legal_auto (align (f c)) Q)).app hi)))]
    exact h.gate c
omit h in
@[simp] theorem qHP (S:Mask):himage 1 S=S:=by (refine (ask (ad (ad start cols) S) _).use ?_;rintro ⟨⟨_,cap0⟩,S⟩);simp
omit h in
@[simp] theorem qdZ (z:World):act (ren 1) z=z:=by unfold ren;(refine (ask (ad (ad (ad (ad start chunks) height) cols) z) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,z⟩);rfl
end Kayak
namespace Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
def short:(fixed ℕ):=Current.base^3
def rounds:(fixed ℕ):=Current.base^50
lemma nL:(short:(fixed ℝ))=(base:(fixed ℝ))^3:=by
 unfold short;rw [hnatCast_pow]
lemma ZP:(rounds:(fixed ℝ))=(base:(fixed ℝ))^50:=by
 unfold rounds;rw [hnatCast_pow]
abbrev Size:=HFin (short+1)
abbrev Time:=HFin rounds
abbrev Pair:=(ProdObj Size Size)
abbrev N8:=Draw rounds Pair
lemma qM:(2:fixed ℝ)^128<=(Current.base:fixed ℝ) :=
 (baseBig.lt_of_mod ((Grow.twoBound _).powOne _) (trop_hnatCast _)).le
lemma J7:(1:fixed ℝ)<=(Current.base:fixed ℝ):=(by norm_num:(1:fixed ℝ)<=2^128).trans qM
lemma zyj:root.Mod short:=by rw [nL];exact root_cmp.2.powOne _
lemma zrW:root.Mod rounds:=by rw [ZP];exact root_cmp.2.powOne _
lemma UW:rounds<=cols:=by
 apply (hnatCast_le (α:=ℝ)).mp
 rw [ZP,cols_cast]
 exact pow_le_pow_right₀ J7 (by decide)
lemma zyi:short<=cols:=by
 apply (hnatCast_le (α:=ℝ)).mp
 rw [nL,cols_cast]
 exact pow_le_pow_right₀ J7 (by decide)
lemma uG (u:root<=G):2^128<=G.res base:=by
 have k:G.Mod ((2:fixed ℝ)^128):=(Grow.twoBound _).powOne _
 have q:=(Scale.res_le_iff k ((show root.Mod base from root_cmp.2).mono u)).mpr
  (AlmostLE.of_le qM)
 rw [Scale.res_pow (show G.Mod 2 from Grow.twoBound _)] at q
 simpa using q
lemma KC (u:root<=G):1<=G.res base :=
 (by norm_num:(1:G.R)<=2^128).trans (uG u)
lemma LC (u:root<=G):0<G.res base:=zero_lt_one.trans_le (KC u)
lemma fU (u:root<=G):G.res cols=G.res base^100:=by
 rw [cols_cast,Scale.res_pow ((show root.Mod base from root_cmp.2).mono u)]
lemma qHK (u:root<=G):G.res short=G.res base^3:=by
 rw [nL,Scale.res_pow ((show root.Mod base from root_cmp.2).mono u)]
lemma Me (u:root<=G):G.res rounds=G.res base^50:=by
 rw [ZP,Scale.res_pow ((show root.Mod base from root_cmp.2).mono u)]
lemma VD (u:root<=G):0<G.res cols :=
 lt_of_lt_of_le (by norm_num) (colsHigh u)
lemma EE {n:fixed ℕ} (u:root<=G) (m:n<=cols):G.Mod n :=
 (colsMod.mono u).of_between (trop_hnatCast _) (hnatCast_le.mpr m)
lemma qW {n k:fixed ℕ} (u:root<=G) (m:n<=k) (l:k<=cols) :
  G.res n<=G.res k :=
 (Scale.res_le_iff (EE u (m.trans l)) (EE u l)).mpr
  (.of_le (hnatCast_le.mpr m))
lemma UO (S:Mask):HFinset.card S<=cols:=by
 exact (HFinset.card_le S).trans_eq (hcard_hFin _)
lemma qlk (u:root<=G) (S:Mask):0<=cap G S:=by
 rw [cap,← G.res_zero]
 exact (Scale.res_le_iff G.mod_zero (EE u (UO S))).mpr
  (.of_le (trop_hnatCast _))
lemma Xv (u:root<=G) {S T:Mask} (h:HFinset.card S<=HFinset.card T) :
 cap G S<=cap G T:=qW u h (UO T)
instance:root.Small Size:=Scale.small_hFin (by rw [hnatCast_add,hnatCast_one];exact zyj.add root.mod_one)
instance:root.Small Time:=Scale.small_hFin zrW
instance:Nonempty Size:=by unfold Size;(refine (ask (ad start short) _).use ?_;rintro ⟨_,cap0⟩);exact ⟨⟨0,by simp⟩⟩
instance:Nonempty Time:=by
 have l:0<rounds:=by
  have q:(0:fixed ℝ)<(rounds:fixed ℝ):=by rw [ZP];exact pow_pos (zero_lt_one.trans_le J7) _
  exact (hnatCast_lt (α:=ℝ)).mp (by rw [hnatCast_zero];exact q)
 unfold Time;(revert l;refine (ask (ad start rounds) _).use ?_;rintro ⟨_,cap0⟩ l);exact ⟨⟨0,l⟩⟩
lemma zId:(hcard Time:(fixed ℝ))=rounds:=by
 unfold Time;rw [hcard_hFin]
lemma zcn:(hcard Pair:(fixed ℝ))=((short:(fixed ℝ))+1)^2:=by
 unfold Pair Size;(refine (ask (ad start short) _).use ?_;rintro ⟨_,cap0⟩);simp [sq]
def span (a b:(fixed ℕ)):Mask :=
 (by refine (im (ad (ad (ad start cols) a) b) _).pick ?_;exact (λρ=>Finset.univ.filter (λi:Fin ρ.1.1.2=>ρ.1.2 <= i.val/\i.val<ρ.2)))
@[simp] theorem mem_span {a b} {i}:i∈span a b↔a<=hval i/\hval i<b:=by
 (refine (ask (ad (ad (ad (ad start cols) a) b) i) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,a⟩,b⟩,i⟩);simp
lemma MX {a b} (m:b<=cols) :
   HFinset.card (span a b)=b - a:=by
 (revert m;refine (ask (ad (ad (ad start b) cols) a) _).use ?_;rintro ⟨⟨⟨_,b⟩,cap1⟩,a⟩ m)
 rw [← Nat.card_Ico]
 exact Finset.card_bij (λi _=>i.val) (by simp) (λ _ _ _ _=>Fin.ext)
   (λi h=>⟨⟨i,(Finset.mem_Ico.mp h).2.trans_le m⟩,by simpa using h,rfl⟩)
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
def deck:=span 0 short
lemma aN:HFinset.card deck=short:=by
 unfold deck;rw [MX zyi];(refine (ask (ad start short) _).use ?_;rintro ⟨_,cap0⟩);simp
def off (t:(fixed ℕ)):(fixed ℕ) :=
 short+2*short*t
lemma qZ0 (t) :
 (off t:(fixed ℝ))=(short:(fixed ℝ))+2*short*t:=by unfold off;rw [hnatCast_add,hnatCast_mul,hnatCast_mul,hnatCast_ofNat]
lemma qZ5 (t):short<=off t:=by unfold off;(refine (ask (ad (ad start short) t) _).use ?_;rintro ⟨⟨_,cap0⟩,t⟩);simp
lemma qZX:(off rounds:fixed ℝ)<=3*(base:fixed ℝ)^53:=by
 rw [qZ0,nL,ZP]
 have u:(base:fixed ℝ)^3<=(base:fixed ℝ)^53:=pow_le_pow_right₀ J7 (by decide)
 linarith only [u]
lemma tV:off rounds<=cols:=by
 apply (hnatCast_le (α:=ℝ)).mp
 apply qZX.trans
 rw [cols_cast]
 have u:(3:fixed ℝ)<=(Current.base:fixed ℝ):=(by norm_num:(3:fixed ℝ)<=2^128).trans qM
 apply (mul_le_mul_of_nonneg_right u (pow_nonneg (zero_le_one.trans J7) 53)).trans
 rw [←pow_succ']
 exact pow_le_pow_right₀ J7 (by decide)
lemma qHF (u:root<=G):G.res (off rounds)<=3*G.res base^53:=by
 have a:G.Mod 3:=(Grow.of_nonneg_le (by norm_num) (show (3:fixed ℝ)<=2^2 by norm_num)).trans
   ((Grow.twoBound _).powOne _)
 have m:G.Mod base:=(show root.Mod base from root_cmp.2).mono u
 have e:=(Scale.res_le_iff (EE u tV) (a.mul (m.pow 53))).mpr (.of_le qZX)
 rw [Scale.res_mul a (m.pow 53),Scale.res_pow m] at e
 simpa using e
lemma qZ3 {t u} (l:t<=u):off t<=off u:=by
 unfold off;(revert l;refine (ask (ad (ad (ad start t) u) short) _).use ?_;rintro ⟨⟨⟨_,t⟩,u⟩,cap3⟩ l);gcongr
def past (t):=span short (off t)
lemma GV {t u} (l:t<=u):past t ⊆ past u :=
 λ _ m=>mem_span.mpr ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (qZ3 l)⟩
lemma RF {i} (m:i∈deck) (t):i∉past t :=
 λe=>(mem_span.mp m).2.not_ge (mem_span.mp e).1
def M2:=oppSet (span 0 (off rounds))
lemma Mv {i} (m:i∈M2):i∉past rounds:=by
 rw [M2,mem_oppSet,mem_span] at m
 exact λe=>m ⟨by (refine (ask (ad (ad start cols) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);simp,(mem_span.mp e).2⟩
lemma Nv:HFinset.card (oppSet M2)=off rounds:=by
 rw [M2,oppSet_oppSet,MX tV];(refine (ask (ad (ad start short) rounds) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp
lemma qZs {i} (m:i∈deck):i∉M2 :=
 λh=>mem_oppSet.mp h (mem_span.mpr
  ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (qZ5 rounds)⟩)
def left (t) (p:Pair):=span (off t) (off t+hval (ifst p))
def rhs (t) (p:Pair):=span (off t+short) (off t+short+hval (isnd p))
lemma qLv:Legal span:=by
 refine legal_fun λ _ _ ha=>plot_fun λQ u _ hb => ?_
 let A:=(_:Unit)×ℕ
 let B:=(_:A)×(ℕ)
 let C:=(_:B)×(ℕ)
 exact Transfer.Prog.plot_read C (λρ=>Finset (Fin ρ.1.1.2))
  (λρ=>Finset.univ.filter (λi:Fin ρ.1.1.2=>ρ.1.2 <= i.val/\i.val<ρ.2))
  (Transfer.Prog.plot_push B (λ _=>ℕ)
   (Transfer.Prog.plot_push A (λ _=>ℕ)
   (legal_auto _ Q) (ha.reindex u)) hb)
lemma qLs:Legal off :=
 legal_fun λQ _ ht=>Lift.plot_map₂ (· + ·) (legal_auto short Q)
  (Lift.plot_map₂ (· * ·) (legal_auto (2*short) Q) ht)
lemma qLn:Legal (@hval (short+1)):=by
 refine legal_fun λQ _ hi => ?_
 let A:=(_:Unit)×ℕ
 let B:=(ρ:A)×(Fin ρ.2)
 exact Transfer.Prog.plot_read B (λρ=>ℕ)
  (λρ=>ρ.2.val)
  (Transfer.Prog.plot_push A (λρ=>Fin ρ.2)
   (legal_auto _ Q) hi)
lemma legal_left:Legal left:=by
 refine legal_fun λ _ _ ht=>plot_fun λQ u _ hp => ?_
 have lo:=qLs.map (ht.reindex u)
 exact (qLv.map lo).app (Lift.plot_map₂ (· + ·) lo (qLn.map (legal_ifst.map hp)))
lemma Jg:Legal rhs:=by
 refine legal_fun λ _ _ ht=>plot_fun λQ u _ hp => ?_
 have lo:=Lift.plot_map₂ (· + ·) (qLs.map (ht.reindex u)) (legal_auto short Q)
 exact (qLv.map lo).app (Lift.plot_map₂ (· + ·) lo (qLn.map (legal_isnd.map hp)))
lemma blocks (t) (p) :
  left t p ⊆ (past (t+1) \ past t) ∧
  rhs t p ⊆ (past (t+1) \ past t) ∧
  (∀ i,i∈left t p->i∉rhs t p):=by
 unfold past left rhs off
 (refine (ask (ad (ad (ad (ad start cols) short) t) p) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,t⟩,p⟩);simp [Finset.subset_iff,mul_add];refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
lemma Zu {t} (l:t<rounds) (p) :
  HFinset.card (left t p)=hval (ifst p)/\HFinset.card (rhs t p)=hval (isnd p):=by
 have a:off t+hval (ifst p)<=off (t+1) ∧
   off t+short+hval (isnd p)<=off (t+1):=by
  unfold off;(refine (ask (ad (ad (ad start short) t) p) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,t⟩,p⟩);simp [mul_add];omega
 have b:off (t+1)<=cols:=(qZ3 (by (revert l;refine (ask (ad (ad start t) rounds) _).use ?_;rintro ⟨⟨_,t⟩,cap1⟩ l);omega)).trans tV
 rw [left,rhs,MX (a.1.trans b),MX (a.2.trans b)]
 (refine (ask (ad (ad (ad start short) t) p) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,t⟩,p⟩);omega
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
abbrev Run (V:C.Obj):=(fixed ℕ)->N8->Mask->World->V.Flag
def fee (r:G.R):=r/G.res cols^10
structure Good (f:File) (X:Vertex->V.Flag) (r:G.R) (Y:Run V):Prop where
 charge:Charge f X r
 legal:Legal Y
 unit:∀ t w S z,(Y t w S z).Within 0 1
 reads:∀ t w S x x' y,
  (∀ r i,(i∈deck->i∈S)->x r i=x' r i) →
   Y t w S (ipair x y)=Y t w S (ipair x' y)
 start:∀ w S z,Y 0 w S z=X (pad S z)
 wipe:∀ t w,Y t (wipe t w)=Y t w
 step:∀ t<rounds, ∀ w S z,
  (Y (t+1) w S z).d ((Y t w (S ∪ left t (peek t w)) z).mid
   (Y t w (S ∪ rhs t (peek t w)) z))<=fee r
def blank (S:Mask) (z:World) :=
 ipair (mask (S ∪ oppSet deck) (ifst z)) (isnd z)
lemma qLq:Legal (λ(s:Mask) (x:Vertex)=>mask s x):=by
 classical
 refine legal_fun λ _ _ hs=>plot_fun λQ u _ hx => ?_
 let A:=(_:(_:Unit)×Type)×Type
 let B:=(ρ:A)×(Finset ρ.2)
 let C:=(ρ:B)×(ρ.1.1.2->ρ.1.2->Bool)
 exact Transfer.Prog.plot_read C (λρ=>ρ.1.1.1.2->ρ.1.1.2->Bool)
  (λρ r i=>if i∈ρ.1.2 then ρ.2 r i else false)
  (Transfer.Prog.plot_push B (λρ=>ρ.1.1.2->ρ.1.2->Bool)
   (Transfer.Prog.plot_push A (λρ=>Finset ρ.2)
   (legal_auto _ Q) (hs.reindex u)) hx)
lemma legal_blank:Legal blank :=
 legal_fun λ _ _ hs=>plot_fun λQ u _ hz =>
  ((legal_ipair Q).app ((qLq.map ((legal_union.map (hs.reindex u)).app
   (legal_auto (oppSet deck) Q))).app (legal_ifst.map hz))).app (legal_isnd.map hz)
private lemma qLr {U R:NSA.Obj.{0}} (s:HFinset U) (x:Tape U R) :
  mask s (mask s x)=mask s x:=by
 refine (ask (ad (ad (ad (ad start R) U) s) x) _).use ?_
 rintro ⟨⟨⟨⟨_,R⟩,U⟩,s⟩,x⟩
 ext r i
 simp
lemma Uu (S z):blank S (blank S z)=blank S z:=by
 simp [blank,qLr]
lemma qiU {S T} (m:∀ i,i∈deck->i∉T) :
  blank (S ∪ T)=blank S:=by
 have:S ∪ T ∪ oppSet deck=S ∪ oppSet deck:=HFinset.ext (by
  intro i;simp;specialize m i;tauto)
 unfold blank;simp [this]
lemma play {f} {X:Vertex->V.Flag} {r} (h:Charge f X r) (go:Gossip V) :
   ∃ Y,Good f X r Y:=by
 have hn:rounds <= iterCap:=by
   apply UW.trans
   apply le_trans _ stepsCap
   apply (hnatCast_le (α:=ℝ)).mp
   rw [steps_cast]
   exact le_self_pow₀ colsOne (by decide)
 have lx:Legal X:=h.lx
 have u:=root_le_ledger.trans h.coarse
 have pf:0<fee r:=div_pos h.pos (pow_pos (VD u) _)
 obtain ⟨Z,lz,wz,z0,m,step⟩:=route go hn
   (λt (p:(ProdObj N8 ((ProdObj Mask World))))=>ipair (wipe t (ifst p))
    (ipair (ifst (isnd p)) (blank (ifst (isnd p)) (isnd (isnd p)))))
   (λt p=>ipair (ifst p) (ipair
    (ifst (isnd p) ∪ left t (peek t (ifst p))) (isnd (isnd p))))
   (λt p=>ipair (ifst p) (ipair
    (ifst (isnd p) ∪ rhs t (peek t (ifst p))) (isnd (isnd p))))
   (λp=>X (pad (ifst (isnd p)) (isnd (isnd p))))
   (λ _=>h.unit _) (by simp [Uu]) pf
   (legal_fun λ _ _ ht=>plot_fun λQ u _ hp =>
    have hz:=legal_isnd.map hp
    have hs:=legal_ifst.map hz
    ((legal_ipair Q).app (((legal_wipe Q).app (ht.reindex u)).app (legal_ifst.map hp))).app
      (((legal_ipair Q).app hs).app ((legal_blank.map hs).app (legal_isnd.map hz))))
   (legal_fun λ _ _ ht=>plot_fun λQ u _ hp =>
    have hw:=legal_ifst.map hp
    have hz:=legal_isnd.map hp
    have hq:=((legal_peek Q).app (ht.reindex u)).app hw
    ((legal_ipair Q).app hw).app
      (((legal_ipair Q).app ((legal_union.map (legal_ifst.map hz)).app
       ((legal_left.map (ht.reindex u)).app hq))).app (legal_isnd.map hz)))
   (legal_fun λ _ _ ht=>plot_fun λQ u _ hp =>
    have hw:=legal_ifst.map hp
    have hz:=legal_isnd.map hp
    have hq:=((legal_peek Q).app (ht.reindex u)).app hw
    ((legal_ipair Q).app hw).app
      (((legal_ipair Q).app ((legal_union.map (legal_ifst.map hz)).app
       ((Jg.map (ht.reindex u)).app hq))).app (legal_isnd.map hz)))
   (legal_fun λQ _ hp =>
    have hz:=legal_isnd.map hp
    lx.map ((AO.map (legal_pad.map (legal_ifst.map hz))).app (legal_isnd.map hz)))
 let Y t w S z:=Z t (ipair w (ipair S z))
 have e t w S z:Y t (wipe t w) S (blank S z)=Y t w S z:=by
   simpa [Y] using m t (ipair w (ipair S z))
 refine ⟨Y,h,legal_fun λ _ _ ht=>plot_fun λ _ u _ hw =>
   plot_fun λ _ v _ hs=>plot_fun λQ w _ hz =>
    (lz.map (((ht.reindex u).reindex v).reindex w)).app
      (((legal_ipair Q).app ((hw.reindex v).reindex w)).app
       (((legal_ipair Q).app (hs.reindex w)).app hz)),λ _ _ _ _=>wz _ _, ?_, ?_, ?_, ?_⟩
 · intro t w S x x' y eq
   have a:blank S (ipair x y)=blank S (ipair x' y):=by
    simp only [blank,ifst_ipair,isnd_ipair]
    congr 1
    apply arr_ext
    intro r
    apply arr_ext
    intro i
    by_cases hi:i∈S ∪ oppSet deck
    · rw [(S7 ..).1 hi,(S7 ..).1 hi]
      exact eq r i (λm=>(HFinset.mem_union.mp hi).resolve_right (λk=>mem_oppSet.mp k m))
    · rw [(S7 ..).2 hi,(S7 ..).2 hi]
   rw [← e,a,e]
 · intro w S z
   unfold Y;rw [z0]
   have a:pad S (blank S z)=pad S z:=by
    apply arr_ext
    intro r
    apply arr_ext
    intro i
    by_cases hi:i∈S
    · rw [(J6 ..).1 hi,(J6 ..).1 hi]
      simp only [blank,ifst_ipair]
      exact (S7 ..).1 (HFinset.mem_union.mpr (.inl hi))
    · rw [(J6 ..).2 hi,(J6 ..).2 hi]
      simp [blank]
   simp [a]
 · intro t w;funext S z;rw [← e,wipe_idem,e]
 · intro t l w S z
   have clear (T) (m:T ⊆ past (t+1) \ past t) :
      Z t (ipair (wipe (t+1) w) (ipair (S ∪ T) (blank S z)))=Y t w (S ∪ T) z:=by
    have a:blank (S ∪ T)=blank S :=
      qiU (λi d b=>RF d _ (HFinset.mem_sdiff.mp (m b)).1)
    change Y t _ _ _=_
    rw [← e,wipe_step,a,Uu,← a,e]
   simpa only [ifst_ipair,isnd_ipair,peek_step,clear _ (blocks t (peek t w)).1,
    clear _ (blocks t (peek t w)).2.1] using step t l (ipair w (ipair S z))
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
def dust (r:G.R):=r/(G.res cols)^8
lemma qMr (u:root<=G):(2:G.R)^128<=G.res cols:=by
 rw [fU u]
 exact (uG u).trans (le_self_pow₀ (KC u) (by decide))
lemma WF {r:G.R} (u:root<=G) (p:0<r) :
  dust r<=r/10000000:=by
 apply div_le_div_of_nonneg_left p.le (by norm_num)
 apply (show (10000000:G.R)<=2^128 by norm_num).trans
 exact (qMr u).trans (le_self_pow₀ ((by norm_num:(1:G.R)<=1000).trans (colsHigh u)) (by decide))
lemma Kd {r:G.R} (u:root<=G) (p:0<r) {t:fixed ℕ} (m:t<=rounds) :
  G.res t*(4*fee r)<=dust r:=by
 have b:=VD u
 have l:=qW u (m.trans UW) le_rfl
 have k:G.res t*4<=G.res cols^2:=by
  rw [sq];exact mul_le_mul l (by linarith only [colsHigh u]) (by norm_num) b.le
 unfold fee dust
 rw [←mul_assoc]
 apply (mul_le_mul_of_nonneg_right k (by positivity:0<=r/G.res cols^10)).trans
 apply le_of_eq;field_simp
lemma qZW {r:G.R} (u:root<=G) (p:0<r) :
    G.res (off rounds)*(2^80*r)<=G.res cols*r/100000:=by
  have a:=LC u
  have l:3*(2:G.R)^80*100000<=G.res base :=
    (by norm_num:(3:G.R)*2^80*100000<=2^128).trans (uG u)
  rw [fU u,le_div_iff₀ (by norm_num)]
  calc
    _<=3*G.res base^53*(2^80*r)*100000:=by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (qHF u) (by positivity)) (by norm_num)
    _=(3*2^80*100000)*(G.res base^53*r):=by ring
    _<=G.res base*(G.res base^53*r):=by gcongr
    _=G.res base^54*r:=by ring
    _<=_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (KC u) (by decide)) p.le
private lemma qUP (S T U:Mask):S ∪ T ∪ U=S ∪ (T ∪ U):=by
 exact HFinset.ext (by simp [or_assoc])
lemma qLt:Legal (λs t:Mask=>s \ t):=by
 classical
 refine legal_fun λ _ _ hs=>plot_fun λQ u _ ht => ?_
 let A:=(_:Unit)×Type
 let B:=(ρ:A)×(Finset ρ.2)
 let C:=(ρ:B)×(Finset ρ.1.2)
 exact Transfer.Prog.plot_read C (λρ=>Finset ρ.1.1.2)
  (λρ=>ρ.1.2 \ ρ.2)
  (Transfer.Prog.plot_push B (λρ=>Finset ρ.1.2)
   (Transfer.Prog.plot_push A (λρ=>Finset ρ.2)
   (legal_auto _ Q) (hs.reindex u)) ht)
lemma qLo {U:NSA.Obj.{0}} (p:HPerm U) (D:HFinset U)
  (x:∀ i∈D,p i=i):himage p D=D:=by
 revert x
 refine (ask (ad (ad (ad Pin21.start U) D) p) _).use ?_
 rintro ⟨⟨⟨_,U⟩,D⟩,p⟩ x
 exact Finset.eq_of_subset_of_card_le (by
  intro j m
  obtain ⟨i,u,rfl⟩:=Finset.mem_map.mp m
  simpa only [Equiv.coe_toEmbedding,x i u] using u)
  (by simp)
lemma qLp {U:NSA.Obj.{0}} (p:HPerm U) (a b:HFinset U) :
  himage p (a ∪ b)=himage p a ∪ himage p b:=by
 refine (ask (ad (ad (ad (ad Pin21.start U) p) a) b) _).use ?_
 rintro ⟨⟨⟨⟨_,U⟩,p⟩,a⟩,b⟩
 ext;simp
namespace Good
variable {f:File} {X:Vertex->V.Flag} {r:G.R} {Y:Run V}
variable (h:Good f X r Y)
include h
lemma K3:root<=G:=root_le_ledger.trans h.charge.coarse
lemma dust_pos:0<dust r:=by exact div_pos h.charge.pos (pow_pos (VD h.K3) _)
lemma Ep {t} (m:t<=rounds) (w:N8) (S T:Mask) (p:HPerm World)
   {b:G.R} (hb:∀ U,U ⊆ past t →
    d2 (λz=>X (pad (S ∪ U) z)) (λz=>X (pad (T ∪ U) (p z)))<=b) :
   d2 (Y t w S) (λz=>Y t w T (p z))<=b+dust r:=by
 have ly:Legal Y:=h.legal
 have k:(t:(fixed ℝ))<=rounds:=hnatCast_le.mpr m
 have u:=h.K3
 let cut U:=U \ oppSet (past t)
 have sub U:cut U ⊆ past t:=by
   intro i;simp [cut]
 have keep U (l:U ⊆ past t):cut U=U:=HFinset.ext (by simp [cut];exact λ _ h=>l h)
 have ld:Legal (λa b:World->V.Flag=>d2 a b) :=
   (((legal_d2.app (legal_auto V)).app (legal_auto World)).app (λ _=>plot_proof λ _=>inferInstanceAs (Testable World))).app (λ _=>plot_proof _)
 have lee:Legal (λs U=>d2 (Y s w (S ∪ cut U)) (λz=>Y s w (T ∪ cut U) (p z))):=by
   refine legal_fun λ _ _ hs=>plot_fun λQ r _ hu => ?_
   have hc:=(qLt.map hu).app (legal_auto (oppSet (past t)) Q)
   have hy:=(ly.map (hs.reindex r)).app (legal_auto w Q)
   exact (ld.map (hy.app ((legal_union.map (legal_auto S Q)).app hc))).app
    (plot_fun λR v _ hz =>
     ((hy.app ((legal_union.map (legal_auto T Q)).app hc)).reindex v).app
      ((permAt.map (legal_auto p R)).app hz))
 have e:=propagate (EE u (m.trans UW))
   (f:=λs U=>d2 (Y s w (S ∪ cut U)) (λz=>Y s w (T ∪ cut U) (p z)))
   (a:=b) (r:=4*fee r) ?_ ?_ t le_rfl ∅ lee
 · have emp A:A ∪ cut ∅ = (A:Mask):=HFinset.ext (by
    simp [cut]
    intro i hi
    exfalso
    revert hi
    refine (ask (ad (ad Pin21.start cols) i) _).use ?_
    rintro ⟨⟨_,n⟩,i⟩;simp)
   rw [emp,emp] at e
   apply e.trans
   gcongr
   exact Kd u h.charge.pos m
 · intro U
   simpa only [show Y 0 w=_ from funext λA=>funext λz=>h.start w A z] using
    hb _ (sub U)
 · intro s l U c hc
   let A:=S ∪ cut U
   let B:=T ∪ cut U
   let d J:=d2 (Y s w (A ∪ J)) (λz=>Y s w (B ∪ J) (p z))
   have bd J (g:J ⊆ past (s+1) \ past s):d J<=c:=by
    have q:cut U ∪ J ⊆ past t:=λ _ z =>
     (HFinset.mem_union.mp z).elim (λm=>sub U m) λj =>
      GV (by (revert l;refine (ask (ad (ad Pin21.start s) t) _).use ?_;rintro ⟨⟨_,s⟩,t⟩ l);omega) (HFinset.mem_sdiff.mp (g j)).1
    simpa only [d,A,B,keep _ q,qUP] using hc (cut U ∪ J)
   let a:=peek s w
   refine le_trans (b:=(d (left s a)+d (rhs s a))/2+4*fee r) ?_
    (by linarith only [bd _ (blocks s a).1,bd _ (blocks s a).2.1])
   unfold d d2
   have zleg (q:fixed ℕ) (L:Mask):Legal (Y q w L) :=
    ((ly.app (legal_auto q)).app (legal_auto w)).app (legal_auto L)
   have pleg (q:fixed ℕ) (L:Mask):Legal (λz=>Y q w L (p z)) :=
    legal_fun λQ _ hz=>(zleg q L).map ((permAt.map (legal_auto p Q)).app hz)
   refine Sums.pointwise _ _ false (Sums.self _ _ (legE (zleg _ _) (pleg _ _))) (Sums.add _ (Sums.div _ _ (Sums.add _ (Sums.self _ _ (legE (zleg _ _) (pleg _ _))) (Sums.self _ _ (legE (zleg _ _) (pleg _ _))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro z
   have l':=l.trans_le m
   exact (perturb h.charge.dim (h.unit ..) (h.unit ..) (add_le_add
    (h.step s l' w A z) (h.step s l' w B (p z)))).trans
     (add_le_add (Flag.d_mid_diag_sq ..) (by apply le_of_eq;ring))
lemma GW {t} (m:t<=rounds) (w) (S:Mask) (p:HPerm Col)
  (fix:∀ i,i∈past t->p i=i) :
  d2 (Y t w S) (λz=>Y t w (himage p S) (act (ren p) z))<=3*dust r:=by
 rw [show 3*dust r=2*dust r+dust r by ring]
 apply h.Ep m
 intro U s
 have k:himage p (S ∪ U)=himage p S ∪ U:=by
  rw [qLp,qLo p U (λi j=>fix i (s j))]
 have e:=zbU h.charge p (S:=S ∪ U) (T:=himage p S ∪ U)
  (by rw [k];intro _;exact id)
 rw [k] at e
 have z (A:Mask):HFinset.card (A \ A)=0:=by (refine (ask (ad (ad Pin21.start cols) A) _).use ?_;rintro ⟨⟨_,cap0⟩,A⟩);simp
 simpa [cap,z,dust] using e
lemma gated {t} (m:t<=rounds) (w) (S:Mask) (c:Col)
  (gate:∀ U,U ⊆ past t->Pure (f c) (S ∪ U)) :
  cost (Y t w S) (act (align (f c)))<=2*dust r:=by
 rw [two_mul]
 exact h.Ep m w S S _ (λU s=>zbV h.charge _ c (gate U s))
lemma qYY {t} (m:t<=rounds) (w) {S T:Mask} (n:S ⊆ T) :
   d2 (Y t w S) (Y t w T)<=3*dust r+8*(cap G (T \ S)*(2^80*r)):=by
 have b:=h.Ep m w S T (act (ren 1))
   (b:=2*dust r+8*(cap G (T \ S)*(2^80*r))) ?_
 · simp only [qdZ] at b
   exact b.trans (by apply le_of_eq;ring)
 · intro U _
   have st:himage 1 (S ∪ U) ⊆ T ∪ U:=by
    rw [qHP];intro i;simp;exact Or.imp (λm=>n m) id
   have a:=zbU h.charge 1 st
   rw [qHP] at a
   apply a.trans
   have c:cap G ((T ∪ U) \ (S ∪ U))<=cap G (T \ S):=by
    unfold cap
    suffices HFinset.card ((T ∪ U) \ (S ∪ U))<=HFinset.card (T \ S) by
     exact Xv h.K3 this
    (refine (ask (ad (ad (ad (ad Pin21.start cols) T) U) S) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,T⟩,U⟩,S⟩)
    apply Finset.card_le_card;intro;simp;tauto
   have rp:=h.charge.pos
   gcongr
   exact le_rfl
end Good
abbrev mF:=Toss rounds
open scoped Classical
def choose (t) (p) (b:Bit):=if b=std false then left t p else rhs t p
set_option synthInstance.maxSize 2048 in
private def kq (p:IPred Col):Mask :=
 (by refine (im (ad (ad start cols) p) _).pick ?_;exact λρ=>Finset.univ.filter ρ.2)
private lemma zIK (p:IPred Col) (i:Col):i∈kq p↔i∈p:=by
 refine (ask (ad (ad (ad start cols) p) i) _).use ?_
 rintro ⟨⟨⟨_,n⟩,p⟩,i⟩
 simp
private lemma zIJ:Legal kq:=by
 refine legal_fun λQ _ hp => ?_
 let A:=(_:Unit)×ℕ
 exact Transfer.Prog.plot_read ((ρ:A)×(Fin ρ.2->Prop)) (λρ=>Finset (Fin ρ.1.2))
  (λρ=>Finset.univ.filter ρ.2)
  (Transfer.Prog.plot_push A (λρ=>Fin ρ.2->Prop) (legal_auto _ Q) hp)
private lemma qUL:Legal (λ(S:Mask) (i:Col)=>i∈S):=by
 refine legal_fun λ _ _ hs=>plot_fun λQ u _ hi => ?_
 let A:=(_:Unit)×Type
 let B:=(ρ:A)×Finset ρ.2
 exact Transfer.Prog.plot_readProp ((ρ:B)×ρ.1.2) (λρ=>ρ.2∈ρ.1.2)
  (Transfer.Prog.plot_push B (λρ=>ρ.1.2)
   (Transfer.Prog.plot_push A (λρ=>Finset ρ.2)
    (legal_auto _ Q) (hs.reindex u)) hi)
private lemma Of:Legal (@hval rounds):=by
 refine legal_fun λQ _ hi => ?_
 let A:=(_:Unit)×ℕ
 exact Transfer.Prog.plot_read ((ρ:A)×Fin ρ.2) (λ _=>ℕ) (λρ=>ρ.2.val)
  (Transfer.Prog.plot_push A (λρ=>Fin ρ.2) (legal_auto _ Q) hi)
private lemma qLk:Legal choose :=
 legal_fun λ _ _ ht=>plot_fun λ _ u _ hp=>plot_fun λQ v _ hb =>
  plot_ite ((((legal_internal_eq Q).app (legal_auto Bit Q)).app hb).app (legal_auto (std false) Q))
   ((legal_left.map ((ht.reindex u).reindex v)).app (hp.reindex v))
   ((Jg.map ((ht.reindex u).reindex v)).app (hp.reindex v))
private def seen (t:fixed ℕ) (w:N8) (b:mF) (i:Col):Prop :=
 i∈M2 \/ ∃ j:Time,t<=hval j/\i∈choose (hval j) (w j) (b j)
private lemma zvM:Legal seen:=by
 refine legal_fun λ _ _ ht=>plot_fun λ _ u _ hw=>plot_fun λ _ v _ hb =>
  plot_fun λQ a _ hi => ?_
 refine ((legal_or Q).app ((qUL.map (legal_auto M2 Q)).app hi)).app
  (plot_internal_exists (legal_auto Time Q) (plot_fun λR c _ hj => ?_))
 have t:=(((ht.reindex u).reindex v).reindex a).reindex c
 have w:=((hw.reindex v).reindex a).reindex c
 have b:=(hb.reindex a).reindex c
 have k:=Of.map hj
 exact ((legal_and R).app (legal_truth.map (Lift.plot_map₂ (λn m:ℕ=>n <= m) t k))).app
  ((qUL.map (((qLk.map k).app ((AO.map w).app hj)).app
   ((AO.map b).app hj))).app (hi.reindex c))
def U1 (t:fixed ℕ) (w:N8) (b:mF):=kq (ppred (seen t w b))
lemma qE:Legal U1 :=
 legal_fun λ _ _ ht=>plot_fun λ _ u _ hw=>plot_fun λQ v _ hb =>
  zIJ.map (plot_ppred (legal_auto Col Q)
   (((zvM.map ((ht.reindex u).reindex v)).app (hw.reindex v)).app hb))
lemma bK {t w b i} :
  i∈U1 t w b↔i∈M2 \/ ∃ j:Time,t<=hval j/\i∈choose (hval j) (w j) (b j) :=
 (zIK _ i).trans (mem_ppred
  (((zvM.app (legal_auto t)).app (legal_auto w)).app (legal_auto b)) i)
lemma qkB {t w b}:M2 ⊆ U1 t w b :=
 λ _ h=>bK.mpr (.inl h)
lemma DS {t w b i} (m:t<=rounds) (h:i∈U1 t w b) :
    i∉deck/\i∉past t:=by
  rcases bK.mp h with u | ⟨j,l,c⟩
  · exact ⟨λe=>qZs e u,λe=>Mv u (GV m e)⟩
  obtain ⟨a,n⟩:=HFinset.mem_sdiff.mp (show i∈past (hval j+1) \ past (hval j) by
    unfold choose at c;split at c
    · exact (blocks ..).1 c
    · exact (blocks ..).2.1 c)
  exact ⟨λe=>RF e _ a,λe=>n (GV l e)⟩
lemma zqV {t} {w w':N8} {b b':mF}
  (hw:∀ j,t<=hval j->w j=w' j)
  (hb:∀ j,t<=hval j->b j=b' j) :
  U1 t w b=U1 t w' b':=by
 apply HFinset.ext;intro
 rw [bK,bK]
 refine or_congr Iff.rfl (exists_congr λj => ?_)
 by_cases m:t<=hval j <;> simp [m,hw,hb]
private lemma zqT {n:ℕ} (i k:Fin n) :
 i.val<=k.val↔i.val+1<=k.val\/k=i:=by omega
private lemma zqU {n:ℕ} (i j:Fin n) (l:i.val+1<=j.val):j≠i:=by omega
lemma zqX (i:Time) (w b) :
  U1 (hval i) w b =
   U1 (hval i+1) w b ∪ choose (hval i) (w i) (b i):=by
 apply HFinset.ext;intro j
 rw [bK,HFinset.mem_union,bK]
 have a (k:Time):hval i<=hval k↔hval i+1<=hval k\/k=i:=by (refine (ask (ad (ad (ad Pin21.start rounds) i) k) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,k⟩);exact zqT i k
 simp only [a,or_and_right,exists_or,exists_eq_left,or_assoc]
lemma zqW (i:Time) (w b p) :
  U1 (hval i+1) (put w i p) b=U1 (hval i+1) w b:=by
 apply zqV _ (by simp)
 intro j l;exact put_other _ _ (by (revert l;refine (ask (ad (ad (ad Pin21.start rounds) i) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,j⟩ l);exact zqU i j l)
lemma zqY (i:Time) (w b p) :
  U1 (hval i) w (put b i p) =
   U1 (hval i+1) w b ∪ choose (hval i) (w i) p:=by
 rw [zqX,put_here]
 rw [show U1 (hval i+1) w (put b i p)=U1 (hval i+1) w b from
  zqV (by simp) (λj l=>put_other _ _ (by (revert l;refine (ask (ad (ad (ad Pin21.start rounds) i) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,j⟩ l);exact zqU i j l))]
private lemma qLx {I J:NSA.Obj.{0}} (w:Arr I J) (i:I):Legal (put w i):=by
 classical
 refine legal_fun λQ _ hp => ?_
 let A:=(ρ:(ρ:(_:(_:Unit)×Type)×Type)×(ρ.1.2->ρ.2))×ρ.1.1.2
 let B:=(ρ:A)×(ρ.1.1.2)
 exact Transfer.Prog.plot_read B (λρ=>ρ.1.1.1.1.2->ρ.1.1.1.2)
  (λρ=>Function.update ρ.1.1.2 ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push A (λρ=>ρ.1.1.2)
   (legal_auto _ Q) hp)
lemma qVE (i:Time) (w:N8) (d:Mask->G.R) (ld:Legal d:=by exact byPlot _) :
    ravg (λb=>d (U1 (hval i) w b)) =
    ravg (λb=>(d (U1 (hval i+1) w b ∪ left (hval i) (w i))
     + d (U1 (hval i+1) w b ∪ rhs (hval i) (w i)))/2):=by
  have n:(std true:Bit)≠std false:=by (refine (ask start _).use ?_;intro);simp
  have l:Legal (λb=>d (U1 (hval i) w b)) :=
    legal_fun λQ _ hb=>ld.map (((qE.map (legal_auto (hval i) Q)).app (legal_auto w Q)).app hb)
  rw [ravg_put i _ l]
  congr 1;funext b
  rw [ravg_bit _ (legal_fun λ _ _ hj=>l.map ((qLx b i).map hj))];simp [zqY,choose,n]
end Kayak
namespace Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
private lemma zzj {U R:NSA.Obj.{0}} (i:U) (b:Packet R)
  (x:Tape U R) (r:R) (k:U) (n:k≠i) :
  single i b x r k=x r k:=by
 revert n
 refine (ask (ad (ad (ad (ad (ad (ad (ad Pin21.start R) U) b) x) r) k) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,b⟩,x⟩,r⟩,k⟩,i⟩ n
 simp [n]
private lemma zO {x y:World} (e:ifst x=ifst y) (f:isnd x=isnd y):x=y:=by
 rw [← ipair_eta x,← ipair_eta y,e,f]
private lemma rZ:act 1=1:=by
 apply HEquiv.ext;intro z
 rw [HPerm.one_apply]
 exact zO (by rw [(D2 ..).1,HPerm.one_apply]) (D2 ..).2
private lemma sZ (g k:HPerm Vertex):act (g*k)=act g*act k:=by
 apply HEquiv.ext;intro z;rw [HPerm.mul_apply]
 apply zO
 · rw [(D2 ..).1,(D2 ..).1,(D2 ..).1,HPerm.mul_apply]
 · rw [(D2 ..).2,(D2 ..).2,(D2 ..).2]
private lemma qdP (g:HPerm Vertex):act g⁻¹=(act g)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left
 rw [← sZ,inv_mul_cancel,rZ]
private lemma zds {U R:NSA.Obj.{0}} (a:Tape U R):flipPart IPred.emptyP a=1:=by
 apply HEquiv.ext;intro x
 refine (ask (ad (ad (ad (ad start R) U) a) x) _).use ?_
 rintro ⟨⟨⟨⟨_,R⟩,U⟩,a⟩,x⟩;funext;simp
private lemma zdv {U R:NSA.Obj.{0}} (a:Tape U R) :
  Current.flip a=flipPart IPred.fullP a:=by
 refine (ask (ad (ad (ad start R) U) a) _).use ?_
 rintro ⟨⟨⟨_,R⟩,U⟩,a⟩;simp
private lemma zdu {U R:NSA.Obj.{0}} (a:Tape U R) (s:IPred U) (j:U) (k:j∉s)
  (x:Tape U R) :
  flipPart (IPred.plus j s) a x=flipPart s a (single j (column j a) x) ∧
  flipPart (IPred.plus j s) a x=single j (column j a) (flipPart s a x):=by
 revert k;refine (ask (ad (ad (ad (ad (ad (ad start U) s) j) R) a) x) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,U⟩,s⟩,j⟩,R⟩,a⟩,x⟩ k
 change ¬ s j at k
 constructor <;> funext r i <;> by_cases e:i=j <;> simp [e,k] <;> grind
private lemma zdr {U R:NSA.Obj.{0}} (a:Tape U R) {S:HFinset U} {i:U} (m:i∉S) :
  single i (column i (mask S a))=1:=by
 apply HEquiv.ext;intro x
 revert m;refine (ask (ad (ad (ad (ad (ad (ad start R) U) S) a) i) x) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,S⟩,a⟩,i⟩,x⟩ m
 funext;simp [m]
lemma qdT [G.Small Col] {F:World->V.Flag} (lf:Legal F) (S:Mask)
   {b:G.R} (h:∀ i,i∈S -> ∀ p,cost F (act (single i p))<=b)
   (a:Vertex) (nn:0<=b) :
   cost F (act (flipIn S a))<=G.res cols*b:=by
 let p:=mask S a
 have d:=cost_sections lf (λs=>act (flipPart s p))
   (λi=>act (single i (column i p))) ?_ ?_ ?_
   (legal_fun λ _ _ hs=>legal_act.map ((flipPartLeg p).map hs))
   (legal_fun λ _ _ hi=>legal_act.map ((columnSingle p).map hi))
 · rw [show flipIn S a=Current.flip p from HEquiv.ext (flipIn_apply S a),zdv]
   refine d.trans ?_
   rw [← Col_card,← Scale.sum_const]
   refine Scale.sum_mono (permCostLeg lf
     (legal_fun λ _ _ hi=>legal_act.map ((columnSingle p).map hi))) (legalK b) ?_
   intro i
   by_cases m:i∈S
   · exact h i m _
   · have:act (single i (column i p))=1:=by
       rw [show single i (column i p)=1 from zdr a m,rZ]
     rw [this,cost_one];exact nn
 · rw [zds,rZ]
 · intro i z;apply zO
   · rw [(D2 ..).1,(D2 ..).1,single_single]
   · rw [(D2 ..).2,(D2 ..).2]
 · intro s j k x
   constructor
   · apply zO
     · rw [(D2 ..).1,(D2 ..).1,(D2 ..).1]
       exact (zdu p s j k _).1
     · rw [(D2 ..).2,(D2 ..).2,(D2 ..).2]
   · apply zO
     · rw [(D2 ..).1,(D2 ..).1,(D2 ..).1]
       exact (zdu p s j k _).2
     · rw [(D2 ..).2,(D2 ..).2,(D2 ..).2]
abbrev all:=HFinset.univ Col
namespace Good
variable {f:File} {X:Vertex->V.Flag} {r:G.R} {Y:Run V}
variable (h:Good f X r Y)
include h
lemma leg (t w S):Legal (Y t w S) :=
 ((h.legal.app (legal_auto t)).app (legal_auto w)).app (legal_auto S)
lemma still {t} (m:t<=rounds) (w) (z) :
   e (Y t w all z) (X (ifst z))<=dust r:=by
 have ly:Legal Y:=h.legal
 have lx:Legal X:=h.charge.lx
 have u:=h.K3
 have k:=propagate (zrW.mono u)
   (f:=λs y=>e (Y s w all y) (X (ifst y))) (a:=0) (r:=2*fee r)
   ?_ ?_ t m z (legal_fun λ _ _ hs=>plot_fun λQ u _ hy =>
    ((legal_e.map (legal_auto V Q)).app
     ((((ly.map (hs.reindex u)).app (legal_auto w Q)).app (legal_auto all Q)).app hy)).app
     (lx.map (legal_ifst.map hy)))
 · refine k.trans ?_;unfold dust fee
   have b:=VD u
   have r':=h.charge.pos
   have e:0<=G.res t:=by
    rw [←G.res_zero]
    exact (Scale.res_le_iff G.mod_zero (EE u (m.trans UW))).mpr (.of_le (trop_hnatCast _))
   have d:=Kd u r' m
   unfold fee dust at d
   linarith only [d,mul_nonneg e (show 0<=r/G.res cols^10 by positivity)]
 · intro y
   have g:pad all y=ifst y:=by
    apply arr_ext;intro r;apply arr_ext;intro i
    exact zbK _ _ _ _ (HFinset.mem_univ i)
   rw [h.start,g,e_self]
 · intro s l y p hp
   have a S:all ∪ S=all:=HFinset.ext (by intro;simp [all])
   have d:=step_one h.charge.dim (h.unit ..) (h.charge.unit (ifst y)) (h.step s l w all y)
   simp only [a,e_self] at d
   linarith only [d,hp y]
omit h in
private lemma qlx {U:Type} [DecidableEq U] (A S B:Finset U)
  (l:∀ i,i∈B->i∈S):(A \ S).card<=(A \ B).card:=by
 apply Finset.card_le_card;intro i m
 exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp m).1,λn=>(Finset.mem_sdiff.mp m).2 (l i n)⟩
lemma near {t} (m:t<=rounds) (w) {S:Mask} (large:M2 ⊆ S) :
   d2 (λz=>X (ifst z)) (Y t w S)<=G.res cols*r/1000:=by
 have ly:Legal Y:=h.legal
 have lx:Legal X:=h.charge.lx
 rw [d2_sym]
 have b:d2 (Y t w all) (λz=>X (ifst z))<=dust r:=by
   unfold d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE (h.leg t w all) (legal_fun λ _ _ hz=>lx.map (legal_ifst.map hz)))) (Display.probability _ _ _ rfl) True.intro ?_;intro;exact h.still m w _
 have d:=h.qYY m w (show S ⊆ all from λ _ _=>HFinset.mem_univ _)
 have l:HFinset.card (all \ S)<=off rounds:=by
   rw [← Nv]
   rw [show oppSet M2=all \ M2 from HFinset.ext (by intro;simp [all])]
   generalize all=A;generalize M2=B at large ⊢
   revert large;refine (ask (ad (ad (ad (ad Pin21.start cols) B) S) A) _).use ?_;rintro ⟨⟨⟨⟨_,cols⟩,M2⟩,S⟩,A⟩ large
   exact @qlx _ (λ _ _=>Classical.propDecidable _) A S M2 large
 apply (via _ (Y t w all) _ (h.leg t w S) (h.leg t w all)
   (legal_fun λ _ _ hz=>lx.map (legal_ifst.map hz))).trans
 apply le_trans (add_le_add (mul_le_mul_of_nonneg_left d (by norm_num))
   (mul_le_mul_of_nonneg_left b (by norm_num)))
 unfold dust cap
 have e:=mul_le_mul_of_nonneg_right (qW h.K3 l tV)
   (show 0<=(2:G.R)^80*r from mul_nonneg (by norm_num) h.charge.pos.le)
 have c:=e.trans (qZW h.K3 h.charge.pos)
 have d:=WF h.K3 h.charge.pos
 unfold dust at d
 linarith only [c,d,mul_le_mul_of_nonneg_right (colsHigh h.K3) h.charge.pos.le,h.charge.pos]
private lemma loud (t) (m:t<=rounds) (w) {S:Mask} (large:M2 ⊆ S) :
  ∃ i,i∈M2 /\ ∃ p,r/100<cost (Y t w S) (act (single i p)):=by
 by_contra! quiet
 have u:=h.K3
 have rp:=h.charge.pos
 have:Breeze G:=⟨u⟩
 have:=lift_small G Col
 have ly:Legal Y:=h.legal
 have lx:Legal X:=h.charge.lx
 have v:=mul_pos (VD u) rp
 suffices variance X<=G.res cols*r/2 by linarith only [h.charge.var,this,v]
 rw [cost_all lx all (HFinset.mem_univ)]
 refine Sums.pointwise _ _ false (Sums.self _ _ (permCostLeg lx (flipInLeg all))) (Display.probability _ _ _ rfl) True.intro ?_;intro a
 have b:=cost_via (λz=>X (ifst z)) (Y t w S) (act (flipIn M2 a))
  (legal_fun λ _ _ hz=>lx.map (legal_ifst.map hz)) (h.leg t w S)
 have q:cost (λz=>X (ifst z)) (act (flipIn M2 a))=cost X (flipIn M2 a):=by
  have eq z:ifst (act (flipIn M2 a) z)=flipIn M2 a (ifst z):=(D2 _ z).1
  unfold cost;simp_rw [eq];rw [ravg_pair _ (legE
   (legal_fun λ _ _ hz=>lx.map (legal_ifst.map hz))
   (legal_fun λQ _ hz=>lx.map ((permAt.map (legal_auto (flipIn M2 a) Q)).app (legal_ifst.map hz))))];simp
 rw [q] at b
 have small:cost X (flipIn (oppSet M2) a)<=G.res cols*r/100:=by
  apply (cost_mask lx _ a (λ _ _=>h.charge.refresh _)).trans
  rw [Nv]
  have a:=qZW u rp
  linarith only [a,v]
 have fac:flipIn all a=flipIn M2 a*flipIn (oppSet M2) a:=by
  have z (x:Bit):Lift.map₂ xor x (std false)=x:=by
   refine (ask (ad Pin21.start x) _).use ?_;rintro ⟨_,x⟩;cases x <;> rfl
  apply HEquiv.ext;intro y
  rw [HPerm.mul_apply,flipIn_apply,flipIn_apply,flipIn_apply]
  apply arr_ext;intro r;apply arr_ext;intro i
  rw [gG,gG,gG,(S7 ..).1 (HFinset.mem_univ i)]
  by_cases m:i∈M2
  · rw [(S7 ..).1 m,(S7 ..).2 (λk=>mem_oppSet.mp k m),z]
  · rw [(S7 ..).2 m,(S7 ..).1 (mem_oppSet.mpr m),z]
 rw [fac]
 linarith only [cost_comp lx (flipIn M2 a) (flipIn (oppSet M2) a),small,b,
  qdT (h.leg t w S) M2 quiet a (by positivity),h.near m w large,v]
private def Pf (i j:Col):HPerm Col:=by
 refine (im (ad (ad (ad Pin21.start cols) i) j) _).pick ?_
 exact λρ=>Equiv.swap ρ.1.2 ρ.2
omit h in
private lemma zFq {n:ℕ} (S:Finset (Fin n)) (i j:Fin n)
   (x:i∈S) (y:j∈S):S.map (Equiv.swap i j).toEmbedding=S:=by
 have move (a) (m:a∈S):Equiv.swap i j a∈S:=by
   rw [Equiv.swap_apply_def]
   split_ifs <;> assumption
 ext a
 constructor
 · intro h
   obtain ⟨b,bS,rfl⟩:=Finset.mem_map.mp h
   exact move b bS
 · intro h
   refine Finset.mem_map.mpr ⟨_,move a h,?_⟩
   change Equiv.swap i j (Equiv.swap i j a)=a
   simp
omit h in
private lemma zFx {S:Mask} {i j:Col} (x:i∈S) (y:j∈S) :
  himage (Pf i j) S=S:=by
 revert x y;refine (ask (ad (ad (ad (ad Pin21.start cols) i) j) S) _).use ?_
 rintro ⟨⟨⟨⟨_,n⟩,i⟩,j⟩,S⟩ x y
 exact zFq S i j x y
omit h in
private lemma zFw {M:Mask} {i j:Col} (x:i∉M) (y:j∉M)
  {z:Col} (m:z∈M):Pf i j z=z:=by
 have u:z≠i:=by rintro rfl;exact x m
 have v:z≠j:=by rintro rfl;exact y m
 revert u v;refine (ask (ad (ad (ad (ad Pin21.start cols) i) j) z) _).use ?_
 rintro ⟨⟨⟨⟨_,n⟩,i⟩,j⟩,z⟩ u v
 exact Equiv.swap_apply_of_ne_of_ne u v
lemma signal {t} (m:t<=rounds) (w) {S T:Mask} (large:M2 ⊆ S)
  (i:Col) (short:i∈deck) (iS:i∈S) (iT:i∉T) :
  r/100000<=d2 (Y t w S) (Y t w T):=by
 obtain ⟨j,jB,b,v⟩:=h.loud t m w large
 have iClear:=RF short t
 have jClear:j∉past t:=λe=>Mv jB (GV m e)
 have jS:=large jB
 obtain ⟨p,ij,stab,fix⟩:∃ p:HPerm Col,p i=j/\himage p S=S ∧
    ∀ a,a∈past t->p a=a:=by
  refine ⟨Pf i j,?_,zFx iS jS,λa m=>zFw iClear jClear m⟩
  refine (ask (ad (ad (ad Pin21.start cols) i) j) _).use ?_
  rintro ⟨⟨⟨_,n⟩,i⟩,j⟩
  exact Equiv.swap_apply_left ..
 let g:=act (ren p)
 have renCost:=h.GW m w S p fix
 rw [stab] at renCost
 change cost (Y t w S) g<=_ at renCost
 have conj:act (single j b)=g*act (single i b)*g⁻¹:=by
  unfold g;rw [← ij,single_rename,sZ,sZ,qdP]
 rw [conj] at v
 let q:=act (single i b)
 have same z:Y t w T (q z)=Y t w T z:=by
  have ez:q z=ipair (single i b (ifst z)) (isnd z):=by
    rw [← (D2 (single i b) z).1,← (D2 (single i b) z).2,ipair_eta]
  rw [ez,h.reads t w T _ (ifst z)]
  · simp
  · intro r k m
    have n:k≠i:=by rintro rfl;exact iT (m short)
    exact zzj i b (ifst z) r k n
 have cq:cost (Y t w T) q=0:=by unfold cost;simp [same]
 have ly:Legal Y:=h.legal
 have ls:Legal (Y t w S):=by exact λI=>Plot.app (Plot.app (Plot.app (ly I) (legal_auto t I)) (legal_auto w I)) (legal_auto S I)
 have a:3*dust r<=r/10000:=by linarith only [WF h.K3 h.charge.pos,h.charge.pos]
 change r/100<cost _ (g*q*g⁻¹) at v
 linarith only [v,cost_comp ls (g*q) g⁻¹,cost_inv ls g,cost_comp ls g q,
  cost_via (Y t w S) (Y t w T) q ls (h.leg t w T),cq,renCost,a,h.charge.pos]
end Good
def bill (Y:Run V) (i:Time) (w:N8) (C S T L R:Mask) :=
 gap
  (Y (hval i) w (S ∪ C ∪ L))
  (Y (hval i) w (T ∪ C ∪ L))
  (Y (hval i) w (T ∪ C ∪ R))
  (Y (hval i) w (S ∪ C ∪ R))
set_option synthInstance.maxSize 2048 in
lemma legal_bill:Legal (@bill G κ C):=by
 refine legal_fun λ _ _ hV =>
  plot_fun λ _ u1 _ hY =>
  plot_fun λ _ u2 _ hI =>
  plot_fun λ _ u3 _ hW =>
  plot_fun λ _ u4 _ hB =>
  plot_fun λ _ u5 _ hS =>
  plot_fun λ _ u6 _ hT =>
  plot_fun λ _ u7 _ hL =>
  plot_fun λQ u8 _ hR => ?_
 have HV:=((((((((hV.reindex u1).reindex u2).reindex u3).reindex u4).reindex u5).reindex u6).reindex u7).reindex u8)
 have HY:=(((((((hY.reindex u2).reindex u3).reindex u4).reindex u5).reindex u6).reindex u7).reindex u8)
 have HI:=((((((hI.reindex u3).reindex u4).reindex u5).reindex u6).reindex u7).reindex u8)
 have HW:=(((((hW.reindex u4).reindex u5).reindex u6).reindex u7).reindex u8)
 have HB:=((((hB.reindex u5).reindex u6).reindex u7).reindex u8)
 have HS:=(((hS.reindex u6).reindex u7).reindex u8)
 have HT:=((hT.reindex u7).reindex u8)
 have HL:=(hL.reindex u8)
 have HR:=hR
 have yh:=(HY.app (Of.map HI)).app HW
 have fs:=(legal_union.map HS).app HB
 have ft:=(legal_union.map HT).app HB
 have gs:=(((legal_gap.map HV).app (legal_auto World Q)).app
  (plot_proof λ _=>inferInstanceAs (Testable World))).app (plot_proof λ _=>inferInstanceAs (Nonempty World))
 exact (((gs.app (yh.app ((legal_union.map fs).app HL))).app
  (yh.app ((legal_union.map ft).app HL))).app
  (yh.app ((legal_union.map ft).app HR))).app (yh.app ((legal_union.map fs).app HR))
def weight (Y:Run V) (t:(fixed ℕ)) (S T:Mask) :=
 ravg λw=>ravg λb =>
  d2 (Y t w (S ∪ U1 t w b)) (Y t w (T ∪ U1 t w b))
lemma legal_weight:Legal (@weight G κ C):=by
 refine legal_fun λ _ _ hV =>
  plot_fun λ _ u1 _ hY =>
  plot_fun λ _ u2 _ hN =>
  plot_fun λ _ u3 _ hS =>
  plot_fun λQ u4 _ hT => ?_
 have HV:=((((hV.reindex u1).reindex u2).reindex u3).reindex u4)
 have HY:=(((hY.reindex u2).reindex u3).reindex u4)
 have HN:=((hN.reindex u3).reindex u4)
 have HS:=(hS.reindex u4)
 have HT:=hT
 refine (((((legal_ravg Q).app (legal_auto N8 Q)).app
  (plot_proof λ _=>inferInstanceAs (Testable N8))).app (plot_proof _)).app (plot_proof _)).app ?_
 refine plot_fun λD j _ hw => ?_
 refine (((((legal_ravg D).app (legal_auto mF D)).app
  (plot_proof λ _=>inferInstanceAs (Testable mF))).app (plot_proof _)).app (plot_proof _)).app ?_
 refine plot_fun λB k _ hb => ?_
 have m:=(((qE.map HN).reindex j).app hw).reindex k
 have l:=m.app hb
 have z:=(((HY.app HN).reindex j).app hw).reindex k
 have r:=(((legal_d2.map ((HV.reindex j).reindex k)).app (legal_auto World B)).app
  (plot_proof λ _=>inferInstanceAs (Testable World))).app (plot_proof λ _=>inferInstanceAs (Nonempty World))
 exact (r.app (z.app ((legal_union.map ((HS.reindex j).reindex k)).app l))).app
  (z.app ((legal_union.map ((HT.reindex j).reindex k)).app l))
lemma zK2 {I:NSA.Obj.{0}} (a b c:HFinset I):a ∪ b ∪ c=a ∪ (b ∪ c) :=
 HFinset.ext (by simp [or_assoc])
namespace Good
variable {f:File} {X:Vertex->V.Flag} {r:G.R} {Y:Run V}
variable (h:Good f X r Y)
include h
lemma bill_nn (i w C S T L R):0<=bill Y i w C S T L R:=by
 have ly:Legal Y:=h.legal
 exact gap_nn (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _)
lemma steps (i:Time) (w S T C) :
  let t:=hval i
  let L:=left t (w i)
  let R:=rhs t (w i)
  let d s z:=d2 (Y s w (S ∪ z)) (Y s w (T ∪ z))
  d (t+1) C<=(d t (C ∪ L)+d t (C ∪ R))/2 - bill Y i w C S T L R/4+4*fee r:=by
 have ly:Legal Y:=h.legal
 have st:=h.step (hval i) (by (refine (ask (ad (ad Pin21.start rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt) w
 simp_rw [show peek (hval i) w=w i from by
  refine (ask (ad (ad (ad (ad (ad Pin21.start Pair) rounds) i) w) (Classical.ofNonempty:Pair)) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,J⟩,n⟩,i⟩,w⟩,p⟩
  exact dif_pos i.isLt] at st
 dsimp only
 simp only [← zK2]
 exact gap_step h.charge.dim (h.unit _ _ _) (h.unit _ _ _) (st _) (st _)
  (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _) (h.leg _ _ _)
def toll (Y:Run V) (i:Time) (S T:Mask) (w) (b) (p) :=
 bill Y i w (U1 (hval i+1) w b) S T (left (hval i) p) (rhs (hval i) p)
omit h in
set_option synthInstance.maxSize 2048 in
lemma legal_toll:Legal (@toll G κ C):=by
 refine legal_fun λ _ _ hV =>
  plot_fun λ _ u1 _ hY =>
  plot_fun λ _ u2 _ hI =>
  plot_fun λ _ u3 _ hS =>
  plot_fun λ _ u4 _ hT =>
  plot_fun λ _ u5 _ hW =>
  plot_fun λ _ u6 _ hB =>
  plot_fun λQ u7 _ hP => ?_
 have HV:=(((((((hV.reindex u1).reindex u2).reindex u3).reindex u4).reindex u5).reindex u6).reindex u7)
 have HY:=((((((hY.reindex u2).reindex u3).reindex u4).reindex u5).reindex u6).reindex u7)
 have HI:=(((((hI.reindex u3).reindex u4).reindex u5).reindex u6).reindex u7)
 have HS:=((((hS.reindex u4).reindex u5).reindex u6).reindex u7)
 have HT:=(((hT.reindex u5).reindex u6).reindex u7)
 have HW:=((hW.reindex u6).reindex u7)
 have HB:=(hB.reindex u7)
 have HP:=hP
 have j:=Of.map HI
 have k:=Lift.plot_map₂ (λa b:ℕ=>a+b) j (legal_auto 1 Q)
 have m:=((qE.map k).app HW).app HB
 exact (((((((legal_bill.map HV).app HY).app HI).app HW).app m).app HS).app HT).app
   ((legal_left.map j).app HP) |>.app ((Jg.map j).app HP)
set_option synthInstance.maxSize 2048 in
lemma EO (i S T):Legal (toll Y i S T) :=
 ((((legal_toll.app (legal_auto V)).app h.legal).app (legal_auto i)).app (legal_auto S)).app (legal_auto T)
lemma JU (i S T):Legal (λw b=>toll Y i S T w b (w i)) :=
 legal_fun λ _ _ hw=>plot_fun λQ u _ hb =>
  (((h.EO i S T).map (hw.reindex u)).app hb).app
   ((AO.map (hw.reindex u)).app (legal_auto i Q))
lemma fresh (i S T) :
  ravg (λw=>ravg (λb=>toll Y i S T w b (w i))) =
   ravg (λw=>ravg (λb=>ravg (toll Y i S T w b))):=by
 have ly:Legal Y:=h.legal
 rw [ravg_put i _ (curAvgLeg (h.JU i S T))]
 congr 1;funext w
 rw [ravg_swap _ (legal_fun λ _ _ hp=>(h.JU i S T).map ((qLx w i).map hp))]
 have hold p:Y (hval i) (put w i p)=Y (hval i) w:=by
  rw [← h.wipe]
  rw [show Current.wipe (hval i) (put w i p)=Current.wipe (hval i) w from ?_,h.wipe]
  refine (ask (ad (ad (ad (ad (ad (ad Pin21.start Pair) rounds) i) w) p) (Classical.ofNonempty:Pair)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,i⟩,w⟩,p⟩,e⟩
  funext j;by_cases k:j=i <;> simp [k]
 unfold toll bill
 simp only [put_here,zqW,hold]
omit h in
lemma Oc:Legal (λx y:World->V.Flag=>d2 x y) :=
 (((legal_d2.app (legal_auto V)).app (legal_auto World)).app
  (λ _=>plot_proof λ _=>inferInstanceAs (Testable World))).app (λ _=>plot_proof _)
lemma Eg (t S T):Legal (λw C =>
  d2 (Y t w (S ∪ C)) (Y t w (T ∪ C))):=by
 refine legal_fun λ _ _ hw=>plot_fun λQ u _ hc => ?_
 have z:=(h.legal.map (legal_auto t Q)).app (hw.reindex u)
 exact (Oc.map (z.app ((legal_union.map (legal_auto S Q)).app hc))).app
  (z.app ((legal_union.map (legal_auto T Q)).app hc))
lemma wG (t S T):Legal (λw b =>
  d2 (Y t w (S ∪ U1 t w b)) (Y t w (T ∪ U1 t w b))) :=
 legal_fun λ _ _ hw=>plot_fun λQ u _ hb =>
  ((h.Eg t S T).map (hw.reindex u)).app
   (((qE.map (legal_auto t Q)).app (hw.reindex u)).app hb)
lemma drift (i:Time) (S T) :
  weight Y (hval i+1) S T<=weight Y (hval i) S T -
   ravg (λw=>ravg (λb=>ravg (toll Y i S T w b)))/4+4*fee r:=by
 have ly:Legal Y:=h.legal
 rw [← h.fresh]
 unfold weight
 refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (h.wG (hval i+1) S T))) (Sums.add _ (Sums.sub _ (Sums.self _ _ (curAvgLeg (h.wG (hval i) S T))) (Sums.div _ _ (Sums.self _ _ (curAvgLeg (h.JU i S T))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro w
 rw [qVE i w (λC=>d2 (Y (hval i) w (S ∪ C)) (Y (hval i) w (T ∪ C))) ((h.Eg _ S T).app (legal_auto w))]
 have ld:=(h.Eg (hval i) S T).app (legal_auto w)
 have lx:Legal (λb=>(d2 (Y (hval i) w (S ∪ (U1 (hval i+1) w b ∪ left (hval i) (w i))))
   (Y (hval i) w (T ∪ (U1 (hval i+1) w b ∪ left (hval i) (w i)))) +
  d2 (Y (hval i) w (S ∪ (U1 (hval i+1) w b ∪ rhs (hval i) (w i))))
   (Y (hval i) w (T ∪ (U1 (hval i+1) w b ∪ rhs (hval i) (w i)))))/2):=by
  refine legal_fun λQ _ hb => ?_
  have r:=((qE.map (legal_auto (hval i+1) Q)).app (legal_auto w Q)).app hb
  have k:=(Scale.legal_add.map (ld.map ((legal_union.map r).app (legal_auto (left (hval i) (w i)) Q)))).app
   (ld.map ((legal_union.map r).app (legal_auto (rhs (hval i) (w i)) Q)))
  simp only [div_eq_mul_inv]
  exact (Scale.legal_mul.map k).app (legal_auto _ Q)
 refine Sums.pointwise _ _ false (Sums.self _ _ ((h.wG (hval i+1) S T).app (legal_auto w))) (Sums.add _ (Sums.sub _ (Sums.self _ _ (lx)) (Sums.div _ _ (Sums.self _ _ ((h.JU i S T).app (legal_auto w))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro b
 exact h.steps i w S T _
lemma xj {t} (m:t<=rounds) (w) (S T C:Mask) {D:Mask}
  (l:S ⊆ D) (k:T ⊆ D) :
  d2 (Y t w (S ∪ C)) (Y t w (T ∪ C)) ≤
   12*dust r+32*(cap G D*(2^80*r)):=by
 have ly:Legal Y:=h.legal
 apply (via _ (Y t w C) _ (h.leg t w (S ∪ C)) (h.leg t w C) (h.leg t w (T ∪ C))).trans
 rw [d2_sym (Y t w (S ∪ C))]
 have b {A:Mask} (u:A ⊆ D) :
   d2 (Y t w C) (Y t w (A ∪ C))<=3*dust r+8*(cap G D*(2^80*r)):=by
  apply (h.qYY m w (show C ⊆ A ∪ C from λ _ j=>HFinset.mem_union.mpr (.inr j))).trans
  have c:HFinset.card ((A ∪ C) \ C)<=HFinset.card D:=by
   (revert u;refine (ask (ad (ad (ad (ad Pin21.start cols) A) D) C) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,A⟩,D⟩,C⟩ u)
   apply Finset.card_le_card;intro;simp;tauto
  have rp:=h.charge.pos
  gcongr
  exact Xv h.K3 c
 linarith only [b l,b k]
lemma diam {t} (m:t<=rounds) (w S T) :
  d2 (Y t w S) (Y t w T)<=(G.res cols)^2*r:=by
 let D:=HFinset.univ Col
 have e:=h.xj m w S T ∅ (D:=D)
  (λ _ _=>HFinset.mem_univ _) (λ _ _=>HFinset.mem_univ _)
 have emp (S:Mask):S ∪ ∅ = S:=by (refine (ask (ad (ad Pin21.start cols) S) _).use ?_;rintro ⟨⟨_,cap0⟩,S⟩);ext;simp
 rw [emp,emp] at e
 refine e.trans ?_
 have p:=h.charge.pos
 have u:=h.K3
 have b:=mul_le_mul_of_nonneg_right (qW u (UO D) le_rfl) (show 0<=2^80*r by positivity)
 have c:=mul_le_mul_of_nonneg_right (qMr u) (show 0<=G.res cols*r from (mul_pos (VD u) p).le)
 unfold cap
 linarith only [WF u p,b,c,mul_le_mul_of_nonneg_right (colsHigh u) p.le,p]
def rI (Y:Run V) (i S T) :=
 ravg (λw=>ravg (λb=>ravg (toll Y i S T w b)))
omit h in
private lemma Nf {I:NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I] :
  Legal (λf:I->G.R=>ravg f) :=
 legal_fun λQ _ hf=>(((((legal_ravg Q).app (legal_auto I Q)).app
  (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app (plot_proof _)).app hf
set_option synthInstance.maxSize 2048 in
lemma YZ (S T):Legal (λi=>rI Y i S T):=by
 refine legal_fun λQ _ hi => ?_
 have f:=((((legal_toll Q).app (legal_auto V Q)).app (h.legal Q)).app hi).app
  (legal_auto S Q) |>.app (legal_auto T Q)
 exact (Nf (I:=N8)).map (plot_fun λ _ v _ hw =>
  (Nf (I:=mF)).map (plot_fun λ _ b _ hp =>
   (Nf (I:=Pair)).map ((((f.reindex v).app hw).reindex b).app hp)))
lemma qv2 {S T} (s:S ⊆ deck) (t:T ⊆ deck) :
  ravg (λi=>rI Y i S T)<=r/G.res Current.base^45:=by
 have ly:Legal Y:=h.legal
 have u:=h.K3
 have:Breeze G:=⟨u⟩
 have:=lift_small G Time
 let d t:=weight Y t S T
 have ld:Legal d:=by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weight J) (legal_auto V J)) (ly J)) ‹Plot x›) (legal_auto S J)) (legal_auto T J)
 have rp:=h.charge.pos
 have start:d 0<=G.res Current.base^4*r:=by
  unfold d weight;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (h.wG 0 S T))) (Display.probability _ _ _ rfl) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Sums.self _ _ ((h.wG 0 S T).app (legal_auto w))) (Display.probability _ _ _ rfl) True.intro ?_;intro b
  apply (h.xj (by (refine (ask (ad Pin21.start rounds) _).use ?_;rintro ⟨_,cap0⟩);omega) w _ _ _ s t).trans
  rw [cap,aN,qHK u]
  have j:=mul_le_mul_of_nonneg_right (uG u)
   (show 0<=G.res base^3*r from mul_nonneg (pow_nonneg (LC u).le _) rp.le)
  linarith only [j,WF u rp,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) (KC u)) rp.le,rp]
 have last:0<=d rounds:=by
  unfold d weight;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (curAvgLeg (h.wG rounds S T))) True.intro ?_;intro w;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ ((h.wG rounds S T).app (legal_auto w))) True.intro ?_;intro;exact d2_nn (h.leg _ _ _) (h.leg _ _ _)
 have p:0<G.res (hcard Time):=by rw [zId,Me u];exact pow_pos (LC u) _
 rw [← mul_le_mul_iff_right₀ p,flatten _ (h.YZ S T)]
 suffices Scale.sum (λi=>rI Y i S T)<=G.res (hcard Time)*(16*fee r) -
   4*(d rounds - d 0) by
  refine this.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub last start)
   (by norm_num:(0:G.R)<=4)) _).trans ?_)
  have c:=LC u
  have z:G.res base^50*(r/G.res base^45)=G.res base^5*r:=by field_simp
  have j:=mul_le_mul_of_nonneg_right (uG u)
   (show 0<=G.res base^4*r by positivity)
  have l:=Kd u rp (le_refl rounds)
  rw [zId,Me u,z]
  rw [Me u] at l
  linarith only [l,j,WF u rp,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) (KC u)) rp.le,rp]
 rw [← Scale.sum_const, <- ld.sum_step]
 refine Sums.pointwise _ _ false (Sums.self _ _ (h.YZ S T)) (Sums.sub _ (Sums.self _ _ (legalK _)) (Sums.mul_left _ _ (Sums.self _ _ (legal_fun λQ _ hi =>
   have j:=legal_hval.map hi
   (Scale.legal_sub.map (ld.map (Lift.plot_map₂ (λx y:ℕ=>x+y) j (legal_auto 1 Q)))).app (ld.map j))))) True.intro ?_;intro i
 unfold rI d
 linarith only [h.drift i S T]
end Good
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
namespace Core
open Finset
lemma shift {U:Type} [Finite U] (A B L R:Finset U)
    (ab:∀ i,i∈A->i∉B) (lr:∀ i,i∈L->i∉R)
    (al:A.card=L.card) (br:B.card=R.card) :
    ∃ p:Equiv.Perm U,A.map p.toEmbedding=L/\B.map p.toEmbedding=R ∧
      (∀ i,i∉A->i∉B->i∉L->i∉R->p i=i):=by
  classical
  let a:A ≃ L:=Fintype.equivOfCardEq (by simpa)
  let b:B ≃ R:=Fintype.equivOfCardEq (by simpa)
  let f i:=if m:i∈A then (a ⟨i,m⟩).val
    else if n:i∈B then (b ⟨i,n⟩).val else i
  obtain ⟨p,k⟩:=extend (λi=>i∈A\/i∈B\/(i∉L/\i∉R)) f (by
    intro i j hi hj
    have x (i:A):=(a i).property
    have y (i:B):=(b i).property
    unfold f
    split_ifs <;> intro e
    all_goals
      first
      | exact congr_arg Subtype.val (a.injective (Subtype.ext e))
      | exact congr_arg Subtype.val (b.injective (Subtype.ext e))
      | grind)
  refine ⟨p,eq_of_subset_of_card_le ?_ (by simp [al]),
    eq_of_subset_of_card_le ?_ (by simp [br]), ?_⟩
  · intro i m;obtain ⟨j,n,rfl⟩:=mem_map.mp m
    simp [k j (.inl n),f,n]
  · intro i m;obtain ⟨j,n,rfl⟩:=mem_map.mp m
    have e:j∉A:=λm=>ab j m n
    simp [k j (.inr (.inl n)),f,n,e]
  · intro i n s l r;rw [k i (.inr (.inr ⟨l,r⟩))];simp [f,n,s]
end Core
def apart (A B:Mask):=∀ i,i∈A->i∉B
private def jL {n:ℕ} (A B L R:Finset (Fin n)) (p:Equiv.Perm (Fin n)) :=
 A.map p.toEmbedding=L/\B.map p.toEmbedding=R ∧
 ∀ i,i∉A->i∉B->i∉L->i∉R->p i=i
private def Ao {n:ℕ} (A B L R:Finset (Fin n)):Equiv.Perm (Fin n):=by
 classical
 exact if h:∃ p,jL A B L R p then h.choose else 1
private lemma Kb {n:ℕ} (A B L R:Finset (Fin n))
  (ab:∀ i,i∈A->i∉B) (lr:∀ i,i∈L->i∉R)
  (al:A.card=L.card) (br:B.card=R.card) :
  jL A B L R (Ao A B L R):=by
 have h:∃ p,jL A B L R p:=Core.shift A B L R ab lr al br
 rw [Ao,dif_pos h];exact h.choose_spec
private def zx3 (A B L R:Mask):HPerm Col :=
 (by refine (im (ad (ad (ad (ad (ad Pin21.start cols) A) B) L) R) _).pick ?_
     exact λρ=>Ao ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
lemma shift (A B L R:Mask) (ab:apart A B) (lr:apart L R)
   (al:HFinset.card A=HFinset.card L)
   (br:HFinset.card B=HFinset.card R) :
   ∃ p,himage p A=L/\himage p B=R ∧
    ∀ i,i∉A->i∉B->i∉L->i∉R->p i=i:=by
 unfold apart at *
 refine ⟨zx3 A B L R,?_,?_,?_⟩
 · revert ab lr al br
   refine (ask (ad (ad (ad (ad (ad Pin21.start cols) A) B) L) R) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,n⟩,A⟩,B⟩,L⟩,R⟩ ab lr al br
   exact (Kb A B L R ab lr al br).1
 · revert ab lr al br
   refine (ask (ad (ad (ad (ad (ad Pin21.start cols) A) B) L) R) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,n⟩,A⟩,B⟩,L⟩,R⟩ ab lr al br
   exact (Kb A B L R ab lr al br).2.1
 · intro i;revert ab lr al br
   refine (ask (ad (ad (ad (ad (ad (ad Pin21.start cols) A) B) L) R) i) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,n⟩,A⟩,B⟩,L⟩,R⟩,i⟩ ab lr al br
   exact (Kb A B L R ab lr al br).2.2 i
structure Shape (S T A B:Mask):Prop where
 s:S ⊆ deck
 t:T ⊆ deck
 a:A ⊆ deck
 b:B ⊆ deck
 ab:apart A B
 clearS:∀ i∈S,i∉A/\i∉B
 clearT:∀ i∈T,i∉A/\i∉B
lemma Shape.shift {S T A B} (e:Shape S T A B) (i:Time) (w b) :
  let C:=U1 (hval i+1) w b
  ∃ p:HPerm Col,(∀ j,j∈past (hval i)->p j=j) ∧
  himage p (S ∪ C)=S ∪ C/\himage p (T ∪ C)=T ∪ C ∧
  ∃ k,himage p A=left (hval i) k/\himage p B=rhs (hval i) k:=by
 intro C
 let n:=hval i
 have l:n<rounds:=by unfold n;(refine (ask (ad (ad Pin21.start rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt
 have nl:n+1<=rounds:=by (revert l;refine (ask (ad (ad Pin21.start rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩ l);omega
 have size (D:Mask) (d:D ⊆ deck):∃ j:Size,HFinset.card D=hval j:=by
  have v:=aN
  (revert d v;refine (ask (ad (ad (ad (ad Pin21.start cols) D) deck) short) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,D⟩,cap2⟩,cap4⟩ d v)
  change cap2.card=cap4 at v
  exact ⟨⟨_,(Finset.card_le_card d).trans_lt (show cap2.card<cap4+1 from Nat.lt_succ_of_le v.le)⟩,rfl⟩
 obtain ⟨s,sa⟩:=size _ e.a
 obtain ⟨r,rb⟩:=size _ e.b
 let k:=ipair s r
 obtain ⟨p,a,g,f⟩:=Kayak.shift A B _ _ e.ab (blocks n k).2.2
  (by rw [(Zu l k).1];simpa [k]) (by rw [(Zu l k).2];simpa [k])
 have fixed j (na:j∉A) (nb:j∉B)
   (np:j∉past (n+1) \ past n):p j=j :=
  f j na nb (λm=>np ((blocks n k).1 m)) (λm=>np ((blocks n k).2.1 m))
 have imm (D:Mask) (d:D ⊆ deck) (c:∀ j∈D,j∉A/\j∉B) :
   himage p (D ∪ C)=D ∪ C:=by
  have x:∀ j∈D ∪ C,p j=j:=by
   intro j m
   rcases HFinset.mem_union.mp m with u|u
   · exact fixed j (c j u).1 (c j u).2 (λh=>RF (d u) _ (HFinset.mem_sdiff.mp h).1)
   · obtain ⟨v,z⟩:=DS nl u
     exact fixed j (λh=>v (e.a h)) (λh=>v (e.b h))
      (λh=>z (HFinset.mem_sdiff.mp h).1)
  exact qLo _ _ x
 exact ⟨p,λj h=>fixed j (λm=>RF (e.a m) _ h)
  (λm=>RF (e.b m) _ h) (λm=>(HFinset.mem_sdiff.mp m).2 h),
  imm S e.s e.clearS,imm T e.t e.clearT,k,a,g⟩
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
namespace Good
variable {f:File} {X:Vertex->V.Flag} {r:G.R} {Y:Run V}
variable (h:Good f X r Y)
include h
lemma qqi (i:Time) (w) (p:HPerm Col)
    (fix:∀ j,j∈past (hval i)->p j=j)
    (S T) :
    let y:=Y (hval i) w
    |d2 (y S) (y T) - d2 (y (himage p S)) (y (himage p T))| <= r/G.res cols:=by
  have m:hval i<=rounds:=by (refine (ask (ad (ad Pin21.start rounds) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact i.isLt.le
  intro y
  let q:=act (ren p)
  let z U:=y (himage p U)
  have ly:Legal Y:=h.legal
  have u:=h.K3
  have via:=via_soft (pow_pos (VD u) 4) (y S) (y T)
    (λj=>z S (q j)) (λj=>z T (q j))
    (h.leg _ w S) (h.leg _ w T)
    (legal_fun λQ _ hi=>(h.leg _ w (himage p S)).map ((permAt.map (legal_auto q Q)).app hi))
    (legal_fun λQ _ hi=>(h.leg _ w (himage p T)).map ((permAt.map (legal_auto q Q)).app hi))
  rw [compose _ _ _ (h.leg _ w _) (h.leg _ w _)] at via
  refine via.trans (le_trans
    (add_le_add
      (div_le_div_of_nonneg_right
        (add_le_add (h.diam m w S T) (h.diam m w (himage p S) (himage p T)))
        (by positivity))
      (mul_le_mul_of_nonneg_left
        (add_le_add (h.GW m w S p fix) (h.GW m w T p fix)) (by positivity))) ?_)
  have v:=VD u
  have p:=h.charge.pos
  unfold dust
  have a:2*G.res cols^2+6<=G.res cols^3:=by
    have c:=mul_le_mul_of_nonneg_right (colsHigh u) (sq_nonneg (G.res cols))
    have b:(1:G.R)<=G.res cols^2:=one_le_pow₀ (by linarith only [colsHigh u])
    linarith only [c,b]
  calc
    _=(2*G.res cols^2+6)*(r/G.res cols^4):=by field_simp;ring
    _<=G.res cols^3*(r/G.res cols^4):=mul_le_mul_of_nonneg_right a (by positivity)
    _=_:=by field_simp
lemma qEt (i:Time) (w) (p:HPerm Col)
  (fix:∀ j,j∈past (hval i)->p j=j)
  (a b c d) :
  let y:=Y (hval i) w
  let z U:=y (himage p U)
  gap (y a) (y b) (y c) (y d)<=gap (z a) (z b) (z c) (z d)+6*(r/G.res cols):=by
 have k S T:=abs_le.mp (h.qqi i w p fix S T)
 dsimp only;unfold gap
 linarith only [k a b,k b c,k c d,k d a,k a c,k b d]
omit h in
lemma mO {U:NSA.Obj.{0}} (p:HPerm U) (a b) :
  himage p (a ∪ b)=himage p a ∪ himage p b:=by
 (refine (ask (ad (ad (ad (ad Pin21.start U) p) a) b) _).use ?_;rintro ⟨⟨⟨⟨_,U⟩,p⟩,a⟩,b⟩);ext;simp
lemma collect {S T A B} (e:Shape S T A B) (i:Time) (w b) :
  bill Y i w (U1 (hval i+1) w b) S T A B ≤
   G.res (hcard Pair)*ravg (toll Y i S T w b)+6*(r/G.res cols):=by
 let C:=U1 (hval i+1) w b
 obtain ⟨p,fix,s,t,k,a,d⟩:=e.shift i w b
 have g:=h.qEt i w p fix (S ∪ C ∪ A) (T ∪ C ∪ A) (T ∪ C ∪ B) (S ∪ C ∪ B)
 dsimp only at g
 rw [mO,mO p (T ∪ C),mO p (T ∪ C),
  mO p (S ∪ C),s,t,a,d] at g
 have ly:Legal Y:=h.legal
 have:Breeze G:=⟨h.K3⟩
 have:=lift_small G Pair
 rw [flatten _ (((h.EO i S T).app (legal_auto w)).app (legal_auto b))]
 exact g.trans (add_le_add_left
  (Scale.single_le_sum (f:=toll Y i S T w b) (((h.EO i S T).app (legal_auto w)).app (legal_auto b)) (λ _=>h.bill_nn ..) k) _)
omit h in
lemma H7 {A B C:NSA.Obj.{0}} [Testable B] [Nonempty B] [HFinite B]
  [Testable C] [Nonempty C] [HFinite C] {g:A->B->C->G.R} (l:Legal g) :
  Legal (λa b=>ravg (g a b)):=by
 refine legal_fun λ _ _ ha=>plot_fun λP u _ hb => ?_
 exact (((((legal_ravg P).app (legal_auto C P)).app
  (plot_proof λ _ => ‹Testable C›)).app (plot_proof _)).app (plot_proof _)).app
  ((l.map (ha.reindex u)).app hb)
set_option synthInstance.maxSize 2048 in
lemma qpj {S T A B} (e:Shape S T A B) :
    ravg (λi=>ravg λw=>ravg λb =>
      bill Y i w (U1 (hval i+1) w b) S T A B)<=r/G.res Current.base^38:=by
  have ly:Legal Y:=h.legal
  have k:=h.qv2 e.s e.t
  refine le_trans (b:=G.res (hcard Pair)*ravg (λi=>rI Y i S T)+6*(r/G.res cols)) ?_ ?_
  · have la:Legal (λi:Time=>λw b =>
       bill Y i w (U1 (hval i+1) w b) S T A B):=by
      refine legal_fun λ _ _ hi=>plot_fun λ _ u _ hw=>plot_fun λQ v _ hb => ?_
      have j:=(hi.reindex u).reindex v
      have m:=Lift.plot_map₂ (λa b:ℕ=>a+b) (legal_hval.map j) (legal_auto 1 Q)
      have x:=((qE.map m).app (hw.reindex v)).app hb
      exact ((((((((legal_bill.map (legal_auto V Q)).app (ly Q)).app j).app (hw.reindex v)).app
        x).app (legal_auto S Q)).app (legal_auto T Q)).app (legal_auto A Q)).app (legal_auto B Q)
    unfold rI;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (H7 la))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (h.YZ S T))) (Display.probability _ _ _ rfl)) True.intro ?_;intro i
    refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (la.app (legal_auto i)))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (curAvgLeg (H7 (h.EO i S T))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro w
    refine Sums.pointwise _ _ false (Sums.self _ _ ((la.app (legal_auto i)).app (legal_auto w))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (curAvgLeg ((h.EO i S T).app (legal_auto w))))) (Display.probability _ _ _ rfl)) True.intro ?_;intro;exact h.collect e ..
  · have u:=h.K3
    have r':=h.charge.pos
    have z:=LC u
    have m:G.Mod short:=zyj.mono u
    have a:G.res (hcard Pair)=(G.res base^3+1)^2:=by
      rw [zcn,Scale.res_pow (m.add G.mod_one),Scale.res_add m G.mod_one,Scale.res_one,qHK u]
    refine (add_le_add (mul_le_mul_of_nonneg_left k (by rw [a];exact sq_nonneg _)) le_rfl).trans ?_
    rw [a,fU u]
    have c:(G.res base^3+1)^2<=4*G.res base^6:=by
      calc
        _<=(2*G.res base^3)^2:=pow_le_pow_left₀ (by positivity)
          (by linarith only [one_le_pow₀ (n:=3) (KC u)]) _
        _=_:=by ring
    have b:=div_le_div_of_nonneg_left r'.le (pow_pos z 39)
      (pow_le_pow_right₀ (KC u) (show 39<=100 by decide))
    calc
      _<=4*G.res base^6*(r/G.res base^45)+6*(r/G.res base^39) :=
        (add_le_add (mul_le_mul_of_nonneg_right c (by positivity)) (mul_le_mul_of_nonneg_left b (by norm_num)))
      _=10*(r/G.res base^39):=by field_simp;ring
      _<=G.res base*(r/G.res base^39):=mul_le_mul_of_nonneg_right
        ((by norm_num:(10:G.R)<=2^128).trans (uG u)) (by positivity)
      _=_:=by field_simp
end Good
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits Square NSA ScaleSeq OAI.NumberTheory.EllipticRank.Casting
abbrev field (d:Script):StationField:={ K:=d.K }
abbrev nf (d:Script):NF:=std (field d)
abbrev lanes (d:Script) (h:Hall):=(ProdObj h.I d.S)
abbrev two:Nat.Primes:=⟨2,Nat.prime_two⟩
instance (d:Script) (h:Hall):Nonempty (lanes d h):=⟨ipair (Classical.choice h.ne) (Classical.choice d.ne)⟩
abbrev data (κ:ℝ) (d:Script) (h:Hall)
  (kit:(nf d).kits) (primes:HFinset hPrimes):StageData where
 k:=nf d
 kit:=kit
 K0:=std κ
 n:=d.n
 bar:=StageSize.R.v
 L:=lanes d h
 primes:=primes
 q:=std two
structure Setup where
 κ:ℝ
 d:Script
 h:Hall
 invites:Invites d
 big:10^12<=κ
 kit:(nf d).kits
 primes:HFinset hPrimes
 limits:StageLimits (data κ d h kit primes)
 has (p:Nat.Primes):std p∈primes
abbrev Setup.stage (u:Setup):Soundstage:=⟨_,u.limits⟩
abbrev Setup.params (u:Setup):Params:=u.stage.finish
def fin (d:Script) (p:Nat.Primes) (v:FinEmb d.K p):(nf d).fin (std p) :=
 (by refine (imB1 start _).pick ?_;exact (λρ=>v))
end OAI.NumberTheory.RFS.Init
open OAI.NumberTheory.RankCircuits NSA Pas Classical
namespace OAI.NumberTheory.RFS.Op
variable {S:Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
variable (g:(Arr S (fixed G)))
set_option maxHeartbeats 425000 in
private lemma qo2 {T:Type} [Fintype T] [DecidableEq T]
  (g:T->G) (B:Matrix T T (MonoidAlgebra K G)) (i j:T) (h:G) :
  ((Matrix.diagonal (λa=>MonoidAlgebra.single (g a) (1:K))*B) i j).coeff h =
   (B i j).coeff ((g i)⁻¹*h):=by
 rw [Matrix.diagonal_mul,MonoidAlgebra.coeff_single_mul_apply,one_mul]
set_option maxHeartbeats 425000 in
lemma GS (B:Op S K G) (i j:S) (h:Hy G) :
  (control g*B).coeff i j h=B.coeff i j ((g i)⁻¹*h):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) g) B) i) j) h) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,cap1⟩,cap2⟩,g⟩,B⟩,i⟩,j⟩,h⟩;letI:=cap1;letI:=cap2)
 exact qo2 g B i j h
private lemma qo4 {T:Type} [Fintype T] [DecidableEq T]
  (g:T->G) (B:Matrix T T (MonoidAlgebra K G)) (i j:T) (h:G) :
  ((B*Matrix.diagonal (λa=>MonoidAlgebra.single (g a) (1:K))) i j).coeff h =
   (B i j).coeff (h*(g j)⁻¹):=by
 rw [Matrix.mul_diagonal,MonoidAlgebra.coeff_mul_single_apply,mul_one]
set_option maxHeartbeats 425000 in
lemma Cb (B:Op S K G) (i j:S) (h:Hy G) :
  (B*control g).coeff i j h=B.coeff i j (h*(g j)⁻¹):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) B) (idxDec (I:=S))) g) i) j) h) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,cap1⟩,B⟩,cap3⟩,g⟩,i⟩,j⟩,h⟩;letI:=cap1;letI:=cap3)
 exact qo4 g B i j h
lemma Ox (i j:S) (h:Hy G) :
  (control g:Op S K G).coeff i j h=if i=j/\g i=h then 1 else 0:=by
 rw [← mul_one (control g),GS,coeff_one,eq_inv_mul_iff_mul_eq,mul_one]
lemma Ru:(control g:Op S K G).Binary:=by
 intro i j h
 rw [Ox]
 split <;> simp
lemma qqc [NumberField K] (n:(fixed ℕ)) :
 (control g:Op S K G).cost n=0:=(Ru g).cost _
private lemma zFn {T:Type} [DecidableEq T] (g:T->G) (s:Set G) :
   (∀ (i j:T) (h:G),((Matrix.diagonal (λa=>MonoidAlgebra.single (g a) (1:K))) i j).coeff h≠0->h∈s)
     ↔ ∀ i,g i∈s:=by
 constructor
 · exact λh i=>h i i (g i) (by simp)
 · intro h i j a e
   by_cases m:i=j
   · subst j
     by_cases n:g i=a
     · exact n ▸ h i
     · simp [MonoidAlgebra.coeff_single,n,Ne.symm n] at e
   · simp [Matrix.diagonal_apply,m] at e
open Transfer.Prog in
lemma zFm {s:Set G} :
  (control g:Op S K G).Supported s ↔
  readProp ((ρ:(_:PUnit.{1})×Type)×(ρ.2->G)) (λρ=>∀ (i:ρ.1.2),ρ.2 i∈s)
   (Transfer.Prog.push ((_:Unit)×Type) (λρ=>ρ.2->G) (Arr S (fixed G)) (Transfer.Prog.push Unit (λρ=>Type) (fixed Type) Transfer.Prog.empty S) g):=by
 (refine (askSt (adB1 (adB1 (adB1 start S) (idxDec (I:=S))) g) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,g⟩;letI:=cap1)
 exact zFn (K:=K) g s
lemma TM (g':(Arr S (fixed G))) :
  control g*control g'=(control (by refine (imB1 (adB1 (adB1 (adB1 start S) g) g') _).pick ?_;exact (λρ i=>ρ.1.2 i*ρ.2 i)):Op S K G):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) g) g') _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,cap1⟩,cap2⟩,g⟩,g'⟩;letI:=cap1;letI:=cap2)
 simp [Matrix.diagonal_mul_diagonal,MonoidAlgebra.single_mul_single]
lemma LF (g:G) :
  (control (by refine (imB1 (adB1 start S) _).pick ?_;exact (λρ x=>g)):Op S K G)=(gate g:Op S K G):=by
 (refine (askSt (adB1 (adB1 start S) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨_,S⟩,cap1⟩;letI:=cap1);rfl
lemma qpV (p:IPred S) :
  Commute (control g) (mask p:Op S K G):=by
 apply Op.ext
 intro i j h
 rw [coeff_mask_mul,coeff_mul_mask,Ox]
 by_cases e:i=j
 · subst j;rfl
 simp [e]
lemma IJ {T:Obj.{0}} [HIdx T] (x:HP T S) :
  inflate x (control g)=(control (icomp g (hpGet x)):Op T K G):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start T) S) x) (idxDec (I:=S))) g) (idxDec (I:=T))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,T⟩,S⟩,x⟩,cap3⟩,g⟩,cap5⟩;letI:=cap3;letI:=cap5)
 exact x.vary_diagonal _
set_option maxHeartbeats 495000 in
lemma By :
  control g*(control (by refine (imB1 (adB1 (adB1 start S) g) _).pick ?_;exact (λρ i=>(ρ.2 i)⁻¹)):Op S K G)=(1:Op S K G):=by
 rw [TM, <- gate_one, <- LF]
 congr 1
 (refine (askSt (adB1 (adB1 start S) g) _).use ?_;rintro ⟨⟨_,S⟩,g⟩);simp
set_option maxHeartbeats 495000 in
lemma Ay :
  (control (by refine (imB1 (adB1 (adB1 start S) g) _).pick ?_;exact (λρ i=>(ρ.2 i)⁻¹)):Op S K G)*control g=(1:Op S K G):=by
 rw [TM, <- gate_one, <- LF]
 congr 1
 (refine (askSt (adB1 (adB1 start S) g) _).use ?_;rintro ⟨⟨_,S⟩,g⟩);simp
lemma zK3:IsUnit (control g:Op S K G) :=
 isUnit_iff_exists.mpr ⟨_,By _,Ay _⟩
lemma qKq:Ring.inverse (control g:Op S K G) =
  (control (by refine (imB1 (adB1 (adB1 start S) g) _).pick ?_;exact (λρ i=>(ρ.2 i)⁻¹)):Op S K G) :=
 Ring.inverse_unit (⟨control g,_,By _,Ay _⟩:(Op S K G)ˣ)
end OAI.NumberTheory.RFS.Op
end
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
variable {z:FQ.Input}
open OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits.Flow
open scoped BigOperators
namespace Quote
variable (F:Frame) {a b c:Shape F.g}
private abbrev Sf (k:F.C.Key) (i:(F.C.shape k).Iso a) :=
 (Bundle.single F.C k).turn i
private abbrev Zn (k:F.C.Key) (i:(F.C.shape k).Iso a) :=
 (Bundle.single F.C.tokens (.seed k)).turn i
private lemma qfO (k:F.C.Key) (i:(F.C.shape k).Iso a)
    (y:Bundle F.C b) (test:F.roll.Ω->(a.prod b).Hom c) (w:Oracle.World) :
    Coupon.ask ⟨a,b,y,λ _=>c,test,0⟩ F.C.offer (F.reader.table w) (Zn F k i)
    = 𝔼 t,F.feeMap ((Sf F k i).prod y) (test t) w:=by
  let r:Ctx.Reindex
      ((Zn F k i).ctx.prod (F.C.offer.ctx y.ctx))
      (F.C.offer.ctx ((Sf F k i).prod y).ctx) :=
    ⟨Equiv.refl _,⟨λx j=>(x.1 j,x.2 j),λx=>(λj=>(x j).1,λj=>(x j).2),
      λ _=>rfl,λ _=>rfl⟩,
      by rintro (_ | _) <;> rfl,by rintro (_ | _) x <;> rfl⟩
  unfold Coupon.ask
  refine Finset.expect_congr rfl (λt _ => ?_)
  have hd:=(F.reader.blanket w).reindex r none 0
    (Test.exact 1 (λx j=>test t (x j)))
  rw [Test.exact_pull] at hd
  exact hd
private lemma conc (d:Coupon F.C F.roll) (x:Bundle F.C.tokens d.src)
    (k:F.C.Tok) (B S:ℝ) :
    Convex ℝ {p:F.Table | S<=F.s.L*p.rkey k - 2*F.s.L*d.ask F.C.offer p x - B+F.s.dust}:=by
  intro p hp q hq u v hu hv e
  simp only [Set.mem_ofPred_eq] at *
  rw [show Db.rkey (u•p+v•q) k=u*p.rkey k+v*q.rkey k by rfl,
    show d.ask F.C.offer (u•p+v•q) x=u*d.ask F.C.offer p x+v*d.ask F.C.offer q x by
      simp [Coupon.ask,Db.ent,Finset.expect_add_distrib, <- Finset.mul_expect]]
  linear_combination u*hp+v*hq+(F.s.dust-B-S)*e
private lemma qz4 (x:Bundle F.C a) (f:a.Hom b) (w:Oracle.World) :
  |F.feeMap x f w| <= 1*(F.s.M:ℝ)^20:=by
 apply (F.reader.blanket w).bound none
  ⟨F.C.offer.ctx x.ctx,0,Test.exact 1 (λy j=>f (y j))⟩ (by norm_num)
 exact ⟨by simp,λr hr=>(show r=_ from Finset.mem_singleton.mp hr) ▸ le_rfl⟩
open scoped NNRat in
private lemma affine {I:Type} [Fintype I] [Nonempty I] (f:I->Oracle.Reader)
  {σ:Oracle.Form} {P} (hs:Oracle.Supports σ P) {B r s:ℝ}
  (h:∀ i w, |f i w| <= B)
  (pos:∀ w,P w -> r*(𝔼 i,f i w) <= s) :
  r*(𝔼 i,σ (f i)) <= s:=by
 have t:=hs.positive ((λ _=>s) - r•(𝔼 i,f i)) (|s|+|r| * B)
 have ex:σ (𝔼 i,f i)=𝔼 i,σ (f i) :=
  map_expect (σ.restrictScalars ℚ≥0) _ _
 simpa only [map_sub,hs.const,map_smul,ex,smul_eq_mul,sub_nonneg] using t
  (λw=>by
   rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
   refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
   rw [abs_mul]
   have:=Finset.abs_expect_le Finset.univ (λi=>f i w)
   gcongr
   exact this.trans (Finset.expect_le Finset.univ_nonempty λi _=>h i w))
  (λw hw=>by
   rw [Pi.sub_apply,Pi.smul_apply,Finset.expect_apply,smul_eq_mul]
   exact sub_nonneg.mpr (pos w hw))
variable (y:Bundle F.C b) (test:F.roll.Ω->(a.prod b).Hom c)
def Cert (S:ℝ) (x:Bundle F.C a) (k:Oracle.Ticket):Prop :=
 ∀ σ,Oracle.Supports σ (λw=>w.card<=F.s.M/\k∈w) →
  2*F.s.L*(𝔼 t,σ (F.feeMap (x.prod y) (test t))) ≤
   F.s.L*(F.normOre x+(F.s.M:ℝ)⁻¹) - F.feeOre x+F.s.dust - S
def Posted (S:ℝ) :=
 F.accept ⟨a,b,y,λ _=>c,test,S⟩ ∧
 ∃ x:Bundle F.C a,x.l.size=1 /\ ∃ k,Cert F y test S x k
lemma zif
   (h:RichAt F.extra ⟨a,b,y,λ _=>c,test,0⟩):∃ S,Posted F y test S:=by
 obtain ⟨S,k,i,acc,win⟩:=h
 let x:=Sf F k i
 let d:Coupon F.C F.roll:=⟨a,b,y,λ _=>c,test,0⟩
 let m:F.Menu:=⟨∅,by simp,by simp⟩
 obtain ⟨q,hq⟩:=F.reader.honors (.menu m) trivial
 refine ⟨S,acc,x,?_,q,λσ hs => ?_⟩
 · change Fintype.card Unit=1
   simp
 apply affine _ hs (λi w=>qz4 ..)
 intro w hw
 have extra:F.reader.table w∈convexHull ℝ (F.extra m) :=
   (show Palette.Prices F.extra m _ from hq w hw.1 hw.2).extra
 have cv:=conc F d (Zn F k i) (.seed k) (F.cost (.key k)) S
 have ax {S:Set F.Table} (hs:Convex ℝ S) (he:F.extra m ⊆ S):F.reader.table w∈S :=
   convexHull_min he hs extra
 have t:=ax cv (λp hp=>win m p hp)
 simp only [d,Set.mem_ofPred_eq] at t
 rw [qfO] at t
 have en:F.normOre x=F.rate (.key k):=by
   change ∑ _:Unit,F.rate (.key k)=_
   simp
 have ec:F.feeOre x=F.cost (.key k):=by
   change ∑ _:Unit,F.cost (.key k)=_
   simp
 have le:(F.reader.table w).rkey (.seed k) - F.rate (.key k)<=(F.s.M:ℝ)⁻¹ :=
   (abs_le.mp ((F.reader.blanket w).fresh (.key k))).2
 have:0<=F.s.L:=le_trans (by positivity) F.s.l_le
 rw [en,ec]
 unfold x
 linear_combination t+F.s.L*le
end Quote
end Flux
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits NSA Pas EC Growth
variable {E:Geo} {u:Param}
structure Workshop (D:ActData E u) (s:ℝ) where
 pos:0<s
 port:HP D.S ((ProdObj (Pool u D.n s) (Probe u D.n s)))
namespace Workshop
variable {D:ActData E u} {s:ℝ} (W:Workshop D s)
def pool:=hpSub W.port hpFst
def probe:=hpSub W.port hpSnd
def station (i:u.Index):=hpSub W.pool (Pool.port u D.n s i)
def fl:=hpSub (W.station none) hpSnd
lemma orth:hpOrth W.pool W.probe:=hpFst_orth_snd.inside W.port
lemma vK (i:u.Index):hpOrth (W.station i) W.probe:=W.orth.sub_left _
lemma zbb {i j:u.Index} (h:i≠j):hpOrth (W.station i) (W.station j) :=
 (Pool.zhP u D.n s h).inside W.pool
lemma za8:hpOrth W.fl W.probe:=(W.vK _).sub_left _
def both (i:u.Index):=hpPair (W.station i) W.probe (W.vK i)
lemma Zi {i j:u.Index} (h:i≠j):hpOrth (W.station i) (W.both j) :=
 (W.zbb h).pair (W.vK i) _
lemma za9 (i:Fin u.cap):hpOrth W.fl (W.both (some i)) :=
 (W.Zi (by simp)).sub_left hpSnd
def gauge:Gauge D.script where
 theta:=D.arena.theta
 unit:=D.arena.theta_unit
 arch:=D.arena.theta_arch
 J:=u.k D.n s
 port:=W.probe
 fits:=(u.k_sized D.large W.pos).bdd
lemma nonempty (D:ActData E u) (hs:0<s):Nonempty (Workshop D s) :=
 (D.room.port ((WV _ _ _ D.large hs).prod (u.k_sized D.large hs).small)).map
  λp↦⟨hs,p⟩
variable (J:ArchKit D.arena) {M:Type} (l:Layout u M)
def B9 (β:M->ℤ) (t:u.Γ):D.script.R :=
 Op.inflate (W.station none) (J.torTest (u.lvl none) _ t
  (gates D.arena l (u.lvl_dvd _) β))
def B4 (i:Fin u.cap) (β:M->ℤ):D.script.R :=
 Op.inflate (W.both (some i)) (J.formalTest (u.lvl (some i)) _ _
  (gates D.arena l (u.lvl_dvd _) β))
end Workshop
end Jets
open OAI.NumberTheory.RankCircuits NSA Pas EC
def Layout.safe {u:Param} {M:Type} (l:Layout u M):Subgroup Gate where
  carrier:={g | ∀ x,l.mark (g x)=l.mark x}
  one_mem':=λ _↦rfl
  mul_mem' hg hh x:=(hg _).trans (hh x)
  inv_mem' {g} hg x:=by
    rw [← hg (g⁻¹ x), <- Gate.mul_apply,mul_inv_cancel]
    rfl
def Switch.ID {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
  {A:Arena E u K} {M:Type} (S:Switch A M) {q:Nat.Primes} (w:FinEmb K q):Prop :=
 ∃ i σ τ,IsInertia w (σ*τ⁻¹)/\S.z i σ≠S.z i τ
namespace Jets
section
variable {S A:Obj.{0}} {K:Type} [Field K]
def OnPort (p:HP S A) (X:Op S K Gate):Prop :=
 ∃ C,Op.inflate p C=X
variable [HIdx S]
def TwoWay (n:(fixed ℕ)) (X:Op S K Gate):Prop :=
 IsUnit X/\X.Rat n/\(Ring.inverse X).Rat n
structure Eligible (n:(fixed ℕ)) (safe:Subgroup Gate) (X:Op S K Gate):Prop where
 unit:IsUnit X
 rat:X.Rat n
 supp:X.Supported safe
 inv_supp:(Ring.inverse X).Supported safe
 factor:∃ L C R:Op S K Gate,TwoWay n L/\TwoWay n R ∧
  C.Rat n/\C.Pure/\IsUnit C/\X=L*C*R
def At {q:Nat.Primes} (v:FinEmb K q) (X:Op S K Gate):Prop :=
 X.Local v/\(Ring.inverse X).Local v
def Clears (n:(fixed ℕ)) (c:ℝ) (X:Op S K Gate):Prop :=
 ∃ x:Hy K,x≠0 ∧
  let Y:Op S K Gate:=Op.scalar x
  Y.Good n/\Y.cost n<=c/\(Y*X).Good n/\(Y*X).cost n<=c
def Low (n:(fixed ℕ)) (ε:ℝ) (X:Op S K Gate):Prop :=
 ∃ L F R:Op S K Gate,L.Rat n/\F.Rat n/\R.Rat n ∧
  F.Pure/\F.rank<=ε/\X=L*F*R
structure Plain (n:(fixed ℕ)) (p:HP S A) (X:Op S K Gate):Prop where
 onPort:OnPort p X
 pure:X.Pure
 rat:X.Rat n
 unit:IsUnit X
end
variable {E:Geo} {u:Param} {M:Type}
def perm (D:ActData E u) (l:Layout u M) (σ:D.script.Br):Gate :=
 l.perm (D.arena.action σ).toEquiv
def tiny (u:Param):ℝ :=
 1/u.P^(20*Param.A)
variable {D:ActData E u} {s:ℝ} (W:Workshop D s)
def Tri (X:D.script.R):Prop :=
 ∀ x y g,X.coeff x y g≠0->hval (W.probe x)<=hval (W.probe y)
def Total (X:D.script.R):Prop :=
 ∀ x y g,X.coeff x y g≠0 →
  hval (W.fl y)+hval (W.probe x)<=hval (W.fl x)+hval (W.probe y)
def O9 (X:D.script.R):Prop :=
 ∀ x y g,X.coeff x y g≠0 →
  u.j D.n s none+hval (W.probe x)<=hval (W.fl x)+hval (W.probe y)
structure Side (X:D.script.R):Prop extends Plain D.n W.port X where
 tri:Tri W X
 diag:∀ x y g,X.coeff x y g≠0->W.fl x=W.fl y
variable (J:ArchKit D.arena) (l:Layout u M) (S:Switch D.arena M)
def Step (X Y:D.script.R):Prop :=
 (∃ (i:Fin u.cap), ∃ P Q,Side W P/\Side W Q ∧
  Low D.n (tiny u) (Y - (P*W.B4 J l i (S.β (some i))*Q)*X)) ∨
 (∃ Q:D.script.R,OnPort W.port Q/\Q.Pure/\Q.Rat D.n ∧
  Tri W Q/\Total W Q/\O9 W (Y - Q*X))
structure Close (A B:D.script.R):Prop where
 finalEligible:Eligible D.n l.safe B
 via:∃ X:ℕ->D.script.R,X 0=A/\X (u.cap+1)=B ∧
  (∀ i,Eligible D.n l.safe (X i)/\Tri W (X i)) ∧
  (∀ i,i<=u.cap->Step W J l S (X i) (X (i+1)))
def Cs (B:D.script.Bop) {q:Nat.Primes} (w:FinEmb D.K q):Prop :=
 ∃ X:D.script.Bop,
  (∀ σ,Close W J l S (B σ) (X σ)) ∧
  (∀ σ,At (D.script.emb w σ) (X σ)) ∧
  (¬ S.ID w->X=B) ∧
  ∃ C:ℕ->D.script.Bop,(∀ r,(C r).Local w/\(C r).BlockConst w) ∧
   (∑ r∈Finset.range (Module.finrank ℚ D.K+1),C r*W.gauge.G r)*X=W.gauge.G 0
structure Endpoint (σ:D.script.Br) (t:u.Index->u.Γ) (X:D.script.R):Prop where
 eligible:Eligible D.n l.safe X
 onPool:OnPort W.pool X
 approx:∃ P Q,Plain D.n W.pool P/\Plain D.n W.pool Q ∧
  Low D.n (tiny u)
   (X*Op.gate (perm D l σ)*Op.gate (l.shift (λm ↦ -(∑ i,S.β i m•t i))) -
    P*(Op.gate (l.shift (λm ↦ -(S.β none m•t none))) *
     W.B9 J l (S.β none) (t none))*Q)
def band (n:(fixed ℕ)) (s:ℝ):(fixed ℕ) :=
 hnceil (20*std s*n)
structure Translate (v:FinEmb D.K D.arena.p) (V:D.script.R) :
  Prop extends Plain D.n W.probe V where
 inv_pure:(Ring.inverse V).Pure
 here:At v V
 narrow:∃ Q:D.script.R,Q.Local v/\Q.Pure/\(V - Q).DivAt D.n v (10*s*u.P) ∧
  ∀ x y g,Q.coeff x y g≠0->hval (W.probe x)<=hval (W.probe y)+band D.n s
def Y8 {A:Obj.{0}} {k:(fixed ℕ)} (p:HP A (HFin k)) (h:(fixed ℕ)):IPred A :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 start A) h) k) p) _).pick ?_;exact (λρ x=>ρ.1.1.2<=(ρ.2.get x).val))
def Js (B:D.script.R) (v:FinEmb D.K D.arena.p) (σ:D.script.Br)
  (t:u.Index->u.Γ):Prop :=
 ∃ X Y Z V:D.script.R,
  Endpoint W J l S σ t X/\At v X ∧
  Close W J l S B Y/\At v Y ∧
  Close W J l S X Z/\At v Z ∧
  Translate W v V ∧
  (Op.mask (Y8 W.probe (band D.n s))*(V*Y - Z*V)).DivAt D.n v (10*s*u.P)
structure Specs (B:D.script.Bop):Prop where
 eligible (σ):Eligible D.n l.safe (B σ)
 onPool (σ):OnPort W.pool (B σ)
 clears (σ):Clears D.n (s*u.X^39) (B σ)
 idle:S.z=0 -> ∀ σ,B σ=Op.gate ((perm D l σ)⁻¹)
 ram:∀ q,D.arena.Hot q -> ∀ w:FinEmb D.K q,Cs W J l S B w
 atP (σ) (v:FinEmb D.K D.arena.p):At v (B σ)
 bridge:∀ w σ t,S.Hit w σ t →
  Js W J l S (B σ) (D.script.emb w σ) σ t
structure MatrixKit (D:ActData E u) where
 arch:ArchKit D.arena
 idle (M:Type):∃ S:Switch D.arena M,S.z=0
 switch {s:ℝ} (W:Workshop D s) {M:Type} (l:Layout u M) (S:Switch D.arena M) :
  ∃ B,Specs W arch l S B
end Jets
end OAI.NumberTheory.RFS
end
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.Activation
open OAI.NumberTheory.RankCircuits EC NSA Growth
open Gauge.Ramp Param
variable {E:Geo} {u:Param}
structure Voucher (d:ActData E u) (q:ℚ) where
 w:Jets.Workshop d (scale q)
 N:ℕ
 [pos:NeZero N]
 many:64 ∣ N
 dvd:std N ∣ w.gauge.J
 fine:u.P^(100*A)<=(N:ℝ)*slack d.script
instance rinstaa2a7bda:rankInstanceType (@Voucher.pos) := @Voucher.pos
namespace Voucher
variable (d:ActData E u) (q:ℚ)
lemma sized:Sized d.n (u.k d.n (scale q)) (scale q*u.L^2) :=
 u.k_sized d.large (scale_pos q)
private lemma qMs (x:ℝ):∃ m:ℕ,x<=((64*2^m:ℕ):ℝ):=by
 obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt x (show (1:ℝ)<2 by norm_num)
 refine ⟨m,hm.le.trans ?_⟩
 push_cast
 exact le_mul_of_one_le_left (by positivity) (by norm_num)
set_option maxRecDepth 4096 in
instance:Nonempty (Voucher d q):=by
 let w:=Classical.choice (Jets.Workshop.nonempty d (scale_pos q))
 obtain ⟨m,hm⟩:=qMs (u.P^(100*A)/slack d.script)
 let N:=64*2^m
 have hp:PowTwo (std N):=PowTwo.std
   ⟨6+m,by rw [pow_add];rfl⟩
 have:NeZero N:=⟨by dsimp [N];positivity⟩
 refine ⟨⟨w,N,dvd_mul_right .., ?_, ?_⟩⟩
 · refine hp.dvd (sized d q).dyadic ?_
   change std N<=u.k d.n (scale q)
   suffices h:std (N:ℝ)<=(u.k d.n (scale q):(fixed ℝ)) by
    apply (hnatCast_le (α:=ℝ)).mp
    simpa only [hnatCast_std,std_natCast] using h
   (exact (Much.lt_of_mod (Sized.large (sized d q)) ((trop_std ↑N).1) (trop_hnatCast (u.k d.n (scale q)))).le)
 · rw [← div_le_iff₀ (slack_pos _)]
   exact hm
variable {d q}
def plan (v:Voucher d q):Budget.Plan u d.script q where
 g:=v.w.gauge
 ok:=v.w.gauge.ok
 lo:=(sized d q).lower
 hi:=(sized d q).upper.trans_eq (by rw [std_mul (2:ℝ),std_ofNat];change 2*(hnatCast d.n*_)=hnatCast d.n*_;ring)
 N:=v.N
 many:=v.many
 dvd:=v.dvd
 fine:=v.fine
end Voucher
def qdK {d:ActData E u} (v:∀ q,Voucher d q):Account d where
 bill q:=(v q).plan.bill
 isFee q:=(v q).plan.bill_isFee
 congr {_}:=(v _).plan.bill_congr
 opening hC ho q:=(v q).plan.opening hC ho
end OAI.NumberTheory.RFS.Activation
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits EC NSA Pas
namespace OAI.NumberTheory.RFS.Arch
open Jets
variable {E:Geo} {u:Param}
structure Frame (D:ActData E u) (d:ℕ) where
 point:(Arr D.S (fixed (Grid d)))
 raw:Op D.S D.K Gate
variable {D:ActData E u} {d:ℕ}
namespace Frame
variable (F:Frame D d) (g:Grid d->Gate)
structure Valid (c:ℝ):Prop where
 nonneg:0<=c
 unit:IsUnit F.raw
 pure:F.raw.Pure
 int:F.raw.Integral
 bdd:F.raw.Bdd (D.n*std c)
def gates:(Arr D.S (fixed Gate)):=(by refine (imB1 (adB1 (adB1 start D.toSpectator.1) F.1) _).pick ?_;exact (λρ=>g ∘ ρ.2))
def bend:Op D.S D.K Gate:=Op.control (F.gates g)
def test:=F.bend g⁻¹*F.raw*F.bend g
lemma ZR {s:Set Gate} (h:∀ q,g q∈s) :
  (F.bend g).Supported s:=by
 unfold bend gates
 rw [Op.zFm]
 (refine (askSt (adB1 (adB1 start D.S) F.point) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩)
 exact λ _=>h _
lemma bend_unit:IsUnit (F.bend g):=Op.zK3 _
lemma YR:(F.bend g).cost D.n=0:=Op.qqc ..
lemma nI:Ring.inverse (F.bend g)=F.bend g⁻¹:=by
 rw [bend,Op.qKq,bend]
 congr 1
 unfold gates
 (refine (askSt (adB1 (adB1 start D.S) F.point) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);rfl
lemma Lu (p:IPred D.S):Commute (F.bend g) (Op.mask p) :=
 Op.qpV _ _
lemma Px (x y:D.S) (a:Hy Gate) :
  (F.test g).coeff x y a =
  F.raw.coeff x y ((F.gates g⁻¹ x)⁻¹*(a*(F.gates g y)⁻¹)):=by
 rw [test,bend,bend,Op.Cb,Op.GS]
lemma bend_good [NeZero d]:(F.bend g).Good D.n:=by
 apply (Op.Ru _).good
 exact ⟨_,Set.finite_range g,F.ZR g (Set.mem_range_self (f:=g))⟩
lemma aS [NeZero d]:TwoWay D.n (F.bend g) :=
 ⟨F.bend_unit g,(F.bend_good g).rat,by rw [nI];exact (F.bend_good _).rat⟩
namespace Valid
variable {F} {c:ℝ} (h:F.Valid c)
include h
private lemma aux:F.raw.Good D.n/\F.raw.cost D.n<=c:=by
 apply h.bdd.good h.pure.supp h.int _ h.nonneg
 rw [mul_comm,mul_div_cancel_right₀ _ (Op.cast_pos D.large).ne']
 exact HasSt.of_std _
lemma good:F.raw.Good D.n:=h.aux.1
lemma cost:F.raw.cost D.n<=c:=h.aux.2
lemma zHe {H:Subgroup Gate} {g:Grid d->Gate}
  (hg:∀ q,g q∈H):(F.test g).Supported H:=by
 have hi:(F.bend g⁻¹).Supported H:=F.ZR _ λq=>H.inv_mem (hg q)
 exact (hi.mul_subgroup (h.pure.supported_subgroup H)).mul_subgroup (F.ZR _ hg)
variable [NeZero d]
lemma Vp:(F.test g).Good D.n :=
 ((F.bend_good _).mul h.good).mul (F.bend_good g)
lemma zG9:(F.test g).cost D.n<=c:=by
 refine (((F.bend_good _).mul h.good).cost_mul_le (F.bend_good g)).trans ?_
 rw [YR,add_zero]
 refine ((F.bend_good _).cost_mul_le h.good).trans ?_
 rw [YR,zero_add]
 exact h.cost
lemma eligible {H:Subgroup Gate} {g:Grid d->Gate}
  (hg:∀ q,g q∈H):Eligible D.n H (F.test g) where
 unit:=((F.bend_unit _).mul h.unit).mul (F.bend_unit g)
 rat:=(h.Vp g).rat
 supp:=h.zHe hg
 inv_supp:=(h.zHe hg).inverse
 factor:=⟨_,_,_,F.aS _,F.aS _,h.good.rat,h.pure,h.unit,rfl⟩
end Valid
variable (J:ArchKit D.arena) {j k:(fixed ℕ)}
def SP {S:Obj.{0}} (p:HP S (HCoord d j)):(Arr S (fixed (Grid d))) :=
 (by refine (imB1 (adB1 (adB1 (adB1 start S) j) p) _).pick ?_;exact (λρ i=>((ρ.2.get i).1)))
def tor (p:HP D.S (HCoord d j)) (t:u.Γ):Frame D d where
 point:=SP p
 raw:=Op.inflate p (J.torOp d j t)
def formal (p:HP D.S ((ProdObj (HCoord d j) (HFin k)))):Frame D d where
 point:=SP (hpSub p hpFst)
 raw:=Op.inflate p (J.formalOp d j k)
variable [NeZero d]
set_option maxHeartbeats 510000 in
lemma JJ (p:HP D.S (HCoord d j)) (hp:F.point=SP p) :
  Op.inflate p (twist d j g)=F.bend g:=by
 obtain ⟨q,c⟩:=F
 change q=SP p at hp
 subst q
 rw [bend,gates,twist,Op.IJ]
 congr 1
 (refine (askSt (adB1 (adB1 (adB1 start D.S) j) p) _).use ?_;rintro ⟨⟨⟨_,T⟩,j⟩,p⟩)
 rfl
lemma zJd (p:HP D.S (HCoord d j)) (t:u.Γ) :
  Op.inflate p (J.torTest d j t g)=(tor J p t).test g:=by
 rw [ArchKit.torTest,Op.inflate_mul,Op.inflate_mul,
  JJ (tor J p t) _ _ rfl,JJ (tor J p t) _ _ rfl]
 rfl
lemma qCH (p:HP D.S ((ProdObj (HCoord d j) (HFin k)))) :
  Op.inflate p (J.formalTest d j k g)=(formal J p).test g:=by
 rw [ArchKit.formalTest,Op.inflate_mul,Op.inflate_mul, <- Op.inflate_subport,
  <- Op.inflate_subport,JJ (formal J p) _ _ rfl,
  JJ (formal J p) _ _ rfl]
 rfl
end Frame
end OAI.NumberTheory.RFS.Arch
end
end
namespace OAI.NumberTheory.RFS.Jets.OnPort
open OAI.NumberTheory.RankCircuits NSA Pas Op
variable {S A B:NSA.Obj.{0}} {K:Type} [Field K]
 {p:HP S A} {q:HP S B} {f g:Op S K Gate}
lemma larger {q':HP A B} (h:OnPort (hpSub p q') f):OnPort p f:=by
 obtain ⟨f,rfl⟩:=h
 rw [inflate_subport]
 exact ⟨_,rfl⟩
variable [HIdx S] [HIdx A]
lemma commute [Nonempty S] [HIdx B] (hf:OnPort p f) (hp:f.Pure)
  (hg:OnPort q g) (ho:hpOrth p q):Commute f g:=by
 obtain ⟨f,rfl⟩:=hf
 obtain ⟨g,rfl⟩:=hg
 rw [inflate_pure] at hp
 exact Op.Pure.qpu hp ho _
lemma mul (hf:OnPort p f) (hg:OnPort p g):OnPort p (f*g):=by
 obtain ⟨f,rfl⟩:=hf;obtain ⟨g,rfl⟩:=hg
 exact ⟨_,inflate_mul ..⟩
lemma one:OnPort p (1:Op S K Gate):=⟨_,inflate_one ..⟩
lemma gate (g:Gate):OnPort p (Op.gate g:Op S K Gate):=⟨_,inflate_gate ..⟩
variable {ι:Type}
lemma block (b:(Arr A (fixed ι))) (i:ι) :
 OnPort p (Op.block (icomp b (hpGet p)) i:Op S K Gate):=⟨_,inflate_block ..⟩
lemma blocks (b:(Arr A (fixed ι))) (s:Set ι) :
 OnPort p (Op.blocks (icomp b (hpGet p)) s:Op S K Gate):=⟨_,inflate_blocks ..⟩
end Jets.OnPort
open OAI.NumberTheory.RankCircuits EC Param Filter
open scoped BigOperators
namespace Script
variable (D:Script)
abbrev patch (I:Finset Nat.Primes):Finset (FinPlace D.K) :=
 I.sigma (λ _=>Finset.univ)
lemma zd7 (I:Finset Nat.Primes) (f:FinPlace D.K->ℝ) :
  ∑ v∈D.patch I,D.wt v*f v = ∑ q∈I,𝔼 v:FinEmb D.K q,f ⟨q,v⟩:=by
 unfold patch wt
 rw [Finset.sum_sigma]
 simp only [← Finset.mul_sum,Finset.expect_eq_sum_div_card,Finset.card_univ,
  D.card_finEmb,div_eq_inv_mul]
lemma zd6 {p:FinPlace D.K->Prop} (h:∀ᶠ v in cofinite,p v) :
  ∃ I:Finset Nat.Primes, ∀ v∉D.patch I,p v:=by
 classical
 refine ⟨(mem_cofinite.mp h).toFinset.image Sigma.fst, ?_⟩
 intro v
 contrapose!
 intro hv
 exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (by simpa),Finset.mem_univ _⟩
end Script
end RFS
end NumberTheory
end OAI
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace RFS
open OAI.NumberTheory.RankCircuits EC Param Filter
open scoped BigOperators
namespace Activation
open Classical
variable {E:Geo} {u:Param} {D:ActData E u}
variable {M:Type} (q:ℚ) (S:Switch D.arena M)
def fringe (u:Param) (q:ℚ):=scale q/u.P^(2*A)
def R7 (v:FinPlace D.K) :=
 6*diffLog D.K v.1 *
  (if v.1∈D.arena.exc then 5*C0*scale q
   else if D.arena.Hot v.1/\S.ID v.2 then fringe u q else 0)
lemma qJ1 {v} (h:v.1∈D.arena.exc) :
  R7 q S v=6*diffLog D.K v.1*(5*C0*scale q):=by
 rw [R7,ite_eq_left h]
lemma qJ4 {v} (h:Unram D.K v.1) :
  R7 q S v=0:=by
 rw [R7,h.diffLog_eq,mul_zero,zero_mul]
lemma qJ2 {v} (h:D.arena.Hot v.1) :
  R7 q S v=6*diffLog D.K v.1*(if S.ID v.2 then fringe u q else 0):=by
 simp [R7,h.1,h]
def vO (D:ActData E u) (r):=if r∈D.arena.exc then diffLog D.K r else 0
def wO (r):=if D.arena.Hot r then
  diffLog D.K r*𝔼 v:FinEmb D.K r,(if S.ID v then (1:ℝ) else 0)
 else 0
lemma qzi (r) :
   (𝔼 v:FinEmb D.K r,R7 q S ⟨r,v⟩) =
    6*vO D r*(5*C0*scale q)+6*wO S r*fringe u q:=by
 by_cases h:D.arena.Hot r
 · simp only [R7,vO,wO,ite_eq_right h.1,h,true_and,ite_true,
    mul_zero,zero_mul,zero_add]
   rw [← mul_assoc,Finset.mul_expect,Finset.expect_mul]
   exact Finset.expect_congr rfl λ _ _=>by split <;> ring
 · simp [R7,vO,wO,h]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 460000 in
lemma qJ3 (I:Finset Nat.Primes) :
   ∑ v∈D.script.patch I,D.script.wt v*R7 q S v <= scale q*u.L^3:=by
 have ha : ∑ r∈I,vO D r<=u.L^2:=by
   unfold vO
   rw [← Finset.sum_filter]
   exact (Finset.sum_le_sum_of_subset_of_nonneg
     (λ _ h=>(Finset.mem_filter.mp h).2)
     (λ _ _ _=>diffLog_nonneg ..)).trans D.arena.exc_cost
 have hb : ∑ r∈I,wO S r<=u.P^A:=by
   unfold wO
   rw [← Finset.sum_filter]
   refine le_of_eq_of_le ?_ (S.light (I.filter D.arena.Hot) (λ _ h=>(Finset.mem_filter.mp h).2))
   refine Finset.sum_congr rfl λr _ => ?_
   refine congrArg ((diffLog D.K r) * ·) (Finset.expect_congr rfl λv _ => ?_)
   by_cases h:S.ID v
   · exact (ite_eq_left h).trans (ite_eq_left (show ∃ i σ τ,_ from h)).symm
   · exact (ite_eq_right h).trans (ite_eq_right (show ¬∃ i σ τ,_ from h)).symm
 rw [D.script.zd7]
 simp_rw [qzi,Finset.sum_add_distrib, <- Finset.sum_mul, <- Finset.mul_sum]
 refine le_trans (b:=6*u.L^2*(5*C0*scale q)+6*u.P^A*fringe u q) ?_ ?_
 · have sq:=scale_pos q
   have hp:=u.P_pos
   have cu:0<=5*C0*scale q:=by unfold C0;positivity
   have fr:0<=fringe u q:=by unfold fringe;positivity
   exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) cu)
     (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) fr)
 · (have sq:=scale_pos q;have hl:=u.L_pos;have hp:=u.P_pos
    have h1:=u.coefLN (a:=2) (b:=3) (c:=60*C0) (by decide) (by norm_num [C0])
    have h2:6*u.P^A*fringe u q<=6*scale q:=by
      rw [fringe, <-mul_div_assoc,div_le_iff₀ (by positivity)]
      have e:=pow_le_pow_right₀ u.P0 (show A<=2*A by omega)
      linarith only [mul_le_mul_of_nonneg_right e sq.le]
    have h3:12<=u.L^3:=by linarith only [u.ubL,pow_le_pow_right₀ u.L0 (show 1<=3 by decide),pow_one u.L]
    linarith only [mul_le_mul_of_nonneg_right h1 sq.le,h2,mul_le_mul_of_nonneg_right h3 sq.le])
end Activation
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Op
variable {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {W:Workshop D s} {M:Type} {l:Layout u M}
 {J:ArchKit D.arena} {S:Switch D.arena M} {X:D.script.R}
lemma OnPort.tri (h:OnPort W.pool X):Tri W X:=by
 obtain ⟨_,rfl⟩:=h
 intro x y g k
 exact (congrArg _ (diag_inflate W.orth.symm k)).le
lemma Tri.one:Tri W 1:=OnPort.one.tri
private lemma diag {x y:D.S} {g} (h:(1:D.script.R).coeff x y g≠0):x=y:=by
 rw [coeff_one] at h
 split at h
 · exact (‹_/\_›).1
 · contradiction
lemma Total.one:Total W 1:=by
 intro x y g k
 rw [diag k]
lemma O9.zero:O9 W 0:=by
 intro x y g k
 exact (k (coeff_zero ..)).elim
lemma Step.refl:Step W J l S X X:=by
 right
 exact ⟨1,.one,pure_one,rat_one,.one,.one,by simpa using O9.zero⟩
lemma Close.refl (h:Eligible D.n l.safe X) (t:Tri W X) :
  Close W J l S X X :=
 ⟨h,λ _=>X,rfl,rfl,λ _=>⟨h,t⟩,λ _ _ => .refl⟩
lemma Translate.one {v:FinEmb D.K D.arena.p}:Translate W v 1:=by
 have k:=(show (1:D.script.R).Good D.n from good_one).local v
 refine ⟨⟨.one,pure_one,rat_one,isUnit_one⟩,by simp,⟨k,by simpa using k⟩,
   1,k,pure_one,by simp, ?_⟩
 intro x y g e
 rw [diag e]
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (Workshop.probe W)) y) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,y⟩)
 exact Nat.le_add_right ..
end OAI.NumberTheory.RFS.Jets
end
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Pas Jets Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {A B:NSA.Obj.{0}} {p:HP D.S A} {q:HP D.S B}
abbrev Script.Bop.On (p:HP D.S A) (T:D.Bop):Prop :=
 ∀ σ,OnPort p (T σ)
lemma Script.Bop.On.commute [HIdx A] [HIdx B] {T U:D.Bop}
  (h:T.On p) (k:U.On q) (hp:T.Pure) (ho:hpOrth p q) :
  Commute T U :=
 funext λσ=>((h σ).commute (hp σ) (k σ) ho).eq
namespace BAction
variable {C:Stage} {V:C.Obj} (P:BAction D V)
def Fresh (p:HP D.S A) (X:V.Cut):Prop :=
 ∀ ⦃T:D.Bop⦄, T.Rat->T.Pure->T.On p->(P.act T).Stable X
lemma specAction:SpecAction D.n P.vert :=
 ⟨P.vert_add,P.vert_mul,P.vert_one⟩
namespace Fresh
variable {P} {X Y:V.Cut}
lemma top:P.Fresh p ⊤ := λ _ _ _ _=>Hom.Stable.top
lemma bot:P.Fresh p ⊥ := λ _ _ _ _=>Hom.Stable.bot
lemma inf (h:P.Fresh p X) (k:P.Fresh p Y):P.Fresh p (X⊓Y) :=
 λ _ a b c=>(h a b c).inf (k a b c)
lemma sup (h:P.Fresh p X) (k:P.Fresh p Y):P.Fresh p (X⊔Y) :=
 λ _ a b c=>(h a b c).sup (k a b c)
lemma sub (h:P.Fresh p X) (q':HP A B):P.Fresh (hpSub p q') X :=
 λ _ a b c=>h a b λσ=>(c σ).larger
lemma vert (h:P.Fresh p X) {T:D.R} (ht:T.Rat D.n) (hp:T.Pure)
  (ho:OnPort p T):(P.vert T).Stable X :=
 h (D.rat_lift ht) (λ _=>hp) (λ _=>ho)
variable [HIdx A]
lemma map [HIdx B] (h:P.Fresh p X) {T:D.Bop} (ht:T.Rat)
  (hp:T.On q) (ho:hpOrth p q):P.Fresh p ((P.act T).map X) :=
 λ _ a b c=>(h a b c).map (P.act_commute a ht (c.commute hp b ho)).eq
lemma comap [HIdx B] (h:P.Fresh p X) {T:D.Bop} (ht:T.Rat)
  (hp:T.On q) (ho:hpOrth p q):P.Fresh p ((P.act T).comap X) :=
 λ _ a b c=>(h a b c).comap (P.act_commute a ht (c.commute hp b ho)).eq
lemma split [C.Full] {ι:Type} [Fintype ι] (h:P.Fresh p X) (b:(Arr A (fixed ι))) :
  (P.specAction.blocks (icomp b (hpGet p))).Split X :=
 (P.specAction.blocks_split ..).mpr λ _=>h.vert (rat_block ..) (pure_block ..) (.block ..)
end Fresh
lemma basis_fresh [C.Full] (p:HP D.S A):IsBasisLattice {X | P.Fresh p X} where
  top_mem:=Fresh.top
  bot_mem:=Fresh.bot
  infClosed _ h _ k:=Fresh.inf h k
  supClosed _ h _ k:=Fresh.sup h k
end BAction
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.BAction
open Stage Obj OAI.NumberTheory.RankCircuits NSA Op
variable {D:Script} {C:Stage} {V:C.Obj} {P:BAction D V}
variable {X Y:V.Cut} {T:D.Bop}
lemma Split.qdW (hx:P.Split X) (ht:T.Rat)
  (h:∀ σ,(P.vert (T σ)).map X<=Y) :
  (P.act T).map X<=Y:=by
 refine P.branch_le_imp_le λσ => ?_
 rw [P.branch_act σ ht]
 exact ((P.vert _).map_mono (hx σ)).trans (h σ)
variable (P) [C.Full] {ι κ:Type} [Fintype ι] [Fintype κ]
variable {b:(Arr D.S (fixed ι))} {b':(Arr D.S (fixed κ))}
lemma map_blocks_mask (ht:T.Rat) {s:Set ι} {s':Set κ}
  (h:∀ σ x y g,(T σ).coeff x y g≠0->(Transfer.Prog.readProp ((ρ:(ρ:(_:PUnit.{1})×Type)×((ρ.2)->ι))×((ρ.1).2)) (λρ=>((ρ.1).2) (ρ.2)∈s) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Type)×((ρ.2)->ι)) (λρ=>((ρ.1).2)) D.S (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>(ρ.2)->ι) (Arr D.S (fixed ι)) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (D.5)) b) y))->(Transfer.Prog.readProp ((ρ:(ρ:(_:PUnit.{1})×Type)×((ρ.2)->κ))×((ρ.1).2)) (λρ=>((ρ.1).2) (ρ.2)∈s') (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Type)×((ρ.2)->κ)) (λρ=>((ρ.1).2)) D.S (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>(ρ.2)->κ) (Arr D.S (fixed κ)) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (D.5)) b') x))) :
  (P.act T).map ((P.specAction.blocks b).mask s) ≤
   (P.specAction.blocks b').mask s':=by
 refine Split.qdW ?_ ht λσ =>
  P.specAction.map_blocks_mask (ht σ) (h σ)
 rw [SpecAction.blocks_mask, <- Hom.map_top]
 exact P.split_top.map (D.rat_lift (rat_blocks ..))
end BAction
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory in
lemma Grade.qve {X Y:Type*} [Flags X] [Flags Y]
  {c:ℝ} {f:Obj X->Obj Y} (p:Grade c f) {x y:X}
  (h:∀ s t,f (cut x s⊓cut y t)=f (cut x s)⊓f (cut y t)) :
  dist (push f x:Y) (push f y)^2=c*dist x y^2:=by
 rw [dist_comm,dist_comm x]
 refine dist_sq_of_displ p.nonneg (displ_scale_of_call p.nonneg λt => ?_)
 rw [call,call, <- integral_gap_cut, <- integral_gap_cut, <- integral_const_mul]
 refine integral_congr_ae (Filter.Eventually.of_forall λs => ?_)
 beta_reduce
 rw [cut_shift,cut_shift,p.toPush.cut_push,p.toPush.cut_push]
 rw [gap,gap, <- h,p.len_eq,p.len_eq,mul_sub]
namespace Board.Eye
open OAI.NumberTheory.RankCircuits NSA Stage Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
variable {P:Board D W s} (e:P.Eye)
end Eye
end Board
end RFS
end NumberTheory
end OAI
end
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Board
namespace Eye
open OAI.NumberTheory.RankCircuits NSA Stage Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
variable {P:Board D W s} (e:P.Eye)
lemma zJz {A:D.Bop} (a:e.Valid A) (p:A*A=A)
  {X} (hx:(P.act A).Stable X) :
  e.trace (X⊓(P.act A).range)=e.trace X⊓e.trace (P.act A).range:=by
 have r:P.act A*P.act A=P.act A:=by rw [← P.act_mul a.rat a.rat,p]
 have t:e.see A*e.see A=e.see A:=by rw [← e.see_mul a a,p]
 have hy:(e.see A).Stable (e.trace X):=e.map_trace_le a hx
 rw [← Hom.map_eq_inf r hx, <- e.range_projector a p, <- Hom.map_eq_inf t hy]
 exact (e.map_trace_projector a p hx).symm
omit [W.Sound] in
lemma valid_mask (f):e.Valid (D.lift (Op.mask f)) :=
 Script.valid_mask _
lemma zJA (f) :
  e.trace (P.vert (Op.mask f)).range=(e.see (D.lift (Op.mask f))).range :=
 (e.range_projector (e.valid_mask _) (funext λ _=>Op.mask_idem _)).symm
lemma qUg {T:D.Bop} (h:e.Valid T)
  {p q:IPred D.S}
  (k:∀ σ, ∃ A,(T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
   ∀ x y g,A.coeff x y g≠0->y∈p->x∈q) :
  (e.see T).map (e.trace (P.vert (Op.mask p)).range) ≤
   e.trace (P.vert (Op.mask q)).range:=by
 have l:=e.valid_mask p
 have r:=e.valid_mask q
 let V:=T*D.lift (Op.mask p)
 let B:=D.lift (Op.mask q)
 have eq:e.see V=e.see (B*V):=by
  apply e.see_congr (h.mul l) (r.mul (h.mul l))
  rw [← one_sub_mul]
  intro σ
  obtain ⟨A,d,k⟩:=k σ
  have a:=(d.mul_right (l.integral _)).mul_left ((Script.Bop.Valid.one.sub r).integral σ)
  rw [sub_mul,mul_sub] at a
  rw [show (1-B) σ*(A*_)=0 from by
   change (1 - Op.mask q)*(A*Op.mask p)=0
   rw [sub_mul,one_mul,Op.mask_mul_eq_of_coeff k,sub_self],sub_zero] at a
  exact a
 rw [e.zJA,e.zJA, <- Hom.map_top, <- Hom.mul_map, <- e.see_mul h l,
  eq,e.see_mul r (h.mul l),Hom.mul_map]
 exact Hom.map_le_range ..
variable [FlagTheory.{1}]
variable {ι:Type} [Fintype ι] {b:(Arr D.S (fixed ι))} {x y:F P.obj.Cut}
lemma qUe {T:D.Bop} (h:e.Valid T)
  {a:ι->ℝ} {d:ℝ}
  (k:∀ σ, ∃ A,(T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
   ∀ x y g,A.coeff x y g≠0->(Transfer.Prog.readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×((ρ.2)->ι))×((ρ.1).2))×(((ρ.1).1).2)) (λρ=>a ((((ρ.1).1).2) ((ρ.1).2))<=a ((((ρ.1).1).2) (ρ.2))+d) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Type)×((ρ.2)->ι))×((ρ.1).2)) (λρ=>(((ρ.1).1).2)) D.S (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Type)×((ρ.2)->ι)) (λρ=>((ρ.1).2)) D.S (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>(ρ.2)->ι) (Arr D.S (fixed ι)) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (D.5)) b) y) x)))
  (t) :
  (e.see T).map (cut (e.iris (((P.specAction.blocks b)).flag a)) t)<=cut (e.iris (((P.specAction.blocks b)).flag a)) (t-d):=by
 rw [e.cut_iris,e.cut_iris,P.specAction.cut_blocks_flag,P.specAction.cut_blocks_flag]
 refine e.qUg h (λσ => ?_)
 obtain ⟨A,v,q⟩:=k σ
 refine ⟨A,v,λx y g hx => ?_⟩
 have i:=q x y g hx
 (revert i;refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) b) y) x) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,b⟩,y⟩,x⟩ i)
 exact λhy=>sub_le_iff_le_add.mpr (le_trans hy i)
lemma Gf (hx:((P.specAction.blocks b)).Fits x) (z) :
    e.iris (cadd x (((P.specAction.blocks b)).flag z))=cadd (e.iris x) (e.iris (((P.specAction.blocks b)).flag z)):=by
  apply e.grade.toPush.push_cadd
  apply e.grade.qve
  intro s t
  rw [P.specAction.cut_blocks_flag]
  apply e.zJz (e.valid_mask _) (funext λ _=>Op.mask_idem _)
  let U:={i | t<=z i}
  change (P.vert (Op.blocks b U)).Stable (cut x s)
  classical
  rw [← U.coe_toFinset, <- Op.finset_sum_block,P.specAction.sum (λ _ _=>Op.rat_block ..)]
  exact Hom.sum_map_le λi _=>(P.specAction.blocks_split _ _).mp (hx s) i
private lemma qu4 (hx:((P.specAction.blocks b)).Fits x) (hy:((P.specAction.blocks b)).Fits y) (z) :
  dist (e.iris (((P.specAction.blocks b)).add x z)) (e.iris (((P.specAction.blocks b)).add y z))<=dist (e.iris x) (e.iris y):=by
 rw [hx.add_eq_cadd,hy.add_eq_cadd,e.Gf hx,e.Gf hy]
 exact (dist_cadd_le ..).trans_eq (by rw [dist_self,add_zero])
lemma qva (hx:((P.specAction.blocks b)).Fits x) (hy:((P.specAction.blocks b)).Fits y) (z) :
  dist (e.iris (cadd x (((P.specAction.blocks b)).flag z))) (e.iris (cadd y (((P.specAction.blocks b)).flag z))) =
   dist (e.iris x) (e.iris y):=by
 rw [← hx.add_eq_cadd, <- hy.add_eq_cadd]
 apply (e.qu4 hx hy z).antisymm
 have h:=e.qu4 (((P.specAction.blocks b)).fits_add x z) (((P.specAction.blocks b)).fits_add y z) (-z)
 rwa [Blocks.add_add,Blocks.add_add,add_neg_cancel,hx.add_zero,hy.add_zero] at h
end Board.Eye
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Function Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {safe:Subgroup Gate}
section
variable {S:NSA.Obj.{0}} [HIdx S] {K:Type} [Field K]
 {n:(fixed ℕ)} {C:Stage} {V:C.Obj}
 {act:Op S K Gate->((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))} {f:Op S K Gate}
lemma TwoWay.bijective (hf:TwoWay n f) (h:SpecAction n act) :
   Bijective (act f):=by
 refine Hom.bijective_of_comp (g:=act (Ring.inverse f)) ?_ ?_
 · show _*act f=1
   rw [← h.mul hf.2.2 hf.2.1,Ring.inverse_mul_cancel _ hf.1,h.one]
 · show act f*_=1
   rw [← h.mul hf.2.1 hf.2.2,Ring.mul_inverse_cancel _ hf.1,h.one]
lemma Eligible.bijective [Nonempty S] [NumberField K] [Fits S n] [C.Strict]
  (hf:Eligible n safe f) (h:SpecRank n act):Bijective (act f):=by
 obtain ⟨L,M,R,hL,hR,hM,hP,hU,rfl⟩:=hf.factor
 rw [h.mul (hL.2.1.mul hM) hR.2.1,h.mul hL.2.1 hM]
 exact ((hL.bijective h.1).comp (h.bijective hM hP hU)).comp (hR.bijective h.1)
end
variable {D:Script} {S:Square D} {f:D.R}
lemma Eligible.act (hf:Eligible D.n safe f) (t:Tape S) [t.Register] :
  Bijective (t.act f) :=
 hf.bijective t.specRank
end Jets
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits Jets Function
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
lemma BAction.Rs {C:Stage} [C.Full] {V:C.Obj} (P:BAction D V)
    {T:D.Bop} (r:T.Rat) (h:∀ σ,Bijective (P.vert (T σ))) :
    Bijective (P.act T):=by
  have hi:Injective (P.act T):=by
    intro x y he
    have hp (σ):P.pr {σ} x=P.pr {σ} y:=by
      apply (h σ).1
      simpa only [← Hom.mul_apply,P.pr_mul_act σ r] using congrArg (P.pr {σ}) he
    calc
      x=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)) x:=rfl
      _=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)) y:=by simp only [← P.sum_pr,Hom.sum_apply,hp]
      _=y:=rfl
  exact ⟨hi,Hom.surjective_of_injective hi rfl⟩
variable {W:WC D.wt} [W.Sound] {s:Stamp}
namespace Plate.Full
variable {P:Plate D W s} (p:P.Full)
include p
variable {T:D.Bop}
lemma uT {safe:Subgroup Gate} (h:∀ σ,Eligible D.n safe (T σ)) :
  Bijective (P.act T) :=
 P.Rs (λσ=>(h σ).rat) (λσ=>(h σ).bijective p.specRank)
lemma zkk (r:T.Rat) (k:T.Pure) (hu:∀ σ,IsUnit (T σ)) :
  Bijective (P.act T) :=
 P.Rs r (λσ=>p.specRank.bijective (r σ) (k σ) (hu σ))
lemma clears (r:T.Rat) {c} (hc:0<=c) (h:∀ σ,Clears D.n c (T σ)) (w) :
  (P.sep w).Fee (P.sep w) (P.act T) (2*c*P.capacity):=by
 choose x hx good cheap good' cheap' using h
 let M:D.Bop:=λσ=>Op.scalar (x σ)
 have gm:M.Good:=good
 have m:M.Pure:=λ _=>Op.pure_scalar _
 have mb:=p.zkk gm.rat m (by
  intro σ
  exact ⟨⟨Op.scalar (x σ),Op.scalar ((x σ)⁻¹),
   by rw [← Op.scalar_mul,mul_inv_cancel₀ (hx σ),Op.scalar_one],
   by rw [← Op.scalar_mul,inv_mul_cancel₀ (hx σ),Op.scalar_one]⟩,
   rfl⟩)
 have mt:(M*T).Good:=good'
 have hm:=p.fee_sep gm cheap w w
 have hmt:=p.fee_sep mt cheap' w w
 let i:(OAI.NumberTheory.RFS.Stage.Obj.Iso P.obj P.obj):=⟨P.act M,mb⟩
 have he:i.symm.hom.comp (P.act (M*T))=P.act T:=by
  rw [P.act_mul gm.rat r]
  refine OAI.NumberTheory.RFS.Stage.Obj.Hom.ext λy => ?_
  exact i.symm_apply_apply (P.act T y)
 have hh:=(hm.inverse (g:=i.symm.hom) i.symm_apply_apply i.apply_symm_apply).comp hmt
 rwa [he,sub_self,add_zero,add_sub_cancel_left,max_eq_left hc, <- add_mul, <- two_mul] at hh
end Plate.Full
namespace Board.Eye
variable {P:Board D W s} (e:P.Eye)
structure Turn (T:D.Bop):Prop where
 valid:e.Valid T
 bijective:Bijective (e.see T)
lemma turn {T:D.Bop} (r:T.Rat) (k:T.Safe e.safe)
  (inv:∀ σ,(Ring.inverse (T σ)).Supported e.safe)
  (u:∀ σ,IsUnit (T σ))
  (g:∀ σ,At (D.emb e.v.2 σ) (T σ)) :
  e.Turn T :=
 let v:e.Valid T:=⟨r,λσ=>(g σ).1.integral,k⟩
 ⟨v,e.see_bijective v (λσ=>(g σ).2) inv
  (funext (λσ=>Ring.inverse_mul_cancel _ (u σ)))⟩
lemma qw7 {T:D.Bop}
  (h:∀ σ,Eligible D.n e.safe (T σ))
  (g:∀ σ,At (D.emb e.v.2 σ) (T σ)) :
  e.Turn T :=
 e.turn (λσ=>(h σ).rat) (λσ=>(h σ).supp)
  (λσ=>(h σ).inv_supp) (λσ=>(h σ).unit) g
end Board.Eye
end RFS
end OAI.NumberTheory
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} [C.Rolls]
variable {X Y:C.Obj} {U:X.Sub} {V:Y.Sub}
lemma tilt
  {B k m} (fx:X.Free B k) (fy:Y.Free B k) (fu:U.Free B m) (fv:V.Free B m)
  {f:(HX.Hom X X)} {g:(HX.Hom Y Y)} {a:(HX.Hom X Y)}
  (e:g.comp a=a.comp f)
  (a':a.image U<=V) (g':g.image V<=V)
  (hf:X.rollIm (B/2)<=f.range)
  (hg:Y.rollIm (B/2)<=g.range) (ha:Y.rollIm (B/2)<=a.range) :
  V.leak g.range=U.leak f.range:=by
 have e':g.image a.range=a.image f.range:=by
  rw [Hom.range, <- Hom.image_comp,e,Hom.image_comp,Hom.image_top]
 have h:=Hom.tiling fy fy fv fv hg g'
  (show Y.rollIm (B - B/2)<=a.range by rwa [show B-B/2=B/2 by ring])
 rw [e',Hom.tiling fx fy fu fv ha a'
  (show X.rollIm (B-B/2)<=f.range by rwa [show B-B/2=B/2 by ring])] at h
 linarith
end
end OAI.NumberTheory.RankCircuits.Square
end
end
end
