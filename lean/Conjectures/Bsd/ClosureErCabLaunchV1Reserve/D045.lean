import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D043
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D042
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D041
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
open NSA.Pin21
namespace Prism.Rotor
local instance matrixLane60 (z:Archive):HIdx z.main.L:=laneIdx z
variable (z:Archive)
private lemma strand60_mul (S L:Type) [fs:Fintype S] [fr:Fintype L]
  [fl:Fintype (S×L)] (U V:Matrix S S ℤ):
  Pas.strand L (U*V)=Pas.strand L U*Pas.strand L V:=by
 rw [show fl= instFintypeProd S L from Subsingleton.elim ..]
 exact Pas.strand_mul L U V
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 155000 in
lemma rise_mul (U V):riseMatrix z (U*V)=riseMatrix z U*riseMatrix z V:=by
 letI:=HIdx.classical (Rest z)
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad (ad (ad start z.Spect ⟨_,constV⟩) (Rest z) ⟨_,constV⟩) (HIdx.idxFin (I:=z.Spect)) (HMatrix.finImage here1)) (HIdx.idxDec (I:=z.Spect)) (HMatrix.decImage here2)) (HIdx.idxFin (I:=Rest z)) (HMatrix.finImage here2)) (HIdx.idxFin (I:=z.main.L)) (HMatrix.finImage (typeV (pushV (pushV emptyV (prev (prev here2))) (prev here2))))) (HIdx.idxDec (I:=z.main.L)) (HMatrix.decImage (typeV (pushV (pushV emptyV (prev (prev (prev here2)))) (prev (prev here2)))))) U (HMatrix.matImage ℤ (prev (prev (prev (prev here2)))) (prev (prev (prev (prev here2)))))) V (HMatrix.matImage ℤ (prev (prev (prev (prev (prev here2))))) (prev (prev (prev (prev (prev here2))))))) _ (by
  constructor
  apply eqV
  apply dataD
  apply pushV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  apply dataD
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev here2))))
  exact (prev (prev (prev here2)))
  exact here1
  exact here
  rfl
  rfl
  rfl
  rfl
  apply dataD
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  apply pushV
  exact emptyV
  apply typeV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  apply typeV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  apply typeV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  exact (prev here2)
  exact here2
  apply dataD
  apply pushV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  exact here1
  rfl
  rfl
  apply dataD
  apply pushV
  apply pushV
  apply pushV
  exact emptyV
  exact (prev (prev (prev (prev (prev (prev here2))))))
  exact (prev (prev (prev (prev (prev here2)))))
  exact here
  rfl
  rfl
  rfl
  rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,L⟩,fi⟩,de⟩,fr⟩,fl⟩,dl⟩,U⟩,V⟩
 letI:Fintype S:=fi
 letI:Fintype L:=fr
 letI:Fintype (S×L):=fl
 change Matrix S S ℤ at U V
 change Pas.strand L (U*V)=Pas.strand L U*Pas.strand L V
 exact @strand60_mul S L fi fr fl U V
set_option maxHeartbeats 155000 in
lemma rise_mask (i) (b:Button):
  riseMatrix z (zMask (select i b))=zMask (select (fan z i) b):=by
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad (ad start z.Spect ⟨_,constV⟩) (Rest z) ⟨_,constV⟩) (HIdx.idxFin (I:=z.Spect)) (HMatrix.finImage here1)) (HIdx.idxDec (I:=z.Spect)) (HMatrix.decImage here2)) (HIdx.idxFin (I:=z.main.L)) (HMatrix.finImage (typeV (pushV (pushV emptyV (prev here2)) here2)))) (HIdx.idxDec (I:=z.main.L)) (HMatrix.decImage (typeV (pushV (pushV emptyV (prev (prev here2))) (prev here2))))) i (HMatrix.vecImage ℕ (prev (prev (prev here2))))) b ⟨_,constV⟩) _ (by
   constructor
   apply eqV
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   exact here1
   exact here
   rfl
   rfl
   exact (prev (prev (prev here2)))
   exact (prev (prev here2))
   rfl
   rfl
   rfl
   rfl
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev here2)))))
   exact (prev (prev (prev (prev here2))))
   exact here1
   rfl
   rfl
   exact here
   rfl
   rfl
   exact (prev here2)
   exact here2
   rfl
   rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,L⟩,fi⟩,de⟩,fl⟩,dl⟩,i⟩,d⟩
 letI:Fintype S:=fi
 letI:DecidableEq S:=de
 letI:Fintype (S×L):=fl
 letI:DecidableEq (S×L):=dl
 classical
 change Pas.strand L (Matrix.diagonal (fun j:S=>if d (i j) then (1:ℤ) else 0))=
  Matrix.diagonal (fun j:S×L=>if d (i j.1) then (1:ℤ) else 0)
 ext ⟨s,x⟩ ⟨t,y⟩
 by_cases h:x=y<;>by_cases e:s=t<;> simp [Pas.strand_apply,Matrix.diagonal_apply,h,e]
set_option maxHeartbeats 155000 in
lemma rise_weight:
  riseMatrix z (weight•1)=((mahDenom span:(fixed ℕ)):(fixed ℤ))•1:=by
 have e:(mahDenom span:(fixed ℤ))=weight:=by
  refine (Pin21.ask (ad start pencilWidthN) _).use ?_
  rintro ⟨_,m⟩
  change ((Pas.denom (m*m)).natAbs:ℤ)=Pas.denom (m*m)
  rw [Int.natCast_natAbs,abs_of_pos (Pas.denom_pos _)]
 rw [e]
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad start z.Spect ⟨_,constV⟩) (Rest z) ⟨_,constV⟩) (HIdx.idxFin (I:=z.Spect)) (HMatrix.finImage here1)) (HIdx.idxDec (I:=z.Spect)) (HMatrix.decImage here2)) (HIdx.idxFin (I:=z.main.L)) (HMatrix.finImage (typeV (pushV (pushV emptyV (prev here2)) here2)))) (HIdx.idxDec (I:=z.main.L)) (HMatrix.decImage (typeV (pushV (pushV emptyV (prev (prev here2))) (prev here2))))) weight ⟨_,constV⟩) _ (by
   constructor
   apply eqV
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev (prev here2)))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev (prev (prev here2))))
   exact here
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev here2))
   exact (prev here2)
   rfl
   rfl
   rfl
   rfl
   rfl
   rfl
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev (prev here2)))
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev (prev here2)))
   exact here
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact (prev (prev (prev here2)))
   exact here2
   exact here1
   rfl
   rfl
   rfl
   rfl)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,L⟩,fi⟩,de⟩,fl⟩,dl⟩,w⟩
 letI:Fintype S:=fi
 letI:DecidableEq S:=de
 letI:Fintype (S×L):=fl
 letI:DecidableEq (S×L):=dl
 classical
 change Pas.strand L (w•(1:Matrix S S ℤ))=w•(1:Matrix (S×L) (S×L) ℤ)
 ext ⟨s,x⟩ ⟨t,y⟩
 simp only [Pas.strand_apply,Matrix.smul_apply,Matrix.one_apply]
 by_cases h:x=y<;>by_cases e:s=t<;> simp [h,e]
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
open Prism.Rotor NSA.Pin21
namespace Prism.Rotor
set_option synthInstance.maxSize 2048 in
local instance guardLane60 (z:Archive):HIdx z.main.L:=laneIdx z
variable {z:Archive} [Keeps z] {s:Slot} {p:HPrime}
variable {m:(fixed ℕ)} {D:Rotor z.Spect m}
set_option synthInstance.maxSize 2048 in
private lemma order_light60 (z:Archive):z.main.G.Tiny (z.main.logSize (groupOrder z.E)):=by
 have a:0≤hlog (groupOrder z.E):=groupOrder_cost _
 have b:=(fee_size z.E).2.abs_lt
 rw [abs_of_nonneg (fee_size z.E).1,abs_of_pos (Q_pos _)] at b
 have e:hlog (groupOrder z.E)≤Q 211:=by
  unfold fee at b
  linarith only [b,a,(apron_eq z.E watchN).1]
 have m:z.main.G.Mod (hlog (groupOrder z.E)):=
  B35.down ((VF.N36.mq (by decide:211≤200000000)).mono VF.N36.camp) a e
 have n:=B35.nLarge z.main.bounds.1 z.main.bounds.2 (trop_hnatCast _)
 unfold Params.logSize
 rw [div_eq_mul_inv,mul_comm]
 exact (n.mono z.main.sharp_ge).mul_mod m
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3800000 in
lemma Valid.guard (hs:z.main.Live s) (hp:z.main.Has p) (h:D.Valid s.t)
   (w:D.Sized) (T:Torch z) (e:Shelters T p)
   {lo hi V W} (r:Runout D lo hi (s:=s) (p:=p) V W):
   let g:=T.hot s p Mode.sep (T.pivot (-D.k))
   (g.image ((((z.hawser.hot s p Mode.sep)).seat D.encode).image W)).leak (z.main.prismY s p)≤
     ((((z.hawser.hot s p Mode.sep)).seat D.encode).image V).leak (z.main.prismY s p):=by
 obtain ⟨a,M,Q,m1,n1,mn,cross,slide⟩:=T.spin_frame p
 obtain ⟨U,N,B,f,k,g,j⟩:=h.triangle w
 let t:Shield.Deck z.main.toPlates:={
   s:=s,live:=hs,p:=p,has:=hp
   index:=fan z (rankLine D)
   E:=riseMatrix z D.encode
   F:=riseMatrix z D.decode
   w:=mahDenom span
   positive:=weight_posNat
   charge:=weight_ok z p
   undo:=by rw [←rise_mul,h.decode_encode w,rise_weight]
   U:=riseMatrix z U
   N:=riseMatrix z N
   B:=riseMatrix z B
   factor:=by rw [←rise_mul,f]
   inverse:=by rw [←rise_mul,k,rise_weight]
   upper:=g
   lower:=j
   J:=_
   f:=T.wave a
   label:=core z
   k:=charge z (-D.k)
   tensor:=e a
   order l u d ap:=by
     rw [←rise_mask,←rise_mask,←rise_mul,←rise_mul,square_rise,square_rise]
     apply h.mast_order w
     unfold Apart
     refine by_fan (z:=z) fun i=>by_fan (z:=z) fun v=> ?_
     simpa only [sel_fan,fan_apply,rankLine_apply] using ap i v
 }
 dsimp only
 rw [pivot_sep T hs hp]
 have enc:((z.hawser.hot s p Mode.sep)).seat D.encode= t.encode:=by
   unfold Shield.Deck.encode
   dsimp only [t]
   rw [front_rise]
   rfl
 rw [enc]
 apply Keeps.law t _ M _ (fan z lo) (fan z hi)
 · have mask (b):t.mask b=((z.hawser.hot s p Mode.sep)).mask (select (rankLine D) b):=by
     unfold Shield.Deck.mask
     dsimp only [t]
     rw [←rise_mask,front_rise]
     rfl
   constructor
   · intro i j;simpa only [t,fan_apply,rankLine_apply] using r.slope (ifst i) (ifst j)
   · intro i;simpa only [t,fan_apply] using r.bound (ifst i)
   · intro b a h
     rw [mask]
     apply r.high
     refine by_fan (z:=z) fun i=> ?_
     simpa only [t,sel_fan,fan_apply] using h i
   · intro b a h
     rw [mask]
     apply r.low
     refine by_fan (z:=z) fun i=> ?_
     simpa only [t,sel_fan,fan_apply] using h i
 · refine ⟨pivot_sea ..,m1,cross _,?_,?_,?_⟩
   · have y:=z.main.valid_sep
     change (z.main.verY s p Mode.sep .sep M).Bijective
     apply Hom.Bijective.of_comp_outer (g:=z.main.verY s p Mode.sep .sep Q)
     rw [←z.main.verY_mul hs hp y y y (z.main.fliesV m1 ..) (z.main.fliesV n1 ..),mn]
     exact z.main.natY_bij hs hp y (groupOrder_pos _) (order_light60 z)
   · dsimp only [t];rw [front_rise];exact slide _
   · intro b;dsimp only [t];rw [←rise_mask,front_rise];exact slide _
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
open Tariff
open scoped Bounds
variable {z:Station} (S:Stage z)
variable [PlaceAPI]
variable [SQ.Passage]
open Desk
namespace Loan
variable {S} (L:S.Loan)
set_option synthInstance.maxSize 2048 in
def depth:(fixed ℝ):=L.e*L.p.log
set_option synthInstance.maxSize 2048 in
def bond:z.k.K:=(Prog.read _ (fun ρ=>Square.StationField.K ρ.1.1.2) (fun ρ=>(↑ρ.1.2.1:Square.StationField.K ρ.1.1.2)^(↑ρ.2:ℤ)) (zu (fun ρ=>ℕ) (zu (fun ρ=>Nat.Primes) (zu (fun ρ=>Square.StationField) Prog.empty ((Square.Params.toAmbient (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets (Square.Trial.toPlates (Square.Factory.toTrial (Square.Station.toFactory z))))))).1)) L.1) L.5) (Square.NF.K (Square.Ambient.k (Square.Params.toAmbient (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets (Square.Trial.toPlates (Square.Factory.toTrial (Square.Station.toFactory z))))))))) (zc (fun _=>zx L.1 _ (zs Nat.Primes) (fun _ h5=>zx L.5 _ (zs ℕ) (fun _ h7=>zx ((Square.Params.toAmbient (Square.Chassis.toParams (Square.Sheets.toChassis (Square.Plates.toSheets (Square.Trial.toPlates (Square.Factory.toTrial (Square.Station.toFactory z))))))).1) _ (zs Square.StationField) (fun _ h9=>zb (zf (zp (zp (zp zm h9) h5) h7) (zt (zp zm h9)))))))))
set_option synthInstance.maxSize 2048 in
def debit:Tariff z.k:=arch L.depth-prin L.bond
open NSA.Pin21
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
theorem cost:(arch L.depth).Cost L.bond:=by
 unfold depth bond
 refine (ask (ad (ad (ad start z.k) L.p) L.e) _).use ?_
 rintro ⟨⟨⟨_,K⟩,p⟩,e⟩
 apply Divisor.cost_arch.mpr
 rw [zpow_natCast]
 refine ⟨(isIntegral_natCast _).pow _,fun σ=> ?_⟩
 have u:0<(p.val:ℝ):=Nat.cast_pos.mpr (Nat.Prime.pos p.property)
 rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast,Real.exp_nat_mul,
  Real.exp_log u]
set_option maxHeartbeats 950000 in
theorem nz:L.bond≠0:=by
 unfold bond
 refine (ask (ad (ad (ad start z.k) L.p) L.e) _).use ?_
 rintro ⟨⟨⟨_,K⟩,p⟩,e⟩
 exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero p.property))
set_option synthInstance.maxSize 2048 in
theorem debit_nn:0≤L.debit:=sub_nonneg.mpr (L.cost.prin_le L.nz)
set_option synthInstance.maxSize 2048 in
theorem debit_deg:L.debit.deg=L.depth:=by simp [debit]
set_option synthInstance.maxSize 2048 in
theorem x_eq:L.depth/z.n=L.x:=by simp [depth,x,Params.fare,hintCast_hnatCast]
set_option synthInstance.maxSize 2048 in
theorem depth_eq:L.depth/S.N=L.price:=by rw [price,←L.x_eq,S.price_ratio]
set_option synthInstance.maxSize 2048 in
theorem debit_amount:S.amount L.debit=L.price:=by rw [amount,L.debit_deg,L.depth_eq]
set_option synthInstance.maxSize 2048 in
theorem modest:S.Modest L.debit:= .nn L.debit_nn (by rw [L.debit_amount];exact L.price_mod)
theorem lite:S.Lite L.bond:=
 (Modest.arch (by rw [L.depth_eq];exact L.price_mod)).lite L.cost
set_option synthInstance.maxSize 2048 in
def paid (D:Tariff z.k):=L.inset (S.band D) (S.scalarIso (pivot D))
set_option synthInstance.maxSize 2048 in
theorem paid_belt (D):(S.adel D).Belt (L.paid D) L.bill S.k.roof.r L.p:=
 L.belt _ _
set_option synthInstance.maxSize 2048 in
def chart (D:Tariff z.k):S.V.Aut:=
 (S.scalarIso (pivot D)).trans (S.scalarIso L.bond).symm
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
theorem forward_pow:(S.scalarIso L.bond).hom=z.ver S.s (z.powMat L.p L.e):=by
 rw [S.scalarIso_hom L.lite L.nz,sv]
 refine congrArg (fun a=>z.ver S.s (z.scalar a)) (show L.bond=z.k.primePow L.p L.e from ?_)
 unfold bond
 refine (ask (ad (ad (ad start z.k) L.p) L.e) _).use ?_
 rintro ⟨⟨⟨_,K⟩,p⟩,e⟩
 rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
theorem reverse_pow:(S.scalarIso L.bond).symm.hom=z.ver S.s (z.powMat L.p (-(L.e:(fixed ℤ)))):=by
 rw [S.scalarIso_inv L.lite L.nz,sv]
 refine congrArg (fun a=>z.ver S.s (z.scalar a))
  (show L.bond⁻¹=z.k.primePow L.p (-(L.e:(fixed ℤ))) from ?_)
 unfold bond
 refine (ask (ad (ad (ad start z.k) L.p) L.e) _).use ?_
 rintro ⟨⟨⟨_,K⟩,p⟩,e⟩
 exact (zpow_neg (p.val:K.K) (e:ℤ)).symm
set_option synthInstance.maxSize 2048 in
def deskRef (D:Tariff z.k):=arch (D-L.debit).deg (k:=z.k)
variable {D:Tariff z.k}
set_option synthInstance.maxSize 2048 in
theorem modest_ref (d:S.Modest D):S.Modest (L.deskRef D):=
 .arch (d.sub L.modest).amount
set_option maxHeartbeats 1400000 in
theorem chart_paid (d:S.Modest D):
   (L.paid D).Flow (S.adel (L.deskRef D)) (L.chart D)∧
   (S.adel (L.deskRef D)).Flow (L.paid D) (L.chart D).symm:=by
 rw [deskRef,S.adel_arch]
 have b:z.u.Mod (S.band D):=d.band.mono S.f_le
 have a:z.u.Mod (S.band (D-L.debit)):=(d.sub L.modest).band.mono S.f_le
 have fare:(pec z.u.v (S.band (D-L.debit)+z.fare L.p L.e) (S.band D)):=by
   rw [band,deg_sub,sub_div,L.debit_deg,L.x_eq,x,sub_add_cancel,band];exact AlmostEq.refl _
 constructor
 · refine S.flow (S.k.slot_twist_back S.ok L.has L.near a b S.k.ready_coat fare)
    (by rw [mul_zero];exact AlmostLE.refl _) ?_
   rw [←L.reverse_pow]
   simp [arc,paid,inset,chart]
 · refine S.flow (S.k.slot_twist S.ok L.has L.near a b S.k.ready_coat fare)
    (by rw [mul_zero];exact AlmostLE.refl _) ?_
   rw [←L.forward_pow]
   simp [arc,paid,inset,chart]
set_option maxHeartbeats 1400000 in
theorem chart_debited (d:S.Modest D):
   (S.adel (D-L.debit)).Flow (S.adel (L.deskRef D)) (L.chart D)∧
   (S.adel (L.deskRef D)).Flow (S.adel (D-L.debit)) (L.chart D).symm:=by
 constructor
 · rw [chart,Iso.hom_trans,S.scalarIso_inv L.lite L.nz,
    S.scalarIso_hom (S.pivot_lite d) (pivot_spec D).1,
    ←S.sv_mul L.lite.inv (S.pivot_lite d)]
   apply S.scalar_flow (d.sub L.modest) (L.modest_ref d) S.spare_hurdle
   refine ((cost_prin _).mul (pivot_spec D).2).mono ?_
   rw [prin_inv,deskRef,deg_sub,L.debit_deg,arch_sub,debit]
   apply le_of_eq;abel
 · rw [chart,Iso.symm_trans,Iso.symm_symm,Iso.hom_trans,S.scalarIso_hom L.lite L.nz,
    S.scalarIso_inv (S.pivot_lite d) (pivot_spec D).1,
    ←S.sv_mul (S.pivot_lite d).inv L.lite]
   obtain ⟨R,r,b⟩:=S.pivot_back D
   apply S.scalar_flow (L.modest_ref d) (d.sub L.modest) r
   refine (b.mul (cost_prin _)).mono ?_
   rw [deskRef,deg_sub,L.debit_deg,arch_sub,debit]
   apply le_of_eq;abel
theorem id_paid (d:S.Modest D):
  (L.paid D).Flow (S.adel (D-L.debit)) (Hom.id _)∧
  (S.adel (D-L.debit)).Flow (L.paid D) (Hom.id _):=by
 rw [show Hom.id _=(L.chart D).symm.hom.comp (L.chart D) by apply Hom.ext;intro;simp]
 exact ⟨(L.chart_debited d).2.comp (L.chart_paid d).1,
   (L.chart_paid d).2.comp (L.chart_debited d).1⟩
theorem align (d:S.Modest D):
  (S.adel D).Align (S.adel (D-L.debit)) (Iso.refl _) (-L.bill):=by
 have f:(L.paid D).Align (S.adel (D-L.debit)) (Iso.refl _) 0:=
  Label.flow_align (L.id_paid d).1 (by rw [Iso.symm_refl];exact (L.id_paid d).2)
 simpa using ((L.paid_belt D).align S.enough).trans f
end Loan
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
open Tariff
open scoped Bounds
variable {z:Station} (S:Stage z)
variable [PlaceAPI]
variable [SQ.Passage]
open Desk
private theorem fg60 (S:Stage z):S.k.f≤z.G:=S.f_le.trans z.ug35
private theorem rg60 (S:Stage z):S.r≤z.G:=S.gaps.2.le.trans (fg60 S)
private theorem invM60 {x:fixed ℝ} (m:S.k.f.Mod x) (n:S.k.f.Mod x⁻¹) (p:0<x):
  S.k.f.Mod ((z.G.res x)⁻¹).val:=by
 rw [←Scale.res_inv (m.mono (fg60 S)) (C38.nz (n.mono (fg60 S)) p)]
 exact B35.resMod (fg60 S) n
theorem stable {U} (h:S.k.f.Mod (S.base.raw U).val):
  z.Stable S.s S.k.f U:=by
 apply S.k.body_stable S.good (x:=0) S.k.f.mod_zero
 rw [base,raw] at h
 have k:S.k.f.Mod (S.D.mult⁻¹).val:=invM60 S S.m_info.2.1 S.m_info.2.2 S.m_info.1
 have q:=k.mul h
 rw [←Scale.R.val_mul,inv_mul_cancel_left₀ S.D.mult_pos.ne'] at q
 exact q
set_option maxHeartbeats 1400000 in
theorem still_iso (i:S.V.Aut)
  (fixed: ∀U,z.Stable S.s S.k.f U→HX.LeAt (S.k.f.eye z.G) (i.image U) U):
  S.base.Still i:=by
 intro U u
 have h:=(fixed U (S.stable (Scale.Mod.mono
  ((C38.changeG (x:=S.base.raw U) (y:=1) (rg60 S)).mp u) S.gaps.2.le))).tiny
 have e:U.delta (i.image U)=2*(i.image U).leak U:=by
  rw [Sub.delta,Sub.leak,Sub.leak,Iso.dim_image,inf_comm];ring
 rw [delta,e,S.slope_def]
 apply (C38.same (rg60 S)).mpr
 unfold pec
 rw [Scale.R.val_zero,sub_zero,Scale.R.val_mul,div_eq_mul_inv,Scale.R.val_mul,
  Scale.R.val_mul]
 have g:S.k.f.Mod (S.D.unit⁻¹).val:=
  invM60 S (Slot.mu35 S.good.1) (Slot.miMu37 S.good) S.s.mu_pos
 have b:S.k.f.Mod (2:z.G.R).val:=by
  rw [←one_add_one_eq_two,Scale.R.val_add,Scale.R.val_one]
  exact S.k.f.mod_one.add S.k.f.mod_one
 rw [mul_comm (2:z.G.R).val _,mul_comm (z.G.res S.k.f.v).val _]
 exact Scale.Tiny.mono (Scale.Tiny.mul_mod (Scale.Tiny.mul_mod
  (Scale.Tiny.mul_mod h b) g) (B35.resMod (fg60 S) (B35.selfMod _))) S.gaps.2.le
theorem still_inverse {a} (pa:S.Lite a) (n:a≠0):
  S.base.Still (S.scalarIso a).symm:=by
 apply S.still_iso
 intro U u
 rw [S.scalarIso_inv pa n]
 exact u.scalar _ pa.inv.price
set_option synthInstance.maxSize 2048 in
def clip (x:(fixed ℝ)):z.G.R:=
 z.G.res' (min S.k.f.v (max (-S.k.f.v) x)) (by
  refine Z37.absmod (Scale.le_def.mp (fg60 S)) (abs_le.mpr ⟨?_,min_le_left ..⟩)
  exact le_min (neg_le_self S.k.f.v_pos.le) (le_max_left ..))
set_option synthInstance.maxSize 2048 in
theorem legal_clip:Legal S.clip:=by
 refine legal_fun fun J _ a=>(Scale.legal_res'.map ?_).app (plot_proof _)
 exact Lift.plot_map₂ (fun x y:ℝ=>min x y) (legal_auto S.k.f.v J)
  (Lift.plot_map₂ (fun x y:ℝ=>max x y) (legal_auto (-S.k.f.v) J) a)
set_option synthInstance.maxSize 2048 in
theorem clip_eq {x} (h:S.r.Mod x):S.clip x=z.G.res x:=by
 unfold clip Scale.res'
 have a:|x|≤S.k.f.v:=le_of_not_gt fun e=>(Scale.lt_def.mp S.gaps.2)
  (B35.down h.abs S.k.f.v_pos.le e.le)
 rw [max_eq_right (abs_le.mp a).1,min_eq_right (abs_le.mp a).2]
set_option synthInstance.maxSize 2048 in
def fee (D:Tariff z.k):=S.clip (S.amount D)
set_option synthInstance.maxSize 2048 in
theorem legal_fee:Legal S.fee:=by
 refine legal_fun fun I _ a=>S.legal_clip.map (Lift.plot_map₂ (fun x y:ℝ=>x/y) ?_ (legal_auto S.N I))
 unfold Tariff.deg
 apply NSA.Transfer.Prog.plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply NSA.Transfer.Prog.plot_push
variable {S} {D E:Tariff z.k}
set_option synthInstance.maxSize 2048 in
theorem Modest.fee_eq (d:S.Modest D):S.fee D=z.G.res (S.amount D):=
 S.clip_eq d.amount
set_option synthInstance.maxSize 2048 in
theorem Modest.fee_mod (d:S.Modest D):(Grow S.D.r (S.fee D) 1):=by
 rw [d.fee_eq];exact D37.grow (rg60 S) (B35.resMod (rg60 S) d.amount)
set_option synthInstance.maxSize 2048 in
theorem Modest.fee_nn (d:S.Modest D) (p:0≤D):0≤ S.fee D:=by
 rw [d.fee_eq];exact B35.nonneg (d.amount.mono (rg60 S)) (S.amount_nn p)
set_option synthInstance.maxSize 2048 in
theorem Modest.fee_add (d:S.Modest D) (e:S.Modest E):S.fee (D+E)= S.fee D+S.fee E:=by
 rw [(d.add e).fee_eq,amount_add,d.fee_eq,e.fee_eq]
 exact Scale.res_add (d.amount.mono (rg60 S)) (e.amount.mono (rg60 S))
set_option synthInstance.maxSize 2048 in
theorem Modest.fee_sub (d:S.Modest D) (e:S.Modest E):S.fee (D-E)= S.fee D-S.fee E:=by
 rw [eq_sub_iff_add_eq,←(d.sub e).fee_add e,sub_add_cancel]
set_option synthInstance.maxSize 2048 in
theorem Loan.fee_debit (L:S.Loan):S.fee L.debit=L.bill:=by
 rw [L.modest.fee_eq,L.debit_amount,bill]
set_option synthInstance.maxSize 2048 in
def HasAlign (S:Stage z) (D:Tariff z.k):=
 ∃i,S.base.Still i∧S.base.Align (S.adel D) i (S.fee D)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
theorem Modest.free (d:S.Modest D) (t:(pec S.r.v (S.amount D) 0)):S.HasAlign D:=by
 refine ⟨(S.scalarIso (pivot D)).symm,S.still_inverse (S.pivot_lite d) (pivot_spec D).1, ?_⟩
 have f:=Label.flow_align (S.reframe D) (S.unframe D)
 have b:z.u.Mod (S.band D):=d.band.mono S.f_le
 have w:S.base.Align (S.arc (S.band D)) (Iso.refl _) 0:=by
  rw [S.amount_eq] at t
  apply Label.flow_align
  · exact S.width z.u.mod_zero b (by rw [zero_sub,mul_neg];have v:=AlmostEq.le (AlmostEq.neg t);rw [neg_zero] at v;exact v)
  rw [Iso.symm_refl]
  exact S.width b z.u.mod_zero (by rw [sub_zero];exact AlmostEq.le t)
 have g:=w.trans f.symm
 rw [Iso.refl_trans,neg_zero,add_zero] at g
 refine g.update S.balanced.len ?_
 rw [d.fee_eq]
 apply (C38.same (rg60 S)).mpr
 rw [Scale.R.val_zero]
 exact AlmostEq.trans (AlmostEq.symm t)
  (Scale.Tiny.mono (Scale.res_approx (d.amount.mono (rg60 S))) (rg60 S))
theorem Loan.equiv (L:S.Loan) (d:S.Modest D):
   S.HasAlign D↔S.HasAlign (D-L.debit):=by
 unfold HasAlign
 rw [d.fee_sub L.modest,L.fee_debit,sub_eq_add_neg (S.fee D)]
 constructor
 · rintro ⟨i,s,a⟩
   exact ⟨i,s,by simpa using a.trans (L.align d)⟩
 · rintro ⟨i,s,a⟩
   exact ⟨i,s,by simpa [add_assoc] using a.trans (L.align d).symm⟩
set_option synthInstance.maxSize 2048 in
theorem Modest.align (d:S.Modest D):S.HasAlign D:=by
 rcases le_total 0 (S.amount D) with p|p
 · obtain ⟨L,_,_,e⟩:=Loan.issue S.k.has₁ S.k.near₁ S.k.coat₁ p d.amount
   apply (L.equiv d).mpr
   apply (d.sub L.modest).free
   rw [amount_sub,L.debit_amount]
   unfold pec
   rw [sub_zero]
   exact AlmostEq.symm e
 · obtain ⟨L,_,_,e⟩:=Loan.issue S.k.has₁ S.k.near₁ S.k.coat₁
    (neg_nonneg.mpr p) d.amount.neg
   rw [←add_sub_cancel_right D L.debit]
   apply (L.equiv (d.add L.modest)).mp
   apply (d.add L.modest).free
   rw [amount_add,L.debit_amount]
   unfold pec
   rw [sub_zero,add_comm,←sub_neg_eq_add]
   exact e
set_option synthInstance.maxSize 2048 in
theorem Modest.balanced (d:S.Modest D):(S.adel D).Balanced (S.fee D):=by
 obtain ⟨_,_,a⟩:=d.align
 simpa using S.balanced.align a
set_option synthInstance.maxSize 2048 in
theorem Modest.tint (d:S.Modest D):S.base.Tint (S.adel D) (S.fee D):=by
 obtain ⟨_,s,a⟩:=d.align
 exact a.tint S.balanced s
set_option synthInstance.maxSize 2048 in
theorem Modest.tint_to (d:S.Modest D) (e:S.Modest E):
  (S.adel D).Tint (S.adel E) (S.fee (E-D)):=by
 rw [e.fee_sub d,sub_eq_add_neg,add_comm]
 exact d.tint.symm.trans e.tint
set_option synthInstance.maxSize 2048 in
theorem Modest.drop {R} (d:S.Modest D) (r:S.Modest R) (p:0≤R):
  (S.adel D).tag.Drop (S.adel (D-R)).tag (S.fee R):=
 Label.drop d.balanced ((d.sub r).tint_to d)
  (S.inc_flow (d.sub r) d (sub_le_self _ p)) (r.fee_nn p) r.fee_mod
  (by rw [sub_sub_cancel];exact AlmostEq.refl _)
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec, AlmostLE → plc, Much → pmc
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
open Tariff
open scoped Bounds
variable {z:Station} (S:Stage z)
variable [PlaceAPI]
variable [SQ.Passage]
open Desk
set_option synthInstance.maxSize 2048 in
def invoice (F:S.V.Flag):=
 -(S.D.mult*F.lift (fun U=>(S.k.body S.s 0).d U))
set_option synthInstance.maxSize 2048 in
private theorem legal60:Legal (fun U=>(S.k.body S.s 0).d U):=by
 refine legal_fun fun I _ u=>?_
 have a:=legal_auto S.base I
 exact (((((Bundle.legal_d (W:=S.k.curve)).map (legal_auto S.V I)).app a.1).app a.2.1).app u).app
  (legal_auto S.k.roof.fast I)
set_option synthInstance.maxSize 2048 in
theorem legal_invoice:Legal S.invoice:=by
 refine legal_fun fun I _ u=>Scale.legal_neg.map ?_
 exact (Scale.legal_mul.map (legal_auto S.D.mult I)).app
  (((Flag.legal_lift.map (legal_auto S.V I)).app u).app (S.legal60 I))
set_option synthInstance.maxSize 2048 in
theorem invoice_eq (F):S.invoice F= S.base.cost F:=by
 unfold invoice Label.cost
 rw [←Flag.lift_mul _ _ S.D.mult S.legal60]
 exact congrArg (fun f=> -F.lift f) (funext fun U=>(S.raw 0 U).symm)
set_option synthInstance.maxSize 2048 in
def levy:Levy S.V:=S.base.levy S.len
set_option synthInstance.maxSize 2048 in
abbrev height:=S.levy.cost
set_option synthInstance.maxSize 2048 in
theorem legal_height:Legal S.height:=S.levy.legal_cost
set_option synthInstance.maxSize 2048 in
theorem penalty_height {I:NSA.Obj.{3}} {F:I→S.V.Flag} (hF:Richly F):
  Penalty (fun i=>S.height (F i)):=by
 change Penalty (fun i=>(F i).lift S.base.rate)
 refine Flag.penalty_lift (g:=fun _=>S.base.rate) hF ?_ (TwoWay.const _) (TwoWay.const _)
 intro J f h U u
 exact Label.penalty_rate (Y:=fun _=>S.V) (B:=fun _=>S.base)
  ⟨legal_fun fun _ _ _=>(legal_all S.V).plot,OnKernel.all fun _ _=>HEq.rfl⟩
  ⟨legal_fun fun _ _ _=>(legal_all S.base).plot,OnKernel.all fun _ _=>HEq.rfl⟩ u
set_option synthInstance.maxSize 2048 in
theorem height_nn (F):0≤ S.height F:=S.levy.nonneg F
theorem home:S.base.Home:=⟨S.len,S.balanced⟩
set_option synthInstance.maxSize 2048 in
theorem rate (U):(pec S.D.r (S.base.deg U) (-S.levy.rate U)):=
 S.home.rate_eq U
set_option synthInstance.maxSize 2048 in
private theorem below60 (S:Stage z):S.r≤z.G:=S.gaps.2.le.trans (S.k.fu37.trans z.ug35)
theorem height_le {F:S.V.Flag} {c} (w:F.box c) (m:S.r.Mod c):
  (plc S.D.r (S.height F) (S.invoice F)):=by
 rw [invoice_eq]
 exact S.home.cost w (C38.rise (below60 S) m)
set_option synthInstance.maxSize 2048 in
theorem recover {F:S.V.Flag} {c} (w:F.box c) (p:0≤c) (m:S.r.Mod c):
  ∃Y:S.V.Flag,Y.box c∧
   (plc S.D.r (S.invoice Y+S.D.slope*(F.d₁ Y/S.V.dim)) (S.height F)):=by
 simp only [S.invoice_eq]
 exact S.home.repair p (C38.rise (below60 S) m) w
set_option synthInstance.maxSize 2048 in
theorem recover_near {F:S.V.Flag} {c} (w:F.box c) (p:0≤c) (m:S.r.Mod c)
  (cheap:(Grow S.D.r (S.height F) 1))
  {v:z.G.R} (r:(Grow v S.D.r 1)) (below:(pmc v 1 S.D.slope)):
  ∃Y:S.V.Flag,Y.box c∧
    (plc S.D.r (S.invoice Y) (S.height F))∧(pmc v (F.d₁ Y/S.V.dim) 1):=by
 obtain ⟨Y,y,b⟩:=S.recover w p m
 refine ⟨Y,y,?_⟩
 let e:=F.d₁ Y/S.V.dim
 have n:0≤S.D.slope*e:=mul_nonneg S.D.slope_nn (div_nonneg (F.d₁_nonneg Y) S.dim_pos.le)
 refine ⟨AlmostLE.trans (AlmostLE.of_le (le_add_of_nonneg_right n)) b,?_⟩
 have h:plc S.D.r 0 (S.invoice Y):=AlmostLE.trans (AlmostLE.of_le (S.height_nn Y)) (S.height_le y m)
 have k:plc S.D.r (S.D.slope*e) (S.height F):=
  almost_shift b h (by dsimp [e];abel)
 have g:=Much.grow (show pmc S.D.r (max (S.D.slope*e-S.height F) 0) 1 from k)
 have t:Grow S.D.r (S.D.slope*e) 1:=by
  apply Grow.trans _ (g.add cheap)
  apply Grow.of_abs_le
  rw [abs_of_nonneg n]
  apply le_trans _ (le_abs_self _)
  linarith only [le_max_left (S.D.slope*e-S.height F) 0]
 intro u
 apply below
 refine Grow.trans ?_ (t.change r)
 simpa only [mul_one] using (Grow.refl S.D.slope).mul u
set_option synthInstance.maxSize 2048 in
theorem scalar_loss {U} (cheap:(Grow S.D.r (S.base.deg U) 1))
  {a} (p:S.k.f.Mod (z.price (z.scalar a))):
  (plc S.D.r ((Levy.loss (S.sv a)).rate U) 0):=by
 obtain ⟨V,v⟩:=S.base.recovery U
 obtain ⟨_,near,c⟩:=S.balanced.recovery cheap v
 have leak:S.k.f.Tiny ((S.sv a).image V |>.leak V).val:=
  ((S.stable (U:=V) (Scale.Mod.mono
    ((C38.changeG (x:=S.base.raw V) (y:=1) (below60 S)).mp c) S.gaps.2.le)).scalar _ p).tiny
 have ineq:
    (Levy.loss (S.sv a)).rate U≤((S.sv a).image V).leak V/S.D.unit+S.D.delta U V:=by
  change ((S.sv a).image U).leak U/S.V.dim≤_
  rw [S.dim,delta,←add_div]
  refine div_le_div_of_nonneg_right ?_ S.D.unit_pos.le
  (simp only [Sub.delta] at*; nlinarith [((S.sv a).image U).leak_triangle ((S.sv a).image V) U,((S.sv a).image V).leak_triangle V U,(S.sv a).leak_image_le U V])
 have fg:=S.k.fu37.trans z.ug35
 have u:S.k.f.Mod (S.D.unit⁻¹).val:=by
  change S.k.f.Mod ((z.G.res S.s.mu)⁻¹).val
  rw [←Scale.res_inv ((Slot.mu35 S.good.1).mono fg) (C38.nz ((Slot.miMu37 S.good).mono fg) S.s.mu_pos)]
  exact B35.resMod fg (Slot.miMu37 S.good)
 have a0:pmc S.D.r (((S.sv a).image V).leak V/S.D.unit) 1:=by
  intro bad
  have q:Grow S.r.v 1 (((S.sv a).image V).leak V/S.D.unit).val:=
    (C38.changeG (x:=1) (y:=((S.sv a).image V).leak V/S.D.unit) (below60 S)).mp bad
  rw [div_eq_mul_inv,Scale.R.val_mul] at q
  exact Scale.Tiny.mono (Scale.Tiny.mul_mod leak u) S.gaps.2.le q
 refine AlmostLE.trans (AlmostLE.of_le ineq) ?_
 have l:=Much.add a0 near
 exact Grow.trans_much (Grow.of_abs_le (by
  rw [sub_zero,max_eq_left ((Levy.loss (S.sv a)).nn U |>.trans ineq)])) l
set_option synthInstance.maxSize 2048 in
theorem scalar_fee {F:S.V.Flag} {c} (w:F.box c) (p:0≤c) (m:S.r.Mod c)
  (cheap:(Grow S.D.r (S.height F) 1))
  {a} (price:S.k.f.Mod (z.price (z.scalar a))):
  (plc S.D.r ((Levy.loss (S.sv a)).cost F) 0):=by
 let l:=Levy.loss (S.sv a)
 refine S.levy.test_le w p (C38.rise (below60 S) m) cheap _ l.bot l.top ?_ l.legal_rate
 intro U
 refine ⟨?_,fun h=>S.scalar_loss (AlmostEq.bounded (S.rate U) (Grow.trans (Grow.of_abs_le (abs_neg _).le) h)) price⟩
 have:l.rate U≤1:=by
  change ((S.sv a).image U).leak U/S.V.dim≤1
  refine (div_le_one S.dim_pos).mpr ((Sub.leak_le_dim _ _).trans ?_)
  simpa using Sub.dim_mono (le_top (a:=(S.sv a).image U))
 change (Grow S.D.r (max (l.rate U) 0) 1)
 exact Grow.of_abs_le (by rw [abs_of_nonneg (le_max_right ..),abs_one];exact max_le this zero_le_one)
set_option synthInstance.maxSize 2048 in
def Free (g:Scale) (i:S.V.Aut):=
 g≤z.h∧g.Tiny (S.D.mult*(S.k.body S.s 0).pole (S.k.body S.s 0) i).val
set_option synthInstance.maxSize 2048 in
theorem free_of_flow {i:S.V.Aut} (h:S.base.Flow S.base i):S.Free S.r i:=by
 refine ⟨S.gaps.2.le.trans (S.k.fu37.trans (z.ur35.trans z.on_h.2.le)),?_⟩
 rw [Label.Flow,Label.dress_eq S.base S.base i.hom i.hom (by simp [base,arc])] at h
 change (plc S.D.r (S.D.mult*(S.k.body S.s 0).pole (S.k.body S.s 0) i) 0) at h
 have k:=(C38.pass (x:=S.D.mult*(S.k.body S.s 0).pole (S.k.body S.s 0) i)
  (y:=0) (below60 S)).mp h
 have a:S.k.f≤z.h:=S.k.fu37.trans (z.ur35.trans z.on_h.2.le)
 have p:=B35.weaken a ((S.k.body S.s 0).pole_nonneg (S.k.body S.s 0) i)
 have m:S.k.f.Mod S.D.mult.val:=B35.resMod (S.k.fu37.trans z.ug35) S.m_info.2.1
 have n:=AlmostLE.mul_left_nonneg p (D37.lo S.D.mult_pos.le) m
 rw [mul_zero] at n
 rw [Scale.R.val_zero,Scale.R.val_mul] at k
 have eq:=AlmostLE.antisymm k (B35.weaken S.gaps.2.le n)
 unfold AlmostEq at eq
 rw [sub_zero] at eq
 exact eq
set_option synthInstance.maxSize 2048 in
theorem free_ver {A} {i:S.V.Aut} (e:i.hom=z.ver S.s A)
  {g} (lo:S.k.f≤ g) (hi:g≤z.u) (price:g.Tiny (z.price A)):
  S.Free g i:=by
 have p:z.u.Mod (z.price A):=(Scale.Tiny.mod price).mono hi
 have b:=ver_price S.k S.ok (x:=0) z.u.mod_zero S.k.ready_coat p
 rw [←e] at b
 have t:g.Tiny (z.price A*S.s.nu):=Scale.Tiny.mul_mod price ((Slot.nu35 S.good.1).mono lo)
 have c:(plc z.u.v (((S.k.body S.s 0).pole (S.k.body S.s 0) i).val) (z.price A*S.s.nu)):=b.pole
 refine ⟨hi.trans (z.ur35.trans z.on_h.2.le),?_⟩
 let x:=(S.k.body S.s 0).pole (S.k.body S.s 0) i
 have lower:plc g.v 0 x.val:=B35.weaken (hi.trans (z.ur35.trans z.on_h.2.le))
  ((S.k.body S.s 0).pole_nonneg (S.k.body S.s 0) i)
 have upper:plc g.v x.val 0:=AlmostLE.trans (B35.weaken hi c) (B35.bound t (sub_zero _).le)
 have b:=AlmostLE.antisymm upper lower
 unfold AlmostEq at b
 rw [sub_zero] at b
 change g.Tiny x.val at b
 rw [Scale.R.val_mul,mul_comm]
 exact b.mul_mod ((B35.resMod (S.k.fu37.trans z.ug35) S.m_info.2.1).mono lo)
variable {S} {g:Scale} {i:S.V.Aut}
theorem Free.rate (h:S.Free g i) (U):
  (plc g.v ((S.levy.rate (i.image U)).val) ((S.levy.rate U).val)):=by
 have p:=S.base.rate_move i U
 rw [Label.dress_eq S.base S.base i.hom i.hom (by simp [base,arc])] at p
 change (plc (z.G.res z.h.v) (S.levy.rate (i.image U)) (S.levy.rate U+S.D.mult*(S.k.body S.s 0).pole (S.k.body S.s 0) i)) at p
 have pr:=(C38.pass (x:=S.levy.rate (i.image U))
  (y:=S.levy.rate U+S.D.mult*(S.k.body S.s 0).pole (S.k.body S.s 0) i) z.on_G.2.1.le).mp p
 rw [Scale.R.val_add] at pr
 exact almost_shift (B35.weaken h.1 pr) (B35.bound h.2 (sub_zero _).le) (by abel)
set_option synthInstance.maxSize 2048 in
theorem Free.height {F:S.V.Flag} (h:S.Free g i) {c} (w:F.box c) (p:0≤c)
   (m:g.Mod c):
   (plc (z.G.res g.v) (S.height (i.move F)) (S.height F)):=by
 unfold Stage.height Levy.cost
 rw [i.lift_move F _ S.levy.legal_rate]
 have u:=h.1.trans z.on_G.2.1.le
 have k:Legal (fun a=>S.levy.rate (i.image a)):=
   legal_fun fun _ _ e=>S.levy.legal_rate.map (i.cutMap.legal.map e)
 rw [Flag.lift_layer _ _ k,Flag.lift_layer _ _ S.levy.legal_rate]
 apply Piece.Layer.both
 intro x
 dsimp only [Piece.Layer.Rule.Goal]
 rw [Flag.density_val,Flag.density_val,HX.Obj.Flag.cut_zero]
 rcases le_or_gt x (-c) with lo|lo
 · left;rw [ite_eq_left (by nlinarith),w.low lo];simp
 rcases le_or_gt x c with hi|hi
 · right
   refine ⟨?_,Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg p];exact abs_le.mpr ⟨lo.le,hi⟩)) (C38.rise u m)⟩
   have le:(plc (z.G.res g.v) (S.levy.rate (i.image (F.cut x))) (S.levy.rate (F.cut x))):=by
    exact (C38.pass u).mpr (h.rate (F.cut x))
   split<;> simpa [S.levy.top,S.levy.bot] using le
 · left;rw [ite_eq_right (by nlinarith),w.high hi];simp
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plc, Much → pmc
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square NSA Growth Igneous Tally
namespace Archive
open MW Arena ScaleSeq
variable [PlaceAPI] (z:Archive)
set_option synthInstance.maxSize 2048 in
abbrev harpSQ:=z.vf
set_option synthInstance.maxSize 2048 in
private theorem harpThin60 (n:ℕ) (k:n<3000000):
   (pmc (QS n).v hiSlot.ell 1)∧(pmc (QS n).v (1/hiSlot.nu*hiSlot.self) 1):=by
 have u:hiSlot.t^2=wickRatio:=by
   rw [hiSlot_eq.2.2,(trop_hsqrt _).2,max_eq_left (inv_pos.mpr (Q_pos 10000000)).le]
 have t:(QS 3000000).Tiny hiSlot.t:=by
   apply D37.sq
   rw [u]
   exact K36.inv (fun v=>Q_gap (by decide:3000000<10000000) (Grow.change v (QS_cmp _).1))
 refine ⟨?_,?_⟩
 · rw [Slot.ell,hiSlot_eq.2.1]
   exact K36.inv (fun v=>Q_gap k (Grow.change v (QS_cmp _).1))
 have c (s:Slot):s.self*s.ell≤2*(2*(s.t*s.nu)):=by
   refine (mul_le_mul_of_nonneg_right s.self_bounds.2 s.ell_pos.le).trans ?_
   have j:s.t*s.ell≤ s.nu*(2*s.a):=
    ((div_le_iff₀ s.b_pos).mp s.nu_bounds.1).trans (mul_le_mul_of_nonneg_left s.b_le s.nu_pos.le)
   field_simp [s.a_pos]
   nlinarith only [mul_le_mul_of_nonneg_left j s.t_pos.le]
 have b:(QS 3000000).Tiny (hiSlot.t*(2*2)*hiSlot.ell⁻¹):=by
   rw [Slot.ell,hiSlot_eq.2.1,inv_inv]
   exact (t.mul_mod ((B35.twoMod _).mul (B35.twoMod _))).mul_mod (QS_cmp _).2
 refine Grow.trans_much (K36.rise (mul_nonneg (div_nonneg zero_le_one hiSlot.nu_pos.le)
   hiSlot.self_pos.le) ?_) (b.mono (QS_strictMono.monotone k.le))
 rw [one_div,inv_mul_eq_div,div_le_iff₀ hiSlot.nu_pos]
 have e:=c hiSlot
 have r:hiSlot.self≤2*(2*(hiSlot.t*hiSlot.nu))*hiSlot.ell⁻¹:=
   (le_div_iff₀ hiSlot.ell_pos).mpr e |>.trans_eq (div_eq_mul_inv _ _)
 exact r.trans_eq (by ring)
abbrev harpFloor:Stage z.main where
 k:=z.harpSQ
 s:=hiSlot
 u:=1
 r:=topS
 gaps:=⟨lt_of_le_of_lt bot_le (QS_strictMono (by decide:0<1260000)),
  QS_strictMono (by decide:1260000<40000000+1)⟩
 good:=Slot.good37 good_hi (QS_strictMono.monotone (by decide:10000000≤40000000+1))
 unit:=⟨zero_lt_one,z.harpSQ.f.mod_one,by rw [inv_one];exact z.harpSQ.f.mod_one⟩
 thin:=harpThin60 1260000 (by decide)
set_option synthInstance.maxSize 2048 in
abbrev harpStage:Stage z.main:=
 { z.harpFloor with
   r:=QS 1000002
   gaps:=⟨lt_of_le_of_lt bot_le (QS_strictMono (by decide:0<1000002)),
    QS_strictMono (by decide:1000002<40000000+1)⟩
   thin:=harpThin60 1000002 (by decide) }
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
def ClearHarp (X:z.Z.Pt):Prop:=
 ∃Y,z.Z.Projects Y X∧
  (plc topS.v ((z.harpStage.height Y).val) 0)
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem stageMove60 {q:Station} (S:Stage q) (r:Scale)
  (g:⊥ <r∧r< S.k.f)
  (t:pmc r.v S.s.ell 1∧pmc r.v (S.u/S.s.nu*S.s.self) 1) (Y:S.V.Flag):
  ({ S with r:=r,gaps:=g,thin:=t }:Stage q).height Y= S.height Y:=by
 cases S
 rfl
theorem harp_height (Y):z.harpStage.height Y=z.harpFloor.height Y:=
 stageMove60 z.harpFloor _ z.harpStage.gaps z.harpStage.thin Y
set_option maxRecDepth 4096 in
theorem clearHarp_of_invoice {X:z.Z.Pt} {Y}
  (p:z.Z.Projects Y X)
  (h:(plc topS.v ((z.harpFloor.invoice Y).val) 0)):z.ClearHarp X:=by
 obtain ⟨c,m,w⟩:=p.fits
 refine ⟨_,p,?_⟩
 rw [z.harp_height]
 have l:=z.harpFloor.height_le w m
 rw [z.harpFloor.r_def] at l
 change (plc (z.main.G.res topS.v) _ _) at l
 have e:topS≤z.main.G:=z.harpFloor.gaps.2.le.trans (z.harpFloor.k.fu37.trans z.main.ug35)
 exact AlmostLE.trans ((C38.pass (x:=z.harpFloor.height Y) (y:=z.harpFloor.invoice Y) e).mp l) h
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plc
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Stage
open NSA Growth HX HX.Obj Square
open scoped Square.CastFees Bounds
variable [PlaceAPI] [SQ.Passage]
 {z:Station} (S:Stage z)
theorem volume:S.V.volumeUnit= S.V.dim:=
 z.volumeUnit_X_eq_dim (Slot.good37 S.good S.k.fu37)
set_option synthInstance.maxSize 2048 in
def K:=4*S.D.slope/S.D.unit
namespace Bounds
end Bounds
theorem rate_lip (U V):
  |S.levy.rate U-S.levy.rate V| ≤ S.K*(U.leak V+V.leak U):=by
 rw [K,div_mul_eq_mul_div,mul_div_assoc]
 exact S.base.rate_lip S.len U V
set_option synthInstance.maxSize 2048 in
theorem height_lip (X Y): |S.height X-S.height Y| ≤ S.K*X.d₁ Y:=
 X.lift_lip Y _ _ S.rate_lip S.levy.legal_rate
set_option synthInstance.maxSize 2048 in
@[simp] theorem height_zero:S.height 0=0:=by simp [height,Levy.cost]
set_option synthInstance.maxSize 2048 in
def Lens (g:Scale):=S.k.f≤ g∧g≤z.h
theorem lens_u:S.Lens z.u:=⟨S.k.fu37,z.ur35.trans z.on_h.2.le⟩
namespace Lens
variable {S} {g:Scale} (h:S.Lens g)
include h
theorem below:g<z.G:=h.2.trans_lt z.on_G.2.1
set_option synthInstance.maxSize 2048 in
abbrev view:=S.V.volView g h.below.le
set_option synthInstance.maxSize 2048 in
theorem spec:LiftSpec g (fun U=> -S.levy.rate U) S.K where
 mono:=h.below.le
 legal_f:=legal_fun fun _ _ a=>Scale.legal_neg.map (S.levy.legal_rate.map a)
 super U V:=by
  change (plc _ (-S.base.rate U+ -S.base.rate V) (-S.base.rate _+ -S.base.rate _))
  have q:=S.base.rate_submod U V
  have k:plc (z.G.res g.v) (S.base.rate (U⊓V)+S.base.rate (U⊔V))
    (S.base.rate U+S.base.rate V):=by
   apply (C38.pass h.below.le).mpr
   exact B35.weaken h.2 ((C38.pass z.on_G.2.1.le).mp q)
  exact almost_shift k (AlmostLE.refl (0:z.G.R)) (by abel)
 lip U V:=by rw [neg_sub_neg,abs_sub_comm];exact S.rate_lip U V
 nonneg:=div_nonneg (mul_nonneg (by norm_num) S.D.slope_nn) S.D.unit_pos.le
 bound:=by
  rw [S.dim,K,div_mul_cancel₀ _ S.D.unit_pos.ne',S.slope_def,Scale.R.val_mul]
  have a:g.Mod (4:z.G.R).val:=by
   rw [show (4:z.G.R)=2+2 by norm_num,Scale.R.val_add]
   have v:g.Mod (2:z.G.R).val:=by
    rw [←one_add_one_eq_two,Scale.R.val_add,Scale.R.val_one]
    exact g.mod_one.add g.mod_one
   exact v.add v
  exact a.mul ((B35.resMod (S.k.fu37.trans z.ug35) (B35.selfMod _)).mono h.1)
variable {X Y:S.V.Flag}
set_option synthInstance.maxSize 2048 in
theorem unit:h.view.unit= S.D.unit:=S.volume.trans S.dim
set_option synthInstance.maxSize 2048 in
theorem small (x:X.Fits g):g.Mod (S.height X).val:=by
 have m:=h.view.small_d₁ x Flag.fits_zero
 have r:=h.spec.bound.mul m
 change g.Mod ((S.K*S.V.dim).val*(X.d₁ 0/h.view.unit).val) at r
 rw [←Scale.R.val_mul,h.unit,←S.dim,mul_assoc,mul_div_cancel₀ _ S.dim_pos.ne'] at r
 have y:=S.height_lip X 0
 rw [height_zero,sub_zero] at y
 exact D37.ma r y
theorem same (x:X.Fits g) (y:Y.Fits g)
  (e:h.view.project X x=h.view.project Y y):
  g.res (S.height X)= g.res (S.height Y):=by
 have t:=h.view.project_eq.mp e
 have r:=Scale.Tiny.mul_mod t h.spec.bound
 change g.Tiny ((X.d₁ Y/h.view.unit).val*(S.K*S.V.dim).val) at r
 rw [mul_comm,←Scale.R.val_mul,h.unit,←S.dim,mul_assoc,mul_div_cancel₀ _ S.dim_pos.ne'] at r
 refine (Scale.res_eq_iff (h.small x) (h.small y)).mpr ?_
 unfold AlmostEq
 rw [←Scale.R.val_sub]
 exact Grow.trans_much (Grow.of_abs_le
  ((Scale.R.val_le.mpr (S.height_lip X Y)).trans (le_abs_self _))) r
theorem sort (x:X.Fits g) (y:Y.Fits g):
  (plc (z.G.res g.v) (S.height (X⊓Y)+S.height (X⊔Y)) (S.height X+S.height Y)):=by
 have:=h.spec.sort x y
 simp only [Flag.lift_neg _ S.levy.rate S.levy.legal_rate] at this
 unfold height Levy.cost;exact almost_shift this (AlmostLE.refl (0:z.G.R)) (by ring)
set_option synthInstance.maxSize 2048 in
theorem convex (x:X.Fits g) (y:Y.Fits g) {t} (l:0≤ t) (r:t≤1):
  (plc (z.G.res g.v) (S.height (X.seg Y t)) ((1-z.G.res t)*S.height X+z.G.res t*S.height Y)):=by
 have:=h.spec.seg x y l r
 simp only [Flag.lift_neg _ S.levy.rate S.levy.legal_rate] at this
 unfold height Levy.cost;exact almost_shift this (AlmostLE.refl (0:z.G.R)) (by ring)
set_option synthInstance.maxSize 2048 in
def reading (p:h.view.Pt):=g.res (S.height (h.view.exists_project p).choose)
theorem reading_project (x:X.Fits g):
  h.reading (h.view.project X x)= g.res (S.height X):=
 let ⟨_,e⟩:=(h.view.exists_project _).choose_spec
 h.same _ x e
theorem legal_reading:Legal h.reading:=by
 apply legal_fun;intro I p lp
 obtain ⟨x,l,b,rfl⟩:=Arena.Obj.projects lp.asLegal
 obtain ⟨f,e⟩:=(show Legal (fun i=>S.height (x i)) from legal_fun fun _ _ a=>S.legal_height.map (l.map a)).approxRes
 simp-index only [h.reading_project]
 have ef (i):Growth.AlmostEq g.v (f i) (S.height (x i)).val:=Scale.Tiny.mono (e i) h.below.le
 have mf (i):g.Mod (f i):=AlmostEq.bounded (ef i) (h.small (b i))
 rw [show (fun i=>g.res (S.height (x i)))=(fun i=>g.res (f i)) from funext fun i=>
  ((Scale.res_eq_iff (mf i) (h.small (b i))).mpr (ef i)).symm]
 exact plot_iff_legal.mpr (g.legal_res_of_mod (legal_ieval_const f) mf)
set_option synthInstance.maxSize 2048 in
def loss:Arena.Loss h.view where
 toFun:=h.reading
 legal_to:=h.legal_reading
 penalty J x hx:=by
  obtain ⟨F,hF,b,rfl⟩:=Arena.Obj.rich_projects hx
  simp-index only [h.reading_project]
  exact (S.penalty_height hF).coarsen h.below.le (fun i=>Scale.res_approx (h.small (b i)))
 convex p q t l r:=by
  obtain ⟨X,x,rfl⟩:=h.view.exists_project p
  obtain ⟨Y,y,rfl⟩:=h.view.exists_project q
  let a:(fixed ℝ):=min 1 (max 0 t.val)
  have b:0≤a∧a≤1:=by unfold a;exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  have ma:g.Mod a:=B35.down g.mod_one b.1 b.2
  have ta:t=g.res a:=by
   unfold a
   rw [Scale.res_min g.mod_one (g.mod_zero.max t.mod),Scale.res_max g.mod_zero t.mod,
    Scale.res_val,Scale.res_one,Scale.res_zero,max_eq_right l,min_eq_right r]
  rw [ta,
   ←h.view.project_seg x y ma]
  simp-index only [h.reading_project]
  have k:=Shade.res h.below.le ma
  have f {Z:S.V.Flag} (z:Z.Fits g):=Shade.read h.below.le (h.small z)
  exact ((f (x.seg y a)).le ((((Shade.one h.below.le).sub k).mul (f x)).add
   (k.mul (f y)))).mpr (h.convex x y b.1 b.2)
 shift p t:=by
  obtain ⟨X,x,rfl⟩:=h.view.exists_project p
  rw [←g.res_val t,
   ←h.view.project_shift x (ma:=h.view.up t.mod) t.mod,
   reading_project,reading_project]
  rw [height,Levy.shift]
 sort p q:=by
  obtain ⟨X,x,rfl⟩:=h.view.exists_project p
  obtain ⟨Y,y,rfl⟩:=h.view.exists_project q
  rw [←h.view.project_inf,←h.view.project_sup]
  simp-index only [h.reading_project]
  have f {Z:S.V.Flag} (u:Z.Fits g):=Shade.read h.below.le (h.small u)
  exact (((f (x.inf y)).add (f (x.sup y))).le ((f x).add (f y))).mpr (h.sort x y)
 nonneg p:=by
  obtain ⟨X,x,rfl⟩:=h.view.exists_project p
  rw [reading_project]
  exact B35.nonneg (h.small x) (D37.lo (S.height_nn X))
 zero:=by
  rw [←h.view.project_zero,reading_project,height_zero]
  exact g.res_zero
theorem loss_project (x:X.Fits g):
 h.loss (h.view.project X x)= g.res (S.height X):=h.reading_project x
theorem shade (x:X.Fits g):
  Shade (S.height X) (h.loss (h.view.project X x)):=by
 rw [loss_project];exact Shade.read h.below.le (h.small x)
end Lens
end OAI.NumberTheory.RankCircuits.MW.Stage
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Dense Obj NSA.Transfer NSA.Transfer.Prog NSA.Pin35
open NSA.ShelfModel hiding Letter
open scoped Classical
namespace Params
variable (z:Params)
private lemma scale59 (a:Hy ℤ) (M:z.intGrid):a•M=(a•(1:z.intGrid))*M:=by
 obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,x,ha⟩:=(rep_std j ℤ).exists_rep a
 obtain ⟨s,X,hM⟩:=(rep_gridAt (α:=ℤ) (h.reidx r)).exists_rep M
 obtain ⟨u,_,e⟩:=reindex_of_eventually ((rep_finite ((h.reidx r).reidx s)).mp (inferInstance:HFinite z.coords).out)
 have d:=((h.reidx r).reidx s).reidx u
 let A:=fun i=>D (r (s (u i)))
 have h1:Rep u.stage (1:z.intGrid) (fun i=>(1:Matrix (A i) (A i) ℤ)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d)
 have sm {N:z.intGrid} {Y:∀ i,Matrix (A i) (A i) ℤ} (p:Rep u.stage N Y):
   Rep u.stage (a•N) (fun i=>x (s (u i))•Y i):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d) ((ha.reidx s).reidx u)) p)
 have mul:Rep u.stage ((a•(1:z.intGrid))*M) (fun i=>letI:=@Fintype.ofFinite _ (e i)
   (x (s (u i))•(1:Matrix (A i) (A i) ℤ))*X (u i)):=
  rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact e)
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d)
    (sm h1)) (hM.reidx u)))
 refine ((sm (hM.reidx u)).eq_iff mul).mpr ?_
 filter_upwards with i
 letI:=@Fintype.ofFinite _ (e i)
 exact (by rw [Matrix.smul_mul,Matrix.one_mul]:
  x (s (u i))•X (u i)=(x (s (u i))•(1:Matrix (A i) (A i) ℤ))*X (u i))
end Params
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj}
structure Paddle (z:Params) (X:C.Obj) where
 act:z.intGrid→((OAI.NumberTheory.RankCircuits.HX.Hom X X))
 legal:Legal act
 one:act 1=Hom.id _
 add (M N):act (M+N)=act M+act N
 mul (M N):act (M*N)=(act M).comp (act N)
namespace Paddle
open scoped Classical
variable {z:Params} (p:Paddle z X)
lemma zero:p.act 0=0:=by
 have h:=p.add 0 0
 have q:(0:z.intGrid)+0=0:=by
  refine (ask (ad start z.coords) _).use ?_
  rintro ⟨_,D⟩
  exact zero_add _
 rw [q] at h
 simpa using h.symm
def wheel:Turnstile X where
 act x:=p.act (x•1)
 legal:=legal_fun fun W _ h=>p.legal.map
  (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
   (legal_auto z.coords W)) h) (legal_auto (1:z.intGrid) W)))
 one:=by
  rw [←p.one]
  apply congrArg p.act
  refine (ask (ad start z.coords) _).use ?_
  rintro ⟨_,D⟩
  exact one_smul ℤ (1:Matrix D D ℤ)
 add a b:=by
  rw [←p.add]
  apply congrArg p.act
  refine (ask (ad (ad (ad start z.coords) a) b) _).use ?_
  rintro ⟨⟨⟨_,D⟩,a⟩,b⟩
  exact add_smul (a:ℤ) (b:ℤ) (1:Matrix D D ℤ)
 mul a b:=by
  rw [←p.mul]
  apply congrArg p.act
  rw [←z.scale59]
  refine (ask (ad (ad (ad start z.coords) a) b) _).use ?_
  rintro ⟨⟨⟨_,D⟩,a⟩,b⟩
  exact mul_smul (a:ℤ) (b:ℤ) (1:Matrix D D ℤ)
lemma wheel_nat (a:(fixed ℕ)):p.wheel.act a=p.act (a•1):=by
 apply congrArg p.act
 refine (ask (ad (ad start z.coords) a) _).use ?_
 rintro ⟨⟨_,D⟩,a⟩
 exact natCast_zsmul (1:Matrix D D ℤ) a
lemma scale (a:(fixed ℤ)) (M):p.act (a•M)=(p.wheel.act a).comp (p.act M):=by
 rw [z.scale59,p.mul]
 rfl
variable (U:X.Sub)
def strain (M:z.intGrid):(OAI.NumberTheory.RankCircuits.HX.Hom U.obj U.quo):=
 U.proj.comp ((p.act M).comp U.inc)
lemma legal_strain:Legal (p.strain U):=by
 refine legal_fun fun W _ h=>?_
 have q:=(((((Hom.legal_comp W).app (legal_all U.obj W)).app (legal_all X W)).app
  (legal_all X W)).app (p.legal.map h)).app (legal_auto U.inc W)
 exact (((((Hom.legal_comp W).app (legal_all U.obj W)).app (legal_all X W)).app
  (legal_all U.quo W)).app (legal_auto U.proj W)).app q
def Stores (M:z.intGrid):Prop:=(p.act M).image U≤U
lemma stores_iff (M):p.Stores U M↔p.strain U M=0:=by
 rw [Stores,Hom.image_le_iff,strain]
 constructor
 · intro h;apply Hom.ext;intro x;simp;exact h (U.inc_mem _)
 · intro h x hx
   obtain ⟨x,rfl⟩:=Sub.exists_inc hx
   simpa using congrArg (fun f:(OAI.NumberTheory.RankCircuits.HX.Hom U.obj U.quo)=>f x) h
lemma strain_add (M N):p.strain U (M+N)=p.strain U M+p.strain U N:=by
 apply Hom.ext;intro x;simp [strain,p.add]
lemma strain_zero:p.strain U 0=0:=by apply Hom.ext;intro x;simp [strain,p.zero]
lemma strain_scale (a:G.Integer) (M):
  p.strain U ((a:(fixed ℤ))•M)=a•p.strain U M:=by
 apply Hom.ext;intro x
 simp only [strain,p.scale,p.wheel.small,Hom.comp_apply,smul_apply,←smul_el,Dense.map_smul]
lemma sandwich (M) {A B} (ha:p.Stores U A) (hb:p.Stores U B):
  p.strain U (A*M*B)=
   ((p.act A).quoMap U U ha).comp ((p.strain U M).comp ((p.act B).subMap U U hb)):=by
 unfold Stores at ha hb
 apply Hom.ext;intro x
 simp only [strain,p.mul,Hom.comp_apply,Hom.quoMap_proj,Hom.inc_subMap]
def runner:Runner U.obj U.quo where
 read d A:=p.strain U (z.run d A)
 legal:=by
  refine legal_fun fun _ _ h=>plot_fun fun W r _ l=>?_
  exact (p.legal_strain U).map (plot_read _ _ _ (plot_push _ _
   (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
    (legal_auto z.coords W)) (legal_auto z.spot W)) (h.reindex r)) l))
structure Loaded:Prop where
 paddles (i):p.Stores U (z.paddle i)
 scalar (a):(p.wheel.act a).image U≤U
variable {p U}
lemma Loaded.wing (h:p.Loaded U) (s r):p.Stores U (z.wing s r):=by
 obtain ⟨i,e⟩:=z.wing_eq s r
 rw [e];exact h.paddles i
lemma Loaded.rules (h:p.Loaded U):(p.runner U).Rules z.depth where
 zero A:=by
  change p.strain U _=0
  obtain ⟨x,e⟩:=z.run_zero A
  rw [←stores_iff,e,Stores,p.scale,Hom.image_comp]
  exact ((p.wheel.act x).image_mono (h.wing false false)).trans (h.scalar x)
 add _ A B:=by
  change p.strain U _=_
  rw [Params.run_add,strain_add];rfl
 scale _ x A:=by
  change p.strain U _=_
  rw [Params.run_scale,strain_scale];rfl
 recovery {d} hd:=by
  have g s a r:p.Stores U (z.finial d s a r):=by
    obtain ⟨i,e⟩:=z.finial_eq hd s a r
    rw [e];exact h.paddles i
  refine ⟨(fun b t=>(p.act _).subMap U U (g t b true)),
    (fun a s=>(p.act _).quoMap U U (g s a false)),?_⟩
  intro a b A
  have eq:=congrArg (p.strain U) (z.recovery hd a b A)
  simp only [strain_add,p.sandwich U _ (g ..) (g ..)] at eq
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply Hom.ext;intro x;simp [twin,runner]
  · split
    · rfl
    · exact strain_zero ..
end Paddle
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace RadialView
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {P:RadialView X} {s t:Slot} {U:X.Sub}
set_option synthInstance.maxSize 2048 in
theorem On.lenShare_full (p:P.On s.a s.b) (U:X.Sub):
  P.lenShare s U=U.dim.val/s.mu:=by
 rw [lenShare,←Scale.R.val_sub,p.lenUp_full]
set_option synthInstance.maxSize 2048 in
theorem On.hlShare_full (p:P.On s.a s.b) (U:X.Sub):
  P.hlShare s s U=(P.hl s U).val/s.nu:=by
 rw [hlShare,←Scale.R.val_sub,p.hlUp_full]
set_option synthInstance.maxSize 2048 in
theorem Locked.lenShare (h:P.Locked g t U) (p:P.On s.a s.b)
  (m:g.Mod t.mu⁻¹):
  (pec g.v (P.lenShare t U) ((P.spread t U).dim.val/t.mu)):=by
 have l:(P.hard t U).dim≤_:=Obj.Sub.dim_mono (p.le_gain U t.lt.le)
 have r:_≤(P.spread t U).dim:=Obj.Sub.dim_mono (P.gain_le U t.a t.b)
 have e:(pec g.v ((P.gain U t.a t.b).dim.val) ((P.spread t U).dim.val)):=by
  exact AlmostLE.antisymm (AlmostLE.of_le r)
   (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (h.close p))) (AlmostLE.of_le l))
 rw [RadialView.lenShare,←Scale.R.val_sub,p.len_increment U t.lt.le,div_eq_mul_inv,div_eq_mul_inv]
 exact AlmostEq.mul_right e m
namespace Sized
variable {k:G.R}
set_option synthInstance.maxSize 2048 in
theorem hl_length (p:P.Sized s k) (hs:s.Good g) (lt:g< G) (U:X.Sub):
  (Grow 2 ((P.hl s U).val-s.nu*(U.dim.val/s.mu)) (s.nu*s.ell)):=by
 have r:=Slot.RadSub.refl s
 have w:s.Warm g G:=⟨hs.1,lt⟩
 have t:=p.tight ⟨hs.1.1.mono lt.le,hs.1.2.1.mono lt.le,hs.1.2.2.mono lt.le⟩ r hs.2.2 hs.2.1 (p.locked_full g U)
 have e:=t.compare (p.hl_bracket w le_rfl r U) (p.len_bracket s U g)
 rwa [p.hlShare_full,p.lenShare_full,mul_div_cancel₀ _ s.nu_pos.ne',add_zero] at e
set_option synthInstance.maxSize 2048 in
theorem length_sized (p:P.Sized s k) (hs:s.Mod G) (U:X.Sub):(Grow 2 U.dim.val s.mu):=by
 have u:U≤(P.slice s.a s.b).range:=by
  rw [p.slice_all];intro a x _
  exact Hom.mem_range.mpr ⟨x,by simp⟩
 simpa [s.muOn_full] using p.dim_density hs s.full u
end Sized
end RadialView
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station} {g:Scale} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable {κC:HX.Sig z.G} {C:HX z.G κC} {X:C.Obj} {P:RadialView X} {U:X.Sub} {f:HPrime→z.G.R}
namespace LowRead
variable [z.G.Light S] (a:z.LowRead g n L H S P U f)
include a
set_option synthInstance.maxSize 2048 in
theorem total_length:
   (Grow 2 ((Scale.sumOn S f).val-hitVolume L H*(U.dim.val/L.mu)) (hitVolume L H*(L.ell+n.error L H))):=by
 obtain ⟨_,sz⟩:=a.sized
 have e:=sz.hl_length a.cross.goodSlots.1 a.cross.low.warm.2 U
 have h:=a.total
 have k:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul e
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl H.mu)
 rw [show L.nu*L.ell*H.mu=hitVolume L H*L.ell by unfold hitVolume;ring] at k
 have pos:=mul_pos L.nu_pos H.mu_pos
 have err:=n.error_pos L H
 have d:0≤hitVolume L H*L.ell:=(mul_pos pos L.ell_pos).le
 have w:0≤hitVolume L H*n.error L H:=(mul_pos pos err).le
 rw [mul_add,show (Scale.sumOn S f).val-hitVolume L H*(U.dim.val/L.mu)=
   (Scale.sumOn S f).val-(P.hl L U).val*H.mu+
   ((P.hl L U).val-L.nu*(U.dim.val/L.mu))*H.mu by unfold hitVolume;ring]
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans h
   apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   rw [abs_of_nonneg w,abs_of_nonneg (add_nonneg d w)]
   exact le_add_of_nonneg_left d
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans k
   apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   rw [abs_of_nonneg d,abs_of_nonneg (add_nonneg d w)]
   exact le_add_of_nonneg_right w
set_option synthInstance.maxSize 2048 in
theorem total_length_narrow (hn:n= .lo):
   (Grow 2 ((Scale.sumOn S f).val-hitVolume L H*(U.dim.val/L.mu)) (hitVolume L H*n.error L H)):=by
 have:n.nar L H=L:=by rw [hn];rfl
 have eq:(n.nar L H).ell=L.ell:=by rw [this]
 have l:L.ell≤n.error L H:=by
   unfold HitSide.error
   rw [eq]
   have r:0<hitRatio L H:=div_pos H.a_pos L.a_pos
   have e:L.ell≤L.ell/(n.wide L H).ell:=
    le_div_iff₀ (n.wide L H).ell_pos |>.mpr
     (mul_le_of_le_one_right L.ell_pos.le (n.wide L H).ell_lt.le)
   have b:=div_nonneg L.t_pos.le H.t_pos.le
   have c:=div_nonneg H.t_pos.le (mul_pos r L.t_pos).le
   have d:=div_nonneg (inv_nonneg.mpr (trop_hsqrt (hsqrt (hitRatio L H))).1) L.ell_pos.le
   exact le_trans e (((le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c)).trans (le_add_of_nonneg_right d))
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans a.total_length
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.mul
 · exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _
 · apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add_of_abs_le
   rwa [abs_of_pos L.ell_pos,abs_of_pos (n.error_pos L H)]
end LowRead
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station} {g:Scale} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
namespace LensCross
variable (lc:z.LensCross n L H S)
include lc
set_option synthInstance.maxSize 2048 in
theorem lowRead (gd:g≤z.d) (rd:n.Reads L H g)
  (U:(z.X L).Sub) (split:n= .hi→(z.rad L).Split g U):
  z.LowRead g n L H S (z.rad L) U (fun p=>(z.lensLowAt n L H p U).dim) where
 cross:=lc
 gd:=gd
 reads:=rd
 sized:=⟨1,z.rad_sized lc.low⟩
 split:=split
 prices _ hp:=(lc.lowProjection hp).quote
  (z.radialModel lc.low (lc.has hp) z.valid_canon) gd (rd.hit (lc.hit hp)) U
 legal:=by
  apply legal_fun
  intro I p hp
  have t:=(((z.legal_lensObj n).map (legal_auto L I)).app (legal_auto H I)).app hp
  exact (Obj.Sub.legal_dim.map t).app
   (((((z.legal_lensLowAt n).map (legal_auto L I)).app (legal_auto H I)).app hp).app (legal_auto U I))
set_option synthInstance.maxSize 2048 in
theorem highRead (gd:g≤z.d) (rd:n.Reads L H g)
  (logs: ∀p:HPrime,p∈ S→ g.Mod p.log)
  (U:(z.X H).Sub) (split:n= .lo→(z.rad H).Split g U)
  (st:z.ScalarStable H g U):
  z.HighRead g n L H S (z.rad H) U (fun p=>(z.lensHighAt n L H p U).dim) where
 cross:=lc
 gd:=gd
 reads:=rd
 sized:=⟨1,z.rad_sized lc.high⟩
 split:=split
 prices _ hp:=(lc.highProjection hp).quote
  (z.vlModel lc.high (lc.has hp) z.valid_canon) (n.high_sub ..)
  gd (rd.hit (lc.hit hp)) (logs _ hp)
  (by
   have m:g.Mod H.mu:=by
    apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans _ rd.2.2.1
    apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    rw [abs_of_pos H.mu_pos,abs_of_pos H.t_pos]
    exact mul_le_of_le_one_right H.t_pos.le H.ell_lt.le
   have e:=Scale.Tiny.mono (Scale.res_approx (m.mono (gd.trans lc.high.warm.2.le)))
    (gd.trans lc.high.warm.2.le)
   have r:g.Mod (z.G.res H.mu).val:=AlmostEq.bounded (AlmostEq.symm e) m
   apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans _ r
   apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
   have l:=U.dim_le
   rw [(z.rad_sized lc.high).dim,one_mul] at l
   rw [abs_of_nonneg (show 0≤U.dim.val from U.dim_nonneg)]
   exact le_trans l (le_abs_self _)) st
 legal:=by
  apply legal_fun
  intro I p hp
  have t:=(((z.legal_lensObj n).map (legal_auto L I)).app (legal_auto H I)).app hp
  exact (Obj.Sub.legal_dim.map t).app
   (((((z.legal_lensHighAt n).map (legal_auto L I)).app (legal_auto H I)).app hp).app (legal_auto U I))
set_option synthInstance.maxSize 2048 in
theorem lowRead_full {U:(z.X L).Sub} (narrow:n= .lo):
  z.LowRead z.d n L H S (z.rad L) U (fun p=>(z.lensLowAt n L H p U).dim):=
 lc.lowRead le_rfl lc.reads U (by simp [narrow])
variable {p:HPrime}
set_option synthInstance.maxSize 2048 in
theorem low_mono (hp:p∈ S):Monotone (z.lensLowAt n L H p):=
 fun _ _ h=>Hom.image_mono _ ((z.barModel L (lc.has hp) .canon).mono h)
set_option synthInstance.maxSize 2048 in
theorem high_mono (hp:p∈ S):Monotone (z.lensHighAt n L H p):=
 fun _ _ h=>Hom.image_mono _ ((z.barModel H (lc.has hp) .canon).mono h)
set_option synthInstance.maxSize 2048 in
theorem low_bot (hp:p∈ S):z.lensLowAt n L H p ⊥ = ⊥ :=by
 simp [lensLowAt,(z.barModel L (lc.has hp) .canon).bot]
set_option synthInstance.maxSize 2048 in
theorem high_bot (hp:p∈ S):z.lensHighAt n L H p ⊥ = ⊥ :=by
 simp [lensHighAt,(z.barModel H (lc.has hp) .canon).bot]
set_option synthInstance.maxSize 2048 in
theorem low_top (hp:p∈ S):z.lensLowAt n L H p ⊤ = ⊤ :=by
 simp [lensLowAt,(z.barModel L (lc.has hp) .canon).top,(lc.low_surj hp).range]
set_option synthInstance.maxSize 2048 in
theorem high_top (hp:p∈ S):z.lensHighAt n L H p ⊤ = ⊤ :=by
 simp [lensHighAt,(z.barModel H (lc.has hp) .canon).top,(lc.high_surj hp).range]
set_option synthInstance.maxSize 2048 in
theorem low_lip (hp:p∈ S) (U V:(z.X L).Sub):
  (z.lensLowAt n L H p U).leak (z.lensLowAt n L H p V)≤
   z.G.res (n.depth L H p)*U.leak V:=
 (lc.lowProjection hp).lip (z.barModel L (lc.has hp) .canon) U V
set_option synthInstance.maxSize 2048 in
theorem high_lip (hp:p∈ S) (U V:(z.X H).Sub):
  (z.lensHighAt n L H p U).leak (z.lensHighAt n L H p V)≤
   (4*z.G.res (n.depth L H p))*U.leak V:=
 (lc.highProjection hp).lip (z.vlModel lc.high (lc.has hp) z.valid_canon) (n.high_sub ..) U V
end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
variable {T U:Config S K α}
def up (x:Reel C Ω α) (v:Flavor K) (T:Config S K α):=
 x.price v T-x.price v 0
@[simp] lemma up_zero (v:Flavor K):x.up v 0=0:=sub_self _
lemma Roll.up_cold (hx:x.Roll) (T:Config S K α):x.up .cold T=x.price .cold T:=by
 rw [up,hx.cold_zero,sub_zero]
lemma Iso.up {e E} (i:x.Iso y e E) (hy:y.Roll) (v:Flavor K)
  {T:Config S K β} (hT:T.Good):x.up v (pull e T)=y.up v T:=by
 have h:=i.price hy v good_zero
 rw [map_zero] at h
 unfold Reel.up;rw [h,i.price hy v hT]
def localSum (x:Reel C Ω α):=
 x.pot 0-wt K*(∑w,x.price (.arch w) 0)
lemma Roll.local_tendsto (hx:x.Roll):
  Tendsto (fun s=>wt K* ∑v∈ s,x.price (.fin v) 0) atTop (𝓝 x.localSum):=by
 refine ((hx.tendsto_pot good_zero).sub_const _).congr ?_
 intro s
 simp [flux,profile,hx.cold_zero,mul_add]
lemma Roll.local_nonpos (hx:x.Roll):x.localSum≤0:=by
 refine le_of_tendsto hx.local_tendsto (Eventually.of_forall fun _=> ?_)
 exact mul_nonpos_of_nonneg_of_nonpos weight_nonneg (Finset.sum_nonpos
  (fun v _=>(hx.fin_le v good_zero).trans hx.cold_zero.le))
lemma Roll.local_rebate (hx:x.Roll) (hy:y.Roll)
  (h: ∀v,y.price (.fin v) 0≤x.price (.fin v) 0)
  (s:Finset (FinPlace K)) (r:FinPlace K→ℝ)
  (hr: ∀v∈ s,y.price (.fin v) 0+r v≤x.price (.fin v) 0):
  y.localSum+wt K*(∑v∈ s,r v)≤x.localSum:=by
 rw [add_comm, ←le_sub_iff_add_le]
 apply ge_of_tendsto (hx.local_tendsto.sub hy.local_tendsto)
 filter_upwards [eventually_ge_atTop s] with t ht
 rw [←mul_sub, ←Finset.sum_sub_distrib]
 apply mul_le_mul_of_nonneg_left _ weight_nonneg
 exact (Finset.sum_le_sum (fun v hv=>le_sub_iff_add_le'.mpr (hr v hv))).trans
  (Finset.sum_le_sum_of_subset_of_nonneg ht (fun v _ _=>sub_nonneg.mpr (h v)))
lemma Roll.local_mono (hx:x.Roll) (hy:y.Roll)
  (h: ∀v,y.price (.fin v) 0≤x.price (.fin v) 0):y.localSum≤x.localSum:=by
 simpa using hx.local_rebate hy h ∅ 0 (by simp)
namespace Ready
variable {t u:Arch K→ Config S K α}
def liquid (hx:x.Ready) (t:Arch K→ Config S K α):=
 hx.ht+wt K* ∑w,x.up (.arch w) (t w)
lemma liquid_eq (hx:x.Ready) (t:Arch K→ Config S K α):
  hx.liquid t=x.localSum-hx.cap+wt K* ∑w,x.price (.arch w) (t w):=by
 unfold liquid ht localSum up
 rw [Finset.sum_sub_distrib];ring
lemma liquid_zero (hx:x.Ready):hx.liquid 0=hx.ht:=by simp [liquid]
lemma liquid_bound (hx:x.Ready) (b:Arch K→ℝ)
  (h: ∀w,x.price (.arch w) (t w)≤b w):
  hx.liquid t≤wt K* ∑w,b w:=by
 rw [liquid_eq]
 exact (add_le_of_nonpos_left (sub_nonpos.mpr (hx.roll.local_nonpos.trans hx.cap_nonneg))).trans
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _=>h w)) weight_nonneg)
lemma liquid_compare (hx:x.Ready) (hy:y.Ready)
  {u:Arch K→ Config S K β}
  (hc:hx.cap≤hy.cap)
  (h: ∀v,y.price (.fin v) 0≤x.price (.fin v) 0)
  (a: ∀w,y.price (.arch w) (u w)≤x.price (.arch w) (t w)):
  hy.liquid u≤hx.liquid t:=by
 rw [liquid_eq,liquid_eq]
 exact add_le_add (sub_le_sub (hx.roll.local_mono hy.roll h) hc)
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _=>a w)) weight_nonneg)
lemma liquid_mono (hx:x.Ready)
  (h: ∀w,x.price (.arch w) (t w)≤x.price (.arch w) (u w)):
  hx.liquid t≤hx.liquid u:=
 hx.liquid_compare hx le_rfl (fun _=>le_rfl) h
lemma liquid_iso (hx:x.Ready) (hy:y.Ready) {e E} (i:x.Iso y e E)
  {t:Arch K→ Config S K β} (ht: ∀w,(t w).Good):
  hx.liquid (fun w=>pull e (t w))=hy.liquid t:=by
 unfold liquid
 simp only [hx.ht_iso hy i,i.up hy.roll _ (ht _)]
lemma liquid_pi {I:Type} [Fintype I] {Ω α:I→Type}
  [∀i,Finite (Ω i)] [∀i,Nonempty (Ω i)]
  {x: ∀i,Reel C (Ω i) (α i)} (hx: ∀i,(x i).Ready)
  {t: ∀i,Arch K→ Config S K (α i)} (ht: ∀i w,(t i w).Good):
  (Ready.pi hx).liquid (fun w=> ∑i,pull (proj i) (t i w))≤
    ∑i,(hx i).liquid (t i):=by
 unfold liquid
 rw [Finset.sum_add_distrib, ←Finset.mul_sum,Finset.sum_comm (s:=(Finset.univ:Finset I))]
 refine add_le_add (ht_pi hx) ?_
 apply le_of_eq
 congr 1
 refine Finset.sum_congr rfl (fun w _=> ?_)
 unfold up
 rw [price_pi (fun i=>(hx i).roll) _ (fun i=>ht i w),
    base_pi (fun i=>(hx i).roll),Finset.sum_sub_distrib]
lemma liquid_rebate (hx:x.Ready) (hy:y.Ready) {u:Arch K→ Config S K β}
  (h: ∀v,y.price (.fin v) 0≤x.price (.fin v) 0)
  (s:Finset (FinPlace K)) (r:FinPlace K→ℝ) (d:Arch K→ℝ)
  (hr: ∀v∈ s,y.price (.fin v) 0+r v≤x.price (.fin v) 0)
  (hd: ∀w,y.price (.arch w) (u w)+d w≤x.price (.arch w) (t w)):
  hy.liquid u+(hy.cap-hx.cap)+
   wt K*(∑v∈ s,r v)+wt K* ∑w,d w≤hx.liquid t:=by
 rw [liquid_eq,liquid_eq]
 calc
  _=(y.localSum+wt K* ∑v∈ s,r v)-hx.cap+
    wt K* ∑w,(y.price (.arch w) (u w)+d w):=by
   rw [Finset.sum_add_distrib];ring
  _≤_:=
   (add_le_add) (sub_le_sub (hx.roll.local_rebate hy.roll h s r hr) le_rfl)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _=>hd w)) weight_nonneg)
lemma kernel_rebate (hx:x.Ready) (f:α→β) (ht: ∀w,(t w).Good)
   (d:Arch K→ℝ) (hd: ∀w,0≤d w)
   (s:Finset (FinPlace K)) (a:FinPlace K→ℝ) (ha: ∀v∈ s,0≤a v):
   (hx.residual f).liquid t+hx.rate f+
    (∑v∈ s,wt K*(a v*x.H f-x.up (.fin v) (send (a v) f)))+
    wt K*(∑w,d w*x.H f)≤hx.liquid (fun w=>t w+send (d w) f):=by
 rw [←Finset.mul_sum]
 apply hx.liquid_rebate (hx.residual f)
   (fun v=>hx.residual_price (.fin v) f good_zero)
 · intro v hv
   have h:=hx.residual_bound (.fin v) f good_zero (ha v hv)
   rw [add_zero] at h
   unfold up
   linarith only [h]
 · intro w
   rw [add_comm (t w)]
   exact le_sub_iff_add_le.mp (hx.residual_bound _ f (ht w) (hd w))
end Ready
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Credit
variable {R:Type*} [AddCommMonoid R] {B m:R→ℝ}
lemma floor (h:Credit B m) {x} {r} (hB: ∀z,r+B z≤B (x+z)):r≤ m x:=by
 have g (n:ℕ) (z:R):n*r+m z≤B (n•x+z):=by
  induction n with
  | zero=>simpa using h.le z
  | succ n ih=>
   rw [succ_nsmul',add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*_) r,
    (add_assoc)]
   exact (add_le_add le_rfl ih).trans (hB _)
 refine le_of_forall_pos_le_add fun ε hε=> ?_
 obtain ⟨n,z,pos,t⟩:=h.tight x ε hε
 exact le_of_mul_le_mul_left (le_of_add_le_add_right ((g n z).trans t.le))
  (Nat.cast_pos.mpr pos)
end Credit
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
lemma Roll.right_price (hx:x.Roll) (hy:y.Roll) (v:Flavor K)
  {T:Config S K β} (g:T.Good):
  (x.prod y).price v (pull Prod.snd T)=x.price v 0+y.price v T:=by
 simpa [Config.prod] using hx.price_prod hy v good_zero g
lemma Roll.budget_void [Unique α] (hx:x.Roll) (hy:y.Roll):
  x.pot 0+y.budget≤(x.prod y).budget:=by
 apply le_budget
 intro T g
 let u (b:β):=((default:α),b)
 have eu:pull Prod.snd (pull u T)=T:=by
  rw [pull_pull,show u∘Prod.snd= id by ext b;exact Subsingleton.elim ..; rfl,pull_id]
 have k:=(good_pull u).mpr g
 apply le_pot
 intro s
 have eq:(x.prod y).profile T=x.profile 0+y.profile (pull u T):=by
  funext v
  simpa only [eu] using! hx.right_price hy v k
 rw [eq,flux_add]
 exact add_le_add (hx.pot_le good_zero _) ((hy.budget_le k).trans (hy.pot_le k _))
lemma Ready.ht_void [Unique α] (hx:x.Ready):hx.ht=0:=by
 apply le_antisymm _ hx.ht_nonneg
 apply sub_nonpos.mpr
 apply Classes.credit.floor
 intro z
 obtain ⟨_,rfl⟩:=Classes.exists_rep z
 rename_i b
 exact hx.roll.budget_void b.st.ready.roll
def screen (x:Reel C Ω α) (f:α→β):Reel C Ω β:=
 ⟨x.shot,f∘x.port⟩
def blank (x:Reel C Ω α):=x.screen (fun _=>())
lemma Stock.blank (hx:x.Stock):x.blank.Ready:=by
 let f:α→Unit:=fun _=>()
 let d (a:ℝ):Clock→ℝ:=fun _=> -a
 have ex:x.rebase f (d 0)=x.blank:=by
  apply Reel.ext
  · funext s;simp [d,Reel.blank,screen]
  · rfl
 have onto:Function.Surjective f:=
  fun _=>⟨x.port Classical.ofNonempty,rfl⟩
 have h:Rail x.blank (fun a=>x.rebase f (d a)) 0:=by
  rw [←ex]
  exact hx.rail.rebase onto d (fun _=> .const _)
    (fun _ _ _ _ _ _=>Subsingleton.elim ..)
    (fun _ _ _ _=>neg_add ..)
    (fun _ _ _=>(mul_neg ..).symm)
 have m:Mobile x.blank (fun a=>x.rebase f (d a)) 0:=by
  refine ⟨h,fun _=> .of_forall fun _=> ?_⟩
  exact (RD.holds (fun _ _ _=>Subsingleton.elim ..)).cert
 exact m.ready fun _ _ ne=>(ne rfl).elim
structure Echo (x:Reel C Ω α) (y:Reel C Ω' α):Prop where
 left:x.Ready
 right:y.Ready
 height:left.ht≤right.ht
 up (v:Flavor K) {T:Config S K α} (g:T.Good):
  x.up v T=y.up v T
 joint {Ω'' γ:Type} [Finite Ω''] [Nonempty Ω''] {z:Reel C Ω'' γ}
  (hz:z.Roll) {T:Config S K (α× γ)} (g:T.Good):
  (x.prod z).price .cold T=(y.prod z).price .cold T
lemma Iso.echo {Γ δ:Type} [Finite Γ] [Nonempty Γ]
   {z:Reel C Γ δ} {e E}
   (i:z.Iso (x.prod y) e E) (hx:x.Stock) (hy:y.Ready):
   (z.screen (Prod.snd∘e)).Echo y:=by
 let u:=z.screen (Prod.snd∘e)
 let j:u.Iso (x.blank.prod y) (Equiv.punitProd β).symm E:=
   ⟨i.shot,by
     funext a
     have h:=congrArg Prod.snd (i.comm a)
     exact Prod.ext rfl h⟩
 have h:=hx.blank.prod hy
 have r:=j.ready h
 refine ⟨r,hy,?_,?_,?_⟩
 · rw [r.ht_iso h j]
   exact (hx.blank.ht_prod hy).trans (by rw [hx.blank.ht_void,zero_add])
 · intro v T g
   have p:=j.symm.up r.roll v g
   refine p.symm.trans ?_
   unfold Reel.up
   change (x.blank.prod y).price v (pull Prod.snd T)-_=_
   rw [hx.blank.roll.right_price hy.roll v g,hx.blank.roll.base_prod hy.roll]
   ring
 · intro Ω'' γ _ _ z hz T g
   have k:=(j.prod (Iso.refl z)).trans (prod_assoc_iso ..)
   refine (k.symm.price (r.roll.prod hz) .cold g).symm.trans ?_
   change (x.blank.prod _).price _ (pull Prod.snd T)=_
   rw [hx.blank.roll.right_price (hy.roll.prod hz) _ g,hx.blank.roll.cold_zero,zero_add]
lemma price_screen {f:α→β} (hx:x.Roll) (hy:(x.screen f).Roll)
  (v:Flavor K) {T:Config S K β} (g:T.Good):
  (x.screen f).price v T=x.price v (pull f T):=by
 refine tendsto_nhds_unique (hy.tendsto v g)
  ((hx.tendsto v ((good_pull f).mpr g)).congr fun s=> ?_)
 simp [Shot.bill,pull_pull,screen]
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Ports Test Read)
variable {P:OAI.NumberTheory.RankCircuits.Flow.Ports} {v:Flavor K}
namespace Reel
variable {x:Reel C Ω α} {y:Reel C Ω' β} {h:ℝ}
lemma Anchor.prod (hx:x.Anchor h) (hy:y.Anchor h):(x.prod y).Anchor h:=by
 filter_upwards [hx,hy] with s a b
 exact (a.pull Prod.fst).add.pair (b.pull Prod.snd).add_left
lemma Iso.anchor {e E} (i:x.Iso y e E) (hy:y.Anchor h):x.Anchor h:=by
 filter_upwards [hy] with s b
 rw [i.shot]
 apply (b.pull E).mono
 rw [←i.port]
 exact fun _ _ a=>e.injective a
lemma Anchor.pi {I:Type} [Fintype I] {Ω α:I→Type} {x: ∀i,Reel C (Ω i) (α i)}
  (hx: ∀i,(x i).Anchor h):(pi x).Anchor h:=by
 filter_upwards [eventually_all.mpr hx] with s a
 rw [pi_cfg]
 exact RD.tuple (fun i=>RD.of_sum (Finset.mem_univ i) ((a i).pull (proj i)))
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
lemma Ready.anchor (hx:x.Ready) (a:h≤0):x.Anchor h:=
 hx.behind.recover hx.ported a
lemma Ready.anchor_start (hx:x.Ready) {s:ℝ} (a:h≤ s):
  (x.placeAt s).Anchor h:=by
 filter_upwards [hx.anchor (sub_nonpos.mpr a)] with d b
 have g:=b.shift s
 rw [Scene.shift_core,sub_add_cancel] at g
 exact g
lemma Anchor.free (a:x.Anchor h) (hx:x.Roll)
  (v:Flavor K) {T:Config S K α} (hT:T.Good):
  x.price v (send h id+T)=x.price v T:=by
 rw [add_comm]
 exact hx.record_free v hT (a.mono fun _ g=>g.add)
structure Run (x:Reel C Ω α):Prop extends Roll x where
 anchors: ∀ᶠ h in atBot,x.Anchor h
lemma Ready.run (hx:x.Ready):x.Run:=
 ⟨hx.roll,(eventually_le_atBot 0).mono fun _=>hx.anchor⟩
lemma Ready.run_start (hx:x.Ready) (s:ℝ):(x.placeAt s).Run:=
 ⟨hx.roll.placeAt s,(eventually_le_atBot s).mono fun _=>hx.anchor_start⟩
lemma Iso.run {e E} (i:x.Iso y e E) (hy:y.Run):x.Run:=
 ⟨i.roll hy.toRoll,hy.anchors.mono fun _=>i.anchor⟩
lemma Run.prod (hx:x.Run) (hy:y.Run):(x.prod y).Run:=
 ⟨hx.toRoll.prod hy.toRoll,(hx.anchors.and hy.anchors).mono fun _ g=>g.1.prod g.2⟩
lemma Run.pi {I:Type} [Fintype I] {Ω α:I→Type}
   [∀i,Finite (Ω i)] [∀i,Nonempty (Ω i)] {x: ∀i,Reel C (Ω i) (α i)}
   (hx: ∀i,(x i).Run):(pi x).Run:=
 ⟨Roll.pi (fun i=>(hx i).toRoll),
   (eventually_all.mpr (fun i=>(hx i).anchors)).mono fun _=>Anchor.pi⟩
end Reel
namespace Lab
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (L:Lab C v P) {x:Reel C Ω α} {y:Reel C Ω' β}
def pay (x:Reel C Ω α) (t:Test P α):=
 limUnder atBot (fun h=>L.mount x h t)-x.price v 0
lemma pay_eq (hx:x.Run) {h} (a:x.Anchor h) (t:Test P α):
  L.pay x t=L.mount x h t-x.price v 0:=by
 have k:Tendsto (fun d=>L.mount x d t) atBot (𝓝 (L.mount x h t)):=
  tendsto_const_nhds.congr'
   (hx.anchors.mono fun _ b=>L.mount_anchor hx.toRoll a b t)
 rw [pay,k.limUnder_eq]
lemma pay_plain (hx:x.Run) {t:Test P α} (ht:tape t=0):
  L.pay x t=x.up v (manifest S K t):=by
 obtain ⟨h,a⟩:=hx.anchors.exists
 rw [L.pay_eq hx a,L.mount_plain hx.toRoll h ht,a.free hx.toRoll v (good_manifest _ _ _)]
 rfl
lemma pay_exact (hx:x.Run) (d:ℝ) (f:α→β):
  L.pay x (.exact d f)=x.up v (send d f):=by
 rw [L.pay_plain hx (tape_exact ..),manifest_exact]
lemma pay_zero (hx:x.Run):L.pay x 0=0:=by
 rw [L.pay_plain hx (map_zero _),map_zero,Reel.up_zero]
private lemma low (t:Test P α):
  ∀ᶠ h:ℝ in atBot, ∀r∈ t,h≤r.depth:=by
 induction t using Test.induction with
 | zero=>simp
 | step r t ih=>
  filter_upwards [eventually_le_atBot r.depth,ih] with h a b
  intro z hz
  rcases Test.mem_add.mp hz with g|g
  · rwa [Test.mem_singleton.mp g]
  · exact b z g
lemma pay_mono (hx:x.Run) {t u:Test P α} (g:t≤u):
  L.pay x t≤L.pay x u:=by
 obtain ⟨h,a,b⟩:=(hx.anchors.and (low t)).exists
 rw [L.pay_eq hx a,L.pay_eq hx a]
 exact sub_le_sub (L.mount_mono hx.toRoll g b) le_rfl
lemma pay_iso {e E} (i:x.Iso y e E) (hy:y.Run) (t:Test P β):
  L.pay x (t.pull e)=L.pay y t:=by
 obtain ⟨h,b⟩:=hy.anchors.exists
 rw [L.pay_eq (i.run hy) (i.anchor b),L.pay_eq hy b,L.mount_iso i hy.toRoll]
 have h:=i.price hy.toRoll v good_zero
 rw [map_zero] at h
 rw [h]
lemma pay_iso_same {y:Reel C Ω' α} {E} (i:x.Iso y (.refl _) E)
  (hy:y.Run) (t:Test P α):L.pay x t=L.pay y t:=by
 simpa using L.pay_iso i hy t
lemma pay_prod (hx:x.Run) (hy:y.Run) (t:Test P α) (u:Test P β):
  L.pay (x.prod y) (t.pull Prod.fst+u.pull Prod.snd)=L.pay x t+L.pay y u:=by
 obtain ⟨h,a,b⟩:=(hx.anchors.and hy.anchors).exists
 rw [L.pay_eq (hx.prod hy) (a.prod b),L.pay_eq hx a,L.pay_eq hy b,
  L.mount_prod hx.toRoll hy.toRoll,hx.toRoll.base_prod hy.toRoll,add_sub_add_comm]
lemma pay_convex {y z:Reel C Ω α} (hx:x.Run) (hy:y.Run) (hz:z.Run)
  {s:ℝ} (hs:s∈ Set.Icc 0 1) (w:Reel.Blend s x y z)
  (p:x.price v 0=z.price v 0) (q:y.price v 0=z.price v 0)
  (t u:Test P α) (a b:ℝ):
  L.pay z (t+u.shift ((1-s)*a+s*b))≤
    (1-s)*L.pay x (t+u.shift a)+s*L.pay y (t+u.shift b):=by
 obtain ⟨h,i,j,k⟩:=(hx.anchors.and (hy.anchors.and hz.anchors)).exists
 rw [L.pay_eq hx i,L.pay_eq hy j,L.pay_eq hz k,p,q,mul_sub,mul_sub,
  ←add_sub_add_comm, ←add_mul,sub_add_cancel,one_mul]
 exact sub_le_sub (L.mount_convex hx.toRoll hy.toRoll hz.toRoll hs w h t u a b) le_rfl
lemma pay_move {y:Reel C Ω α} (hx:x.Run) (hy:y.Run)
  (p:x.price v 0=y.price v 0)
  {t:Test P α} (ht:tape t=0)
  (M:ℝ→Reel C Ω α)
  (zero:M 0=y)
  (hr: ∀a,(M a).Roll)
  (reach: ∀a,(M 0).Reaches (M a))
  (step: ∀a b (s:ℝ),s∈ Set.Ioo 0 1→
    Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
  {d:ℝ} (c:Reel.Chase x (M 1) (manifest S K t) d)
  (u:Test P α):
  L.pay x (u+t)=L.pay y u+d:=by
 obtain ⟨h,a,b⟩:=(hx.anchors.and hy.anchors).exists
 rw [L.pay_eq hx a,L.pay_eq hy b,p,add_comm u,
  L.mount_chase hx.toRoll (hr 1) c ht,L.mount_flat M hr reach step,zero,
  (add_sub_right_comm)]
end Lab
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
lemma cost_collapse_na (C:Costs S K) [Finite α] [Nonempty α]
  {x:Config S K α} {v:Flavor K} (hv:v.NA)
  (hx:x.Valid) {f:α→β} (hh:x.Holds 0 f)
  (T:Config S K β):
  C.cost v (x+pull f (scale 0 T))=C.cost v x:=by
 induction T using Config.induction_on generalizing x with
 | zero=>simp
 | add u g ih ik=>
  rw [map_add,map_add, ←add_assoc]
  exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
 | record p g=>
  rw [scale_record,Scene.zero_smul_site,pull_record]
  exact C.free _ hx (hh.comp g)
 | mask b g=>
  rw [scale_mask,zero_mul,zero_mul,pull_mask,C.mask_zero hv hx]
  exact C.free _ hx (hh.comp g)
namespace Reel
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {T U:Config S K α}
lemma Stock.collapse_na (hx:x.Stock) {v:Flavor K} (hv:v.NA)
  (T:Config S K α) (hU:U.Good):
  x.price v (Config.scale 0 T+U)=x.price v U:=by
 apply hx.roll.eq_raw v ((good_collapse T).add hU) hU
 filter_upwards [Clock.eventually_ge 0] with s hs
 rw [trial_cfg,map_add,add_comm (pull _ (Config.scale 0 T)), ←add_assoc]
 exact cost_collapse_na C hv (hx.trial_valid hU hs) (hx.ported hs).add T
lemma Stock.inc_push (hx:x.Stock) (v:Flavor K)
  {V W:Config S K α} (p:Push T V W) (hT:T.Good) (hV:V.Good) (hU:U.Good):
  x.price v (W+U)≤x.price v (T+U)+x.price .cold V:=by
 have h:=hx.price_push v (hT.add hU) (hV.add (good_collapse U))
  (p.add (Push.stationary U))
 rwa [hx.roll.collapse hx.ported hV] at h
lemma Stock.inc_na (hx:x.Stock) {v:Flavor K} (hv:v.NA)
  (hT:T.Good) (hU:U.Good):
  x.price v (T+U)≤x.price v U+x.price .cold T:=by
 have p:=Push.along T le_rfl zero_le_one
 rw [zero_add,scale_one] at p
 have h:=hx.inc_push v p (good_collapse T) hT hU
 rwa [hx.collapse_na hv T hU] at h
lemma Stock.up_na (hx:x.Stock) {v:Flavor K} (hv:v.NA) (hT:T.Good):
  x.up v T≤x.price .cold T:=
 sub_le_iff_le_add'.mpr (by simpa using hx.inc_na hv hT good_zero)
def upgrade (x:Reel C Ω α) (T:Config S K α):=(x.attach T).promote
def loss (x:Reel C Ω α) (T:Config S K α):=x.e-(x.upgrade T).e
@[simp] lemma upgrade_port:(x.upgrade T).port=x.port:=rfl
lemma Stock.upgrade (hx:x.Stock) (hT:T.Good):(x.upgrade T).Ready:=
 (hx.attach hT).promote
lemma Stock.upgrade_ext (hx:x.Stock) (hT:T.Good):Extension x (x.upgrade T) id:=
 (hx.attach_ext hT).trans (hx.attach hT).promote_ext
lemma Stock.loss_nonneg (hx:x.Stock) (hT:T.Good):0≤x.loss T:=
 sub_nonneg.mpr ((hx.upgrade_ext hT).H hx.roll (hx.upgrade hT).roll id)
lemma Stock.upgrade_e (hx:x.Stock) (hT:T.Good):
  (x.upgrade T).e=(x.attach T).e:=
 (hx.attach hT).promote_e
lemma Stock.upgrade_base (hx:x.Stock) (v:Flavor K) (hT:T.Good) (hU:U.Good)
  {s:ℝ} (hs:0≤ s):
  (x.upgrade T).price v U≤x.price v (Config.scale s T+U)-s*x.price .cold T:=
 ((hx.attach hT).promote_price v hU).trans (hx.attach_upper v hT hU hs)
lemma Stock.upgrade_na (hx:x.Stock) {v:Flavor K} (hv:v.NA)
  (hT:T.Good) (hU:U.Good):(x.upgrade T).price v U≤x.price v U:=by
 apply (hx.upgrade_base v hT hU le_rfl).trans
 rw [hx.collapse_na hv T hU,zero_mul,sub_zero]
namespace Ready
variable (hx:x.Ready)
include hx
lemma upgrade_cap (hT:T.Good):hx.cap≤(hx.upgrade hT).cap:=
 (hx.upgrade_ext hT).cap _ _
lemma moved (v:Flavor K) (hT:T.Good) {d:ℝ} (hd:0≤d):
  x.price v (T+send d id)=x.price v (shift (-d) T)+d*x.e:=by
 rw [add_comm, ←hx.move hd v ((good_shift (-d)).mpr hT),shift_shift,
  neg_add_cancel,shift_zero]
private lemma neg_limit (hT:T.Good) {u:ℝ} (hu:0≤u):
  Tendsto (fun t=>x.price .cold (shift (-u) (scale t T))-t*x.price .cold T)
   atTop (𝓝 (-(u*x.loss T))):=by
 have h:=(hx.attach_tendsto .cold hT (good_send (f:=id) (d:=u))).sub_const (u*x.e)
 rw [(hx.attach hT).send_price id hu] at h
 rw [loss,hx.upgrade_e hT,mul_sub,neg_sub]
 refine h.congr' ?_
 filter_upwards [eventually_ge_atTop 0] with t ht
 rw [hx.moved .cold (hT.scale ht) hu]
 ring
lemma support (v:Flavor K) (hT:T.Good) (hU:U.Good)
   {s:ℝ} (hs:0≤ s) (u:ℝ):
   (x.upgrade T).price v U≤
     x.price v (shift u (scale s T)+U)-s*x.price .cold T-u*x.loss T:=by
 rcases le_total 0 u with hu | hu
 · rw [sub_eq_add_neg _ (u*_)]
   apply ge_of_tendsto ((hx.neg_limit hT hu).const_add _)
   filter_upwards [eventually_ge_atTop 0] with t ht
   have p:=(Push.along T hs ht).shift u (-u)
   rw [add_neg_cancel,shift_zero] at p
   have q:=hx.inc_push v p ((good_shift _).mpr (hT.scale hs))
     ((good_shift _).mpr (hT.scale ht)) hU
   exact (hx.upgrade_base v hT hU (add_nonneg hs ht)).trans
     ((sub_le_sub q le_rfl).trans (by apply le_of_eq;ring))
 · have hd:=neg_nonneg.mpr hu
   apply ((hx.attach hT).promote_bound v hU hd).trans
   apply (sub_le_sub (hx.attach_upper v hT
     (good_send.add ((good_shift _).mpr hU)) hs) le_rfl).trans
   apply le_of_eq
   rw [add_comm (send (-u) id), ←add_assoc,hx.moved v
     ((hT.scale hs).add ((good_shift _).mpr hU)) hd,neg_neg,map_add,
     shift_shift,neg_add_cancel,shift_zero,loss,hx.upgrade_e hT]
   ring
lemma slope (hT:T.Good) (u:ℝ):
  x.price .cold T+u*x.loss T≤x.price .cold (shift u T):=by
 have h:=hx.support .cold hT good_zero zero_le_one u
 rw [(hx.upgrade hT).roll.cold_zero,add_zero,scale_one,one_mul] at h
 linarith only [h]
lemma upgrade_record (v:Flavor K) (p:S.Site) (f:α→β) (hU:U.Good):
  (x.upgrade (record p f)).price v U≤x.price v U:=by
 apply (hx.upgrade_base v good_record hU le_rfl).trans
 rw [scale_record,Scene.zero_smul_site, ←Scene.core_zero,hx.send_zero v hU,
  zero_mul,sub_zero]
lemma flank_liquid (p:S.Site) (f:α→β) {t:Arch K→ Config S K α}
  (ht: ∀w,(t w).Good):
  (hx.upgrade (good_record (p:=p) (f:=f))).liquid t≤hx.liquid t:=
 hx.liquid_compare _ (hx.upgrade_cap good_record)
  (fun _=>hx.upgrade_record _ _ _ good_zero)
  (fun w=>hx.upgrade_record _ _ _ (ht w))
end Ready
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
def germ (C:Costs S K) (α:Type):Reel C α α:=
 ⟨fun _=>⟨send 0 id,0⟩,id⟩
@[simp] lemma germ_cfg (s):((germ C α).shot s).cfg= send 0 id:=rfl
@[simp] lemma germ_q (s):((germ C α).shot s).q=0:=rfl
@[simp] lemma germ_port:(germ C α).port= id:=rfl
variable [Finite α] [Nonempty α]
lemma cost_full (C:Costs S K) (v:Flavor K) (p:S.Site):
  C.cost v (record p (@id α))=0:=by
 have h:=C.pair v α (Scene.Step.refl p)
 rwa [C.free v valid_id holds_record,zero_mul] at h
lemma germ_bill (s) (v:Flavor K):((germ C α).shot s).bill v=0:=by
 rw [Shot.bill,germ_cfg,germ_q,sub_zero]
 exact cost_full ..
lemma germ_stock:(germ C α).Stock where
 light:=Light.const _
 valid _:=valid_id
 capture _:=by simp [germ_bill]
 onto:=Function.surjective_id
 ported:=fun _ _=>holds_record
 joined:=⟨rfl,rfl,fun _ _=>⟨by
  simp only [germ_cfg]
  simpa only [add_zero] using Push.core (S:=S) (K:=K) (@id α) 0 0,by simp⟩⟩
 hom:=by
  intro r hr s hs
  apply Shot.ext
  · rw [germ_cfg,Shot.cfg_scale,germ_cfg,scale_send hr,mul_zero]
  · simp
lemma germ_price (v:Flavor K) {T:Config S K α} (hT:T.Good):
  (germ C α).price v T=C.cost v (send 0 id+T):=by
 refine tendsto_nhds_unique (germ_stock.roll.tendsto v hT) ?_
 simp [Shot.bill]
lemma germ_base (v:Flavor K):(germ C α).price v 0=0:=by
 rw [germ_price v good_zero,add_zero]
 exact cost_full ..
lemma germ_e:(germ C α).e=Real.log (Nat.card α):=by
 have step:Scene.Step (S.core 0) (S.core 1) 1:=by
  simpa using Scene.Step.core (S:=S) 0 1
 rw [e,H,germ_price _ good_send,C.pair _ α step,one_mul]
def fresh (C:Costs S K) (α:Type) [Finite α] [Nonempty α]:=(germ C α).promote
lemma fresh_ready:(fresh C α).Ready:=germ_stock.promote
lemma fresh_e:(fresh C α).e=Real.log (Nat.card α):=
 germ_stock.promote_e.trans germ_e
lemma fresh_ht:(fresh_ready (C:=C) (α:=α)).ht=0:=by
 refine le_antisymm (sub_nonpos.mpr ?_) fresh_ready.ht_nonneg
 apply germ_stock.promote_pot.trans
 apply le_trans _ fresh_ready.cap_nonneg
 simp [pot,flux,profile,germ_base]
lemma fresh_bound (v:Flavor K) {T:Config S K α} (hT:T.Good)
  {s:ℝ} (hs:0≤ s):
  (fresh C α).price v T≤C.cost v (send 0 id+send (-s) id+T)
    -s*Real.log (Nat.card α):=by
 apply (germ_stock.promote_bound v hT hs).trans
 rw [germ_price v (good_send.add ((good_shift s).mpr hT)),germ_e]
 have g:(send 0 id+send (-s) id+T).Valid:=
  (valid_id.add good_send).add hT
 rw [←C.shift v g s,map_add,map_add,shift_send,shift_send,neg_add_cancel,
  zero_add,add_comm (send s id) (send 0 id),add_assoc]
variable {I:Type} [Fintype I]
def array (S:Scene) (b:I→Band) (f:I→α→𝓞 K):Config S K α:=
 ∑i,mask (b i) (f i) 0 1
variable {b:I→Band} {f:I→α→𝓞 K}
omit [NumberField K] [Finite α] [Nonempty α] in
lemma good_array:(array S b f).Good:=by simp [array]
def mark (C:Costs S K) (b:I→Band) (f:I→α→𝓞 K):=
 (fresh C α).upgrade (array S b f)
lemma mark_ready:(mark C b f).Ready:=fresh_ready.upgrade good_array
lemma mark_bound (v:Flavor K) {T:Config S K α} (hT:T.Good)
  {s:ℝ} (hs:0≤ s):
  (mark C b f).price v T≤C.cost v (cluster S b f s+T)
    -s*(Real.log (Nat.card α)+(fresh C α).price .cold (array S b f)):=by
 apply (fresh_ready.upgrade_base v good_array hT hs).trans
 rw [mul_add,sub_add_eq_sub_sub]
 apply sub_le_sub _ le_rfl
 apply (fresh_bound v ((good_array.scale hs).add hT) hs).trans
 simp [array,cluster,send,add_assoc]
lemma mark_cert
  (rate:(∑i,(b i).rate)≤(fresh C α).price .cold (array S b f))
  {w:Arch K} {d:ℝ} (hd:0<d) {g:α→β} (c:Cert b f g w d):
  (mark C b f).price (.arch w) (send d g)≤d*rangeLog g+c.bound:=by
 apply le_of_forall_pos_le_add
 intro ε hε
 obtain ⟨s,h,hs⟩:=((C.cert hd c hε).and (eventually_ge_atTop 0)).exists
 apply (mark_bound _ good_send hs).trans
 rw [sub_le_iff_le_add,add_comm _ (s*_)]
 apply h.trans
 rw [add_assoc,add_assoc,add_assoc (d*_)]
 exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl rate) hs) le_rfl
lemma mark_ticket
  (rate:(∑i,(b i).rate)≤(fresh C α).price .cold (array S b f))
  {U:Arch K→Type} (r: ∀w,α→U w) (d:Arch K→ℝ) (hd: ∀w,0<d w)
  (c: ∀w,Cert b f (r w) w (d w)):
  (mark_ready (C:=C) (b:=b) (f:=f)).liquid (fun w=>send (d w) (r w))≤
    wt K* ∑w,(d w*rangeLog (r w)+(c w).bound):=
 mark_ready.liquid_bound _ (fun w=>mark_cert rate (hd w) (c w))
end Reel
lemma rangeLog_comp (f:α→β) {g:Ω→α} (hg:Function.Surjective g):
  rangeLog (f∘g)=rangeLog f:=by
 unfold rangeLog
 rw [Set.range_comp,hg.range_eq,Set.image_univ]
lemma Reel.Stock.size [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} (hx:x.Stock) (f:α→β):
  x.H f≤rangeLog f:=by
 rw [H, ←zero_add (rangeLog f), ←hx.roll.cold_zero]
 apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_send)
  ((hx.roll.tendsto_base _).add_const _)
 filter_upwards [Clock.eventually_ge 0] with s hs
 have p:=C.move .cold (Scene.Step.core 0 1)
  ((hx.valid hs).record (f:=f∘x.port))
 rw [rangeLog_comp f hx.onto,Scene.core_zero,C.free _ (hx.valid hs) ((hx.ported hs).comp f)] at p
 rw [Shot.bill,trial_cfg,pull_send,trial_q,Shot.bill,sub_add_eq_add_sub]
 exact sub_le_sub (by simpa using p) le_rfl
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx)
open Translator
structure Panel (S:Scene) (K:Type) [Field K] (Ω α:Type) where
 base:Clock→ Config S K Ω
 a:Ω→α
 h:ℝ
namespace Panel
section
variable (p:Panel S K Ω α) (t:Test (Hot S v) α)
def run (r:Clock):Session S v Ω:=
 (wick p.h).run (stage (p.base r) p.a t) (Tape.pull p.a (tape t))
def Valid:= ∀ᶠ r in horizon,Plug p.h (p.base r) p.a
def Prices [Finite Ω] [Nonempty Ω] (R:Spectrum.Arena C v.2) (Q:Test (Hot S v) α→ℝ):Prop:=
 ∀t u:Test (Hot S v) α,
  Tendsto (fun r=>(p.run t r).cost R-(p.run u r).cost R) horizon (𝓝 (Q t-Q u))
omit [NumberField K]
lemma run_light (g:Light p.base):Light (p.run t):=
 g.map fun b=>(wick p.h).run (stage b p.a t) (Tape.pull p.a (tape t))
lemma run_zero (r:Clock):p.run (v:=v) 0 r=⟨p.base r,0⟩:=by
 simp [run,Translator.run]
lemma run_exact (d:ℝ) (f:α→β) (r:Clock):
  p.run (t+Test.exact d f) r=(p.run t r).put (send d (f∘p.a)):=by
 simp [run,Translator.run,stage_add,stage_exact,Session.put]
def dial (p:Panel S K Ω α) (v:FinPlace K) (l:WLabel S) (d:ℝ):=
 (wick (v:=v) p.h).dial l d
lemma ready (p:Panel S K Ω α) (v:FinPlace K) (l:WLabel S) (d:ℝ):
  l.Ready v.1 (p.dial v l d) 0 (d-p.h):=
 (l.eventually_ready _ _ _).exists.choose_spec
lemma run_probe (d:ℝ) (l:WLabel S) (f:α→Ainf v.1) (r:Clock):
  p.run (t+Test.probe d l f) r=
   (p.run t r).ask (l.compile (f∘p.a) (p.dial v l d) p.h 0 (d-p.h)):=by
 simp only [run,Translator.run,stage_add,map_add]
 erw [stage_probe,tape_probe,Translator.read]
 rfl
lemma sub (u) (r:Clock):(p.run t r).Sub (p.run (t+u) r):=by
 rw [run,run,stage_add,map_add,map_add]
 simp only [Session.Sub,Translator.run,map_add]
 exact ⟨⟨_,rfl⟩,_,rfl⟩
variable {p}
lemma Valid.open (g:p.Valid): ∀ᶠ r in horizon,(p.run t r).Open p.h p.a:=by
 filter_upwards [g] with r u
 exact ⟨(wick p.h).valid ((u.stage t).legit _),(u.stage t).port⟩
lemma Valid.spectator (g:p.Valid) (u):Sees.Spectator (p.run t) (p.run (t+u)):=
 (g.open (t+u)).mono fun r h=>⟨p.sub t u r,h.valid⟩
end
lemma shell_eq (p:Nat.Primes) (F:Frame S) (b:Band)
  (e:b.a*p.val=b.b) (n:ℕ):
  WLabel.shell p F b.a b.pos n=bandLabel F b n:=by
 rcases b with ⟨a,b,h,g⟩
 have:(p.val:ℝ)*a=b:=(mul_comm _ _).trans e
 subst b
 rfl
variable [Finite Ω] [Nonempty Ω] [World.Rules S v.1]
variable {P:Setup K S} [Flow.Laws P.flow] {c:Ctx P.flow}
variable {s:c.I→ℝ} {t:Test (Hot S v) c.Ω}
variable {p:Panel S K Ω c.Ω} {w:World S v.1 c.Ω} {R:Spectrum.Arena C v.2}
lemma Prices.digit_cap (q:p.Prices R (c.Q (some v) s)) (g:p.Valid)
   (sw:Sees R (p.run t) p.h p.a w) (fw:w.Forward)
   (d:ℝ) (F:Frame S) (b:Band) (n:ℕ) (f:c.Ω→ℤ)
   (e:b.a*v.1.val=b.b) (le:p.h≤d)
   (hit:w.Hit (bandLabel F b n) 0 (d-p.h) (fun i=>(f i:Ainf v.1))):
   Cap c (some v) s t (Test.exact d (fun i=>(f i:ZMod (v.1.val^n)))) 0:=by
 rw [←shell_eq v.1 F b e] at hit
 have digit:=World.Rules.digit fw f b.pos n F (sub_nonneg.mpr le) hit
 apply Cap.via_bits
 intro z u
 let bit:=z∘(fun i=>(f i:ZMod (v.1.val^n)))
 rw [←sub_le_iff_le_add']
 refine sw.bit_le (g.spectator t u) F le bit (digit bit ?_) ?_
 · intro i j h
   exact congrArg z ((ZMod.intCast_eq_intCast_iff ..).mpr (by rwa [Nat.cast_pow]))
 · refine (q (t+u+Test.exact d bit) (t+u)).congr' (Eventually.of_forall fun r=> ?_)
   rw [p.run_exact (t+u) d bit r]
lemma Prices.sound (q:p.Prices R (c.Q (some v) s)) (g:p.Valid)
  (sw:Sees R (p.run t) p.h p.a w) (fw:w.Forward)
  (carry: ∀i,((c.desk i).2.world v).Carries id w (c.sym i))
  (starts: ∀i, ∀ᶠ r in horizon,(p.base r).Holds (S.core (s i)) (c.sym i∘p.a)):
  Sound c v s t p.h w:={
 forward:=fw
 carry:=carry
 exact:=by
  intro d A f hf k l
  have ev: ∀ᶠ r in horizon,(p.run t r).c.Holds (S.core d) (f∘p.a):=by
   rcases Test.mem_add.mp hf with h|h
   · exact Eventually.of_forall fun _=>stage_holds h
   · obtain ⟨i,-,e⟩:=Test.mem_sum.mp h
     cases Test.mem_exact.mp e
     exact (starts i).mono fun _ u=>u.add
  exact sw.exact (ev.mono fun _ u=>u.comp k)
 probe:=by
  intro d l f hf
  apply sw.to_hit
  filter_upwards [g] with r plug
  exact (wick p.h).installed R (wick_ready _ _) ((plug.stage t).legit _)
   (Lab.tape_has p.a hf)
,add_probe:=by
  intro u d l f b c m hm sl low high
  rw [←sub_le_iff_le_add']
  refine sw.scan_le (g.spectator t u) (p.ready v l d) sl hm low high ?_
  have hq:=q (t+u+Test.probe d l f) (t+u)
  refine hq.congr' (Eventually.of_forall fun r=> ?_)
  exact congrArg (fun s=>s.cost R-(p.run (t+u) r).cost R) (p.run_probe (t+u) d l f r)
,add_digit:=by
  intro u d F b n f e le hit
  simpa only [add_zero] using q.digit_cap g sw fw d F b n f e le hit u }
end Panel
namespace Reel
variable [Finite Ω] [Nonempty Ω]
variable {x:Reel C Ω α} {h:ℝ}
lemma prices [World.Rules S v.1] (R:Spectrum.Arena C v.2) (hx:x.Run)
  (a:x.Anchor h) {base:Clock→ Config S K Ω}
  (g:Panel.Valid ⟨base,x.port,h⟩)
  (m: ∀ᶠ r in horizon,Match (base r) ((x.shot r).cfg+send h x.port)):
  Panel.Prices ⟨base,x.port,h⟩ R ((hotLab R).pay x):=by
 intro t u
 rw [(hotLab R).pay_eq hx a t,(hotLab R).pay_eq hx a u,sub_sub_sub_cancel_right]
 refine (((hotLab R).tendsto_mount hx.toRoll h t).sub
  ((hotLab R).tendsto_mount hx.toRoll h u)).congr' ?_
 filter_upwards [g,m,eventually_ge 0] with r plug i hr
 rw [(hotLab R).raw_eq_meter plug i (hx.valid hr) t,
  (hotLab R).raw_eq_meter plug i (hx.valid hr) u,
  sub_sub_sub_cancel_right]
 rfl
def panel (x:Reel C Ω α) (h:ℝ):Panel S K Ω α:=
 ⟨fun r=>(x.shot r).cfg+send h x.port,x.port,h⟩
lemma Pulse.panel (hx:x.Pulse) (h):(x.panel h).Valid:=
 (eventually_ge 0).mono fun _ hr=>Lab.mount_plug (hx.valid hr) _ _
lemma Pulse.panel_light (hx:x.Pulse) (h):Light (x.panel h).base:=
 hx.light.map fun z=>z.cfg+send h x.port
omit [Finite Ω] [Nonempty Ω] in
lemma panel_run_add (x:Reel C Ω α) (h) (t:Test (Hot S v) α) (r):
   ∃d,((x.panel h).run t r).c=(x.shot r).cfg+d:=
 ⟨_,add_assoc ..⟩
lemma Run.panel_prices [World.Rules S v.1] (R:Spectrum.Arena C v.2)
  (hx:x.Run) (a:x.Anchor h):
  (x.panel h).Prices R ((hotLab R).pay x):=
 prices R hx a (hx.panel _) (Eventually.of_forall fun _=>Match.refl _)
def console (x:Reel C Ω α):Panel S K Ω α:=
 ⟨fun r=>(x.shot r).cfg,x.port,0⟩
lemma Ready.console (hx:x.Ready):x.console.Valid:=
 (eventually_ge 0).mono fun _ hr=>⟨hx.valid hr,hx.ported hr⟩
lemma Ready.console_prices [World.Rules S v.1] (R:Spectrum.Arena C v.2)
  (hx:x.Ready):
  x.console.Prices R ((hotLab R).pay x):=
 prices R hx.run (hx.anchor le_rfl) hx.console
  ((eventually_ge 0).mono fun _ hr=>(RD.holds (hx.ported hr)).cert)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Test Read Ctx Request)
def Reel.ray [Finite Ω] [Nonempty Ω] (x:Reel C Ω α) (p:S.Site):Prop:=
 x.price .cold (record p id)=0
def flavor:Option (FinPlace K)→Flavor K
 | none=> .cold
 | some v=> .fin v
omit [NumberField K] in
lemma flavor_na (v:Option (FinPlace K)):(flavor v).NA:=by cases v<;>constructor
structure Kit (C:Costs S K) where
 lab (v:Option (FinPlace K)):Lab C (flavor v) (ports S v)
 world {α:Type} (x:Station C α) (v:FinPlace K):Spectrum.World S v.1 α
namespace Kit
def setup (k:Kit C):Setup K S where
 carrier:=Station C
 finite:=Station.finite
 nonempty:=Station.nonempty
 liquid x t:=x.ready.liquid (fun w=>manifest S K (t w))
 cost v _ _ _ x _ e s t:=(k.lab v).pay
  ((Reel.pi fun i=>(x i).reel.placeAt (s i)).rename e (.refl _)) t
 ray x:=x.reel.ray
 world:=k.world
abbrev flow (k:Kit C):=k.setup.flow
variable {k:Kit C}
abbrev st (x:Desk k.setup α):Station C α:=x
abbrev box (k:Kit C) (x:Station C α):Desk k.setup α:=x
lemma liquid_eq (x:Desk k.setup α) (t:Ticket K α):
 x.liquid t=(st x).ready.liquid (fun w=>manifest S K (t w)):=rfl
lemma ht_eq (x:Desk k.setup α):x.ht=(st x).ready.ht:=by
 rw [Desk.ht,liquid_eq]
 simp only [Pi.zero_apply,map_zero]
 exact (st x).ready.liquid_zero
variable (c:Ctx k.flow)
abbrev item (i:c.I):=st (c.desk i).2
abbrev labels:= ∀i,(item c i).Ω
def part (s:c.I→ℝ) (i:c.I):=(item c i).reel.placeAt (s i)
def rig (s:c.I→ℝ):Reel C (labels c) c.Ω:=
 (Reel.pi (part c s)).rename c.symbols (.refl _)
lemma Q_eq (v) (s) (t):c.Q v s t=(k.lab v).pay (rig c s) t:=rfl
lemma parts_run (s) (i):(part c s i).Run:=
 (item c i).ready.run_start (s i)
lemma rig_iso (s):(rig c s).Iso (Reel.pi (part c s)) c.symbols (.refl _):=
 Reel.rename_iso ..
lemma rig_run (s):(rig c s).Run:=
 (rig_iso c s).run (Reel.Run.pi (parts_run c s))
lemma rig_anchor {s} {h} (hh: ∀i,h≤ s i):(rig c s).Anchor h:=
 (rig_iso c s).anchor (Reel.Anchor.pi (fun i=>(item c i).ready.anchor_start (hh i)))
lemma rig_behind (s):(rig c s).Behind:=
 (rig_iso c s).behind (Reel.Behind.pi (fun i=>(item c i).ready.behind.placeAt _))
lemma rig_zero_iso:
  (rig c 0).Iso (Reel.pi (fun i=>(item c i).reel)) c.symbols (.refl _):=by
 have eq:part c 0= fun i=>(item c i).reel:=by funext i;simp [part]
 rw [←eq]
 exact rig_iso c _
lemma rig_ready:(rig c 0).Ready:=
 (rig_zero_iso c).ready (Reel.Ready.pi (fun i=>(item c i).ready))
lemma rig_sym (s) (a) (i):
  c.sym i ((rig c s).port a)=(item c i).reel.port (a i):=
 congrFun ((rig_iso c s).comm a) i
lemma rig_port (s) (a):
  c.symbols ((rig c s).port a)= fun i=>(item c i).reel.port (a i):=
 (rig_iso c s).comm a
lemma rig_shot (s) (t):
  (rig c s).shot t=
   ∑i,Shot.pull (proj i) (Shot.shift (s i) ((item c i).reel.shot t)):=by
 rw [(rig_iso c s).shot]
 change Shot.pull id _=_
 rw [Shot.pull_id]
 rfl
lemma rig_cfg (s) (t):
  ((rig c s).shot t).cfg= ∑i,
   pull (proj i) (shift (s i) ((item c i).reel.shot t).cfg):=by
 simp [rig_shot,Shot.cfg_sum]
lemma rig_start (s) (i) {t:Clock} (ht:0≤ t):
  ((rig c s).shot t).cfg.Holds (S.core (s i)) (c.sym i∘(rig c s).port):=by
 rw [rig_cfg]
 apply holds_sum (Finset.mem_univ i)
 have eq:c.sym i∘(rig c s).port=(item c i).reel.port∘proj i:=
  funext (fun a=>rig_sym c s a i)
 rw [eq]
 apply Holds.pull
 rw [←zero_add (s i), ←Scene.shift_core]
 simpa using ((item c i).ready.ported ht).shift (s i)
lemma rig_base (s) (v:Flavor K):
  (rig c s).price v 0= ∑i,(item c i).reel.price v 0:=by
 have r:=fun i=>(parts_run c s i).toRoll
 have h:=(rig_iso c s).price (Reel.Roll.pi r) v good_zero
 rw [map_zero] at h
 rw [h,Reel.base_pi r]
 exact Finset.sum_congr rfl (fun i _=>(item c i).ready.roll.placeAt_base _ v)
lemma Q_exact (v) (s) (d:ℝ) (f:c.Ω→α):
  c.Q v s (.exact d f)=(rig c s).up (flavor v) (send d f):=by
 rw [Q_eq,Lab.pay_exact _ (rig_run c s)]
lemma Q_cold (s) (t:Exact c.Ω):
  c.Q none s t=(rig c s).price .cold (manifest S K t):=by
 change (k.lab none).pay (rig c s) t=_
 rw [(k.lab none).pay_plain (rig_run c s) (plain_tape t)]
 exact (rig_run c s).toRoll.up_cold _
lemma Q_widen (v) (s) (t:Exact c.Ω):
  c.Q v s (widen t)=(rig c s).up (flavor v) (manifest S K t):=by
 rw [Q_eq,(k.lab v).pay_plain (rig_run c s) (widen_tape t),widen_manifest]
lemma ent_eq (f:c.Ω→α):c.ent f=(rig c 0).H f:=by
 rw [Flow.Ctx.ent,Q_exact]
 exact (rig_run c 0).toRoll.up_cold _
variable (x:Desk k.setup α)
def oneLabel:labels x.ctx≃(st x).Ω where
 toFun a:=a ()
 invFun b _:=b
 left_inv _:=rfl
 right_inv _:=rfl
lemma single_iso_start (s):
  (rig x.ctx s).Iso ((st x).reel.placeAt (s ())) (.refl _) (oneLabel x) where
 shot t:=by
  rw [rig_shot]
  change ∑i:Unit,_=_
  rw [Fintype.sum_unique]
  rfl
 port:=funext (fun a=>rig_sym x.ctx s a ())
lemma single_iso:
  (rig x.ctx 0).Iso (st x).reel (.refl _) (oneLabel x):=by
 simpa using single_iso_start x 0
lemma Q_single (v) (t):
  x.ctx.Q v 0 t=(k.lab v).pay (st x).reel t:=by
 rw [Q_eq]
 exact Lab.pay_iso_same _ (single_iso x) (st x).ready.run _
lemma Q_single_exact (v) (d:ℝ) (f:α→β):
  x.ctx.Q v 0 (.exact d f)=(st x).reel.up (flavor v) (send d f):=by
 rw [Q_single]
 exact Lab.pay_exact _ (st x).ready.run _ _
lemma Q_single_cold (t:Exact α):
  x.ctx.Q none 0 t=(st x).reel.price .cold (manifest S K t):=by
 refine (Q_single x none t).trans ?_
 rw [(k.lab none).pay_plain (st x).ready.run (plain_tape t)]
 exact (st x).ready.roll.up_cold _
lemma H_eq (f:α→β):x.H f=(st x).reel.H f:=by
 rw [Desk.H,Flow.Ctx.ent,Q_single_exact]
 exact (st x).ready.roll.up_cold _
lemma e_eq:x.e=(st x).reel.e:=H_eq x id
lemma flow_e (i:c.I):
  k.flow.e (c.desk i)=(item c i).reel.e:=
 e_eq (c.desk i).2
end Kit
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open Filter
open scoped Topology
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B D:Type}
structure Booth (C:Costs S K) (α:Type) where
 x:Station C α
 v:Option (FinPlace K)
 lab:Lab C (flavor v) (ports S v)
 t:Test (ports S v) α
namespace Booth
variable (b:Booth C α)
abbrev R:=b.x.reel
abbrev L:=b.lab
def raw (a:Config S K α) (s:Clock):=
 b.L.meter 0 (b.R.trial a s).cfg b.R.port b.t-(b.R.shot s).q
def q (a:Config S K α):=limUnder Clock.horizon (b.raw a)
variable {a u:Config S K α}
lemma plug (h:a.Good) {s:Clock} (hs:0≤ s):
   Plug 0 (b.R.trial a s).cfg b.R.port:=
 ⟨b.x.ready.roll.trial_valid h hs,(b.x.ready.ported hs).add⟩
lemma raw_plain (h:a.Good) (ht:tape b.t=0):
  Tendsto (b.raw a) Clock.horizon
   (𝓝 (b.R.price (flavor b.v) (a+manifest S K b.t))):=by
 refine (b.x.ready.roll.tendsto _ (h.add (good_manifest _ _ _))).congr' ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 rw [raw,Lab.meter_plain _ (b.plug h hs) ht,stage,Shot.bill,
  Reel.trial_cfg,Reel.trial_cfg,Reel.trial_q,map_add,add_assoc]
lemma plain (h:a.Good) (ht:tape b.t=0):
  b.q a=b.R.price (flavor b.v) (a+manifest S K b.t):=
 (b.raw_plain h ht).limUnder_eq
lemma bounds: ∃t,tape t=0∧ ∀{a:Config S K α},a.Good→
   ({b with t:=0}).raw a≤ᶠ[Clock.horizon] b.raw a∧
   b.raw a≤ᶠ[Clock.horizon] ({b with t}).raw a:=by
 obtain ⟨t,ht,g⟩:=b.L.meter_majorant (Ω:=b.x.Ω) b.t
 refine ⟨t,ht,fun h=>⟨?_,?_⟩⟩
 · filter_upwards [Clock.eventually_ge 0] with s hs
   exact sub_le_sub (by simpa using b.L.meter_add (b.plug h hs) 0 b.t) le_rfl
 · filter_upwards [Clock.eventually_ge 0] with s hs
   exact sub_le_sub (by simpa using g (b.plug h hs) 0) le_rfl
lemma tendsto (h:a.Good):Tendsto (b.raw a) Clock.horizon (𝓝 (b.q a)):=by
 obtain ⟨t,ht,g⟩:=b.bounds
 have lo:=({b with t:=0}).raw_plain h (map_zero _)
 have hi:=({b with t}).raw_plain h ht
 have ev:=((g h).1.and (g h).2).and
  ((lo.eventually (le_mem_nhds (sub_lt_self _ one_pos))).and
   (hi.eventually (ge_mem_nhds (lt_add_of_pos_right _ one_pos))))
 have light:Clock.Light (b.raw a):=
  b.x.ready.roll.light.map fun shot=>
   b.L.meter 0 (shot.cfg+pull b.R.port a) b.R.port b.t-shot.q
 obtain ⟨_,_,k⟩:=light.compact isCompact_Icc (ev.mono (fun _ h=>⟨le_trans h.2.1 h.1.1,
  le_trans h.1.2 h.2.2⟩))
 rwa [q,k.limUnder_eq]
lemma cold_bound:
   ∃u:Config S K α,u.Good∧ ∀{a},a.Good→
    b.q a≤b.R.price .cold (a+u):=by
 obtain ⟨t,ht,g⟩:=b.bounds
 refine ⟨manifest S K t,good_manifest _ _ _,fun {a} h=> ?_⟩
 apply (le_of_tendsto_of_tendsto (b.tendsto h) (({b with t}).raw_plain h ht) (g h).2).trans
 suffices ∀v,b.R.price (flavor v) (a+manifest S K t)≤b.R.price .cold (a+manifest S K t)
   from this _
 rintro (_ | v)
 · exact le_rfl
 · exact b.x.ready.roll.fin_le _ (h.add (good_manifest _ _ _))
lemma mono (h:a.Good) (g:u.Good):b.q a≤b.q (a+u):=by
 refine le_of_tendsto_of_tendsto (b.tendsto h) (b.tendsto (h.add g)) ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 refine sub_le_sub ?_ le_rfl
 rw [Lab.meter,Lab.meter]
 rw [show stage _ b.R.port b.t=
  stage (b.R.trial a s).cfg b.R.port b.t+pull b.R.port u from
  show stage (b.R.trial (a+u) s).cfg .. =_ by
  simp only [stage,Reel.trial_cfg,map_add];abel]
 exact b.L.mono_cfg (((b.plug h hs).stage _).legit _) ((good_pull _).mpr g)
lemma free (h:a.Good) {p:S.Site} {f:α→A}
  (g:a.Holds p f∨p=0):b.q (a+record p f)=b.q a:=by
 refine tendsto_nhds_unique (b.tendsto (h.add good_record)) ((b.tendsto h).congr' ?_)
 filter_upwards [Clock.eventually_ge 0] with s hs
 have gp:(b.R.trial a s).cfg.Holds p (f∘b.R.port):=by
  rcases g with g|rfl
  · exact (g.pull _).add_left
  · exact (b.x.ready.ported hs).add.comp f
 rw [raw,raw,Lab.meter,Lab.meter,
  show stage (b.R.trial (a+record p f) s).cfg b.R.port b.t=
    stage (b.R.trial a s).cfg b.R.port b.t+record p (f∘b.R.port) by
    rw [stage,stage,Reel.trial_cfg,Reel.trial_cfg,map_add,pull_record]
    abel,
  b.L.free (((b.plug h hs).stage _).legit _) gp.add]
lemma convex {z:Config S K α} (h:a.Good) (g:u.Good)
  {t:ℝ} (ht:t∈ Set.Icc 0 1) (m:Mix t a u z):
  b.q z≤(1-t)*b.q a+t*b.q u:=by
 have r:=m.good ht h g
 refine le_of_tendsto_of_tendsto (b.tendsto r)
  (((b.tendsto h).const_mul _).add ((b.tendsto g).const_mul _)) ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 have he:=b.L.convex (((b.plug h hs).stage b.t).legit (tape b.t))
  (((b.plug g hs).stage b.t).legit (tape b.t)) (((b.plug r hs).stage b.t).legit (tape b.t)) ht
  (.add (.add (.refl _) (m.pull _)) (.refl _)) (.refl _)
 unfold raw Lab.meter
 linarith only [he]
lemma pay_vertical (y:Exact α):
  b.L.pay b.R (widen y+b.t)=
  b.q (manifest S K y)-b.R.price (flavor b.v) 0:=by
 have h:b.q (manifest S K y+send 0 id)=b.q (manifest S K y):=
  b.free (good_manifest _ _ _) (.inr (by simp))
 rw [Lab.pay_eq _ b.x.ready.run (b.x.ready.anchor le_rfl), ←h,add_comm _ (send ..)]
 congr 1
 unfold Lab.mount q
 congr 1
 funext s
 rw [Lab.raw,raw,Lab.meter_add_plain _ (widen_tape ..),stage,widen_manifest,Reel.trial_cfg,
  map_add,pull_send,Function.id_comp,add_assoc]
end Booth
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gems
open scoped NumberField
namespace Stage
variable (t:Stage) (r:Shard)
def E:=t.n*Nat.card (t.RowLabel r)*t.W
def Z:=t.E r*t.n
theorem n_pos:0<(t.n:ℝ):=lt_of_lt_of_le (by norm_num) t.n_large
theorem E_pos:0< t.E r:=
 mul_pos (mul_pos t.n_pos (Nat.cast_pos.mpr Nat.card_pos)) t.W_pos
theorem Z_pos:0< t.Z r:=mul_pos (t.E_pos r) t.n_pos
end Stage
structure Theater extends Stage where
 K:Type
 [field:Field K]
 [num:NumberField K]
 [gal:IsGalois ℚ K]
 scene:Scene
 C:Config.Costs scene K
 kit:Kit C
 frame:Chart scene (Housing.Axis d)
 retain:Finset (FinPlace K)
 wt_le:retain.card*wt K≤ I.l
instance cabLaunchInst0211x1:(fun {t:Sort _} (_:t)=>t) (@Theater.field):= @Theater.field
instance cabLaunchInst0211x2:(fun {t:Sort _} (_:t)=>t) (@Theater.num):= @Theater.num
instance cabLaunchInst0211x3:(fun {t:Sort _} (_:t)=>t) (@Theater.gal):= @Theater.gal
namespace Theater
variable (t:Theater)
abbrev clock:Gems.Clock where
 V:=t.retain
 wt _:=wt t.K
 hot v:=ports t.scene (some v.val)
abbrev P:=t.kit.setup
abbrev mode:Option t.clock.V→Option (FinPlace t.K)
 | none=>none
 | some v=>some v.val
abbrev toTest {Ω:Type}:(v:Option t.clock.V)→Flow.Test (t.clock.ports v) Ω→
  Flow.Test (ports t.scene (t.mode v)) Ω
 | none=>id
 | some _=>id
abbrev raw (d:ℝ):=d*t.n
end Theater
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Test Read Ctx Request)
namespace Kit
variable {k:Kit C} (c d:Ctx k.flow)
def prodLabel:labels (c.prod d)≃labels c×labels d:=
 Equiv.sumPiEquivProdPi (fun i=>(item (c.prod d) i).Ω)
lemma rig_prod_port (s t) (a:labels (c.prod d)):
   (rig (c.prod d) (Sum.elim s t)).port a=
    ((rig c s).port ((prodLabel c d) a).1,(rig d t).port ((prodLabel c d) a).2):=by
 apply (c.prod d).symbols.injective
 rw [rig_port]
 funext i
 rcases i with i | i
 · exact (rig_sym c s ((prodLabel c d) a).1 i).symm
 · exact (rig_sym d t ((prodLabel c d) a).2 i).symm
lemma prod_iso (s t):
  (rig (c.prod d) (Sum.elim s t)).Iso ((rig c s).prod (rig d t)) (.refl _)
   (prodLabel c d) where
 shot a:=by
  rw [rig_shot,Reel.prod_shot,rig_shot,rig_shot]
  rw [Fintype.sum_sum_type]
  simp only [Shot.prod,map_add,map_sum,Shot.pull_pull]
  rfl
 port:=funext (rig_prod_port c d s t)
lemma prod_zero_iso:
  (rig (c.prod d) 0).Iso ((rig c 0).prod (rig d 0)) (.refl _) (prodLabel c d):=by
 have eq:(0:(c.prod d).I→ℝ)= Sum.elim (0:c.I→ℝ) (0:d.I→ℝ):=by
  funext i;cases i<;>rfl
 rw [eq]
 exact prod_iso c d 0 0
lemma ent_prod (f:c.Ω×d.Ω→α):
  (c.prod d).ent f=((rig c 0).prod (rig d 0)).H f:=by
 rw [ent_eq]
 exact (prod_zero_iso c d).H ((rig_ready c).roll.prod (rig_ready d).roll) f
lemma Q_prod (v) (s) (t) (u):
  (c.prod d).Q v (Sum.elim s t) u=
   (k.lab v).pay ((rig c s).prod (rig d t)) u:=by
 rw [Q_eq]
 exact (k.lab v).pay_iso_same (prod_iso c d s t)
  ((rig_run c s).prod (rig_run d t)) u
lemma prod_add (v) (s) (t)
  (u:Test (ports S v) c.Ω) (w:Test (ports S v) d.Ω):
  (c.prod d).Q v (Sum.elim s t) (u.pull Prod.fst+w.pull Prod.snd)=
   c.Q v s u+d.Q v t w:=by
 rw [Q_prod,Q_eq,Q_eq]
 exact Lab.pay_prod _ (rig_run c s) (rig_run d t) u w
abbrev fiber (x:k.flow.Desk):=(st x.2).Ω
lemma item_iso {x y:k.flow.Desk} (h:x=y):
  (st x.2).reel.Iso (st y.2).reel
   (.cast (congrArg k.flow.Sym h)) (.cast (congrArg fiber h)):=by
 cases h;exact Reel.Iso.refl _
section Reindex
variable (a:c.I≃d.I) (b:c.Ω≃d.Ω)
 (ha: ∀i,c.desk i=d.desk (a i))
 (hb: ∀i x,cast (congrArg k.flow.Sym (ha i)) (c.sym i x)=d.sym (a i) (b x))
def indexLabel (ha: ∀i,c.desk i=d.desk (a i)):labels c≃labels d:=
 (Equiv.piCongrRight (fun i=>Equiv.cast (congrArg fiber (ha i)))).trans
  (Equiv.piCongrLeft (fun j=>(item d j).Ω) a)
lemma indexLabel_apply (r:labels c) (i:c.I):
  indexLabel c d a ha r (a i)=
   Equiv.cast (congrArg fiber (ha i)) (r i):=by
 rw [indexLabel,Equiv.trans_apply,Equiv.piCongrLeft_apply_apply];rfl
include hb
lemma reindex_iso (s:d.I→ℝ):
  (rig c (s∘a)).Iso (rig d s) b (indexLabel c d a ha) where
 shot t:=by
  rw [rig_shot,rig_shot,map_sum]
  apply Fintype.sum_equiv a
  intro i
  have q:(item c i).reel.Iso (item d (a i)).reel _ _:=item_iso (ha i)
  have e:proj (a i)∘indexLabel c d a ha=
    Equiv.cast (congrArg fiber (ha i))∘proj i:=
   funext (fun r=>indexLabel_apply c d a ha r i)
  rw [q.shot,←Shot.pull_shift,Shot.pull_pull,Shot.pull_pull,e]
  rfl
 port:=by
  funext r
  apply d.symbols.injective
  funext j
  obtain ⟨i,rfl⟩:=a.surjective j
  change d.sym (a i) (b ((rig c (s∘a)).port r))=
   d.sym (a i) ((rig d s).port (indexLabel c d a ha r))
  rw [←hb i,rig_sym,rig_sym,indexLabel_apply]
  exact (item_iso (ha i)).comm _
lemma reindex (v) (s:d.I→ℝ) (t:Test (ports S v) d.Ω):
  c.Q v (s∘a) (t.pull b)=d.Q v s t:=by
 rw [Q_eq,Q_eq]
 exact Lab.pay_iso _ (reindex_iso c d a b ha hb s) (rig_run d s) _
end Reindex
end Kit
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Test Read Ctx Request)
namespace Reel
def Inlet (x:Reel C Ω α) (y:Reel C Ω' β) (f:β→α):Prop:=
 ∃g:Ω'→Ω,Function.Surjective g∧f∘y.port=x.port∘g∧
  ∀s,∃T,(y.shot s).cfg= pull g (x.shot s).cfg+T
variable {x:Reel C Ω α} {y:Reel C Ω' β} {f:β→α}
lemma Inlet.trans {Ω'' γ:Type} {z:Reel C Ω'' γ} {g:γ→β}
  (h:Inlet x y f) (k:Inlet y z g):Inlet x z (f∘g):=by
 obtain ⟨e,s,p,q⟩:=h
 obtain ⟨e',s',p',q'⟩:=k
 refine ⟨e∘e',s.comp s',by rw [Function.comp_assoc,p',←Function.comp_assoc,p];rfl,
  fun t=> ?_⟩
 obtain ⟨T,a⟩:=q t
 obtain ⟨U,b⟩:=q' t
 exact ⟨pull e' T+U,by rw [b,a,map_add,pull_pull,add_assoc]⟩
lemma Iso.inlet {e E} (i:x.Iso y e E):Inlet y x e:=
 ⟨E,E.surjective,i.port,fun s=>⟨0,by rw [add_zero,i.shot];rfl⟩⟩
lemma inlet_left [Nonempty Ω']:Inlet x (x.prod y) Prod.fst:=
 ⟨Prod.fst,Prod.fst_surjective,rfl,fun _=>⟨_,rfl⟩⟩
lemma inlet_pi {I:Type} [Fintype I] {Ω α:I→Type} [∀i,Nonempty (Ω i)]
   {x: ∀i,Reel C (Ω i) (α i)} (i:I):
   Inlet (x i) (pi x) (proj i):=by
 classical
 refine ⟨proj i,?_,rfl,fun s=> ?_⟩
 · intro a
   obtain ⟨r⟩:=(inferInstance:Nonempty (∀i,Ω i))
   exact ⟨Function.update r i a,Function.update_self ..⟩
 · rw [pi_cfg,←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
   exact ⟨_,rfl⟩
end Reel
namespace Kit
variable {k:Kit C}
lemma rig_inlet (c:Ctx k.flow) (s) (i):
  Reel.Inlet ((item c i).reel.placeAt (s i)) (rig c s) (c.sym i):=
 (Reel.inlet_pi i).trans (rig_iso c s).inlet
lemma rig_zero_inlet (c:Ctx k.flow) (i):
  Reel.Inlet (item c i).reel (rig c 0) (c.sym i):=by
 simpa using rig_inlet c 0 i
variable [Finite Ω] [Nonempty Ω]
variable {x:Reel C Ω α}
abbrev desk (k:Kit C) (hx:x.Ready):Desk k.setup α:=
 k.box hx.box
structure Traffic (k:Kit C):Prop where
 inlet {Ω Ω' α β:Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  {x:Reel C Ω α} {y:Reel C Ω' β}
  (hx:x.Ready) (hy:y.Ready) {f:β→α} (h:x.Inlet y f):
  (k.desk hx).Carries id (k.desk hy) f
 residual {Ω α β:Type} [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
  (hx:x.Ready) (f:α→β):
  (k.desk hx).Carries id (k.desk (hx.residual f)) id∧
    (k.desk (hx.residual f)).Vanish f
 flight {Ω α β:Type} [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
  (hx:x.Ready) {f:α→β} (hf:Function.Surjective f)
  {T:Config S K α} (hT:T.Good):
  (k.desk hx).Carries f (k.desk (hx.flight hf hT)) id
end Kit
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open Filter
open scoped Topology
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B D:Type}
open Wind
variable {ι:Type} [Fintype ι]
variable (a:Chart S ι) (f:α→A)
abbrev tap (a:Chart S ι) (f:α→A) (p:Face ι):Config S K α:=
 record (here a p) f
section
omit [NumberField K]
lemma scale_tap {s:ℝ} (hs:0≤ s) (p):
  scale s (tap (K:=K) a f p)= tap a f (s•p):=by
 rw [tap,tap,scale_record,here,here,map_smul,a.site_smul hs]
lemma mix_tap {s:ℝ} (p q:Face ι):
  Mix s (tap (K:=K) a f p) (tap a f q) (tap a f ((1-s)•p+s•q)):=by
 simp only [tap,here,map_add,map_smul]
 exact .record _ (.apt ..)
lemma push_tap (p q:Face ι):
  Push (tap (K:=K) a f p) (tap a f q) (tap a f (p+q)):=by
 intro s hs
 have hp:=sub_pos.mpr hs.2
 rw [scale_tap _ _ (inv_pos.mpr hp).le,scale_tap _ _ (inv_pos.mpr hs.1).le,
  show p+q=(1-s)•((1-s)⁻¹•p)+s•(s⁻¹•q) by
   rw [smul_inv_smul₀ hp.ne',smul_inv_smul₀ hs.1.ne']]
 exact mix_tap ..
end
def solo (x:Station C α) (a:Chart S ι) (f:α→A) (p:Face ι):=
 x.reel.price .cold (tap a f p)
variable (x:Station C α)
lemma solo_nonneg (p):0≤ solo x a f p:=x.ready.roll.nonneg good_record
lemma solo_smul {s:ℝ} (hs:0≤ s) (p):
  solo x a f (s•p)= s*solo x a f p:=by
 rw [solo, ←scale_tap _ _ hs,x.ready.scale good_record hs,solo]
lemma solo_zero:solo x a f 0=0:=by simpa using solo_smul a f x le_rfl 0
lemma solo_recede {u:Config S K α} (hu:u.Good) (p r:Face ι):
  x.reel.price .cold (tap a f (p+r)+u)≤
   x.reel.price .cold (tap a f p+u)+solo x a f r:=by
 have h:=x.ready.price_push .cold (good_record.add hu)
  (good_record.add (good_collapse u)) ((push_tap a f p r).add (.stationary u))
 rw [x.ready.roll.collapse x.ready.ported good_record] at h
 exact h
lemma Booth.recede (b:Booth C α) {u:Config S K α} (hu:u.Good) (p r:Face ι):
  b.q (u+tap a f (p+r))≤b.q (u+tap a f p)+solo b.x a f r:=by
 obtain ⟨v,hv,h⟩:=b.cold_bound
 let c:=b.R.price .cold (tap a f p+(u+v))
 let q:=b.q (u+tap a f p)
 have t:Tendsto (fun s:ℝ=>(1-s)*q+(s*c+solo b.x a f r)) (𝓝[>] 0)
    (𝓝 (q+solo b.x a f r)):=by
  have j:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  simpa using ((j.const_sub 1).mul_const q).add ((j.mul_const c).add_const (solo b.x a f r))
 apply ge_of_tendsto t
 filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
 have m:=mix_tap (K:=K) (s:=s) a f p (p+s⁻¹•r)
 rw [smul_add,smul_inv_smul₀ hs.1.ne', ←add_assoc, ←add_smul,sub_add_cancel,one_smul] at m
 apply (b.convex (hu.add good_record) (hu.add good_record)
  ⟨hs.1.le,hs.2.le⟩ (.add (.refl _) m)).trans
 refine add_le_add le_rfl ?_
 rw [show s*c+solo b.x a f r= s*(c+s⁻¹*solo b.x a f r) by
  rw [mul_add,mul_inv_cancel_left₀ hs.1.ne']]
 apply mul_le_mul_of_nonneg_left _ hs.1.le
 apply (h (hu.add good_record)).trans
 rw [add_comm u,add_assoc, ←solo_smul _ _ _ (inv_pos.mpr hs.1).le]
 exact solo_recede _ _ _ (hu.add hv) _ _
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField
open scoped Classical
structure Scenery extends StationField where
 kit:Square.Kit K
 L:Type
 [finite:Finite L]
 [nonempty:Nonempty L]
 primes:Finset Nat.Primes
 q:Nat.Primes
 q_mem:q∈ primes
 pad:ℕ
 [pad_pos:NeZero pad]
 bar:ℝ
 K0:ℝ
 dial:Gate.Dial
 stock:Housing.Stock dial.d
 fits:Housing.Fits dial.toEnv stock
 lane_fit:(Nat.card (Fin pad×(L×Arch K)):ℝ)≤dial.s⁻¹
 pad_fit:pad≤dial.I.G
 prime_fit:primes.card≤dial.I.l
 depth_fit:0≤bar∧2*bar≤dial.I.B
 scene:Scene
 costs:Config.Costs scene K
 desk:DeskTheory.Proof.Kit costs
 chart:Wind.Chart scene (Housing.Axis dial.d)
instance cabLaunchInst0290x1:(fun {t:Sort _} (_:t)=>t) (@Scenery.finite):= @Scenery.finite
instance cabLaunchInst0290x2:(fun {t:Sort _} (_:t)=>t) (@Scenery.nonempty):= @Scenery.nonempty
instance cabLaunchInst0290x3:(fun {t:Sort _} (_:t)=>t) (@Scenery.pad_pos):= @Scenery.pad_pos
namespace Scenery
variable (s:Scenery)
abbrev Rows:=s.L×Arch s.K
abbrev Pad:=Fin s.pad
def stage:Gate.Stage where
 toDial:=s.dial
 stock:=s.stock
 fits:=s.fits
 D:=s.Pad×s.Rows
 card:=s.lane_fit
 ratio:=s.pad
 ratio_ge:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s.pad)
 ratio_le:=by exact_mod_cast s.pad_fit
def retain:Finset (FinPlace s.K):=s.primes.sigma fun _=>Finset.univ
@[simp] theorem retain_card:
  s.retain.card= s.primes.card*Module.finrank ℚ s.K:=by
 simp [retain,FinEmb,Embeddings.card]
@[simp] theorem mem_retain (x:FinPlace s.K):
 x∈ s.retain↔x.1∈ s.primes:=by simp [retain]
def theater:Gate.Theater where
 toStage:=s.stage
 K:=s.K
 scene:=s.scene
 C:=s.costs
 kit:=s.desk
 frame:=s.chart
 retain:=s.retain
 wt_le:=by
  simp only [retain_card,Nat.cast_mul,DeskTheory.wt]
  rw [mul_assoc,mul_inv_cancel₀,mul_one]
  · exact_mod_cast s.prime_fit
  · exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=s.K) |>.ne'
def emb {p} (hp:p∈ s.primes):
  FinEmb s.K p ↪ s.retain where
 toFun v:=⟨⟨p,v⟩,(s.mem_retain _).mpr hp⟩
 inj':=fun _ _ h=>sigma_mk_injective (congr_arg Subtype.val h)
def group (p:Nat.Primes):Finset s.retain:=
 if hp:p∈ s.primes then Finset.univ.map (s.emb hp) else ∅
theorem group_eq {p} (hp:p∈ s.primes):
 s.group p= Finset.univ.map (s.emb hp):=dite_eq_left hp
theorem group_mass {p} (hp:p∈ s.primes):
  ∑_v∈ s.group p,DeskTheory.wt s.K=1:=by
 simp [group_eq _ hp,DeskTheory.wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
theorem group_disjoint {p q} (hp:p∈ s.primes) (hq:q∈ s.primes) (h:p≠q):
  Disjoint (s.group p) (s.group q):=by
 rw [s.group_eq hp,s.group_eq hq,Finset.disjoint_left]
 rintro v hp' hq'
 obtain ⟨x,_,e⟩:=Finset.mem_map.mp hp'
 obtain ⟨y,_,f⟩:=Finset.mem_map.mp hq'
 exact h (congrArg (fun z:s.retain=>z.val.fst) (e.trans f.symm))
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
namespace Rotor
open HX.Obj NSA.Transfer.Prog
variable {z:Archive} {s:Slot} {p:HPrime}
variable [Keeps z]
open Stairs in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
private lemma veilPoint (z:Archive):Legal (point z.main.G):=by
 classical
 refine legal_fun fun P a ha=> ?_
 unfold point
 apply plot_dite
 · exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y)
    (legal_auto (grid z.main.G).lo P) ha))).app (legal_truth.map
     (Lift.plot_map₂ (fun x y:ℝ=>x≤y) ha (legal_auto (grid z.main.G).hi P)))
 · refine plot_fun fun W r _ e=> ?_
   have g:=legal_auto (grid z.main.G) W
   have i:=((Grain.legal_cellAt.map g).app (ha.reindex r)).app e
   have t:=Lift.plot_map₂ (fun x y:ℝ=>x+y) (Grain.plot_left g i) (Grain.plot_right g i)
   have b:=Lift.plot_map₂ (fun x y:ℝ=>x/y) t (legal_auto (2:Hy ℝ) W)
   exact Lift.plot_map₂ (fun x y:ℝ=>x+y) b (legal_auto (1/2:Hy ℝ) W)
 · exact plot_fun fun W r _ _=>plot_ite (legal_truth.map
    (Lift.plot_map₂ (fun x y:ℝ=>x≤y) (ha.reindex r)
     (legal_auto (grid z.main.G).lo W))) (legal_auto (0:Hy ℝ) W) (legal_auto (1:Hy ℝ) W)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
private lemma veilTooth (z:Archive) (s:Slot):Legal (tooth z s):=by
 refine legal_fun fun W _ h=> ?_
 unfold tooth Station.teeth hnceil
 exact plot_read _ _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W)
  (Lift.plot_map₂ (fun x y:ℝ=>x*y)
  (legal_auto (z.main.n:Hy ℝ) W) (Lift.plot_map₂ (fun x y:ℝ=>x*y)
   ((veilPoint z).map h) (legal_auto s.t W))))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma Valid.veil (hs:z.main.Live s) (hp:z.main.Has p)
   (T:Torch z) (e:Shelters T p) {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m}
   (h:D.Valid s.t) (w:D.Sized)
   (mA:z.main.G.Mod D.a) (x):
   let b:=z.hawser.hot s p .sep
   let C:=b.stripe D.dye+(z.main.rampY s p .sep).scale D.a mA
   let g:=T.hot s p .sep (T.pivot (-D.k))
   (g.image ((b.seat D.encode).image (C.cut x))).leak (z.main.prismY s p)≤
    ((b.seat D.encode).image (C.cut (x-haze))).leak (z.main.prismY s p):=by
 intro b C g
 have stripe:b.Striped D.dye _:=
   (z.hawser.hot_covers hs hp (by
    unfold Station.PilotMode
    rw [Mode.shift_sep,Params.load_zero,abs_zero]
    exact zero_le_two.trans z.main.d.two_le)).stripe
     (h.paint_printable ((QS_strictMono (by decide:400000<30000000)).trans_le (VF.pin_G z)) _)
 have lines (u): ∃l:Shield.Line z.Spect, ∀i,l i= tooth z s ((u-D.dye i)/D.a):=by
   have h:Legal (fun i=>tooth z s ((u-D.dye i)/D.a)):=by
    exact legal_fun fun W _ i=>(veilTooth z s).map
     (Lift.plot_map₂ (fun x y:ℝ=>x/y) (Lift.plot_map₂ (fun x y:ℝ=>x-y)
      (legal_auto u W) ((legal_ieval_const D.dye).map i)) (legal_auto D.a W))
   obtain ⟨l,e⟩:=h.internal
   exact ⟨l,congrFun e.symm⟩
 obtain ⟨lo,l⟩:=lines (x-haze)
 obtain ⟨hi,r⟩:=lines x
 apply h.guard hs hp w T e (lo:=lo) (hi:=hi)
 constructor
 · simp only [l,r];exact h.tooth_slope s x
 · simp only [l];intro;exact tooth_le ..
 · intro c a k
   exact highButton hs hp h.a_pos mA stripe x c a (by simpa only [r] using k)
 · intro c a k
   exact ⟨_,thin_low hs hp a,thin_free hs hp a,
    lowButton hs hp h.a_pos mA stripe _ c a (by simpa only [l] using k)⟩
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
