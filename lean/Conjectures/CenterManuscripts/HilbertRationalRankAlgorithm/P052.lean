import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P022
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P046
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P047
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P049
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P051
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Spindle
private def prismOfLoom {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p:Nat.Primes} {v:FinEmb K p} {J:ℤ} (P:Loom v J):WPrism v J where
  R:=Surface p (Spindle.period K p)
  u:=Surface.u
  μ:=P.μ
  map:=P.map
  e:=P.e
  Xi:=P.Xi
  β:=P.β
  c:=P.overlap
  q_gt:=Surface.residue_card
  p_prime:=Surface.p_prime
  u_prime:=Surface.u_prime
  p_ndvd:=Surface.p_ndvd
  u_ndvd:=Surface.u_ndvd
  maximal:=Surface.maximal
  μ_pos:=P.μ_pos
  teich:=P.teich
  teich_norm:=P.teich_norm
  e_pos:=P.e_pos
  e_mul:=P.e_mul
  ζ_lifts:=P.ζ_lifts
  Xi_eq:=P.Xi_eq
  prod_beta:=P.prod_beta
  beta_reg:=P.beta_reg
  beta_dvd:=P.beta_dvd
  U_not:=P.U_not
  p_not:=P.p_not
  beta_unit:=P.beta_unit
  beta_card:=P.beta_card
  c_eq:=P.overlap_eq
  c_symm:=P.overlap_symm
  c_self:=P.overlap_self
  c_sum:=P.overlap_sum
  c_sum_ne:=P.overlap_sum_ne
  c_residue:=P.overlap_residue
  c_norm:=P.overlap_same_norm
  c_frob:=P.overlap_frob
  ram_lb:=P.ram_lb
lemma prismAPI:PrismAPI where
  fine v J ε h:=by
    obtain ⟨P,hP⟩:=Loom.fine v J ε h
    exact ⟨prismOfLoom P,hP⟩
  local_frac {K} _ _ {p} v x hx:=by
    obtain ⟨a,ha,hb⟩:=weak_single v 1 (by simp)
      (fun w=>1/(1 + ‖w x‖)) (fun _=>by positivity)
    have h1 : ‖v a‖ = 1:=by
      rw [← norm_one (α:=Cp p)]
      apply cp_norm_eq_of_sub_lt
      rw [norm_one,← map_one v]
      exact (ha v rfl).trans_le (div_le_self zero_le_one (le_add_of_nonneg_right (norm_nonneg _)))
    have h2 (w:FinEmb K p) : ‖w (a*x)‖ ≤ 1:=by
      by_cases he:padAV w=padAV v
      · change padAV w _≤_
        rw [he];change ‖v _‖ ≤ _;rwa [map_mul,norm_mul,h1,one_mul]
      rw [map_mul,norm_mul]
      apply le_trans _ ((le_div_iff₀ (by positivity:0<1 + ‖w x‖)).mp (hb w he).le)
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    obtain ⟨z,hz,hi⟩:=clear_p _ h2
    exact ⟨(z:𝓞 K)*a,⟨_,hi⟩,by simp [hz,h1],by
      change (z:K)*(a:K)*x=(z:K)*((a:K)*x)
      exact mul_assoc ..⟩
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA
def Cabin (n:(fixed ℕ)) (T:Obj.{0}):Obj :=
  (ProdObj (((ProdObj (HFin n) (fixed Bool)))) ((ProdObj (fixed Bool) ((ProdObj T (((Arr (fixed (Fin 12)) (HFin (n*n))))))))))
abbrev Air (S:Obj.{0}) (n:(fixed ℕ)) (T:Obj.{0}):Type :=
  HP S (Cabin n T)
instance {n:(fixed ℕ)} {T:Obj.{0}} [HIdx T]:HIdx (Cabin n T) :=
  ⟨(Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×Type)×Fintype ρ.2) (fun ρ=>Fintype ((Fin ρ.1.1.2×Bool)×Bool×ρ.1.2×(Fin 12→Fin (ρ.1.1.2*ρ.1.1.2)))) (fun ρ=>letI:=ρ.2;inferInstance) (push _ (fun ρ=>Fintype ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (T)) (idxFin (I:=T))) _ (zc (fun w0=>(zx (T) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxFin (I:=T)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zx (n) (zs (ℕ)) (fun w6 w7=>(zb (zg (zm (zm (zm zk w7) (w2.reidx w3)) w5) (zt (zm zk (rep_prod (rep_prod (rep_hfin w7) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod (w2.reidx w3) (rep_arr (zs (Fin 12)) (rep_hfin (pm w7 w7))))))))))))))))))),(Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×Type)×DecidableEq ρ.2) (fun ρ=>DecidableEq ((Fin ρ.1.1.2×Bool)×Bool×ρ.1.2×(Fin 12→Fin (ρ.1.1.2*ρ.1.1.2)))) (fun ρ=>letI:=ρ.2;inferInstance) (push _ (fun ρ=>DecidableEq ρ.2) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (T)) (idxDec (I:=T))) _ (zc (fun w0=>(zx (T) (zs (Type)) (fun w1 w2=>(discharge _ _ _ (idxDec (I:=T)) _ (zt (zm zk w2)) (fun w3 w4 w5=>(zx (n) (zs (ℕ)) (fun w6 w7=>(zb (zg (zm (zm (zm zk w7) (w2.reidx w3)) w5) (zt (zm zk (rep_prod (rep_prod (rep_hfin w7) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod (w2.reidx w3) (rep_arr (zs (Fin 12)) (rep_hfin (pm w7 w7)))))))))))))))))))⟩
variable {S T:Obj.{0}} {n:(fixed ℕ)}
namespace Air
def mix (a:Air S n T):HP S ((ProdObj (HFin n) (fixed Bool))) :=
  (Prog.read ((ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×Type)×Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) (fun ρ=>Port ρ.1.1.1.2 (Fin ρ.1.1.2×Bool)) (fun ρ=>ρ.2.sub Port.fst) (push _ (fun ρ=>Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (n)) (T)) (a)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (T) (zs (Type)) (fun w5 w6=>(zd (a) (zt (zm (zm zk w2) (rep_prod (rep_prod (rep_hfin w4) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w6 (rep_arr (zs (Fin 12)) (rep_hfin (pm w4 w4)))))))) (fun w7 w8 w9=>(zb (zg (zm (zm (zm (zm zk (w2.reidx w7)) (w4.reidx w7)) (w6.reidx w7)) w9) (zt (zm (zm zk (w2.reidx w7)) (rep_prod (rep_hfin (w4.reidx w7)) (zs (Bool))))))))))))))))))
def probe (a:Air S n T):HP S (fixed Bool) :=
  (Prog.read ((ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×Type)×Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) (fun ρ=>Port ρ.1.1.1.2 Bool) (fun ρ=>ρ.2.sub (Port.snd.sub Port.fst)) (push _ (fun ρ=>Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (n)) (T)) (a)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (T) (zs (Type)) (fun w5 w6=>(zd (a) (zt (zm (zm zk w2) (rep_prod (rep_prod (rep_hfin w4) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w6 (rep_arr (zs (Fin 12)) (rep_hfin (pm w4 w4)))))))) (fun w7 w8 w9=>(zb (zg (zm (zm (zm (zm zk (w2.reidx w7)) (w4.reidx w7)) (w6.reidx w7)) w9) (zt (zm (zm zk (w2.reidx w7)) (zs (Bool)))))))))))))))))
def tank (a:Air S n T):HP S T :=
  (Prog.read ((ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×Type)×Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) (fun ρ=>Port ρ.1.1.1.2 ρ.1.2) (fun ρ=>ρ.2.sub (Port.snd.sub (Port.snd.sub Port.fst))) (push _ (fun ρ=>Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (n)) (T)) (a)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (T) (zs (Type)) (fun w5 w6=>(zd (a) (zt (zm (zm zk w2) (rep_prod (rep_prod (rep_hfin w4) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w6 (rep_arr (zs (Fin 12)) (rep_hfin (pm w4 w4)))))))) (fun w7 w8 w9=>(zb (zg (zm (zm (zm (zm zk (w2.reidx w7)) (w4.reidx w7)) (w6.reidx w7)) w9) (zt (zm (zm zk (w2.reidx w7)) (w6.reidx w7))))))))))))))))
def spare (a:Air S n T) (i:fixed (Fin 12)):HP S (HFin (n*n)) :=
  (Prog.read ((_:(ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×Type)×Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2))))×Fin 12) (fun ρ=>Port ρ.1.1.1.1.2 (Fin (ρ.1.1.1.2*ρ.1.1.1.2))) (fun ρ=>ρ.1.2.sub (Port.snd.sub (Port.snd.sub (Port.snd.sub (Port.coord (fun a=>Fin (ρ.1.1.1.2*ρ.1.1.1.2)) ρ.2))))) (push _ (fun ρ=>Fin 12) _ (push _ (fun ρ=>Port ρ.1.1.2 ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>Type) _ Prog.empty (S)) (n)) (T)) (a)) (i)) _ (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zx (T) (zs (Type)) (fun w5 w6=>(zd (a) (zt (zm (zm zk w2) (rep_prod (rep_prod (rep_hfin w4) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w6 (rep_arr (zs (Fin 12)) (rep_hfin (pm w4 w4)))))))) (fun w7 w8 w9=>(zx (i) (zs (Fin 12)) (fun w10 w11=>(zb (zg (zm (zm (zm (zm (zm zk (w2.reidx w7)) (w4.reidx w7)) (w6.reidx w7)) w9) w11) (zt (zm (zm zk (w2.reidx w7)) (rep_hfin (pm (w4.reidx w7) (w4.reidx w7))))))))))))))))))))
def wing (a:Air S n T) (i:fixed (Fin 12)) {m:(fixed ℕ)} (h:m ∣ n*n):HP S (HFin m) :=
  hpSub (a.spare i) (Prog.read ({ ρ:((_:(_:PUnit.{1})×ℕ)×ℕ) // ρ.2 ∣ ρ.1.2*ρ.1.2 }) (fun ρ=>Port (Fin (ρ.1.1.2*ρ.1.1.2)) (Fin ρ.1.2)) (fun ρ=>Classical.choice (Port.exists_port (Eq.mpr (id (congr (congrArg Dvd.dvd (Eq.trans Nat.card_eq_fintype_card (Fintype.card_fin ρ.1.2))) (Eq.trans Nat.card_eq_fintype_card (Fintype.card_fin (ρ.1.1.2*ρ.1.1.2))))) ρ.2))) (assumeProof ((_:(_:PUnit.{1})×ℕ)×ℕ) (fun ρ=>ρ.2 ∣ ρ.1.2*ρ.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (m)) (h)) _ (zc (fun w0=>(zx (m) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (h) (tr_rewrite _ _ (internal_dvd m (n*n)) _ (rep_truth (Lift.rep_map₂ (· ∣ · : ℕ→ℕ→Prop) w2 (pm w4 w4)))) (fun w5 w6=>(zb (zg (zv (Γ:=((_:(_:PUnit.{1})×ℕ)×ℕ)) (P:=(fun ρ=>ρ.2 ∣ ρ.1.2*ρ.1.2)) (y:=w6) (zm (zm zk (w4.reidx w5)) (w2.reidx w5))) (zt (zm (zm zk (rep_hfin (pm (w4.reidx w5) (w4.reidx w5)))) (rep_hfin (w2.reidx w5)))))))))))))))
example (a:Air S n T):HP S (HFin (n*n)):=a.spare 1
variable (a:Air S n T) (i:fixed (Fin 12))
variable {i}
end Air
lemma hpOrth.sub_left {A B C:Obj.{0}} {x:HP S A} {y:HP S B}
    (h:hpOrth x y) (z:HP A C):hpOrth (hpSub x z) y:=by
  (suffices q7:∀ {S A B:Type} {x:Port S A} {y:Port S B},x.Orth y → ∀ {C:Type} (z:Port A C),(x.sub z).Orth y by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zx (B) (zs (Type)) (fun w5 w6=>(zd (x) (zt (zm (zm zk w2) w4)) (fun w7 w8 w9=>(zd (y) (zt (zm (zm zk (w2.reidx w7)) (w6.reidx w7))) (fun w10 w11 w12=>(zp (h) (zq (zm (zm (zm (zm (zm zk ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) (w9.reidx w10)) w12)) (fun w13 w14=>(zx (C) (zs (Type)) (fun w15 w16=>(zd (z) (zt (zm (zm zk (((w4.reidx w7).reidx w10).reidx w13)) w16)) (fun w17 w18 w19=>(zb (zf (zq (zm (zm (zm (zm (zm zk ((((w2.reidx w7).reidx w10).reidx w13).reidx w17)) (w16.reidx w17)) ((((w6.reidx w7).reidx w10).reidx w13).reidx w17)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w7).reidx w10).reidx w13).reidx w17)) ((((w4.reidx w7).reidx w10).reidx w13).reidx w17)) (w16.reidx w17)) (((w9.reidx w10).reidx w13).reidx w17)) w19))) ((w12.reidx w13).reidx w17))) (fun w20=>(@q7 ((fun i=>(fun i=>(fun i=>w1 (w7.run i)) (w10.run i)) (w13.run i)) (w17.run w20)) ((fun i=>(fun i=>(fun i=>w3 (w7.run i)) (w10.run i)) (w13.run i)) (w17.run w20)) ((fun i=>(fun i=>(fun i=>w5 (w7.run i)) (w10.run i)) (w13.run i)) (w17.run w20)) ((fun i=>(fun i=>w8 (w10.run i)) (w13.run i)) (w17.run w20)) ((fun i=>w11 (w13.run i)) (w17.run w20)) (w14 (w17.run w20)) (w15 (w17.run w20)) (w18 w20))))))))))))))))))))))));intro S A B x y h C z
  exact h.sub_left _
lemma hpOrth.sub_right {A B C:Obj.{0}} {x:HP S A} {y:HP S B}
    (h:hpOrth x y) (z:HP B C):hpOrth x (hpSub y z) :=
  (h.symm.sub_left z).symm
namespace Air
variable (a:Air S n T) (i:fixed (Fin 12)) {m:(fixed ℕ)} (h:m ∣ n*n)
variable {i h}
end Air
def cabinAir (n:(fixed ℕ)) (T:Obj.{0}):Air (Cabin n T) n T :=
  (Prog.read ((_:(_:PUnit.{1})×ℕ)×Type) (fun ρ=>Port ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2))) ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2)))) (fun ρ=>Port.full (Equiv.refl ((Fin ρ.1.2×Bool)×Bool×ρ.2×(Fin 12→Fin (ρ.1.2*ρ.1.2))))) (push _ (fun ρ=>Type) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (T)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (T) (zs (Type)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zt (zm (zm zk (rep_prod (rep_prod (rep_hfin w2) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w4 (rep_arr (zs (Fin 12)) (rep_hfin (pm w2 w2))))))) (rep_prod (rep_prod (rep_hfin w2) (zs (Bool))) (rep_prod (zs (Bool)) (rep_prod w4 (rep_arr (zs (Fin 12)) (rep_hfin (pm w2 w2)))))))))))))))))
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.SAM (Clock Port)
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ}
def NoPort (O:C.Obj):Prop :=
  O.dim=1∧(Hom.id O+Hom.id O).Injective ∧
  ∃ c:Clock G,
    ledgerD.Mod c.q∧((Grow ((c.q:(fixed ℝ))) ledgerD.v 1)) ∧ ¬ Port c O
end OAI.NumberTheory.RankCircuits.XTR
end
section
section
section
namespace OAI.NumberTheory.RFS.Tower.Sub
open Stage.Obj
variable {H:Stage} {M:H.Motion} {T:Tower M}
lemma sg_eq_sup (R:T.Lat) {X Y Z:T.Sub} (ha:X≤Z) (hb:Y≤Z)
    (h:Z.cut R (R.down 1)≤X.cut R (R.down 1)⊔Y.cut R (R.down 1)) :
    R.sg⊓Z.sg=R.sg⊓X.sg⊔R.sg⊓Y.sg:=by
  let f:(OAI.NumberTheory.RFS.Tower.Hom ((OAI.NumberTheory.RFS.Tower.prod X.sub Y.sub)) Z.sub) :=
    (X.incl.comp (Tower.fst ..)+Y.incl.comp (Tower.snd ..)).restrict Z fun p =>
      Z.sg.add_mem (ha p.1.property) (hb p.2.property)
  let L:=(X.subLat R).prod (Y.subLat R)
  have hf:f.Sends L (Z.subLat R) :=
    fun _ hp=>R.add_mem hp.1 hp.2
  have g:f.Onto L (Z.subLat R):=by
    refine hf.onto fun z hz => ?_
    obtain ⟨_,hx,_,hy,e⟩:=Cut.mem_sup.mp (h (mem_cut.mpr ⟨⟨z.val,hz⟩,z.property,rfl⟩))
    obtain ⟨x,kx,rfl⟩:=mem_cut.mp hx
    obtain ⟨y,ky,rfl⟩:=mem_cut.mp hy
    refine ⟨(⟨_,kx⟩,⟨_,ky⟩),⟨x.property,y.property⟩,?_⟩
    rw [← subLat_down]
    rw [← map_add] at e
    exact (R.cls_eq_cls ..).mp e.symm
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl ha) (inf_le_inf le_rfl hb))
  intro z hz
  obtain ⟨⟨x,y⟩,hp,e⟩:=g.lift ⟨z,hz.2⟩ hz.1
  exact AddSubgroup.mem_sup.mpr
    ⟨_,⟨hp.1,x.property⟩,_,⟨hp.2,y.property⟩,congrArg Z.incl e⟩
end OAI.NumberTheory.RFS.Tower.Sub
end
end
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Contour
variable {H:V→Stage} {motion:∀ v,(H v).Motion} {C:Stage}
variable (F G:Contour C motion)
def barMap {v} {g:(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
    (h:g.Sends (F.base v) (G.base v)) (d):(OAI.NumberTheory.RFS.Stage.Obj.Hom (F.bar v d) (G.bar v d)) :=
  g.win h (h.down d)
def defect (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) {v} {g:(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
    (h:g.Sends (F.base v) (G.base v)) (X:F.obj.Cut) (Y:G.obj.Cut)
    (d:ℝ):ℝ :=
  len (G.trace v d (f.map X⊔Y)) -
    len ((F.barMap G h d).map (F.trace v d X)⊔G.trace v d Y)
end Contour
structure Kit (wt:V→ℝ) where
  pos (v):0<wt v
  C:Stage
  H:V→Stage
  motion:∀ v,(H v).Motion
  unit (v):(motion v).unit=1
  cFull:C.Full
  cBounded:C.Bounded
  hFull (v):(H v).Full
  hBounded (v):(H v).Bounded
  Label:Contour C motion→Type 2
  d {F}:Label F→F.obj.Cut→WithBot ℝ
  prod {F G}:Label F→Label G →
    Ink Label ((OAI.NumberTheory.RFS.Stage.Obj.prod F.obj G.obj)) (fun v=>(OAI.NumberTheory.RFS.Tower.prod (F.loc v) (G.loc v)))
      (fun v=>(F.base v).prod (G.base v))
  Arrow {F G}:Label F→Label G→((OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) →
    (∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v)))→Prop
namespace Kit
instance rinstf946a13d:rankInstanceType (@cFull) := @cFull
instance rinst57f79a28:rankInstanceType (@cBounded) := @cBounded
instance rinstacc1af73:rankInstanceType (@hFull) := @hFull
instance rinst39d9e7de:rankInstanceType (@hBounded) := @hBounded
variable (K:Kit wt)
abbrev Face:=Contour K.C K.motion
class Law:Prop where
  has:∃ F,Nonempty (K.Label F)
  rank_red {F} (a:K.Label F) (v) (X):(F.red v X).rank=len X
  red_top {F} (a:K.Label F) (v):F.red v ⊤ = ⊤
  red_bot {F} (a:K.Label F) (v):F.red v ⊥ = ⊥
  d_bot {F} (a:K.Label F):K.d a ⊥ = 0
  good_top {F} (a:K.Label F):K.d a ⊤ ≠ ⊥
  bdd {F} (a:K.Label F):∃ r:ℝ, ∀ X,K.d a X ≤ ↑r
  usc {F} (a:K.Label F) (r:ℝ):IsClosed {X | ↑r≤K.d a X}
  id {F} (a:K.Label F):K.Arrow a a F.obj.id (fun v=>(F.loc v).id)
  zero {F G} (a:K.Label F) (b:K.Label G):K.Arrow a b 0 0
  comp {F G H} {a:K.Label F} {b:K.Label G} {c:K.Label H} {f f' g g'} :
    K.Arrow b c f g→K.Arrow a b f' g' →
    K.Arrow a c (f.comp f') (fun v=>(g v).comp (g' v))
  add {F G} {a:K.Label F} {b:K.Label G} {f f' g g'} :
    K.Arrow a b f g→K.Arrow a b f' g' →
    K.Arrow a b (f+f') (g+g')
  neg {F G} {a:K.Label F} {b:K.Label G} {f g} :
    K.Arrow a b f g→K.Arrow a b (-f) (-g)
  fst {F G} (a:K.Label F) (b:K.Label G) :
    K.Arrow (K.prod a b).label a (F.obj.fst G.obj)
      (fun v=>(F.loc v).fst (G.loc v))
  snd {F G} (a:K.Label F) (b:K.Label G) :
    K.Arrow (K.prod a b).label b (F.obj.snd G.obj)
      (fun v=>(F.loc v).snd (G.loc v))
  inl {F G} (a:K.Label F) (b:K.Label G) :
    K.Arrow a (K.prod a b).label (F.obj.inl G.obj)
      (fun v=>(F.loc v).inl (G.loc v))
  inr {F G} (a:K.Label F) (b:K.Label G) :
    K.Arrow b (K.prod a b).label (F.obj.inr G.obj)
      (fun v=>(F.loc v).inr (G.loc v))
  sends {F G} {a:K.Label F} {b:K.Label G} {f g}
    (h:K.Arrow a b f g) (v):(g v).Sends (F.base v) (G.base v)
  carries {F G} {a:K.Label F} {b:K.Label G} {f g}
    (h:K.Arrow a b f g) (v) {X Y} (hl:f.map X≤Y) :
      (g v).Carries (F.red v X) (G.red v Y)
  rebate {F G} {a:K.Label F} {b:K.Label G} {f g}
    (h:K.Arrow a b f g) (X Y) (s:Finset V) (d:V→ℝ) :
      K.d a X+K.d b Y +
        ↑(∑ v∈s,wt v*F.defect G f (sends h v) X Y (d v)) ≤
      K.d a (X⊓f.comap Y)+K.d b (f.map X⊔Y)
namespace Arrow
export Law (comp add neg sends carries rebate)
end Arrow
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC
open Tower Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Filter
variable {V:Type}
namespace Skin
variable {C:Stage} [C.Full] {H:V→Stage} {motion:∀ v,(H v).Motion}
  (A:Skin C motion)
  (v:V) [(H v).Full]
  (hr:∀ X,(A.red v X).rank=len X)
include hr
lemma dist_cut_red_down (L:(A.loc v).Lat) {d} (hd:0≤d) (X Y) :
    dist ((A.red v X).cut L (L.down d)) ((A.red v Y).cut L (L.down d)) ≤
      (motion v).unit*d*dist X Y:=by
  let f:=fun X=>(A.red v X).cut L (L.down d)
  have mono:Monotone f:=fun _ _ h=>Sub.cut_mono (A.red_mono v h) ..
  have aux X Y:gap (f X) (f Y)≤(motion v).unit*d*gap X Y:=by
    have h:len (f (X⊓Y))≤len (f X⊓f Y) :=
      len_mono (le_inf (mono inf_le_left) (mono inf_le_right))
    rw [gap,gap]
    apply (sub_le_sub_left h _).trans_eq
    simp only [f,Sub.len_cut_down _ _ hd,hr]
    ring
  rw [dist_eq_d1,dist_eq_d1,d1_eq,d1_eq,mul_add]
  exact add_le_add (aux X Y) (aux Y X)
lemma continuous_cut_red (L K:(A.loc v).Lat) :
    Continuous (fun X=>(A.red v X).cut L K):=by
  obtain ⟨d,hd,h⟩:=((eventually_ge_atTop 0).and (L.ev_down_le K)).exists
  apply Continuous.congr (f:=fun X =>
    (Lat.trim (le_refl L) h).map ((A.red v X).cut L (L.down d)))
  · apply (Lat.trim _ h).continuous_map.comp
    apply LipschitzWith.continuous (K:=⟨_,mul_nonneg (motion v).pos.le hd⟩)
    exact LipschitzWith.of_dist_le_mul (A.dist_cut_red_down v hr L hd)
  · exact fun X=>(A.red v X).rigid.cut_right h
lemma continuous_idx_red (L K:(A.loc v).Lat) :
    Continuous (fun X=>(A.red v X).idx L K) :=
  ((continuous_len.comp (A.continuous_cut_red v hr L K)).sub
    (continuous_len.comp (A.continuous_cut_red v hr K L))).div_const _
end Skin
namespace Bundle
variable {wt:V→ℝ} {W:WC wt} [W.Sound] (A:W.Bundle) (v:V)
lemma continuous_cut_red (L K:(A.loc v).Lat) :
    Continuous (fun X=>(A.red v X).cut L K) :=
  A.skin.continuous_cut_red v (A.rank_red v) L K
lemma continuous_idx_red (L K:(A.loc v).Lat) :
    Continuous (fun X=>(A.red v X).idx L K) :=
  A.skin.continuous_idx_red v (A.rank_red v) L K
end Bundle
end OAI.NumberTheory.RFS.WC
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
lemma bounded_of_sends (h:l.Bound L) (k:m.Bound A)
    (p:∀ᶠ i in s.filter,(f i).Sends (L i) (A i)) :
    l.Bounded m f:=by
  obtain ⟨b,hb⟩:=h.root_near.symm.1
  obtain ⟨a,ha⟩:=k.1
  refine ⟨a+b, ?_⟩
  filter_upwards [p,hb,ha] with i si bi ai
  rw [← Lat.down_down]
  exact (si.down b).mono bi (Lat.down_mono b ai)
lemma Bounded.sends (p:l.Bounded m f) (h:l.Bound L) (k:m.Bound A) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter,(f i).Sends (L i) ((A i).down a):=by
  obtain ⟨t,ht⟩:=p
  obtain ⟨b,hb⟩:=h.1
  have v:=((m.bound_root.down (t+b)).near k).upper
  filter_upwards [v] with a ha
  filter_upwards [hb,ht,ha] with i bi ti ai
  exact (ti.down b).mono bi (by rwa [Lat.down_down])
lemma bounded_id (l:S.TLink X x):l.Bounded l (fun i=>(X i).id):=⟨0,by simp⟩
lemma bounded_zero (l:S.TLink X x) (m:S.TLink Y y) :
    l.Bounded m (fun _=>0):=⟨0,by simp⟩
lemma Bounded.congr (p:l.Bounded m f) (e:∀ᶠ i in s.filter,f i=g i) :
    l.Bounded m g:=by
  obtain ⟨t,h⟩:=p
  refine ⟨t, ?_⟩
  filter_upwards [h,e] with i hi ei using ei ▸ hi
lemma Bounded.neg (p:l.Bounded m f):l.Bounded m (fun i => - f i) :=
  let ⟨t,h⟩:=p
  ⟨t,h.mono fun _ hi=>hi.neg⟩
lemma Bounded.add (p:l.Bounded m f) (q:l.Bounded m g) :
    l.Bounded m (fun i=>f i+g i):=by
  obtain ⟨t,h,k⟩:=((p.sends l.bound_root m.bound_root).and (q.sends l.bound_root m.bound_root)).exists
  exact ⟨t,(h.and k).mono fun _ hi=>hi.1.add hi.2⟩
lemma Bounded.sub (p:l.Bounded m f) (q:l.Bounded m g) :
    l.Bounded m (fun i=>f i - g i):=by simpa only [sub_eq_add_neg] using p.add q.neg
lemma Bounded.comp {g:Y.Arrow Z} (q:m.Bounded n g) (p:l.Bounded m f) :
    l.Bounded n (fun i=>(g i).comp (f i)):=by
  obtain ⟨t,h⟩:=p
  obtain ⟨u,k⟩:=(q.sends (m.bound_root.down t) n.bound_root).exists
  exact ⟨u,(h.and k).mono fun _ hi=>hi.2.comp hi.1⟩
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
lemma Join.reads_gap (h:l.Join L L') (k:l.Join K K') :
    s.Reads (fun i=>(M i).unit*gap (L i) (K i)) (N.unit*gap L' K'):=by
  simpa only [TowerFam.Lats.window,Lat.vol_window] using (l.window h k).reads_vol
lemma Join.reads_idx (h:l.Join L L') (k:l.Join K K') :
    s.Reads (fun i=>(M i).unit*(L i).idx (K i)) (N.unit*L'.idx K'):=by
  have e {H:Stage} {M:H.Motion} {T:Tower M} (L K:T.Lat) :
      L.idx K=gap L K - gap K L:=by
    rw [Lat.idx_eq,gap,gap,inf_comm K L,sub_sub_sub_cancel_right]
  simp_rw [e,mul_sub]
  exact (h.reads_gap k).sub (k.reads_gap h)
lemma Join.reads_sub_cut (h:l.Join L L') (k:l.Join K K') (U:X.Subs) :
    s.Reads (fun i=>len ((U i).cut (L i) (K i))) (len ((l.sub U).cut L' K')):=by
  rw [← l.window_cut_sub h k]
  exact (l.window h k).reads_len _
lemma Join.reads_sub_idx (h:l.Join L L') (k:l.Join K K') (U:X.Subs) :
    s.Reads (fun i=>(M i).unit*(U i).idx (L i) (K i)) (N.unit*(l.sub U).idx L' K'):=by
  simp_rw [Tower.Sub.idx,mul_div_cancel₀ _ (M _).pos.ne',mul_div_cancel₀ _ N.pos.ne']
  exact (h.reads_sub_cut k U).sub (k.reads_sub_cut h U)
lemma reads_sub_rank (l:S.TLink X x) (U:X.Subs) :
    s.Reads (fun i=>(M i).unit*(U i).rank) (N.unit*(l.sub U).rank):=by
  simpa only [Tower.Sub.idx_down,mul_one] using l.join_root.reads_sub_idx (l.join_root.down 1) U
private lemma le_of_sub_cut_le (_h:l.Join L L') {U V:x.Sub} (k:∀ a b,
    U.cut (L'.down a) (L'.down b)≤V.cut (L'.down a) (L'.down b)):U≤V :=
  Rigid.le_of_cuts (U:=U.rigid) (V:=V.rigid) _ k
@[simp] theorem sub_bot (l:S.TLink X x):l.sub (fun _=>⊥) = ⊥ := by
  apply le_bot_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp
@[simp] theorem sub_top (l:S.TLink X x):l.sub (fun _=>⊤) = ⊤ := by
  apply top_le_iff.mp
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  simp
lemma reads_rank (l:S.TLink X x) :
    s.Reads (fun i=>(M i).unit*(X i).rank) (N.unit*x.rank):=by
  simpa using l.reads_sub_rank (fun _=>⊤)
lemma fits (l:S.TLink X x):ScoreScale.FitsTower s X:=l.reads_rank.bound
variable [D.Strict]
lemma sub_mono (l:S.TLink X x) {U V:X.Subs}
    (h:∀ᶠ i in s.filter,U i≤V i):l.sub U≤l.sub V:=by
  apply le_of_sub_cut_le l.join_root
  intro a b
  rw [← l.window_cut_sub (l.join_root.down _) (l.join_root.down _),
    ← l.window_cut_sub (l.join_root.down _) (l.join_root.down _)]
  exact Link.cut_mono' _ (h.mono fun _ e=>Tower.Sub.cut_mono e _ _)
lemma Join.le_iff (h:l.Join L L') (k:l.Join K K') :
    L'≤K'↔s.Reads (fun i=>(M i).unit*gap (L i) (K i)) 0:=by
  rw [← gap_eq_zero]
  constructor
  · intro e;simpa only [e,mul_zero] using h.reads_gap k
  · intro e
    exact (mul_eq_zero.mp ((h.reads_gap k).unique e)).resolve_left N.pos.ne'
lemma Join.inf (h:l.Join L L') (k:l.Join K K') :
    l.Join (fun i=>L i⊓K i) (L'⊓K'):=by
  let R:=l.lat (fun i=>L i⊓K i)
  have hr:=(h.bound.inf k.bound).join
  suffices R=L'⊓K' by rwa [← this]
  have le:R≤L'⊓K':=le_inf
    (hr.le h (Eventually.of_forall fun _=>inf_le_left))
    (hr.le k (Eventually.of_forall fun _=>inf_le_right))
  have e:gap L' K'=L'.idx R :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (Lat.idx_eq (L i) (L i⊓K i)).symm).unique (h.reads_idx hr))
  rw [Lat.idx_eq,gap] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_right_injective e.symm)
lemma Join.sup (h:l.Join L L') (k:l.Join K K') :
    l.Join (fun i=>L i⊔K i) (L'⊔K'):=by
  let R:=l.lat (fun i=>L i⊔K i)
  have hr:=(h.bound.sup k.bound).join
  suffices L'⊔K'=R by rwa [this]
  have le:L'⊔K'≤R:=sup_le
    (h.le hr (Eventually.of_forall fun _=>le_sup_left))
    (k.le hr (Eventually.of_forall fun _=>le_sup_right))
  have aux {H:Stage} {M:H.Motion} {T:Tower M} (L K:T.Lat) :
      gap L K=(L⊔K).idx K:=by
    rw [Lat.idx_eq,gap];linarith [len_val L K]
  have e:gap L' K'=R.idx K' :=
    mul_left_cancel₀ N.pos.ne' (((h.reads_gap k).congr fun i =>
      congrArg (_ * ·) (aux (L i) (K i))).unique (hr.reads_idx k))
  rw [aux,Lat.idx_eq,Lat.idx_eq] at e
  by_contra n
  exact (strictMono_len (le.lt_of_ne n)).ne (sub_left_injective e)
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal
lemma Link.square [D.Strict] {X Y Z U:ObFam C} {x y z u:D.Obj}
    (l:P.Link X x) (m:P.Link Y y) (r:P.Link Z z) (n:P.Link U u)
    {p:X.Arrow Y} {q:Z.Arrow U} {f:X.Arrow Z} {g:Y.Arrow U}
    (h:∀ᶠ i in s.filter,(q i).comp (f i)=(g i).comp (p i)) :
    (r.map n q).comp (l.map r f)=(m.map n g).comp (l.map m p):=by
  rw [← l.map_comp, ← l.map_comp]
  exact l.map_congr' _ h
namespace Swing
lemma square [D.Strict] {X Y Z U:ObFam C} {x y z u:D.Obj}
    (S:P.Swing M N)
    (l:P.Link X x) (m:P.Link Y y) (r:P.Link Z z) (n:P.Link U u)
    (t:ℝ) (p:∀ i,X i→Y i) (q:∀ i,Z i→U i)
    (hp:∀ i,(M i).Semi t _ _ (p i)) (hq:∀ i,(M i).Semi t _ _ (q i))
    {f:X.Arrow Z} {g:Y.Arrow U}
    (h:∀ᶠ i in s.filter, ∀ a,q i (f i a)=g i (p i a))
    (a) :
    S.mapSemi r n t q hq (l.map r f a)=m.map n g (S.mapSemi l m t p hp a):=by
  suffices e:(S.mapSemi r n t q hq).comp (l.map r f).toAdd =
      (m.map n g).toAdd.comp (S.mapSemi l m t p hp) from DFunLike.congr_fun e a
  rw [← S.mapSemi_pre, ← S.mapSemi_post]
  exact S.mapSemi_congr' _ _ rfl (h.mono fun _ hi=>funext hi)
variable [D.Strict] {X:TowerFam M} {x:Tower N}
variable {L K A B:X.Lats} {L' K' A' B':x.Lat}
lemma resonant_zero_iff
    {l:P.Link (L.window K) (L'.window K')} {m:P.Link (A.window B) (A'.window B')}
    (h:∀ᶠ i in s.filter,L i≤A i) (k:∀ᶠ i in s.filter,K i≤B i)
    (h':L'≤A') (k':K'≤B') :
    S.Resonant l m 0↔l.map m (L.peek K A B)=L'.peek K' A' B':=by
  have e:S.mapSemi l m 0 (fun _=>Lat.peekShift 0 _ _ _ _)
      (fun _=>Lat.semi_peekShift ..)=(l.map m (L.peek K A B)).toAdd:=by
    rw [← S.mapSemi_zero]
    exact S.mapSemi_congr' _ _ rfl ((h.and k).mono fun _ a=>funext (Lat.peekShift_zero a.1 a.2))
  simp_rw [Resonant,e,Obj.Hom.toAdd_apply,Lat.peekShift_zero h' k']
  exact ⟨Obj.Hom.ext,by intro h;rw [h];exact fun _=>rfl⟩
lemma TLink.window_peek {l:S.TLink X x}
    (h:l.Join L L') (k:l.Join K K') (ha:l.Join A A') (hb:l.Join B B')
    (p:∀ᶠ i in s.filter,L i≤A i) (q:∀ᶠ i in s.filter,K i≤B i) :
    (l.window h k).map (l.window ha hb) (L.peek K A B)=L'.peek K' A' B' :=
  (resonant_zero_iff p q (h.le ha p) (k.le hb q)).mp
    (l.resonant h k ha hb 0 (by simpa) (by simpa))
end Swing
end StagePortal
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} [K.Law] {F G:K.Face}
variable {a:K.Label F} {b:K.Label G} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)}
variable {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
lemma Arrow.grade (h:K.Arrow a b f g) (X Y) :
    K.d a X+K.d b Y≤K.d a (X⊓f.comap Y)+K.d b (f.map X⊔Y):=by
  simpa using h.rebate X Y ∅ 0
lemma Arrow.map (h:K.Arrow a b f g) (X) :
    K.d a X≤K.d a (X⊓f.ker)+K.d b (f.map X):=by
  simpa [Law.d_bot] using! h.grade X ⊥
variable (a b)
private lemma d_left (X) :
    K.d (K.prod a b).label (X.prod ⊥)=K.d a X:=by
  apply le_antisymm
  · have e:X.prod ⊥ ⊓ (F.obj.fst G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro p hp
      exact Prod.ext hp.2 hp.1.2
    have h:=(Law.fst a b).map (X.prod ⊥)
    rwa [e,Law.d_bot,zero_add,fst_map_prod] at h
  · have h:=(Law.inl a b).map X
    have e:X⊓(F.obj.inl G.obj).ker = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    have r:(F.obj.inl G.obj).map X=X.prod ⊥ := by
      apply le_antisymm
      · exact Obj.Hom.map_le.mpr fun _ hx=>⟨hx,rfl⟩
      rintro ⟨x,y⟩ hp
      exact Obj.Hom.mem_map.mpr ⟨x,hp.1,Prod.ext rfl (Eq.symm hp.2)⟩
    rwa [e,Law.d_bot,zero_add,r] at h
lemma d_prod (X Y) :
    K.d (K.prod a b).label (X.prod Y)=K.d a X+K.d b Y:=by
  apply le_antisymm
  · have e:X.prod Y⊓(F.obj.snd G.obj).ker=X.prod ⊥ := by
      apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;rintro ⟨x,y⟩
      change ((x∈X∧y∈Y)∧y=0)↔x∈X∧y=0
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · rintro ⟨hx,rfl⟩;exact ⟨⟨hx,Y.zero_mem⟩,rfl⟩
    have h:=(Law.snd a b).map (X.prod Y)
    rwa [e,d_left,snd_map_prod] at h
  · have e:Y⊓(F.obj.inr G.obj).comap (X.prod ⊥) = ⊥ :=
      le_bot_iff.mp fun _ hy=>hy.2.2
    have r:(F.obj.inr G.obj).map Y⊔X.prod ⊥ = X.prod Y:=by
      apply le_antisymm
      · refine sup_le (Obj.Hom.map_le.mpr fun _ hy=>⟨X.zero_mem,hy⟩) ?_
        intro _ hp
        exact ⟨hp.1,(bot_le (a:=Y)) hp.2⟩
      rintro ⟨x,y⟩ hp
      exact Cut.mem_sup.mpr ⟨_,Obj.Hom.mem_map.mpr ⟨y,hp.2,rfl⟩,
        (x,0),⟨hp.1,rfl⟩,Prod.ext (zero_add x) (add_zero y)⟩
    have h:=(Law.inr a b).grade Y (X.prod ⊥)
    rwa [e,Law.d_bot,zero_add,r,d_left,add_comm] at h
lemma red_prod (v X Y) :
    (K.prod a b).red v (X.prod Y)=(F.red v X).prod (G.red v Y):=by
  apply le_antisymm
  · intro p hp
    exact ⟨(Law.fst a b).carries v (fst_map_prod X Y).le hp,
      (Law.snd a b).carries v (snd_map_prod X Y).le hp⟩
  rintro ⟨x,y⟩ hp
  have hx:(F.obj.inl G.obj).map X≤X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hx=>⟨hx,Y.zero_mem⟩
  have hy:(F.obj.inr G.obj).map Y≤X.prod Y :=
    Obj.Hom.map_le.mpr fun _ hy=>⟨X.zero_mem,hy⟩
  have e:(x,y)=(F.loc v).inl (G.loc v) x+(F.loc v).inr (G.loc v) y :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  rw [e]
  exact ((K.prod a b).red _ _).add_mem ((Law.inl a b).carries v hx hp.1)
    ((Law.inr a b).carries v hy hp.2)
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
variable (K) in
structure Frame (obj:K.C.Obj) (loc:∀ v,Tower (K.motion v))
    (base:∀ v,(loc v).Lat) where
  big:K.Face
  label:K.Label big
  num:big.obj.Cut
  p:(OAI.NumberTheory.RFS.Stage.Obj.Hom num.sub obj)
  q v:(OAI.NumberTheory.RFS.Tower.Hom ((big.red v num).sub) (loc v))
  surj:Function.Surjective p
  onto v:(q v).Onto ((big.red v num).subLat (big.base v)) (base v)
variable {obj:K.C.Obj} {loc:∀ v,Tower (K.motion v)} {base:∀ v,(loc v).Lat}
namespace Frame
variable (A:K.Frame obj loc base)
def pre (X:obj.Cut):A.big.obj.Cut:=A.num.incl.map (A.p.comap X)
lemma mem_pre (X) (x:A.num.sub):x.1∈A.pre X↔A.p x∈X:=by
  rw [pre,Obj.Hom.mem_map]
  exact ⟨fun ⟨y,hy,e⟩=>(Subtype.ext e:y=x) ▸ hy,fun h=>⟨x,h,rfl⟩⟩
@[simp] theorem pre_top:A.pre ⊤ = A.num:=by simp [pre]
lemma pre_mono:Monotone A.pre:=A.num.incl.map_mono.comp A.p.comap_mono
lemma pre_le (X):A.pre X≤A.num :=
  (A.pre_mono le_top).trans_eq A.pre_top
structure Valid:Prop where
  upper:K.d A.label A.num ≠ ⊥
  lower:K.d A.label (A.pre ⊥) ≠ ⊥
  kernel (v x):A.q v x=0↔x.1∈A.big.red v (A.pre ⊥)
end Frame
variable (K) in
structure Chart (F:K.Face) extends frame:K.Frame F.obj F.loc F.base where
  valid:frame.Valid
  match_red (v X x):frame.q v x∈F.red v X↔x.1∈frame.big.red v (frame.pre X)
namespace Frame
variable {A:K.Frame obj loc base}
abbrev inside (A:K.Frame obj loc base) (v) (X) :=
  (A.big.red v A.num).subSub (A.big.red v (A.pre X)) (A.big.red_mono v (A.pre_le X))
def Valid.red (h:A.Valid) (v) (X:obj.Cut):(loc v).Sub :=
  (A.onto v).subImage (U:=A.inside v X) fun x e =>
    A.big.red_mono v (A.pre_mono bot_le) ((h.kernel v x).mp e)
lemma Valid.mem_red (h:A.Valid) (v X x) :
    A.q v x∈h.red v X↔x.1∈A.big.red v (A.pre X) :=
  (A.onto v).mem_subImage _ x
abbrev Valid.ink (h:A.Valid):Ink K.Chart obj loc base where
  red:=h.red
  mono v X Y le y:=by
    obtain ⟨x,rfl⟩:=(A.onto v).surjective y
    rw [h.mem_red,h.mem_red]
    exact fun hx=>A.big.red_mono v (A.pre_mono le) hx
  label:=⟨A,h,h.mem_red⟩
end Frame
namespace Chart
variable (A:K.Chart F)
include A
lemma red_top (v):F.red v ⊤ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩:=(A.onto v).surjective y
  rw [A.match_red,Frame.pre_top]
  exact x.2
lemma red_bot (v):F.red v ⊥ = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩:=(A.onto v).surjective y
  exact (A.valid.kernel ..).mpr ((A.match_red ..).mp hy)
def offset:ℝ:=(K.d A.label (A.pre ⊥)).unbot A.valid.lower
lemma coe_offset:(↑A.offset:WithBot ℝ)=K.d A.label (A.pre ⊥) :=
  WithBot.coe_unbot ..
def d (X:F.obj.Cut):WithBot ℝ :=
  K.d A.label (A.pre X) + ↑(-A.offset)
lemma d_add (X):A.d X+K.d A.label (A.pre ⊥)=K.d A.label (A.pre X):=by
  rw [d, ← A.coe_offset,add_assoc, ← WithBot.coe_add]
  simp
lemma good_iff (X):A.d X ≠ ⊥ ↔ K.d A.label (A.pre X) ≠ ⊥ := by simp [d]
lemma d_bot:A.d ⊥ = 0:=by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [d_add,zero_add]
lemma good_top:A.d ⊤ ≠ ⊥ := (A.good_iff _).mpr (by simpa using A.valid.upper)
lemma bdd [K.Law]:∃ r:ℝ, ∀ X,A.d X ≤ ↑r:=by
  obtain ⟨b,hb⟩:=Law.bdd A.label
  exact ⟨b + -A.offset,fun X=>by rw [WithBot.coe_add];exact add_le_add (hb _) le_rfl⟩
lemma usc [K.Law] (r:ℝ):IsClosed {X | ↑r≤A.d X}:=by
  have c:Continuous A.pre:=A.num.incl.continuous_map.comp A.p.continuous_comap
  convert (Law.usc A.label (r+A.offset)).preimage c using 1
  ext X
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  rw [WithBot.coe_add,coe_offset, ← A.d_add X,WithBot.add_le_add_iff_right A.valid.lower]
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Tower
namespace Tower.Lat
variable {C:Stage} {M:C.Motion} {X:Tower M} {Y:Tower M}
variable {L A:X.Lat} {B K:Y.Lat} {f:(OAI.NumberTheory.RFS.Tower.Hom X Y)}
private lemma eq_impose_iff (le:A≤L) (p:f.Sends L B) (q:f.Sends A K) :
    A=L.impose f K↔Function.Injective (f.peek L A B K):=by
  constructor
  · rintro rfl
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩:=(L.cls_surj _ x)
    rw [Tower.Hom.peek_cls p q,cls_eq_zero,cls_eq_zero,mem_impose]
    exact fun h=>⟨x.prop,h⟩
  · intro h
    apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro x
    rw [mem_impose]
    refine ⟨fun hx=>⟨le hx,q hx⟩,fun ⟨hx,hf⟩=>(L.cls_eq_zero A ⟨x,hx⟩).mp (h ?_)⟩
    rw [map_zero,Tower.Hom.peek_cls p q,cls_eq_zero]
    exact hf
variable {ι:Type*}
private lemma imp_empty (L:X.Lat) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom X Y)) (K:Y.Lat) :
    L.imposeSet ∅ f K=L:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro qx;simp
private lemma imp_insert [DecidableEq ι] (a:ι) (s:Finset ι)
    (L:X.Lat) (f:ι→(OAI.NumberTheory.RFS.Tower.Hom X Y)) (K:Y.Lat) :
    L.imposeSet (insert a s) f K=(L.imposeSet s f K).impose (f a) K:=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro qx
  simp only [mem_impose,mem_imposeSet,Finset.forall_mem_insert]
  tauto
end Tower.Lat
namespace StagePortal.Swing.TLink
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N} [D.Strict]
variable {X Y:TowerFam M} {x y:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y}
variable {L:X.Lats} {K:Y.Lats} {L':x.Lat} {K':y.Lat}
lemma Join.impose (h:l.Join L L') (k:m.Join K K')
    {f:X.Arrow Y} {f':(OAI.NumberTheory.RFS.Tower.Hom x y)} (p:l.Maps m f f') :
    l.Join (fun i=>(L i).impose (f i) (K i)) (L'.impose f' K'):=by
  let A:X.Lats:=fun i=>(L i).impose (f i) (K i)
  obtain ⟨a,hf,ha⟩ :=
    ((p.bounded.sends h.bound k.bound).and (eventually_le_atBot 0)).exists
  have hl (i):A i≤L i:=fun _ hx=>hx.1
  have hs (i):(f i).Sends (A i) (K i):=fun _ hx=>hx.2
  have bd:l.Bound A:=by
    refine ((h.down (-a)).bound.between h.bound ?_ (.of_forall hl))
    filter_upwards [hf] with i hi
    have hh:=hi.down (-a)
    simp only [Lat.down_down,add_neg_cancel,Lat.down_zero] at hh
    have hd:(L i).down (-a)≤L i:=by
      simpa using (L i).down_anti (neg_nonneg.mpr ha)
    exact fun _ hx=>⟨hd hx,hh hx⟩
  have e:=bd.join
  refine join_iff.mpr ⟨bd,(Lat.eq_impose_iff (e.le h (.of_forall hl))
    (p.sends h (k.down a) hf) (p.sends e k (.of_forall hs))).mpr ?_⟩
  rw [← p.peek h e (k.down a) k hf (.of_forall hs)]
  apply Link.injective'
  filter_upwards [hf] with i hi
  exact (Lat.eq_impose_iff (hl i) hi (hs i)).mp rfl
lemma Join.imposeSet (h:l.Join L L') (k:m.Join K K')
    {ι:Type*} {t:Finset ι}
    {f:∀ i,ι→(OAI.NumberTheory.RFS.Tower.Hom (X i) (Y i))} {f':ι→(OAI.NumberTheory.RFS.Tower.Hom x y)}
    (p:∀ a∈t,l.Maps m (fun i=>f i a) (f' a)) :
    l.Join (fun i=>(L i).imposeSet t (f i) (K i)) (L'.imposeSet t f' K'):=by
  classical
  induction t using Finset.induction_on
  · simp only [Lat.imp_empty];exact h
  · rename_i a t _ ih
    rw [Finset.forall_mem_insert] at p
    simp only [Lat.imp_insert]
    exact (ih p.2).impose k p.1
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
structure Anchor (l:S.TLink X x) (m:S.TLink Y y) (f:X.Arrow Y) where
  src:X.Lats
  dst:Y.Lats
  src':x.Lat
  dst':y.Lat
  js:l.Join src src'
  jd:m.Join dst dst'
  sends:∀ᶠ i in s.filter,(f i).Sends (src i) (dst i)
lemma Bounded.anchor (p:l.Bounded m f):Nonempty (Anchor l m f) :=
  let ⟨t,h⟩:=p
  ⟨_,_,_,_,l.join_root,m.join_root.down t,h⟩
namespace Anchor
variable (a b c d:Anchor l m f)
include a in
lemma bounded:l.Bounded m f :=
  bounded_of_sends a.js.bound a.jd.bound a.sends
def down (a:Anchor l m f) (t:ℝ):Anchor l m f :=
  ⟨_,_,_,_,a.js.down t,a.jd.down t,a.sends.mono fun _ hi=>hi.down t⟩
instance:LE (Anchor l m f) where
  le a b:=(∀ᶠ i in s.filter,a.src i≤b.src i) ∧ ∀ᶠ i in s.filter,a.dst i≤b.dst i
lemma le_down:∀ᶠ t in atBot,a≤b.down t :=
  (a.js.near b.js).upper.and (a.jd.near b.jd).upper
lemma down_le:∀ᶠ t in atTop,a.down t≤b :=
  (b.js.near a.js).lower.and (b.jd.near a.jd).lower
lemma common:∃ c,a≤c∧b≤c :=
  let ⟨_,h⟩:=((a.le_down a).and (b.le_down a)).exists
  ⟨_,h⟩
def win:(OAI.NumberTheory.RFS.Stage.Obj.Hom (a.src'.window b.src') (a.dst'.window b.dst')) :=
  (l.window a.js b.js).map (m.window a.jd b.jd) (f.peek _ _ _ _)
section
variable {a b}
lemma down_mono (h:a≤b) (t:ℝ):a.down t≤b.down t :=
  ⟨h.1.mono fun _ hi=>Lat.down_mono t hi,h.2.mono fun _ hi=>Lat.down_mono t hi⟩
lemma le_src (h:a≤b):a.src'≤b.src':=a.js.le b.js h.1
lemma le_dst (h:a≤b):a.dst'≤b.dst':=a.jd.le b.jd h.2
end
private lemma self_le:a≤a :=
  ⟨.of_forall fun _=>le_rfl, .of_forall fun _=>le_rfl⟩
variable [D.Strict]
lemma win_trim {a b c d:Anchor l m f} (h:a≤c) (k:b≤d) (z) :
    Lat.trim (le_dst h) (le_dst k) (a.win b z) =
      c.win d (Lat.trim (le_src h) (le_src k) z):=by
  rw [← Lat.peek_eq, ← Lat.peek_eq,
      ← window_peek a.jd b.jd c.jd d.jd h.2 k.2,
      ← window_peek a.js b.js c.js d.js h.1 k.1]
  unfold win
  rw [← Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (g:=(l.window c.js d.js).map _ _)]
  refine DFunLike.congr_fun (Link.square _ _ _ _ ?_) z
  filter_upwards [a.sends,b.sends,c.sends,d.sends,h.1,h.2,k.1,k.2]
    with i u v p q s r t e
  exact Tower.Hom.peek_square' u v p q s t r e
lemma win_shift {a b c d:Anchor l m f} (t:ℝ)
    (h:a.down t≤c) (k:b.down t≤d) (z) :
    Lat.peekShift t _ _ c.dst' d.dst' (a.win b z) =
      c.win d (Lat.peekShift t _ _ c.src' d.src' z):=by
  rw [← m.resonant a.jd b.jd c.jd d.jd t h.2 k.2,
      ← l.resonant a.js b.js c.js d.js t h.1 k.1]
  unfold win
  apply Swing.square
  filter_upwards [a.sends,b.sends,c.sends,d.sends,h.1,h.2,k.1,k.2]
    with i u v p q s r t' e z
  exact Tower.Hom.peek_square u v p q t s t' r e z
structure Fits (a:Anchor l m f) (f':(OAI.NumberTheory.RFS.Tower.Hom x y)):Prop where
  sends:f'.Sends a.src' a.dst'
  peek (t):a.win (a.down t) =
    f'.peek a.src' (a.src'.down t) a.dst' (a.dst'.down t)
variable {a b}
lemma Fits.unique_le (h:a.Fits f') (k:b.Fits g') (p:a≤b):f'=g':=by
  apply OAI.NumberTheory.RFS.Tower.Hom.ext;intro z
  obtain ⟨s,hs⟩:=(a.src'.ev_mem_down z).exists
  obtain ⟨w,hw,rfl⟩:=Lat.mem_down.mp hs
  rw [Tower.Hom.map_roll,Tower.Hom.map_roll]
  suffices f' w=g' w by rw [this]
  apply sub_eq_zero.mp
  apply b.dst'.sep_down
  intro t
  have e:=win_trim p (down_mono p t)
    (a.src'.cls (a.down t).src' ⟨w,hw⟩)
  rw [Lat.trim_cls,h.peek,k.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t),
       Tower.Hom.peek_cls k.sends (k.sends.down t),Lat.trim_cls] at e
  exact (b.dst'.cls_eq_cls ..).mp e
lemma Fits.peek_any (h:a.Fits f') (k:b.Fits f') :
    a.win b=f'.peek a.src' b.src' a.dst' b.dst':=by
  obtain ⟨t,ht⟩:=(a.down_le b).exists
  apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
  obtain ⟨x,rfl⟩:=a.src'.cls_surj b.src' z
  rw [Tower.Hom.peek_cls h.sends k.sends]
  have e:=win_trim a.self_le ht (a.src'.cls (a.down t).src' x)
  rw [h.peek] at e
  erw [Tower.Hom.peek_cls h.sends (h.sends.down t),Lat.trim_cls,Lat.trim_cls] at e
  exact e.symm
omit [D.Strict] in
@[simp] theorem down_zero (a:Anchor l m f):a.down 0=a:=by
  cases a
  simp [down]
lemma fits_exists (a:Anchor l m f):∃ f',a.Fits f':=by
  have down_le' {r s t} (h:s≤r+t):(a.down r).down t≤a.down s :=
    ⟨.of_forall fun _=>Lat.down_down_le _ h, .of_forall fun _=>Lat.down_down_le _ h⟩
  obtain ⟨f',h,k⟩:=Lat.liftHom a.src' a.dst' (fun r s=>(a.down r).win (a.down s))
    (by
      intro t r s u v hr hs z
      rw [← Lat.peekShift_eq, ← Lat.peekShift_eq]
      exact (win_shift t (down_le' hr) (down_le' hs) z).symm)
  refine ⟨f',h,fun t => ?_⟩
  have e:(a.down 0).win (a.down t) =
      f'.peek (a.down 0).src' (a.down t).src' (a.down 0).dst' (a.down t).dst' :=
    (k 0 t).symm.trans (Tower.Hom.peek_eq (h.down _) (h.down _)).symm
  rw [down_zero] at e
  exact e
lemma Fits.maps (h:a.Fits f') :
    l.Maps m f f':=by
  have e (b:Anchor l m f):b.Fits f':=by
    obtain ⟨c,hc,hc'⟩:=a.common b
    obtain ⟨_,hcw⟩:=fits_exists c
    obtain ⟨_,hbw⟩:=fits_exists b
    rwa [h.unique_le hcw hc, ← hbw.unique_le hcw hc']
  refine ⟨a.bounded, ?_, ?_⟩
  · exact fun h k p=>(e ⟨_,_,_,_,h,k,p⟩).sends
  · exact fun h k ha hb p q=>(e ⟨_,_,_,_,h,ha,p⟩).peek_any (e ⟨_,_,_,_,k,hb,q⟩)
end Anchor
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower.Lat
variable {H:Stage} {M:H.Motion} {T:Tower M}
variable {L K A:T.Lat}
lemma peek_ker (h:K≤A) :
    (peek L K L A).ker=A.cut L K:=by
  rw [peek_eq le_rfl h,ker_trim]
lemma peek_range (h:L≤A) :
    (peek L K A K).range=L.cut A K:=by
  rw [peek_eq h le_rfl,range_trim]
private lemma cut_eq_top (h:L≤A):A.cut L K = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨x,rfl⟩:=L.cls_surj K z
  exact mem_cut.mpr ⟨_,h x.property,rfl⟩
end Tower.Lat
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.Grid
variable [D.Strict] {X:TowerFam M} {x:Tower N} {R:X.Lats} {R':x.Lat}
variable (G:S.Grid R R')
variable {a b c d:ℝ} {L K A B:X.Lats} {L' K' A' B':x.Lat}
variable {U V:∀ i,(X i).Rigid}
lemma cell_peek (ha:c≤a) (hb:d≤b) :
    (G.cell a b).map (G.cell c d) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i=>(R i).down_anti ha)
    (.of_forall fun i=>(R i).down_anti hb) (R'.down_anti ha) (R'.down_anti hb)).mp
    (G.resonant 0 (by simpa) (by simpa))
lemma cell_trim (ha:c≤a) (hb:d≤b) :
    (G.cell a b).map (G.cell c d)
      (fun i=>Lat.trim ((R i).down_anti ha) ((R i).down_anti hb)) =
      Lat.trim (R'.down_anti ha) (R'.down_anti hb):=by
  rw [← Lat.peek_eq, ← G.cell_peek ha hb]
  exact congrArg _ (funext fun i=>(Lat.peek_eq ((R i).down_anti ha) ((R i).down_anti hb)).symm)
def profile (U:∀ i,(X i).Rigid):Profile R' where
  C a b:=(G.cell a b).cut (fun i=>(U i).cut _ _)
  right a b d h:=by
    rw [← G.cell_trim le_rfl h, ← Link.cut_map]
    exact congrArg _ (funext fun i=>(U i).cut_right _)
  left {a c} h b:=by
    rw [← G.cell_trim h le_rfl, ← Link.cut_comap]
    exact congrArg _ (funext fun i=>((U i).profile (R i)).left h b)
def pass (U:∀ i,(X i).Rigid):x.Rigid:=(G.profile U).realize
lemma cell_cut (U:∀ i,(X i).Rigid) (a b:ℝ) :
    (G.cell a b).cut (fun i=>(U i).cut _ _) =
      (G.pass U).cut (R'.down a) (R'.down b) :=
  ((G.profile U).realize_cut ..).symm
lemma pass_mono (h:∀ᶠ i in s.filter,(U i).sg≤(V i).sg) :
    (G.pass U).sg≤(G.pass V).sg:=by
  apply Rigid.le_of_cuts R'
  intro a b
  rw [← G.cell_cut, ← G.cell_cut]
  exact Link.cut_mono' _ (h.mono fun _ hi=>Rigid.cut_mono hi _ _)
lemma cell_cut_down (a b c:ℝ) :
    (G.cell a b).cut (fun i=>((R i).down c).cut _ _)=(R'.down c).cut _ _:=by
  rcases le_total c a with h|h
  · rw [Lat.cut_eq_top (R'.down_anti h), ← (G.cell a b).cut_top]
    exact congrArg _ (funext fun i=>Lat.cut_eq_top ((R i).down_anti h))
  · rw [← Lat.peek_range (R'.down_anti h), ← G.cell_peek h le_rfl, ← Link.cut_range]
    exact congrArg _ (funext fun i=>(Lat.peek_range ((R i).down_anti h)).symm)
lemma pass_down (c:ℝ) :
    G.pass (fun i=>((R i).down c).rigid)=(R'.down c).rigid:=by
  apply Rigid.sg_injective
  apply le_antisymm <;> apply Rigid.le_of_cuts R' <;> intro a b <;> rw [← G.cell_cut]
  · exact (G.cell_cut_down ..).le
  · exact (G.cell_cut_down ..).ge
lemma pass_roll (t:ℝ)
    (h:∀ i, ∀ z∈(U i).sg,(X i).roll t z∈(V i).sg)
    (z:x) (hz:z∈(G.pass U).sg) :
    x.roll t z∈(G.pass V).sg:=by
  obtain ⟨a,ha⟩:=(R'.ev_mem_down z).exists
  apply Rigid.mem_of_cuts ⟨_,R'.down_down_le le_rfl (Lat.roll_mem_down.mpr ha)⟩ R'
  apply Eventually.of_forall
  intro d
  obtain ⟨b,rfl⟩:∃ b,d=b+t:=⟨_,(sub_add_cancel d t).symm⟩
  erw [← Lat.shiftWin_cls t _ (R'.down_down_le le_rfl) ⟨z,ha⟩,
    ← Lat.peekShift_eq, ← G.resonant t le_rfl le_rfl, ← G.cell_cut]
  apply Swing.sends (U:=fun i=>(U i).cut _ _)
  · intro i y hy
    obtain ⟨w,hw,rfl⟩:=Rigid.mem_cut.mp hy
    erw [Lat.peekShift_eq t ((R i).down_down_le le_rfl) ((R i).down_down_le le_rfl),
         Lat.shiftWin_cls]
    exact Rigid.cls_mem _ (h i _ hw)
  · rw [G.cell_cut]
    exact Rigid.cls_mem _ hz
def sub (U:X.Subs):x.Sub where
  __:=G.pass (fun i=>(U i).rigid)
  rolls t z hz:=G.pass_roll t (U:=fun i=>(U i).rigid)
    (V:=fun i=>(U i).rigid) (fun i _ hi=>(U i).rolls t hi) z hz
def Join (L:X.Lats) (L':x.Lat):Prop :=
  L.Near s R∧G.pass (fun i=>(L i).rigid)=L'.rigid
lemma domain (L:X.Lats):(∃ L',G.Join L L')↔L.Near s R:=by
  refine ⟨fun ⟨_,h⟩=>h.1,fun h => ?_⟩
  let U:=G.pass (fun i=>(L i).rigid)
  obtain ⟨a,ha⟩:=h.1
  obtain ⟨b,hb⟩:=h.2
  have hi:U.sg≤(R'.down a).rigid.sg:=by
    rw [← G.pass_down];exact G.pass_mono ha
  have lo:(R'.down b).rigid.sg≤U.sg:=by
    rw [← G.pass_down];exact G.pass_mono hb
  obtain ⟨c,hc⟩:=(R'.down a).upper
  obtain ⟨d,hd⟩:=(R'.down b).lower
  exact ⟨⟨_,U.adm,⟨d,hd.trans lo⟩,⟨c,hi.trans hc⟩,
    fun {t} ht z hz=>G.pass_roll t (U:=fun i=>(L i).rigid)
      (V:=fun i=>(L i).rigid) (fun i _ hi=>(L i).rolls ht hi) z hz⟩,h,rfl⟩
lemma mark (a:ℝ):G.Join (R.down a) (R'.down a) :=
  ⟨R.down_near a,G.pass_down a⟩
variable {G}
lemma Join.le (h:G.Join L L') (k:G.Join K K')
    (p:∀ᶠ i in s.filter,L i≤K i):L'≤K':=by
  change L'.rigid.sg≤K'.rigid.sg
  rw [← h.2, ← k.2]
  exact G.pass_mono p
lemma Join.down (h:G.Join L L') (t:ℝ):G.Join (L.down t) (L'.down t):=by
  refine ⟨(L.down_near t).trans h.1,Rigid.sg_injective (SetLike.ext fun z => ?_)⟩
  obtain ⟨z,rfl⟩:=(x.roll t).surjective z
  change _↔_∈L'.down t
  rw [Lat.roll_mem_down]
  change _↔_∈L'.rigid.sg
  rw [← h.2]
  constructor
  · intro hz
    have u:=G.pass_roll (-t) (V:=fun i=>(L i).rigid) ?_ _ hz
    · simpa [Tower.roll_roll] using u
    · intro i w hw
      obtain ⟨w,hm,rfl⟩:=(Lat.mem_down (L:=L i) (s:=t)).mp hw
      rw [Tower.roll_roll,add_neg_cancel,Tower.roll_zero]
      exact hm
  · apply G.pass_roll
    exact fun i _ hi=>Lat.roll_mem_down.mpr hi
end StagePortal.Swing.Grid
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing
variable [D.Strict] {X Y:ObFam C} {x y x' y':D.Obj}
lemma post_relink
    (S:P.Swing M N) (l:P.Link X x) (m:P.Link Y y) (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x x')) (d:(OAI.NumberTheory.RFS.Stage.Obj.Iso y y'))
    (t:ℝ) (p hp) (a) :
    S.mapSemi (l.relink e) (m.relink d) t p hp (e a)=d (S.mapSemi l m t p hp a):=by
  have h:=S.square l m (l.relink e) (m.relink d) t p p hp hp
    (f:=fun _=>Obj.id _) (g:=fun _=>Obj.id _) (.of_forall fun _ _=>rfl) a
  rw [l.map_relink,m.map_relink] at h
  exact h
end StagePortal.Swing
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
structure Anchor (W:WC wt) where
  Arrow {F G}:W.Label F→W.Label G→((OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) →
    (∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v)))→Prop
namespace Anchor
variable {W:WC wt} (R:Anchor W)
abbrev kit:Kit wt where
  pos:=W.pos
  C:=W.C
  H:=W.H
  motion:=W.motion
  unit:=W.unit
  cFull:=W.cFull
  cBounded:=W.cBounded
  hFull:=W.hFull
  hBounded:=W.hBounded
  Label:=W.Label
  d:=W.d
  prod:=W.prodLabel
  Arrow:=R.Arrow
class Law:Prop where
  core:R.kit.Law
  d_sub {F} (a:W.Label F) (U h X) :
    W.d (W.subLabel a U h) X=W.d a (U.incl.map X)
  d_quot {F} (a:W.Label F) (U h X) :
    W.d (W.quotLabel a U h) X+W.d a U=W.d a (U.proj.comap X)
  incl {F} (a:W.Label F) (U h) :
    R.Arrow (W.subLabel a U h) a U.incl (fun v=>(F.red v U).incl)
  proj {F} (a:W.Label F) (U h) :
    R.Arrow a (W.quotLabel a U h) U.proj (fun v=>(F.red v U).proj)
  eval {ι:Type} [Finite ι] {F:ι→W.Face} (a:∀ i,W.Label (F i)) (i) :
    R.Arrow (W.piLabel a).label (a i) (Obj.eval (fun j=>(F j).obj) i)
      (fun v=>Tower.eval (fun j=>(F j).loc v) i)
  single {ι:Type} [Finite ι] [DecidableEq ι] {F:ι→W.Face} (a:∀ i,W.Label (F i)) (i) :
    R.Arrow (a i) (W.piLabel a).label (Obj.single (fun j=>(F j).obj) i)
      (fun v=>Tower.single (fun j=>(F j).loc v) i)
  transport {F G} (a:W.Label F) (e:F.Iso G) :
    ∃ b:W.Label G,R.Arrow a b e.cold.hom (fun v=>(e.hot v).hom) ∧
      R.Arrow b a e.cold.symm.hom (fun v=>(e.hot v).symm.hom)
instance rinst22bfadf5:rankInstanceType (@Law.core) := @Law.core
structure Wire (A B:W.Bundle) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj))
    (g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))):Prop where
  arrow:R.kit.Arrow A.coat.label B.coat.label f g
  sends (v):(g v).Sends (A.base v) (B.base v)
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
section
variable (A:K.Chart F) (B:K.Chart G)
variable (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) (g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v)))
structure Square (i:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.big.obj B.big.obj)) (j:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.big.loc v) (B.big.loc v))) :
    Prop where
  arrow:K.Arrow A.label B.label i j
  cold (x:A.num.sub):∃ y:B.num.sub,i x.1=y.1∧f (A.p x)=B.p y
  hot v (x:(A.big.red v A.num).sub):∃ y:(B.big.red v B.num).sub,
    j v x.1=y.1∧g v (A.q v x)=B.q v y
def Arrow:Prop:=∃ i j,A.Square B f g i j
end
variable {A:K.Chart F} {B:K.Chart G}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
variable {i:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.big.obj B.big.obj)} {j:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.big.loc v) (B.big.loc v))}
namespace Square
variable (h:A.Square B f g i j)
include h
lemma pre_map {X Y} (le:f.map X≤Y):i.map (A.pre X)≤B.pre Y:=by
  refine Obj.Hom.map_le.mpr fun x hx => ?_
  obtain ⟨x,hx',rfl⟩:=Obj.Hom.mem_map.mp hx
  obtain ⟨y,e,r⟩:=h.cold x
  change i x.1∈_
  rw [e,B.mem_pre,← r]
  exact Obj.Hom.map_le.mp le hx'
lemma pre_stop (X Y) :
    A.pre (X⊓f.comap Y)=A.pre X⊓i.comap (B.pre Y):=by
  apply le_antisymm
  · exact le_inf (A.pre_mono inf_le_left)
      (i.gc _ _ |>.mp (h.pre_map ((f.gc _ _).mpr inf_le_right)))
  intro x hx
  obtain ⟨x,hx',rfl⟩:=Obj.Hom.mem_map.mp hx.1
  obtain ⟨y,e,r⟩:=h.cold x
  apply (A.mem_pre ..).mpr
  refine ⟨hx', ?_⟩
  change f (A.p x)∈Y
  rw [r,← B.mem_pre,← e]
  exact hx.2
lemma pre_pass (X Y) :
    B.pre (f.map X⊔Y)=i.map (A.pre X)⊔B.pre Y:=by
  refine le_antisymm ?_ (sup_le (h.pre_map le_sup_left) (B.pre_mono le_sup_right))
  intro y hy
  obtain ⟨y,hy',rfl⟩:=Obj.Hom.mem_map.mp hy
  obtain ⟨_,hx0,z,hz,eq⟩:=Cut.mem_sup.mp (Obj.Hom.mem_comap.mp hy')
  obtain ⟨x,hx,rfl⟩:=Obj.Hom.mem_map.mp hx0
  obtain ⟨x,rfl⟩:=A.surj x
  obtain ⟨w,e,r⟩:=h.cold x
  refine Cut.mem_sup.mpr ⟨w.1,Obj.Hom.mem_map.mpr ⟨x.1,(A.mem_pre ..).mpr hx,e⟩,
    (y-w).1,(B.mem_pre ..).mpr ?_,add_sub_cancel _ _⟩
  rw [map_sub,← eq,r,add_sub_cancel_left]
  exact hz
end Square
variable [K.Law]
namespace Arrow
lemma sends (h:A.Arrow B f g) (v):(g v).Sends (F.base v) (G.base v):=by
  obtain ⟨i,j,h⟩:=h
  intro x hx
  obtain ⟨x,hx',rfl⟩:=(A.onto v).lift _ hx
  obtain ⟨y,e,r⟩:=h.hot v x
  rw [r]
  apply (B.onto v).sends
  change y.1∈B.big.base v
  rw [← e]
  exact h.arrow.sends v hx'
lemma carries (h:A.Arrow B f g) (v) {X Y} (le:f.map X≤Y) :
    (g v).Carries (F.red v X) (G.red v Y):=by
  obtain ⟨i,j,h⟩:=h
  intro x hx
  obtain ⟨x,rfl⟩:=(A.onto v).surjective x
  obtain ⟨y,e,r⟩:=h.hot v x
  rw [r,B.match_red,← e]
  rw [A.match_red] at hx
  exact h.arrow.carries v (h.pre_map le) hx
lemma id (A:K.Chart F):A.Arrow A F.obj.id (fun v=>(F.loc v).id) :=
  ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,rfl⟩,fun _ x=>⟨x,rfl,rfl⟩⟩
lemma zero (A:K.Chart F) (B:K.Chart G):A.Arrow B 0 0 :=
  ⟨_,_,Law.zero _ _,fun _=>⟨0,rfl,(map_zero B.p).symm⟩,
    fun v _=>⟨0,rfl,(map_zero (B.q v)).symm⟩⟩
lemma comp {H:K.Face} {C:K.Chart H} {f' g'} (k:B.Arrow C f' g') (h:A.Arrow B f g) :
    A.Arrow C (f'.comp f) (fun v=>(g' v).comp (g v)):=by
  obtain ⟨_,_,h⟩:=h
  obtain ⟨_,_,k⟩:=k
  refine ⟨_,_,k.arrow.comp h.arrow,fun x => ?_,fun v x => ?_⟩
  · obtain ⟨y,e,r⟩:=h.cold x
    simpa [e,r] using k.cold y
  · obtain ⟨y,e,r⟩:=h.hot v x
    simpa [e,r] using k.hot v y
lemma add {f' g'} (h:A.Arrow B f g) (k:A.Arrow B f' g') :
    A.Arrow B (f+f') (g+g'):=by
  obtain ⟨_,_,h⟩:=h
  obtain ⟨_,_,k⟩:=k
  refine ⟨_,_,h.arrow.add k.arrow,fun x => ?_,fun v x => ?_⟩
  · obtain ⟨y,e,r⟩:=h.cold x
    obtain ⟨z,e',r'⟩:=k.cold x
    exact ⟨y+z,congrArg₂ _ e e',by simp [r,r']⟩
  · obtain ⟨y,e,r⟩:=h.hot v x
    obtain ⟨z,e',r'⟩:=k.hot v x
    exact ⟨y+z,congrArg₂ _ e e',by simp [r,r']⟩
lemma neg (h:A.Arrow B f g):A.Arrow B (-f) (-g):=by
  obtain ⟨_,_,h⟩:=h
  refine ⟨_,_,h.arrow.neg,fun x => ?_,fun v x => ?_⟩
  · obtain ⟨y,e,r⟩:=h.cold x
    exact ⟨-y,congrArg _ e,by simp [r]⟩
  · obtain ⟨y,e,r⟩:=h.hot v x
    exact ⟨-y,congrArg _ e,by simp [r]⟩
end Arrow
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
section
section
section
open Filter
namespace OAI.NumberTheory.RFS
open Stage Tower
namespace Tower.Lat
variable {C:Stage} {M:C.Motion} {X:Tower M} {Y:Tower M}
variable {L A:X.Lat} {B K:Y.Lat} {f:(OAI.NumberTheory.RFS.Tower.Hom X Y)}
lemma image_sup_iff (le:K≤B) (p:f.Sends L B) (q:f.Sends A K) :
    B.sg=L.sg.map f.toAdd⊔K.sg↔Function.Surjective (f.peek L A B K):=by
  constructor
  · intro h y
    obtain ⟨y,rfl⟩:=B.cls_surj K y
    have hy:(y:Y)∈L.sg.map f.toAdd⊔K.sg:=h ▸ y.property
    obtain ⟨_,⟨x,hx,rfl⟩,v,hv,e⟩:=AddSubgroup.mem_sup.mp hy
    refine ⟨L.cls A ⟨x,hx⟩, ?_⟩
    rw [Tower.Hom.peek_cls p q,eq_comm,cls_eq_cls]
    change y.val - f x∈K
    rw [← e]
    simpa using hv
  · intro h
    refine le_antisymm ?_ (sup_le (AddSubgroup.map_le_iff_le_comap.mpr p) le)
    intro y hy
    obtain ⟨x,e⟩:=h (B.cls K ⟨y,hy⟩)
    obtain ⟨x,rfl⟩:=L.cls_surj A x
    rw [Tower.Hom.peek_cls p q,eq_comm,cls_eq_cls] at e
    exact AddSubgroup.mem_sup.mpr ⟨f x,⟨_,x.property,rfl⟩,_,e,add_sub_cancel ..⟩
end Tower.Lat
namespace StagePortal.Swing.TLink
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N} [D.Strict]
variable {X Y:TowerFam M} {x y:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y}
variable {L:X.Lats} {B K:Y.Lats} {L':x.Lat} {B' K':y.Lat}
lemma Maps.image_sup {f:X.Arrow Y} {f':(OAI.NumberTheory.RFS.Tower.Hom x y)} (p:l.Maps m f f')
    (h:l.Join L L') (k:m.Join K K') (b:m.Join B B')
    (src:∀ᶠ i in s.filter,(B i).sg=(L i).sg.map (f i).toAdd⊔(K i).sg) :
    B'.sg=L'.sg.map f'.toAdd⊔K'.sg:=by
  have le:∀ᶠ i in s.filter,K i≤B i:=src.mono fun i e =>
    show _≤(B i).sg by
      rw [e];exact le_sup_right
  have send:∀ᶠ i in s.filter,(f i).Sends (L i) (B i):=src.mono fun i e _ hx =>
    show _∈(B i).sg by
      rw [e]
      exact AddSubgroup.mem_sup_left ⟨_,hx,rfl⟩
  have q (i):(f i).Sends ((L i).impose (f i) (K i)) (K i):=fun _ hv=>hv.2
  refine (Lat.image_sup_iff (k.le b le) (p.sends h b send)
    (p.sends (h.impose k p) k (.of_forall q))).mpr ?_
  rw [← p.peek h (h.impose k p) b k send (.of_forall q)]
  apply Link.surjective'
  filter_upwards [le,send,src] with i hi hfi he
  exact (Lat.image_sup_iff hi hfi (q i)).mp he
end OAI.NumberTheory.RFS.StagePortal.Swing.TLink
end
end
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
lemma Maps.win (p:l.Maps m f f')
    (h:l.Join L L') (k:l.Join K K')
    (ha:m.Join A A') (hb:m.Join B B')
    (u:∀ i,(f i).Sends (L i) (A i))
    (v:∀ i,(f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (fun i=>(f i).win (u i) (v i)) =
      f'.win (p.sends h ha (.of_forall u)) (p.sends k hb (.of_forall v)):=by
  have e:(fun i=>(f i).win (u i) (v i))=f.peek L K A B :=
    funext fun i=>(Tower.Hom.peek_eq (u i) (v i)).symm
  rw [e,p.peek h k ha hb (.of_forall u) (.of_forall v)]
  exact Tower.Hom.peek_eq _ _
variable [D.Strict]
lemma Maps.unique (p:l.Maps m f f') (q:l.Maps m f g'):f'=g':=by
  obtain ⟨a⟩:=p.bounded.anchor
  have fits {f'} (h:l.Maps m f f'):a.Fits f' :=
    ⟨h.sends a.js a.jd a.sends,fun t =>
      h.peek _ _ _ _ a.sends (a.down t).sends⟩
  exact (fits p).unique_le (fits q) ⟨.of_forall fun _=>le_rfl, .of_forall fun _=>le_rfl⟩
lemma Bounded.maps (h:l.Bounded m f):l.Maps m f (l.map m f):=by
  obtain ⟨a⟩:=h.anchor
  obtain ⟨_,k⟩:=a.fits_exists
  exact Classical.epsilon_spec ⟨_,k.maps⟩
lemma Maps.map (p:l.Maps m f f'):l.map m f=f':=p.bounded.maps.unique p
lemma maps_iff:l.Maps m f f'↔l.Bounded m f∧l.map m f=f' :=
  ⟨fun p=>⟨p.bounded,p.map⟩,by rintro ⟨p,rfl⟩;exact p.maps⟩
lemma maps_of_peek (h:l.Join L L') (k:m.Join A A')
    (p:∀ᶠ i in s.filter,(f i).Sends (L i) (A i))
    (p':f'.Sends L' A')
    (e:∀ t,(l.window h (h.down t)).map (m.window k (k.down t))
      (f.peek _ _ _ _)=f'.peek L' (L'.down t) A' (A'.down t)) :
    l.Maps m f f' :=
  Anchor.Fits.maps (a:=⟨_,_,_,_,h,k,p⟩) ⟨p',e⟩
lemma Maps.congr (p:l.Maps m f f') (e:∀ᶠ i in s.filter,f i=g i) :
    l.Maps m g f':=by
  obtain ⟨a⟩:=p.bounded.anchor
  have u:=a.js
  have v:=a.jd
  apply maps_of_peek u v _ (p.sends u v a.sends)
  · intro t
    rw [← p.peek u (u.down t) v (v.down t) a.sends (a.down t).sends]
    apply Link.map_congr'
    filter_upwards [e] with i ei
    simp [TowerFam.Arrow.peek,ei]
  · filter_upwards [a.sends,e] with i hi ei using ei ▸ hi
lemma Maps.eq (p:l.Maps m f f') (q:l.Maps m g g') (e:∀ᶠ i in s.filter,f i=g i) :
    f'=g':=(p.congr e).unique q
lemma Bounded.map_congr (p:l.Bounded m f) (e:∀ᶠ i in s.filter,f i=g i) :
    l.map m f=l.map m g:=(p.maps.congr e).map.symm
lemma maps_id (l:S.TLink X x):l.Maps l (fun i=>(X i).id) x.id :=
  ⟨l.bounded_id,fun h k=>h.le k,fun h k ha hb=>window_peek h k ha hb⟩
omit [D.Strict] in
lemma maps_zero (l:S.TLink X x) (m:S.TLink Y y) :
    l.Maps m (fun _=>0) 0:=by
  have e {H:Stage} {N:H.Motion} {x y:Tower N}
      (L K:x.Lat) (A B:y.Lat):(0:(OAI.NumberTheory.RFS.Tower.Hom x y)).peek L K A B=0:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Hom.ext;intro z
    obtain ⟨u,rfl⟩:=L.cls_surj K z
    rw [Tower.Hom.peek_cls .zero .zero,Obj.Hom.zero_apply]
    exact map_zero _
  refine ⟨bounded_zero .., fun _ _ _ => .zero, ?_⟩
  intros
  unfold TowerFam.Arrow.peek
  simp [e]
lemma Maps.comp {g:Y.Arrow Z} {g':(OAI.NumberTheory.RFS.Tower.Hom y z)} (q:m.Maps n g g') (p:l.Maps m f f') :
    l.Maps n (fun i=>(g i).comp (f i)) (g'.comp f'):=by
  obtain ⟨a⟩:=p.bounded.anchor
  obtain ⟨r,w⟩:=(q.bounded.sends a.jd.bound n.bound_root).exists
  let b:Anchor m n g:=⟨_,_,_,_,a.jd,n.join_root.down r,w⟩
  have ha:=p.sends a.js a.jd a.sends
  have hb:=q.sends b.js b.jd b.sends
  refine maps_of_peek a.js b.jd ((a.sends.and b.sends).mono fun _ h=>h.2.comp h.1)
    (hb.comp ha) fun t => ?_
  rw [Tower.Hom.comp_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek a.js (a.js.down t) a.jd (a.jd.down t) a.sends (a.down t).sends,
       ← q.peek a.jd (a.jd.down t) b.jd (b.jd.down t) b.sends (b.down t).sends]
  rw [← Link.map_comp]
  apply Link.map_congr'
  filter_upwards [a.sends,b.sends] with i h k
  exact Tower.Hom.comp_peek h (h.down t) k (k.down t)
lemma Maps.add (p:l.Maps m f f') (q:l.Maps m g g') :
    l.Maps m (fun i=>f i+g i) (f'+g'):=by
  obtain ⟨r,u,v⟩:=((p.bounded.sends l.bound_root m.bound_root).and
    (q.bounded.sends l.bound_root m.bound_root)).exists
  have h:=l.join_root
  have k:=m.join_root.down r
  have ha:=p.sends h k u
  have hb:=q.sends h k v
  refine maps_of_peek h k ((u.and v).mono fun _ e=>e.1.add e.2) (ha.add hb) fun t => ?_
  rw [Tower.Hom.add_peek ha (ha.down t) hb (hb.down t)]
  erw [← p.peek h (h.down t) k (k.down t) u (u.mono fun _ e=>e.down t),
       ← q.peek h (h.down t) k (k.down t) v (v.mono fun _ e=>e.down t)]
  rw [← Link.map_add]
  apply Link.map_congr'
  filter_upwards [u,v] with i a b
  exact Tower.Hom.add_peek a (a.down t) b (b.down t)
lemma Maps.neg (p:l.Maps m f f'):l.Maps m (fun i => - f i) (-f'):=by
  have q:=p.bounded.neg.maps
  have e:=(q.add p).eq (l.maps_zero m) (by simp)
  rwa [← eq_neg_iff_add_eq_zero.mpr e]
lemma Maps.sub (p:l.Maps m f f') (q:l.Maps m g g') :
    l.Maps m (fun i=>f i - g i) (f'-g'):=by
  simp_rw [sub_eq_add_neg]
  exact p.add q.neg
lemma Maps.sum {κ:Type*} {s:Finset κ} {f:κ→X.Arrow Y} {f':κ→((OAI.NumberTheory.RFS.Tower.Hom x y))}
    (h:∀ j∈s,l.Maps m (f j) (f' j)) :
    l.Maps m (fun i => ∑ j∈s,f j i) (∑ j∈s,f' j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using l.maps_zero m
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
@[simp] theorem map_id (l:S.TLink X x):l.map l (fun i=>(X i).id)=x.id :=
  l.maps_id.map
@[simp] theorem map_zero (l:S.TLink X x) (m:S.TLink Y y) :
    l.map m (fun _=>0)=0:=(l.maps_zero m).map
lemma Bounded.map_add (p:l.Bounded m f) (q:l.Bounded m g) :
    l.map m (fun i=>f i+g i)=l.map m f+l.map m g:=(p.maps.add q.maps).map
lemma Bounded.map_neg (p:l.Bounded m f) :
    l.map m (fun i => - f i) = - l.map m f:=p.maps.neg.map
lemma Bounded.map_sub (p:l.Bounded m f) (q:l.Bounded m g) :
    l.map m (fun i=>f i - g i)=l.map m f - l.map m g:=(p.maps.sub q.maps).map
lemma Bounded.map_comp {g:Y.Arrow Z} (q:m.Bounded n g) (p:l.Bounded m f) :
    l.map n (fun i=>(g i).comp (f i))=(m.map n g).comp (l.map m f) :=
  (q.maps.comp p.maps).map
lemma Maps.carries (p:l.Maps m f f') {U:X.Subs} {V:Y.Subs}
    (h:∀ᶠ i in s.filter,(f i).Carries (U i) (V i)) :
    f'.Carries (l.sub U) (m.sub V):=by
  intro z hz
  obtain ⟨a0⟩:=p.bounded.anchor
  obtain ⟨r,hr⟩:=(a0.src'.ev_mem_down z).exists
  let a:=a0.down r
  have k:=p.sends a.js a.jd a.sends
  apply Rigid.mem_of_cuts (U:=(m.sub V).rigid) ⟨f' z,k hr⟩ a.dst'
  refine Eventually.of_forall fun t => ?_
  let b:=a.down t
  have k':=p.sends b.js b.jd b.sends
  have e:(l.sub U).cut a.src' b.src' ≤
      (f'.peek a.src' b.src' a.dst' b.dst').comap ((m.sub V).cut a.dst' b.dst'):=by
    rw [← l.window_cut_sub a.js b.js, ← m.window_cut_sub a.jd b.jd,
      ← p.peek a.js b.js a.jd b.jd a.sends b.sends, ← Link.cut_comap]
    apply Link.cut_mono'
    filter_upwards [a.sends,b.sends,h] with i u v w
    intro c hc
    obtain ⟨d,hd,rfl⟩:=Tower.Sub.mem_cut.mp hc
    rw [Obj.Hom.mem_comap]
    erw [Tower.Hom.peek_cls u v]
    exact Tower.Sub.mem_cut.mpr ⟨_,w hd,rfl⟩
  have hz':a.src'.cls b.src' ⟨z,hr⟩∈(l.sub U).cut a.src' b.src' :=
    Tower.Sub.mem_cut.mpr ⟨_,hz,rfl⟩
  have j:=Obj.Hom.mem_comap.mp (e hz')
  rw [Tower.Hom.peek_cls k k'] at j
  exact j
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower.Lat
variable {H:Stage} {M:H.Motion} {T:Tower M}
variable {L K A:T.Lat}
lemma peek_surj (h:K≤A):Function.Surjective (peek L K L A):=by
  rw [peek_eq le_rfl h]
  exact trim_surj _ _ le_sup_left
lemma peek_inj (h:L≤A):Function.Injective (peek L K A K):=by
  rw [peek_eq h le_rfl]
  exact trim_inj _ _ inf_le_right
end Tower.Lat
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.Grid
variable [D.Strict] {X:TowerFam M} {x:Tower N} {R:X.Lats} {R':x.Lat}
variable (G:S.Grid R R')
variable {a b c d:ℝ} {L K A B:X.Lats} {L' K' A' B':x.Lat}
lemma half_exists (a:ℝ) (k:G.Join K K') :
    ∃ m:P.Link ((R.down a).window K) ((R'.down a).window K'),
      ∀ᶠ b in atTop,(G.cell a b).map m (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _:=by
  obtain ⟨d,hd⟩:=k.1.2
  have d':=(G.mark d).le k hd
  obtain ⟨m,hm⟩:=(G.cell a d).over_epi ((R.down a).peek (R.down d) (R.down a) K)
    _ (hd.mono fun _ e=>Lat.peek_surj e) (Lat.peek_surj d') (by
      rw [Lat.peek_ker d']
      change _=K'.rigid.cut _ _
      rw [← k.2, ← G.cell_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e=>Lat.peek_ker e))
  use m
  filter_upwards [eventually_ge_atTop d] with b hb
  rw [← Lat.peek_comp le_rfl (R'.down_anti hb) le_rfl d', ← hm, ← G.cell_peek le_rfl hb,
    ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp le_rfl ((R i).down_anti hb) le_rfl e).symm)
def half (a:ℝ) (k:G.Join K K') :
    P.Link ((R.down a).window K) ((R'.down a).window K') :=
  (G.half_exists a k).choose
lemma half_proj (a:ℝ) (k:G.Join K K') :
    ∀ᶠ b in atTop,(G.cell a b).map (G.half a k) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _ :=
  (G.half_exists a k).choose_spec
lemma half_cell (a b:ℝ):G.half a (G.mark b)=G.cell a b:=by
  obtain ⟨d,h,hd⟩:=((G.half_proj a (G.mark b)).and (eventually_ge_atTop b)).exists
  apply (G.cell a d).ext_epi (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_surj (R'.down_anti hd)
  · rw [h,G.cell_peek le_rfl hd]
lemma half_cut (a:ℝ) (k:G.Join K K') (U:∀ i,(X i).Rigid) :
    (G.half a k).cut (fun i=>(U i).cut _ _)=(G.pass U).cut _ _:=by
  obtain ⟨b,h,hb⟩:=((G.half_proj a k).and k.1.lower).exists
  have e:=(G.mark b).le k hb
  rw [← (G.pass U).cut_right e, ← Lat.peek_eq, ← h, ← G.cell_cut, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [hb] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi,(U i).cut_right]
lemma half_resonant (k:G.Join K K') (l:G.Join L L') (t:ℝ)
    (h:c≤a+t) (p:∀ᶠ i in s.filter,(K i).down t≤L i) :
    S.Resonant (G.half a k) (G.half c l) t:=by
  obtain ⟨d,v,hd⟩:=((G.half_proj c l).and l.1.lower).exists
  obtain ⟨b,u,hb,hbd⟩:=((G.half_proj a k).and
    (k.1.lower.and (eventually_ge_atTop (d-t)))).exists
  have bd:d≤b+t:=sub_le_iff_le_add.mp hbd
  have sq:=S.square (G.cell a b) (G.cell c d) (G.half a k) (G.half c l) t
    (fun _=>Lat.peekShift t _ _ _ _) (fun _=>Lat.peekShift t _ _ _ _)
    (fun _=>Lat.semi_peekShift ..) (fun _=>Lat.semi_peekShift ..)
    (f:=TowerFam.Lats.peek _ _ _ _) (g:=TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [hb,hd,p] with i hi hj hp z
      exact Lat.shift_square le_rfl hi le_rfl hj t
        ((R i).down_down_le h) ((R i).down_down_le bd)
        ((R i).down_down_le h) hp z)
  rw [u,v] at sq
  intro z
  have hi:=(G.mark b).le k hb
  obtain ⟨w,rfl⟩:=Lat.peek_surj hi z
  rw [sq,G.resonant t h bd]
  exact (Lat.shift_square le_rfl hi le_rfl ((G.mark d).le l hd) t
    (R'.down_down_le h) (R'.down_down_le bd)
    (R'.down_down_le h) ((k.down t).le l p) w).symm
lemma half_peek (k:G.Join K K') (l:G.Join L L')
    (h:c≤a) (p:∀ᶠ i in s.filter,K i≤L i) :
    (G.half a k).map (G.half c l) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _ :=
  (resonant_zero_iff (.of_forall fun i=>(R i).down_anti h) p
    (R'.down_anti h) (k.le l p)).mp
      (G.half_resonant k l 0 (by simpa) (by simpa))
end StagePortal.Swing.Grid
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
lemma usc_add_real {X:Type*} [TopologicalSpace X] {d:X→WithBot ℝ}
    (hd:∀ r:ℝ,IsClosed {x | ↑r≤d x})
    {f:X→ℝ} (hf:Continuous f) (r:ℝ) :
    IsClosed {x | ↑r≤d x + ↑(f x)}:=by
  have e x : ↑r≤d x + ↑(f x) ↔ ↑(r - f x)≤d x:=by
    cases d x with
    | bot=>simp
    | coe a=>simp [← WithBot.coe_add]
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
  intro x hx
  have h:d x < ↑(r - f x):=not_le.mp (fun k=>hx ((e x).mpr k))
  obtain ⟨s,hxs,hsx⟩:=exists_between h
  lift s to ℝ using (ne_bot_of_gt hxs)
  refine ⟨_, ?_,(hd s).isOpen_compl.inter
    (isOpen_lt continuous_const (continuous_const.sub hf)),
    not_le.mpr hxs,WithBot.coe_lt_coe.mp hsx⟩
  intro y hy k
  exact hy.1 ((WithBot.coe_lt_coe.mpr hy.2).le.trans ((e y).mp k))
namespace Bundle
variable {W:WC wt} (A:W.Bundle)
def changes:Finset V:=(mem_cofinite.mp A.coat.near).toFinset
lemma changes_mem (v) :
    v∈A.changes ↔ ¬ A.base v=A.coat.origin v :=
  Set.Finite.mem_toFinset _
lemma deg_on {s} (h:A.changes ⊆ s) (X) :
    A.deg X=W.d A.coat.label X +
      ↑(∑ v∈s,wt v*(A.red v X).idx (A.base v) (A.coat.origin v)):=by
  rw [deg,finsum_eq_sum_of_support_subset (s:=s)]
  intro v hv
  exact h ((A.changes_mem v).mpr fun e=>hv (by dsimp;rw [e,Tower.Sub.idx_self,mul_zero]))
end Bundle
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] (A B:W.Bundle)
include R
lemma rank_red (v X):(A.red v X).rank=len X :=
  Kit.Law.rank_red (K:=R.kit) A.coat.label v X
lemma red_top (v):A.red v ⊤ = ⊤ :=
  Kit.Law.red_top (K:=R.kit) A.coat.label v
lemma red_bot (v):A.red v ⊥ = ⊥ :=
  Kit.Law.red_bot (K:=R.kit) A.coat.label v
lemma deg_bot:A.deg ⊥ = 0:=by
  have e:W.d A.coat.label ⊥ = 0:=Kit.Law.d_bot (K:=R.kit) _
  simp [Bundle.deg,e,R.red_bot]
lemma good_top:A.Good ⊤ :=
  (A.good_iff ⊤).mpr (Kit.Law.good_top (K:=R.kit) _)
lemma deg_bdd:∃ r:ℝ, ∀ X,A.deg X ≤ ↑r:=by
  obtain ⟨r,h⟩:=Kit.Law.bdd (K:=R.kit) A.coat.label
  refine ⟨r + ∑ v∈A.changes,wt v*gap (A.base v) (A.coat.origin v),fun X => ?_⟩
  rw [A.deg_on (by rfl),WithBot.coe_add]
  exact add_le_add (h X) (WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (Tower.Sub.idx_le_gap ..) (W.pos v).le))
lemma usc (r:ℝ):IsClosed {X | ↑r≤A.deg X}:=by
  simp only [A.deg_on (s:=A.changes) (by rfl)]
  exact usc_add_real (Kit.Law.usc (K:=R.kit) A.coat.label)
    (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (A.skin.continuous_idx_red v (R.rank_red A v) ..)) r
lemma deg_sub (U h) (X:U.sub.Cut) :
    (A.sub U h).deg X=A.deg (U.incl.map X):=by
  rw [Bundle.deg,Bundle.deg]
  refine congrArg₂ (· + ·) (Law.d_sub (R:=R) A.coat.label U ((A.good_iff U).mp h) X)
    (congrArg _ (finsum_congr fun v=>congrArg (wt v * ·) ?_))
  exact Tower.Sub.idx_subSub (A.red v U)
    (A.red_mono v (show U.incl.map X≤U from Obj.Hom.map_le.mpr fun x _=>x.prop)) (A.base v) (A.coat.origin v)
lemma deg_quot (U h) (X:U.quot.Cut) :
    (A.quot U h).deg X=A.deg (U.proj.comap X) + ↑(-A.price U):=by
  classical
  suffices e:(A.quot U h).deg X+A.deg U=A.deg (U.proj.comap X) by
    rw [← e,h.price,add_assoc, ← WithBot.coe_add,add_neg_cancel,
      WithBot.coe_zero,add_zero]
  let s:=(A.quot U h).changes ∪ A.changes
  rw [(A.quot U h).deg_on (s:=s) Finset.subset_union_left,
    A.deg_on (s:=s) Finset.subset_union_right,
    A.deg_on (s:=s) Finset.subset_union_right,add_add_add_comm, ← WithBot.coe_add, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Law.d_quot (R:=R) A.coat.label U ((A.good_iff U).mp h) X)
    (congrArg _ (Finset.sum_congr rfl fun v _ => ?_))
  rw [← mul_add]
  have k:U≤U.proj.comap X:=by simpa using U.proj.comap_mono (bot_le (a:=X))
  exact congrArg (wt v * ·) (eq_sub_iff_add_eq.mp
    (Tower.Sub.idx_quotSub _ (A.red_mono v k) (A.base v) (A.coat.origin v)))
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] (A B:W.Bundle)
lemma id:R.Wire A A A.obj.id (fun v=>(A.loc v).id) :=
  ⟨Kit.Law.id _,fun _ => .id⟩
lemma zero:R.Wire A B 0 0 :=
  ⟨Kit.Law.zero _ _,fun _ => .zero⟩
namespace Wire
variable {R A B} {C:W.Bundle}
variable {f f':(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g g':∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
lemma comp (h:R.Wire A B f g)
    {f':(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj A.obj)} {g':∀ v,(OAI.NumberTheory.RFS.Tower.Hom (C.loc v) (A.loc v))}
    (h':R.Wire C A f' g') :
    R.Wire C B (f.comp f') (fun v=>(g v).comp (g' v)) :=
  ⟨h.arrow.comp h'.arrow,fun v=>(h.sends v).comp (h'.sends v)⟩
lemma add (h:R.Wire A B f g) (h':R.Wire A B f' g') :
    R.Wire A B (f+f') (g+g') :=
  ⟨h.arrow.add h'.arrow,fun v=>(h.sends v).add (h'.sends v)⟩
lemma neg (h:R.Wire A B f g):R.Wire A B (-f) (-g) :=
  ⟨h.arrow.neg,fun v=>(h.sends v).neg⟩
lemma carries (h:R.Wire A B f g) (v) {X Y} (hl:f.map X≤Y) :
    (g v).Carries (A.red v X) (B.red v Y):=h.arrow.carries v hl
end Wire
lemma fst :
    R.Wire (A.prod B) A (A.obj.fst B.obj) (fun v=>(A.loc v).fst (B.loc v)) :=
  ⟨Kit.Law.fst (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx=>hx.1⟩
lemma snd :
    R.Wire (A.prod B) B (A.obj.snd B.obj) (fun v=>(A.loc v).snd (B.loc v)) :=
  ⟨Kit.Law.snd (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx=>hx.2⟩
lemma inl :
    R.Wire A (A.prod B) (A.obj.inl B.obj) (fun v=>(A.loc v).inl (B.loc v)) :=
  ⟨Kit.Law.inl (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx=>⟨hx,(B.base _).zero_mem⟩⟩
lemma inr :
    R.Wire B (A.prod B) (A.obj.inr B.obj) (fun v=>(A.loc v).inr (B.loc v)) :=
  ⟨Kit.Law.inr (K:=R.kit) A.coat.label B.coat.label,
    fun _ _ hx=>⟨(A.base _).zero_mem,hx⟩⟩
lemma incl (X h) :
    R.Wire (A.sub X h) A X.incl (fun v=>(A.red v X).incl) :=
  ⟨Law.incl (R:=R) A.coat.label X ((A.good_iff X).mp h),fun _ _ hx=>hx⟩
lemma proj (X h) :
    R.Wire A (A.quot X h) X.proj (fun v=>(A.red v X).proj) :=
  ⟨Law.proj (R:=R) A.coat.label X ((A.good_iff X).mp h),
    fun _ x hx=>⟨x,hx,rfl⟩⟩
lemma eval {ι:Type} [Finite ι] (X:ι→W.Bundle) (i) :
    R.Wire (Bundle.pi X) (X i) (Obj.eval (fun j=>(X j).obj) i)
      (fun v=>Tower.eval (fun j=>(X j).loc v) i) :=
  ⟨Law.eval (R:=R) (fun j=>(X j).coat.label) i,fun _ _ hx=>hx i trivial⟩
lemma single {ι:Type} [Finite ι] [DecidableEq ι] (X:ι→W.Bundle) (i) :
    R.Wire (X i) (Bundle.pi X) (Obj.single (fun j=>(X j).obj) i)
      (fun v=>Tower.single (fun j=>(X j).loc v) i):=by
  refine ⟨Law.single (R:=R) (fun j=>(X j).coat.label) i, ?_⟩
  intro v x hx j _
  change Tower.single (fun j=>(X j).loc v) i x j∈(X j).base v
  by_cases e:j=i
  · subst j;rwa [Tower.single_apply_same]
  rw [Tower.single_apply_of_ne e];exact ((X j).base v).zero_mem
lemma transport {G} (e:A.face.Iso G) :
    ∃ c:W.Coat G,R.Wire A c.bundle e.cold.hom (fun v=>(e.hot v).hom) ∧
      R.Wire c.bundle A e.cold.symm.hom (fun v=>(e.hot v).symm.hom):=by
  let L (v):=(e.hot v).lat (A.coat.origin v)
  let z:(A.reset A.coat.origin).Iso (G.reset L) :=
    ⟨e.cold,e.hot,e.red,fun v=>(e.hot v).apply_mem_lat _⟩
  obtain ⟨b,h,h'⟩:=Law.transport (R:=R) A.coat.label z
  refine ⟨⟨L,?_,b⟩,⟨h,fun v x hx=>(e.base v x).mpr hx⟩,⟨h',?_⟩⟩
  · filter_upwards [A.coat.near] with v hv
    apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro y
    obtain ⟨x,rfl⟩:=(e.hot v).bijective.2 y
    unfold L
    rw [Tower.Iso.apply_mem_lat, ← hv]
    exact e.base v x
  · intro v y hy
    apply (e.base v _).mp
    simpa using! hy
variable {R A B}
lemma Wire.prod {C:W.Bundle} {f f' g g'}
    (h:R.Wire A B f g) (h':R.Wire A C f' g') :
    R.Wire A (B.prod C) (f.prod f') (fun v=>(g v).prod (g' v)):=by
  have h:=((R.inl B C).comp h).add ((R.inr B C).comp h')
  convert h using 1
  · exact Obj.Hom.ext fun _=>Prod.ext (add_zero _).symm (zero_add _).symm
  · exact funext fun _=>Tower.Hom.ext fun _ =>
      Prod.ext (add_zero _).symm (zero_add _).symm
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
variable (K) [K.Law] (a:K.Label F)
abbrev initialFrame:K.Frame F.obj F.loc F.base where
  big:=F
  label:=a
  num:=⊤
  p:=Cut.incl _
  q _:=Tower.Sub.incl _
  surj x:=⟨⟨x,trivial⟩,rfl⟩
  onto v :=
    ⟨fun _ hx=>hx,fun x hx=>⟨⟨x,by rw [Law.red_top a];trivial⟩,hx,rfl⟩⟩
lemma initial_pre (X):(K.initialFrame a).pre X=X :=
  Obj.Hom.map_comap_of_surjective (K.initialFrame a).surj X
abbrev initial:K.Chart F where
  frame:=K.initialFrame a
  valid:={
    upper:=Law.good_top a
    lower:=by rw [initial_pre,Law.d_bot];simp
    kernel v x:=by
      rw [initial_pre]
      change x.1=0↔x.1∈F.red v ⊥
      rw [Law.red_bot a]
      rfl
  }
  match_red v X x:=by rw [initial_pre];rfl
lemma d_initial (X):(K.initial a).d X=K.d a X:=by
  have h:=(K.initial a).d_add X
  change _+K.d a ((K.initialFrame a).pre ⊥)=K.d a ((K.initialFrame a).pre X) at h
  rwa [initial_pre,initial_pre,Law.d_bot,add_zero] at h
lemma has_chart:∃ F,Nonempty (K.Chart F):=by
  obtain ⟨F,⟨a⟩⟩:=Law.has (K:=K)
  exact ⟨F,⟨K.initial a⟩⟩
variable {K a}
lemma Arrow.initial {b:K.Label G} {f g} (h:K.Arrow a b f g) :
    (K.initial a).Arrow (K.initial b) f g:=by
  refine ⟨f,g,h,fun x=>⟨⟨f x.1,trivial⟩,rfl,rfl⟩,fun v x => ?_⟩
  have hy:g v x.1∈G.red v ⊤ := by rw [Law.red_top b];trivial
  exact ⟨⟨g v x.1,hy⟩,rfl,rfl⟩
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable (A:K.Chart F) (B:K.Chart G)
def pLeft:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((A.num.prod B.num).sub) A.num.sub) :=
  (A.big.obj.fst B.big.obj).subMap _ _ (Obj.Hom.map_le.mpr fun _ hx=>hx.1)
def pRight:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((A.num.prod B.num).sub) B.num.sub) :=
  (A.big.obj.snd B.big.obj).subMap _ _ (Obj.Hom.map_le.mpr fun _ hx=>hx.2)
def pPair (x:A.num.sub) (y:B.num.sub):(A.num.prod B.num).sub :=
  ⟨(x.1,y.1),x.2,y.2⟩
abbrev prodSub (v):=(K.prod A.label B.label).red v (A.num.prod B.num)
variable [K.Law]
lemma mem_prodSub (v x):x∈A.prodSub B v ↔
    x.1∈A.big.red v A.num∧x.2∈B.big.red v B.num:=by
  rw [prodSub,red_prod]
  rfl
def qLeft (v):(OAI.NumberTheory.RFS.Tower.Hom ((A.prodSub B v).sub) ((A.big.red v A.num).sub)) :=
  ((A.big.loc v).fst _).subMap _ _ fun x hx=>((A.mem_prodSub B v x).mp hx).1
def qRight (v):(OAI.NumberTheory.RFS.Tower.Hom ((A.prodSub B v).sub) ((B.big.red v B.num).sub)) :=
  ((A.big.loc v).snd _).subMap _ _ fun x hx=>((A.mem_prodSub B v x).mp hx).2
def qPair (v) (x:(A.big.red v A.num).sub) (y:(B.big.red v B.num).sub) :
    (A.prodSub B v).sub :=
  ⟨(x.1,y.1),(A.mem_prodSub B v _).mpr ⟨x.2,y.2⟩⟩
abbrev prodFrame:K.Frame ((OAI.NumberTheory.RFS.Stage.Obj.prod F.obj G.obj)) (fun v=>(OAI.NumberTheory.RFS.Tower.prod (F.loc v) (G.loc v)))
    (fun v=>(F.base v).prod (G.base v)) where
  big:=_
  label:=(K.prod A.label B.label).label
  num:=A.num.prod B.num
  p:=(A.p.comp (A.pLeft B)).prod (B.p.comp (A.pRight B))
  q v:=((A.q v).comp (A.qLeft B v)).prod ((B.q v).comp (A.qRight B v))
  surj:=by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩:=A.surj x
    obtain ⟨y,rfl⟩:=B.surj y
    exact ⟨A.pPair B x y,rfl⟩
  onto v:=by
    constructor
    · intro x hx
      exact ⟨(A.onto v).sends (x:=A.qLeft B v x) hx.1,(B.onto v).sends (x:=A.qRight B v x) hx.2⟩
    rintro ⟨x,y⟩ h
    obtain ⟨x,hx,rfl⟩:=(A.onto v).lift _ (show x∈F.base v from h.1)
    obtain ⟨y,hy,rfl⟩:=(B.onto v).lift _ (show y∈G.base v from h.2)
    exact ⟨A.qPair B v x y,⟨hx,hy⟩,rfl⟩
lemma prodFrame_bot:(A.prodFrame B).pre ⊥ = (A.pre ⊥).prod (B.pre ⊥):=by
  apply le_antisymm
  · refine Obj.Hom.map_le.mpr fun x hx => ?_
    have e:(A.p (A.pLeft B x),B.p (A.pRight B x))=(0,0):=hx
    exact ⟨(A.mem_pre ⊥ (A.pLeft B x)).mpr (congrArg Prod.fst e),
      (B.mem_pre ⊥ (A.pRight B x)).mpr (congrArg Prod.snd e)⟩
  rintro ⟨x,y⟩ h
  obtain ⟨x,hx,rfl⟩:=Obj.Hom.mem_map.mp (show x∈A.pre ⊥ from h.1)
  obtain ⟨y,hy,rfl⟩:=Obj.Hom.mem_map.mp (show y∈B.pre ⊥ from h.2)
  exact ((A.prodFrame B).mem_pre ⊥ (A.pPair B x y)).mpr (Prod.ext hx hy)
lemma prodValid:(A.prodFrame B).Valid where
  upper:=by
    change K.d (K.prod A.label B.label).label (A.num.prod B.num) ≠ ⊥
    simp [d_prod,A.valid.upper,B.valid.upper]
  lower:=by
    rw [A.prodFrame_bot]
    change K.d (K.prod A.label B.label).label _ ≠ ⊥
    simp [d_prod,A.valid.lower,B.valid.lower]
  kernel v x:=by
    rw [A.prodFrame_bot]
    change _↔x.1∈(K.prod A.label B.label).red v _
    rw [red_prod]
    exact Prod.ext_iff.trans (and_congr (A.valid.kernel v (A.qLeft B v x))
      (B.valid.kernel v (A.qRight B v x)))
abbrev prod:=(A.prodValid B).ink
lemma fst:(A.prod B).label.Arrow A (F.obj.fst G.obj)
    (fun v=>(F.loc v).fst (G.loc v)) :=
  ⟨_,_,Law.fst A.label B.label,fun x=>⟨A.pLeft B x,rfl,rfl⟩,
    fun v x=>⟨A.qLeft B v x,rfl,rfl⟩⟩
lemma snd:(A.prod B).label.Arrow B (F.obj.snd G.obj)
    (fun v=>(F.loc v).snd (G.loc v)) :=
  ⟨_,_,Law.snd A.label B.label,fun x=>⟨A.pRight B x,rfl,rfl⟩,
    fun v x=>⟨A.qRight B v x,rfl,rfl⟩⟩
lemma inl:A.Arrow (A.prod B).label (F.obj.inl G.obj)
    (fun v=>(F.loc v).inl (G.loc v)) :=
  ⟨_,_,Law.inl A.label B.label,
    fun x=>⟨A.pPair B x 0,rfl,Prod.ext rfl (map_zero B.p).symm⟩,
    fun v x=>⟨A.qPair B v x 0,rfl,Prod.ext rfl (map_zero (B.q v)).symm⟩⟩
lemma inr:B.Arrow (A.prod B).label (F.obj.inr G.obj)
    (fun v=>(F.loc v).inr (G.loc v)) :=
  ⟨_,_,Law.inr A.label B.label,
    fun x=>⟨A.pPair B 0 x,rfl,Prod.ext (map_zero A.p).symm rfl⟩,
    fun v x=>⟨A.qPair B v 0 x,rfl,Prod.ext (map_zero (A.q v)).symm rfl⟩⟩
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable (A:K.Chart F) (U:F.obj.Cut)
abbrev quotFrame:K.Frame (F.quot U).obj (F.quot U).loc (F.quot U).base where
  big:=A.big
  label:=A.label
  num:=A.num
  p:=U.proj.comp A.p
  q v:=(F.red v U).proj.comp (A.q v)
  surj:=U.proj_surjective.comp A.surj
  onto v:=by
    refine ⟨fun _ hx=>⟨_,(A.onto v).sends hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩:=(A.onto v).lift _ hy
    exact ⟨x,hx,rfl⟩
lemma quotFrame_pre (X):(A.quotFrame U).pre X=A.pre (U.proj.comap X):=rfl
lemma quotFrame_bot:(A.quotFrame U).pre ⊥ = A.pre U:=by
  rw [A.quotFrame_pre,Obj.Hom.comap_bot,Cut.ker_proj]
abbrev quot (h:A.d U ≠ ⊥):K.Chart (F.quot U) where
  frame:=A.quotFrame U
  valid:={
    upper:=A.valid.upper
    lower:=by rw [A.quotFrame_bot];exact (A.good_iff U).mp h
    kernel v x:=by
      rw [A.quotFrame_bot]
      exact (Tower.Sub.proj_eq_zero ..).trans (A.match_red v U x)
  }
  match_red v X x:=by
    have le:U≤U.proj.comap X:=by simpa using U.proj.comap_mono (bot_le (a:=X))
    exact (Tower.Sub.proj_mem_quotSub (h:=F.red_mono v le) ..).trans
      (A.match_red v (U.proj.comap X) x)
variable (h:A.d U ≠ ⊥)
lemma d_quot (X):(A.quot U h).d X+A.d U=A.d (U.proj.comap X):=by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [add_assoc,A.d_add,A.d_add,← A.quotFrame_bot U]
  exact (A.quot U h).d_add X
lemma arrow_proj [K.Law] :
    A.Arrow (A.quot U h) U.proj (fun v=>(F.red v U).proj) :=
  ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,rfl⟩,fun _ x=>⟨x,rfl,rfl⟩⟩
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable (A:K.Chart F) (U:F.obj.Cut)
def numIncl:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((A.pre U).sub) A.num.sub) :=
  (A.pre U).incl.restrict A.num (by simpa using A.pre_le U)
def hotIncl (v):(OAI.NumberTheory.RFS.Tower.Hom ((A.big.red v (A.pre U)).sub) ((A.big.red v A.num).sub)) :=
  (A.big.red v (A.pre U)).incl.restrict _ fun x=>A.big.red_mono v (A.pre_le U) x.2
abbrev subFrame:K.Frame (F.sub U).obj (F.sub U).loc (F.sub U).base where
  big:=A.big
  label:=A.label
  num:=A.pre U
  p:=(A.p.comp (A.numIncl U)).restrict U (by
    intro y hy
    obtain ⟨x,rfl⟩:=Obj.Hom.mem_range.mp hy
    exact (A.mem_pre U (A.numIncl U x)).mp x.2)
  q v:=((A.q v).comp (A.hotIncl U v)).restrict (F.red v U)
    (fun x=>(A.match_red v U (A.hotIncl U v x)).mpr x.2)
  surj:=by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩:=A.surj y
    exact ⟨⟨x.1,(A.mem_pre U x).mpr hy⟩,rfl⟩
  onto v:=by
    constructor
    · intro x hx
      exact (A.onto v).sends (show A.hotIncl U v x∈(A.big.red v A.num).subLat _ from hx)
    rintro ⟨y,hy⟩ h
    obtain ⟨x,hx,rfl⟩:=(A.onto v).lift _ (show y∈F.base v from h)
    exact ⟨⟨x.1,(A.match_red v U x).mp hy⟩,hx,rfl⟩
lemma subFrame_pre (X):(A.subFrame U).pre X=A.pre (U.incl.map X):=by
  apply le_antisymm
  · refine Obj.Hom.map_le.mpr fun x hx=>(A.mem_pre _ (A.numIncl U x)).mpr ?_
    exact Obj.Hom.mem_map.mpr ⟨_,Obj.Hom.mem_comap.mp hx,rfl⟩
  refine Obj.Hom.map_le.mpr fun x hx => ?_
  obtain ⟨y,hy,e⟩:=Obj.Hom.mem_map.mp (Obj.Hom.mem_comap.mp hx)
  have h:x.1∈A.pre U:=(A.mem_pre U x).mpr (by rw [← e];exact y.2)
  apply ((A.subFrame U).mem_pre X ⟨x.1,h⟩).mpr
  rwa [show (A.subFrame U).p ⟨x.1,h⟩=y from Subtype.ext e.symm]
lemma subFrame_bot:(A.subFrame U).pre ⊥ = A.pre ⊥ := by
  rw [A.subFrame_pre,Obj.Hom.map_bot]
variable (h:A.d U ≠ ⊥)
abbrev sub (h:A.d U ≠ ⊥):K.Chart (F.sub U) where
  frame:=A.subFrame U
  valid:={
    upper:=(A.good_iff U).mp h
    lower:=by rw [A.subFrame_bot];exact A.valid.lower
    kernel v x:=by
      rw [A.subFrame_bot]
      exact (Subtype.ext_iff).trans (A.valid.kernel v (A.hotIncl U v x))
  }
  match_red v X x:=by
    rw [A.subFrame_pre]
    exact A.match_red v _ (A.hotIncl U v x)
lemma d_sub (X):(A.sub U h).d X=A.d (U.incl.map X):=by
  apply (WithBot.add_right_inj A.valid.lower).mp
  rw [A.d_add]
  have e:=(A.sub U h).d_add X
  change _+K.d A.label ((A.subFrame U).pre ⊥)=K.d A.label ((A.subFrame U).pre X) at e
  rwa [A.subFrame_bot,A.subFrame_pre] at e
lemma arrow_incl [K.Law] :
    (A.sub U h).Arrow A U.incl (fun v=>(F.red v U).incl) :=
  ⟨_,_,Law.id A.label,fun x=>⟨A.numIncl U x,rfl,rfl⟩,
    fun v x=>⟨A.hotIncl U v x,rfl,rfl⟩⟩
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable (A:K.Chart F) (v:V) (t:ℝ)
abbrev numBase:=(A.big.red v A.num).subLat (A.big.base v)
abbrev numBar:=(A.numBase v).window ((A.numBase v).down t)
def barQ:(OAI.NumberTheory.RFS.Stage.Obj.Hom (A.numBar v t) (F.bar v t)) :=
  (A.q v).win (A.onto v).sends ((A.onto v).sends.down t)
lemma incl_sends:(A.big.red v A.num).incl.Sends (A.numBase v) (A.big.base v) :=
  fun _ hx=>hx
def barIncl:(OAI.NumberTheory.RFS.Stage.Obj.Hom (A.numBar v t) (A.big.bar v t)) :=
  (A.big.red v A.num).incl.win (A.incl_sends v) ((A.incl_sends v).down t)
def barPre (X:(F.bar v t).Cut):(A.big.bar v t).Cut :=
  (A.barIncl v t).map ((A.barQ v t).comap X)
abbrev atBar (G:K.Face) (x) (hx:x∈G.base v):G.bar v t :=
  (G.base v).cls ((G.base v).down t) ⟨x,hx⟩
lemma mem_barPre (X z) :
    z∈A.barPre v t X ↔ ∃ x:(A.big.red v A.num).sub, ∃ hx:x∈A.numBase v,
      atBar v t F (A.q v x) ((A.onto v).sends hx)∈X∧atBar v t A.big x.1 hx=z:=by
  rw [barPre,Obj.Hom.mem_map]
  simp only [Obj.Hom.mem_comap,barQ,barIncl]
  constructor
  · rintro ⟨w,hk,e⟩
    obtain ⟨x,rfl⟩:=(A.numBase v).cls_surj _ w
    rw [Tower.Hom.win_cls] at hk e
    exact ⟨x.1,x.2,hk,e⟩
  rintro ⟨x,hx,hk,e⟩
  refine ⟨(A.numBase v).cls _ ⟨x,hx⟩, ?_⟩
  rw [Tower.Hom.win_cls,Tower.Hom.win_cls]
  exact ⟨hk,e⟩
lemma barQ_surjective:Function.Surjective (A.barQ v t):=by
  intro z
  obtain ⟨⟨x,hx⟩,rfl⟩:=(F.base v).cls_surj _ z
  obtain ⟨y,hy,rfl⟩:=(A.onto v).lift _ hx
  exact ⟨(A.numBase v).cls _ ⟨y,hy⟩,Tower.Hom.win_cls ..⟩
lemma barIncl_injective:Function.Injective (A.barIncl v t):=by
  intro z w e
  obtain ⟨x,rfl⟩:=(A.numBase v).cls_surj _ z
  obtain ⟨y,rfl⟩:=(A.numBase v).cls_surj _ w
  rw [barIncl,Tower.Hom.win_cls,Tower.Hom.win_cls,Lat.cls_eq_cls] at e
  rw [Lat.cls_eq_cls,← Tower.Sub.subLat_down]
  exact e
lemma trace_pre (X):A.big.trace v t (A.pre X)=A.barPre v t (F.trace v t X):=by
  apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro z
  rw [A.mem_barPre,Contour.trace,Tower.Sub.mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,h,rfl⟩
    let y:(A.big.red v A.num).sub:=⟨x,A.big.red_mono v (A.pre_le X) h⟩
    exact ⟨y,hx,Tower.Sub.mem_cut.mpr ⟨_,(A.match_red v X y).mpr h,rfl⟩,rfl⟩
  rintro ⟨x,hx,h,rfl⟩
  obtain ⟨⟨y,hy⟩,k,e⟩:=Tower.Sub.mem_cut.mp h
  have δ:y - A.q v x∈(F.base v).down (max t 0):=by
    rcases le_total t 0 with l | l
    · rw [max_eq_right l,Lat.down_zero]
      exact (F.base v).sub_mem hy ((A.onto v).sends hx)
    · rw [max_eq_left l]
      exact (Lat.cls_eq_cls ..).mp e
  obtain ⟨d,hd,eq⟩:=((A.onto v).down _).lift _ δ
  have ha:=(A.numBase v).add_mem ((A.numBase v).down_le (le_max_right ..) hd) hx
  refine ⟨⟨(d+x).1,ha⟩,(A.match_red v X (d+x)).mp ?_,(Lat.cls_eq_cls ..).mpr ?_⟩
  · rw [map_add,eq,sub_add_cancel]
    exact k
  · change d.1+x.1 - x.1∈_
    rw [add_sub_cancel_right]
    exact (A.incl_sends v).down t ((A.numBase v).down_anti (le_max_left ..) hd)
private lemma len_pull {C:Stage} {M X Y:C.Obj} {i:(OAI.NumberTheory.RFS.Stage.Obj.Hom M X)} {p:(OAI.NumberTheory.RFS.Stage.Obj.Hom M Y)}
    (hi:Function.Injective i) (hp:Function.Surjective p) (U:Y.Cut) :
    len (i.map (p.comap U))=len U+len (i.map (p.comap ⊥)):=by
  rw [Obj.Hom.len_map_of_injective hi,Obj.Hom.len_map_of_injective hi,
    ← p.rank (p.comap U),Obj.Hom.map_comap_of_surjective hp,Obj.Hom.ker,
    inf_eq_right.mpr (p.comap_mono bot_le)]
lemma len_pre (X):len (A.pre X)=len X+len (A.pre ⊥) :=
  len_pull A.num.incl_injective A.surj _
lemma len_barPre (X):len (A.barPre v t X)=len X+len (A.barPre v t ⊥) :=
  len_pull (A.barIncl_injective v t) (A.barQ_surjective v t) _
include A in
lemma rank_red [K.Law] (X):(F.red v X).rank=len X:=by
  have trace (G:K.Face) (Y):len (G.trace v 1 Y)=(G.red v Y).rank:=by
    rw [Contour.trace,Tower.Sub.len_cut_down _ _ zero_le_one,K.unit,one_mul,mul_one]
  have h (Y):len (A.pre Y)=(F.red v Y).rank+len (A.barPre v 1 ⊥):=by
    rw [← Law.rank_red A.label v,← trace,A.trace_pre,len_barPre,trace]
  have hb:=h ⊥
  rw [A.red_bot,Tower.Sub.rank_bot,zero_add] at hb
  exact add_right_cancel ((h X).symm.trans ((A.len_pre X).trans (by rw [hb])))
lemma barPre_mono:Monotone (A.barPre v t) :=
  (A.barIncl v t).map_mono.comp (A.barQ v t).comap_mono
lemma atBar_congr {x y} {hx hy} (e:x=y):atBar v t F x hx=atBar v t F y hy:=by
  cases e
  rfl
lemma barMap_atBar {j:(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))} (s:j.Sends (F.base v) (G.base v))
    (x hx):F.barMap G s t (atBar v t F x hx)=atBar v t G (j x) (s hx) :=
  Tower.Hom.win_cls ..
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable (A:K.Chart F)
section
variable {obj:K.C.Obj} {loc:∀ v,Tower (K.motion v)} {base:∀ v,(loc v).Lat}
variable (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso F.obj obj)) (j:∀ v,(OAI.NumberTheory.RFS.Tower.Iso (F.loc v) (loc v)))
variable (h:∀ v x,(j v).hom x∈base v↔x∈F.base v)
include h
abbrev shiftFrame (h:∀ v x,(j v).hom x∈base v↔x∈F.base v):K.Frame obj loc base where
  big:=A.big
  label:=A.label
  num:=A.num
  p:=e.hom.comp A.p
  q v:=(j v).hom.comp (A.q v)
  surj:=e.surjective.comp A.surj
  onto v:=by
    refine ⟨fun _ hx=>(h v _).mpr ((A.onto v).sends hx),fun x hx => ?_⟩
    have y:=(h v ((j v).inv x)).mp (by rwa [(j v).right])
    obtain ⟨z,hz,eq⟩:=(A.onto v).lift _ y
    exact ⟨z,hz,by rw [Tower.Hom.comp_apply,eq,(j v).right]⟩
lemma shiftValid:(A.shiftFrame e j h).Valid:=by
  have g:(A.shiftFrame e j h).pre ⊥ = A.pre ⊥ := by
    change A.pre (e.hom.comap ⊥)=_
    congr 1
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro x
    exact map_eq_zero_iff e.hom e.bijective.1
  refine ⟨A.valid.upper,by rw [g];exact A.valid.lower,fun v x => ?_⟩
  rw [g]
  exact (map_eq_zero_iff _ (Function.LeftInverse.injective (j v).left)).trans (A.valid.kernel v x)
lemma shift [K.Law]:∃ z:Ink K.Chart obj loc base,
    A.Arrow z.label e.hom (fun v=>(j v).hom) ∧
    z.label.Arrow A e.symm.hom (fun v=>(j v).symm.hom) :=
  ⟨(A.shiftValid e j h).ink,
   ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,rfl⟩,fun _ x=>⟨x,rfl,rfl⟩⟩,
   ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,e.symm_apply_apply _⟩,
      fun v x=>⟨x,rfl,(j v).left _⟩⟩⟩
end
lemma transport [K.Law] (e:F.Iso G) :
    ∃ B:K.Chart G,
      A.Arrow B e.cold.hom (fun v=>(e.hot v).hom) ∧
      B.Arrow A e.cold.symm.hom (fun v=>(e.hot v).symm.hom):=by
  refine ⟨⟨_,A.shiftValid e.cold e.hot e.base, ?_⟩,
    ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,rfl⟩,fun _ x=>⟨x,rfl,rfl⟩⟩,
    ⟨_,_,Law.id A.label,fun x=>⟨x,rfl,e.cold.symm_apply_apply _⟩,
      fun v x=>⟨x,rfl,(e.hot v).left _⟩⟩⟩
  intro v X x
  have r:=e.red v (e.cold.hom.comap X) (A.q v x)
  rw [Obj.Hom.map_comap_of_surjective e.cold.bijective.2] at r
  exact r.trans (A.match_red ..)
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX NumberField
open scoped Classical
namespace Kit
variable {K L:Type} [Field K] [NumberField K] [Fintype L]
  (k:Kit K)
def table (A:Matrix L L K):Matrix (L×Arch K) (L×Arch K) ℤ :=
  LinearMap.toMatrix' <| ((((k.coord L).toAddMonoidHom.comp (Track.act A)).comp
    (k.coord L).symm.toAddMonoidHom)).toIntLinearMap
lemma table_coord (A:Matrix L L K) (x) :
    (k.table A).mulVec (k.coord L x)=k.coord L (Track.act A x):=by
  rw [table,LinearMap.toMatrix'_mulVec]
  change k.coord L (Track.act A ((k.coord L).symm _))=_
  rw [AddEquiv.symm_apply_apply]
lemma table_eq {M} {A:Matrix L L K} (h :
    ∀ x,Matrix.mulVec M (k.coord L x)=k.coord L (Track.act A x)) :
    k.table A=M:=by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,rfl⟩:=(k.coord L).surjective v
  rw [h,table_coord]
lemma table_one:k.table (1:Matrix L L K)=1:=by
  apply k.table_eq
  intro x
  rw [Matrix.one_mulVec]
  congr
  funext i
  apply Subtype.ext
  have t:=Track.coe_act integral_one x
  rw [Matrix.one_mulVec] at t
  exact congrFun t.symm i
lemma table_nat {m:ℕ} :
    k.table ((m:K)•(1:Matrix L L K))=m•(1:Matrix _ _ ℤ):=by
  apply k.table_eq
  intro x
  rw [Matrix.smul_mulVec,Matrix.one_mulVec, ← map_nsmul]
  apply congrArg
  funext i
  apply Subtype.ext
  have t:=Track.coe_act (integral_one.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec,Matrix.one_mulVec] at t
  refine Eq.trans ?_ (congrFun t.symm i)
  simp
  change (algebraMap (𝓞 K) K) (m*x i)=_
  rw [map_mul,map_natCast]
end Kit
namespace Params
variable (z:Params)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny
private abbrev MatEntry :=
  (ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K)×Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K
private abbrev RepEntry :=
  (ρ:(ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K) ×
    Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ) ×
    Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K
private def tc (ρ:{ ρ:MatEntry // Finite ρ.1.1.2 }) :=
  letI:=ρ.2
  letI:=Fintype.ofFinite ρ.1.1.1.2
  ρ.1.1.2.table ρ.1.2
set_option maxHeartbeats 950000 in
def table (A:z.mat):z.intGrid :=
  Prog.read { ρ:MatEntry // Finite ρ.1.1.2 }
    (fun ρ=>Matrix (ρ.1.1.1.2×Arch ρ.1.1.1.1.2.K) (ρ.1.1.1.2×Arch ρ.1.1.1.1.2.K) ℤ)
    tc
    (assumeProof MatEntry (fun ρ=>Finite ρ.1.1.2) (IsHFinite z.L)
      (push _ _ z.mat (push _ _ z.k.kits (push _ _ (fixed Type) (push _ _ (fixed StationField)
        Prog.empty z.k) z.L) z.kit) A) z.finite.out) z.intGrid (by
    refine zc fun j=>zx z.k (zs StationField) fun ak hk=>zx z.L (zs Type) fun al hl =>
      zd z.kit (NF.rep_kits hk) fun r u hu =>
      zd A (NF.rep_mat (hk.reidx r) (hl.reidx r) (hl.reidx r)) fun s v hv =>
      zp z.finite.out (rep_finite ((hl.reidx r).reidx s)) fun t ht=>zb ?_
    have hk':=((hk.reidx r).reidx s).reidx t
    have hl':=((hl.reidx r).reidx s).reidx t
    refine zg (j:=t.stage)
      (s:=fun i=>⟨⟨⟨⟨⟨(),ak (r (s (t i)))⟩,al (r (s (t i)))⟩,u (s (t i))⟩,v (t i)⟩,ht i⟩) ?_ ?_
    · refine models_assumeProof MatEntry (fun ρ=>Finite ρ.1.1.2) _ _ _
        (fun i=>⟨⟨⟨⟨(),ak (r (s (t i)))⟩,al (r (s (t i)))⟩,u (s (t i))⟩,v (t i)⟩) ht ?_
      exact zm (zm (zm (zm zk hk') hl') ((hu.reidx s).reidx t)) (hv.reidx t)
    · exact rep_gridAt (α:=ℤ) (rep_prod hl' (NF.rep_arch hk')))
set_option maxHeartbeats 950000 in
private lemma rankRepTable {j:Stage} {k:Sample→StationField} {L:Sample→Type}
    {u:∀ i,Kit (k i).K} {A:z.mat} {v:∀ i,Matrix (L i) (L i) (k i).K}
    (hk:Rep j z.k k) (hl:Rep j z.L L) (hu:Rep j z.kit u)
    (hv:Rep j A v) (hf:∀ i,Finite (L i)) :
    Rep j (z.table A) (fun i=>letI:=hf i;letI:=Fintype.ofFinite (L i);(u i).table (v i)):=by
  unfold table
  refine rep_read { ρ:MatEntry // Finite ρ.1.1.2 } _ tc _ _ _
    (fun i=>⟨⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩,hf i⟩) ?_
  refine models_assumeProof MatEntry (fun ρ=>Finite ρ.1.1.2) _ _ _
    (fun i=>⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩) hf ?_
  exact zm (zm (zm (zm zk hk) hl) hu) hv
set_option maxHeartbeats 1400000 in
lemma rankRepresents {A} (h:z.OK A):z.Represents (z.table A) A:=by
  refine ⟨h,?_⟩
  refine zc fun j=>zx z.k (zs StationField) fun ak hk=>zx z.L (zs Type) fun al hl =>
    zd z.kit (NF.rep_kits hk) fun r u hu =>
    zd A (NF.rep_mat (hk.reidx r) (hl.reidx r) (hl.reidx r)) fun s v hv =>
    zp z.finite.out (rep_finite ((hl.reidx r).reidx s)) fun t ht=>zb ?_
  have hk':=((hk.reidx r).reidx s).reidx t
  have hl':=((hl.reidx r).reidx s).reidx t
  have hu':=(hu.reidx s).reidx t
  have hv':=hv.reidx t
  have hm:=z.rankRepTable hk' hl' hu' hv' ht
  unfold representsCore
  let m (i:Sample):=(by
      letI:=ht i
      letI:=Fintype.ofFinite (al (r (s (t i))))
      exact (u (s (t i))).table (v (t i)) :
        Matrix (al (r (s (t i)))×Arch (ak (r (s (t i)))).K)
          (al (r (s (t i)))×Arch (ak (r (s (t i)))).K) ℤ)
  let w (i:Sample):(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K :=
    ⟨⟨⟨(),ak (r (s (t i)))⟩,al (r (s (t i)))⟩,u (s (t i))⟩
  refine zf (j:=t.stage) (tr_readProp _ _ _ _ (models_assumeProof RepEntry (fun ρ=>Finite ρ.1.1.1.2) _ _ _
    (fun i=>⟨⟨w i,m i⟩,v (t i)⟩) ht ?_)) ?_
  · refine models_push ((ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K) ×
        Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ)
        (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) z.mat _ A
        (fun i=>⟨w i,m i⟩) (fun i=>v (t i)) ?_ hv'
    refine models_push ((ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K)
      (fun ρ=>Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ) z.intGrid _ (z.table A) w m ?_ hm
    exact zm (zm (zm zk hk') hl') hu'
  intro i
  letI:=ht i
  letI:=Fintype.ofFinite (al (r (s (t i))))
  exact Kit.table_coord (u (s (t i))) (v (t i))
set_option maxHeartbeats 950000 in
lemma table_one:z.table 1=1:=by
  refine zc fun j=>zx z.k (zs StationField) fun ak hk=>zx z.L (zs Type) fun al hl =>
    zd z.kit (NF.rep_kits hk) fun r u hu =>
    zp z.finite.out (rep_finite (hl.reidx r)) fun t ht=>zb ?_
  have hk':=(hk.reidx r).reidx t
  have hl':=(hl.reidx r).reidx t
  have hi:=rep_prod hl' (NF.rep_arch hk')
  refine zf (ze (z.rankRepTable (A:=1) hk' hl' (hu.reidx t) (NF.rep_matrixOne hk' hl') ht)
    (by exact zr (zm zk hi))) ?_
  intro i
  letI:=ht i
  letI:=Fintype.ofFinite (al (r (t i)))
  refine (Kit.table_one (L:=al (r (t i))) (u (t i))).trans ?_
  exact congrArg (fun d => @One.one _ (@Matrix.one _ ℤ d _ _)) (Subsingleton.elim _ _)
set_option maxHeartbeats 950000 in
lemma table_natMat (d:(fixed ℕ)):z.table (z.natMat d)=d•(1:z.intGrid):=by
  refine zc fun j=>zx z.k (zs StationField) fun ak hk=>zx z.L (zs Type) fun al hl =>
    zx d (zs ℕ) fun a h=>zd z.kit (NF.rep_kits hk) fun r u hu =>
    zp z.finite.out (rep_finite (hl.reidx r)) fun t ht=>zb ?_
  have hk':=(hk.reidx r).reidx t
  have hl':=(hl.reidx r).reidx t
  have hd:=(h.reidx r).reidx t
  have hi:=rep_prod hl' (NF.rep_arch hk')
  refine zf (ze (z.rankRepTable (A:=z.natMat d) hk' hl' (hu.reidx t)
    (NF.rep_matrixSMul hk' hl' hl' (NF.rep_nn hk' hd) (NF.rep_matrixOne hk' hl')) ht)
    (by exact zr (zm (zm (zm zk hi) hd) (by exact zr (zm zk hi))))) ?_
  intro i
  letI:=ht i
  letI:=Fintype.ofFinite (al (r (t i)))
  refine (Kit.table_nat (L:=al (r (t i))) (m:=a (r (t i))) (u (t i))).trans ?_
  apply congrArg (fun x=>a (r (t i))•x)
  exact congrArg (fun d => @One.one _ (@Matrix.one _ ℤ d _ _)) (Subsingleton.elim _ _)
end Params
namespace GridMotor
variable {z:Chassis} (g:GridMotor z)
lemma legal_slide:Legal g.slide:=by
  unfold slide
  exact fun I=>plot_fun fun J r x hx=>Plot.app (g.legal_strut J)
    (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×ℕ)×Matrix ρ.1.2 ρ.1.2 ℤ)
      (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ=>ρ.1.2•ρ.2)
      (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×ℕ)
        (fun ρ=>Matrix ρ.1.2 ρ.1.2 ℤ) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type)
          (fun _=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun _=>Type)
            (fixed Type) Transfer.Prog.empty z.coords) J) hx) (legal_auto (1:z.intGrid) J)))
lemma strut_table {A} (ha:z.OK A):g.strut (z.table A)=z.track A :=
  g.strut_track (z.rankRepresents ha)
lemma slide_track (d:(fixed ℕ)):g.slide d=z.track (z.natMat d):=by
  rw [← g.strut_table (z.ok_natMat d),z.table_natMat]
  rfl
end GridMotor
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Tilt (G:Scale) where
  b:(fixed ℕ)
  mod:G.Mod b
  one:1≤b
namespace Tilt
variable (t:Tilt G)
def m:=t.b+t.b*t.b
abbrev Row:=HFin t.m
abbrev Col:=HFin (2*t.m)
def B:G.R:=G.res t.b
def M:G.R:=G.res t.m
lemma mod_m:G.Mod t.m:=by
  unfold m;rw [hnatCast_add,hnatCast_mul];exact t.mod.add (t.mod.mul t.mod)
instance:G.Small (HFin t.b):=Scale.small_hFin t.mod
instance:G.Small t.Row:=Scale.small_hFin t.mod_m
instance:G.Small t.Col:=Scale.small_hFin (by
  rw [hnatCast_mul,hnatCast_ofNat]
  exact Scale.Mod.mul (Grow.twoBound _) t.mod_m)
lemma B_pos:0<t.B:=by
  have h:=(hnatCast_le (α:=ℝ)).mpr t.one
  rw [hnatCast_one] at h
  exact zero_lt_one.trans_le (by
    simpa only [B,Scale.res_one] using (Scale.res_le_iff G.mod_one t.mod).mpr (AlmostLE.of_le h))
lemma MB:t.M=t.B+t.B*t.B:=by
  unfold M B m
  rw [hnatCast_add,hnatCast_mul,Scale.res_add t.mod (t.mod.mul t.mod),Scale.res_mul t.mod t.mod]
lemma M_pos:0<t.M:=by rw [t.MB];exact add_pos t.B_pos (mul_pos t.B_pos t.B_pos)
end Tilt
lemma hvalMap {n:fixed ℕ}:Legal (@hval n) :=
  legal_fun fun P _ hx=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty P) (legal_auto n P)) hx)
set_option maxHeartbeats 850000 in
lemma cone (t:Tilt G)
    (r:(fixed ℕ)→(fixed ℕ)→G.R) (hr:Legal r)
    (D e:G.R) (he:0≤e)
    (lo:∀ i j,0≤r i j)
    (cap:∀ j,r t.m j≤r t.m (2*t.m))
    (inc:∀ i<t.m, ∀ j,0≤r (i+1) j - r i j∧r (i+1) j - r i j≤D)
    (step:∀ i<t.m, ∀ j<2*t.m,
      D/2 - e+(r (i+1) j - r i j)/2 ≤
        (r (i+1) (j+1) - r i (j+1))+(r (i+1) (j+1) - r (i+1) j)) :
    t.M*(D - 2*e) - 4*t.B*D≤r t.m (2*t.m):=by
  let R (i:(fixed ℕ)):=Scale.sum (fun j:HFin t.b=>r (t.b+i) (2*i+hval j))
  have L (a c:fixed ℕ):Legal (fun j:HFin t.b=>r a (c+hval j)) :=
    legal_fun fun P _ h=>(hr.map (legal_auto a P)).app
      (Lift.plot_map₂ (· + ·) (legal_auto c P) (hvalMap.map h))
  have lR:Legal R:=by
    refine legal_fun fun P _ hi=>(((Scale.legal_sum P).app (legal_auto (HFin t.b) P)).app (plot_proof _)).app ?_
    refine plot_fun fun Q f _ hj => ?_
    have u:=hi.reindex f
    exact (hr.map (Lift.plot_map₂ (· + ·) (legal_auto t.b Q) u)).app
      (Lift.plot_map₂ (· + ·) (Lift.plot_map₂ (· * ·) (legal_auto (2:fixed ℕ) Q) u)
        (hvalMap.map hj))
  let c:=t.B*(D - 2*e) - 3*D
  have drift (i) (hi:i<t.b*t.b):c≤R (i+1) - R i:=by
    have u:t.b+i<t.m:=by exact add_lt_add_right hi _
    let v (j:(fixed ℕ)):=r (t.b+i+1) (2*i+j) - r (t.b+i) (2*i+j)
    let w (j:(fixed ℕ)):=v j*3/2+v (j+1)
    have lv:Legal v:=by
      refine legal_fun fun P _ h => ?_
      have k:=Lift.plot_map₂ (· + ·) (legal_auto (2*i) P) h
      exact (Scale.legal_sub.map ((hr.map (legal_auto (t.b+i+1) P)).app k)).app
        ((hr.map (legal_auto (t.b+i) P)).app k)
    have lw:Legal w:=by
      refine legal_fun fun P _ h => ?_
      exact (Scale.legal_add.map ((Scale.legal_div_const (2:G.R)).map
        ((Scale.legal_mul.map (lv.map h)).app (legal_auto (3:G.R) P)))).app
        (lv.map (Lift.plot_map₂ (· + ·) h (legal_auto (1:fixed ℕ) P)))
    have vb (j):0≤v j∧v j≤D:=inc _ u _
    have wb:w t.b - w 0≤3*D:=by
      unfold w
      have hd:=(vb 0).1.trans (vb 0).2
      have q:v t.b*3/2≤D*2:=by
        rw [div_le_iff₀ (by norm_num)]
        refine (mul_le_mul_of_nonneg_right (vb t.b).2 (by norm_num)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by norm_num) hd
      exact (sub_le_self _ (add_nonneg
        (div_nonneg (mul_nonneg (vb 0).1 (by norm_num)) (by norm_num)) (vb (0+1)).1)).trans
        ((add_le_add q (vb (t.b+1)).2).trans (le_of_eq (by ring)))
    have o:t.B=G.res (hcard (HFin t.b)):=by rw [hcard_hFin];rfl
    suffices t.B*(D - 2*e)≤R (i+1) - R i+(w t.b - w 0) by
      unfold c
      (linarith only [wb,this])
    rw [o, ← lw.sum_step]
    unfold R
    have a:=L (t.b+(i+1)) (2*(i+1))
    have b:=L (t.b+i) (2*i)
    have d:Legal (fun j:HFin t.b=>w (hval j+1) - w (hval j)) :=
      legal_fun fun P _ h=>(Scale.legal_sub.map (lw.map
        (Lift.plot_map₂ (· + ·) (hvalMap.map h) (legal_auto (1:fixed ℕ) P)))).app
        (lw.map (hvalMap.map h))
    rw [← Scale.sum_const,← Scale.sum_sub a b,← Scale.sum_add (legal_bin Scale.legal_sub a b) d]
    apply Scale.sum_mono (legalK _) (legal_bin Scale.legal_add (legal_bin Scale.legal_sub a b) d)
    intro j
    have zj:2*i+hval j+1<2*t.m:=by
      unfold Tilt.m
      (suffices q7:∀ (i capture:ℕ),i<capture*capture → ∀ (j:Fin capture), ↑2*i + ↑j+1 < ↑2*(capture+capture*capture) by exact (zc (fun w0=>(zx (i) (zs (ℕ)) (fun w1 w2=>(zx (t.1) (zs (ℕ)) (fun w3 w4=>(zp (hi) (plt w2 (pm w4 w4)) (fun w5 w6=>(zd (j) (rep_hfin (w4.reidx w5)) (fun w7 w8 w9=>(zb (zf (plt (pa (pa (pm (zs (↑2)) ((w2.reidx w5).reidx w7)) (rep_hval ((w4.reidx w5).reidx w7) w9)) (zs (1))) (pm (zs (↑2)) (pa ((w4.reidx w5).reidx w7) (pm ((w4.reidx w5).reidx w7) ((w4.reidx w5).reidx w7))))) (fun w10=>(@q7 ((fun i=>w1 (w5.run i)) (w7.run w10)) ((fun i=>w3 (w5.run i)) (w7.run w10)) (w6 (w7.run w10)) (w8 w10))))))))))))))));intro i capture hi j
      norm_num;omega
    have yj:2*i+hval j<2*t.m:=by (suffices q7:∀ (i capture:ℕ) (j:Fin capture) (capture_1:ℕ), ↑2*i + ↑j+1 < ↑2*capture_1 → ↑2*i + ↑j < ↑2*capture_1 by exact (zc (fun w0=>(zx (i) (zs (ℕ)) (fun w1 w2=>(zx (t.1) (zs (ℕ)) (fun w3 w4=>(zd (j) (rep_hfin w4) (fun w5 w6 w7=>(zx (t.m) (zs (ℕ)) (fun w8 w9=>(zp (zj) (plt (pa (pa (pm (zs (↑2)) (w2.reidx w5)) (rep_hval (w4.reidx w5) w7)) (zs (1))) (pm (zs (↑2)) w9)) (fun w10 w11=>(zb (zf (plt (pa (pm (zs (↑2)) ((w2.reidx w5).reidx w10)) (rep_hval ((w4.reidx w5).reidx w10) (w7.reidx w10))) (pm (zs (↑2)) (w9.reidx w10))) (fun w12=>(@q7 ((fun i=>w1 (w5.run i)) (w10.run w12)) ((fun i=>w3 (w5.run i)) (w10.run w12)) (w6 (w10.run w12)) (w8 (w10.run w12)) (w11 w12))))))))))))))))));intro i capture j capture zj;omega
    unfold w v
    rw [← add_assoc t.b,show 2*(i+1)+hval j=2*i+hval j+1+1 by ring]
    simp only [← add_assoc]
    (linarith only [step (t.b+i) u (2*i+hval j) yj,step (t.b+i) u (2*i+hval j+1) zj])
  have:=Scale.small_hFin (show G.Mod (↑(t.b*t.b)) by
    rw [hnatCast_mul];exact t.mod.mul t.mod)
  have o:t.B*t.B=G.res (hcard (HFin (t.b*t.b))):=by
    rw [hcard_hFin]
    unfold Tilt.B
    rw [hnatCast_mul,Scale.res_mul t.mod t.mod]
  have diag:t.B*t.B*c≤R (t.b*t.b) - R 0:=by
    rw [o, ← lR.sum_step]
    rw [← Scale.sum_const]
    apply Scale.sum_mono (legalK _)
      (legal_fun fun P _ h=>(Scale.legal_sub.map (lR.map
        (Lift.plot_map₂ (· + ·) (hvalMap.map h) (legal_auto (1:fixed ℕ) P)))).app
        (lR.map (hvalMap.map h)))
    intro i
    exact drift (hval i) (by (suffices q7:∀ (capture:ℕ) (i:Fin (capture*capture)), ↑i<capture*capture by exact (zc (fun w0=>(zx (t.1) (zs (ℕ)) (fun w1 w2=>(zd (i) (rep_hfin (pm w2 w2)) (fun w3 w4 w5=>(zb (zf (plt (rep_hval (pm (w2.reidx w3) (w2.reidx w3)) w5) (pm (w2.reidx w3) (w2.reidx w3))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro capture i;exact i.isLt)
  have low:t.B*t.B*c≤t.B*r t.m (2*t.m):=by
    apply diag.trans
    rw [show t.B=G.res (hcard (HFin t.b)) by rw [hcard_hFin];rfl]
    unfold R
    have a:=L (t.b+(t.b*t.b)) (2*(t.b*t.b))
    have b:=L (t.b+0) (2*0)
    rw [← Scale.sum_const,← Scale.sum_sub a b]
    apply Scale.sum_mono (legal_bin Scale.legal_sub a b) (legalK _)
    intro j
    exact sub_le_self _ (lo ..) |>.trans (cap _)
  rw [t.MB]
  have h:=(mul_le_mul_iff_right₀ t.B_pos).mp
    ((mul_assoc t.B t.B c) ▸ low)
  unfold c at h
  nlinarith only [h,mul_nonneg t.B_pos.le he]
end Dither
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.Grid
variable [D.Strict] {X:TowerFam M} {x:Tower N} {R:X.Lats} {R':x.Lat}
variable (G:S.Grid R R')
variable {a b c d:ℝ} {L K A B:X.Lats} {L' K' A' B':x.Lat}
lemma full_exists (l:G.Join L L') (k:G.Join K K') :
    ∃ m:P.Link (L.window K) (L'.window K'),
      ∀ᶠ a in atBot,m.map (G.half a k) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _:=by
  obtain ⟨d,hd⟩:=l.1.1
  have d':=l.le (G.mark d) hd
  obtain ⟨m,hm⟩:=(G.half d k).over_mono (L.peek K (R.down d) K) _
    (hd.mono fun _ e=>Lat.peek_inj e) (Lat.peek_inj d') (by
      rw [Lat.peek_range d']
      change _=L'.rigid.cut _ _
      rw [← l.2, ← G.half_cut]
      exact Link.cut_congr' _ (hd.mono fun _ e=>Lat.peek_range e))
  use m
  filter_upwards [eventually_le_atBot d] with a ha
  rw [← Lat.peek_comp d' le_rfl (R'.down_anti ha) le_rfl, ← hm,
      ← G.half_peek k k ha (.of_forall fun _=>le_rfl), ← Link.map_comp]
  exact Link.map_congr' _ _ (hd.mono fun i e =>
    (Lat.peek_comp e le_rfl ((R i).down_anti ha) le_rfl).symm)
def full (l:G.Join L L') (k:G.Join K K') :
    P.Link (L.window K) (L'.window K') :=
  (G.full_exists l k).choose
lemma full_incl (l:G.Join L L') (k:G.Join K K') :
    ∀ᶠ a in atBot,(G.full l k).map (G.half a k) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _ :=
  (G.full_exists l k).choose_spec
lemma full_half (a:ℝ) (k:G.Join K K') :
    G.full (G.mark a) k=G.half a k:=by
  obtain ⟨c,h,hc⟩:=((G.full_incl (G.mark a) k).and (eventually_le_atBot a)).exists
  symm
  apply (G.half c k).ext_mono (TowerFam.Lats.peek _ _ _ _)
  · rw [h]
    exact Lat.peek_inj (R'.down_anti hc)
  · rw [h,G.half_peek k k hc (.of_forall fun _=>le_rfl)]
lemma full_resonant (l:G.Join L L') (k:G.Join K K')
    (p:G.Join A A') (q:G.Join B B') (t:ℝ)
    (u:∀ᶠ i in s.filter,(L i).down t≤A i)
    (v:∀ᶠ i in s.filter,(K i).down t≤B i) :
    S.Resonant (G.full l k) (G.full p q) t:=by
  obtain ⟨a,ea,ha⟩:=((G.full_incl l k).and l.1.upper).exists
  obtain ⟨c,ec,hc,h⟩:=((G.full_incl p q).and
    (p.1.upper.and (eventually_le_atBot (a+t)))).exists
  have sq:=S.square (G.full l k) (G.full p q) (G.half a k) (G.half c q) t
    (fun _=>Lat.peekShift t _ _ _ _) (fun _=>Lat.peekShift t _ _ _ _)
    (fun _=>Lat.semi_peekShift ..) (fun _=>Lat.semi_peekShift ..)
    (f:=TowerFam.Lats.peek _ _ _ _) (g:=TowerFam.Lats.peek _ _ _ _) (by
      filter_upwards [ha,hc,u,v] with i hi hj hu hv z
      exact Lat.shift_square hi le_rfl hj le_rfl t hu hv ((R i).down_down_le h) hv z)
  rw [ea,ec] at sq
  intro z
  have j:=p.le (G.mark c) hc
  have w:=(k.down t).le q v
  apply Lat.peek_inj j
  rw [← sq,G.half_resonant k q t h v]
  exact Lat.shift_square (l.le (G.mark a) ha) le_rfl j le_rfl t
    ((l.down t).le p u) w (R'.down_down_le h) w z
lemma full_peek (l:G.Join L L') (k:G.Join K K')
    (p:G.Join A A') (q:G.Join B B')
    (u:∀ᶠ i in s.filter,L i≤A i) (v:∀ᶠ i in s.filter,K i≤B i) :
    (G.full l k).map (G.full p q) (TowerFam.Lats.peek _ _ _ _)=Lat.peek _ _ _ _ :=
  (resonant_zero_iff u v (l.le p u) (k.le q v)).mp
    (G.full_resonant l k p q 0 (by simpa) (by simpa))
private lemma full_cut_of_le (l:G.Join L L') (k:G.Join K K')
    (h:∀ᶠ i in s.filter,K i≤L i)
    (U:∀ i,(X i).Rigid) :
    (G.full l k).cut (fun i=>(U i).cut _ _)=(G.pass U).cut _ _:=by
  obtain ⟨a,e,ha⟩:=((G.full_incl l k).and l.1.upper).exists
  rw [← (G.pass U).cut_left (k.le l h) (l.le (G.mark a) ha), ← Lat.peek_eq,
      ← e, ← G.half_cut a k, ← Link.cut_comap]
  apply Link.cut_congr'
  filter_upwards [h,ha] with i hi hj
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq hj le_rfl,(U i).cut_left hi]
lemma full_cut (l:G.Join L L') (k:G.Join K K') (U:∀ i,(X i).Rigid) :
    (G.full l k).cut (fun i=>(U i).cut _ _)=(G.pass U).cut _ _:=by
  obtain ⟨b,h,v⟩:=(l.1.lower.and k.1.lower).exists
  rw [← (G.pass U).cut_right ((G.mark b).le k v), ← Lat.peek_eq,
      ← G.full_peek l (G.mark b) l k (.of_forall fun _=>le_rfl) v,
      ← G.full_cut_of_le l (G.mark b) h, ← Link.cut_map]
  apply Link.cut_congr'
  filter_upwards [v] with i hi
  unfold TowerFam.Lats.peek
  erw [Lat.peek_eq le_rfl hi,(U i).cut_right]
def link:S.TLink X x where
  root:=R
  Join:=G.Join
  domain:=G.domain
  mono:=Join.le
  slide:=Join.down
  sub:=G.sub
  window:=G.full
  window_cut_lat {_ _ _ _ A _} l k h:=by
    have e:=G.full_cut l k (fun i=>(A i).rigid)
    rw [h.2] at e
    exact e
  window_cut_sub l k U:=G.full_cut l k (fun i=>(U i).rigid)
  resonant:=G.full_resonant
end StagePortal.Swing.Grid
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Sub
variable (A B:V.Sub)
lemma lift_flag (f:V.Sub→G.R) (l:Legal f:=by assumption) :
    A.flag.lift f=f A - f ⊥ := by
  have h:=Piece.integral_pulse 0 1 G.mod_zero G.mod_one (f A - f ⊥)
  simp at h
  rw [← h,Flag.lift_layer _ _ l]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [Flag.density_val,Piece.pulse_val,cut_flag,Flag.cut_zero]
  rcases lt_or_ge 1 t with k|k
  · simp [k,k.not_ge,(zero_lt_one.trans k).not_ge]
  rcases le_or_gt t 0 with q|q
  · simp [k,k.not_gt,q,q.not_gt]
  · simp [k,k.not_gt,q,q.not_ge]
lemma moment_flag:A.flag.moment B=(B⊓A).dim:=by
  have l:Legal (fun x:V.Sub=>(B⊓x).dim):=legal_fun fun P _ h =>
    ((Sub.legal_dim P).app (legal_auto V P)).app
      ((((Sub.legal_inf P).app (legal_auto V P)).app (legal_auto B P)).app h)
  rw [Flag.moment,lift_flag A _ l]
  simp
lemma tr_flag:A.flag.tr=A.dim:=by rw [← Flag.moment_top,moment_flag,top_inf_eq]
lemma pair_flag (X:V.Flag):A.flag.pair X=X.moment A:=by
  rw [Flag.pair,lift_flag A X.moment ((Flag.legal_moment.app (legal_auto V)).app (legal_auto X)),
    Flag.moment_bot,sub_zero]
lemma d₁_flag_zero:A.flag.d₁ 0=A.dim:=by
  have e:=(Sub.flag_le_flag.mpr (show ⊥ ≤ A from bot_le))
  rw [flag_bot] at e
  rw [Flag.d₁_comm,Flag.d₁_of_le e,tr_flag]
  simp
end Sub
namespace Bins
variable (g:Bins G) (X Y:V.Flag) (A:V.Sub)
lemma incidence :
    |g.ht*ravg (fun p=>Scale.sum (fun i=>((g.part p X i).lo⊓A).dim)) -
      ((g.trim X).moment A - G.res g.a*A.dim)| ≤ g.err*A.dim:=by
  simpa only [Sub.moment_flag,Sub.tr_flag,Sub.pair_flag,Sub.d₁_flag_zero]
    using g.moments A.flag X
lemma lo_volume :
    |g.ht*ravg (fun p=>Scale.sum (fun i=>(g.part p X i).lo.dim)) -
      ((g.trim X).tr - G.res g.a*V.dim)| ≤ g.err*V.dim:=by
  simpa using g.incidence X ⊤
private lemma lower_inf (p i) :
    (g.part p (X⊓Y) i).lo=(g.part p X i).lo⊓(g.part p Y i).lo:=by
  change g.post p _ (hval i+1)=g.post p X _⊓g.post p Y _
  simp only [post_succ]
  split
  · rfl
  · simp
lemma lo_leak :
    g.ht*ravg (fun p=>Scale.sum (fun i =>
      (g.part p X i).lo.leak (g.part p Y i).lo)) ≤
      X.over Y+2*g.err*V.dim:=by
  let q (Z:V.Flag) :=
    g.ht*ravg (fun p=>Scale.sum (fun i=>(g.part p Z i).lo.dim))
  apply le_trans (b:=q X - q (X⊓Y))
  · have ld (Z:V.Flag):Legal (fun p i=>(g.part p Z i).lo.dim):=by
      refine legal_fun fun _ _ hp=>plot_fun fun I r _ hi => ?_
      have va:=legal_auto V I
      exact ((Sub.legal_dim I).app va).app (((Sector.legal_lo I).app va).app
        (((((g.legal_part I).app va).app (hp.reindex r)).app (legal_auto Z I)).app hi))
    apply le_of_eq
    unfold q
    letI:Testable g.Shift:=Scale.Small.testable G _
    rw [← mul_sub,← ravg_sub (g.sumRows (ld X)) (g.sumRows (ld (X⊓Y)))]
    apply congrArg (g.ht * ·)
    apply congrArg ravg
    funext p
    rw [← Scale.sum_sub ((ld X).app (legal_auto p)) ((ld (X⊓Y)).app (legal_auto p))]
    apply congrArg Scale.sum
    funext i
    rw [lower_inf]
    rfl
  have h:(g.trim X).tr - (g.trim (X⊓Y)).tr≤X.over Y:=by
    let s:=stageOf X Y
    have u:=Stage.Eval.x s
    have v:=Stage.Eval.y s
    refine s.finish (Stage.le ((u.clamp _ _ g.ma g.mb).tr.sub
      ((u.inf v).clamp _ _ g.ma g.mb).tr) (u.over v)) ?_
    intro x y _ _
    grind
  unfold q
  linarith only [h,(abs_le.mp (g.lo_volume X)).2,(abs_le.mp (g.lo_volume (X⊓Y))).1]
lemma hi_leak :
    g.ht*ravg (fun p=>Scale.sum (fun i =>
      (g.part p X i).hi.leak (g.part p Y i).hi)) ≤
      X.over Y+2*g.err*V.dim:=by
  apply le_trans _ (g.lo_leak X Y)
  apply le_of_eq
  apply congrArg (g.ht * ·)
  apply congrArg ravg
  funext p
  let f j:=((g.slices p X).U j).leak ((g.slices p Y).U j)
  have h:f (g.n+1) - f 0=0:=by simp [f,Slices.stop,Slices.start]
  have lf:Legal f:=legal_fun fun I _ e =>
    (((Sub.legal_leak I).app (legal_auto V I)).app
      ((g.slices p X).leg.map e)).app ((g.slices p Y).leg.map e)
  have lo:Legal (fun i:g.Row=>f (hval i+1)):=legal_fun fun I _ e =>
    lf.map (Lift.plot_map₂ (· + ·) (legal_hval.map e) (legal_auto (1:fixed ℕ) I))
  have hi:Legal (fun i:g.Row=>f (hval i)) :=
    legal_fun fun _ _ e=>lf.map (legal_hval.map e)
  have e:=lf.sum_step (g.n+1)
  rw [Scale.sum_sub lo hi,h] at e
  exact (sub_eq_zero.mp e).symm
end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open OAI.NumberTheory.RankCircuits.Flow (Ctx Ports Read Test)
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def crate (k d:ℕ):P.Lattice :=
  (OAI.NumberTheory.RankCircuits.WPrism.move (P.pp^k) P.O)⊔(OAI.NumberTheory.RankCircuits.WPrism.move (P.uu^d) P.O)
lemma crate_O (k d):P.crate k d≤P.O :=
  sup_le (pp_le ..) (uu_le ..)
lemma crate_ι {k d} {x:P.T} :
    P.ι x∈P.crate k d↔x∈(⟨k,d⟩:P.Pane).slab:=by
  simp only [crate,Submodule.mem_sup,mem_shift,pp_pow,uu_pow,mem_O,Pane.slab,mem_box]
  constructor
  · rintro ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,e⟩
    exact ⟨y,z,P.inject (by rw [map_add,map_mul,map_mul,e])⟩
  · rintro ⟨y,z,rfl⟩
    exact ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,by rw [map_add,map_mul,map_mul]⟩
variable {L:Type}
abbrev Rack (L:Type):=Submodule P.T (L→P.F)
def push:(L→P.T) →ₗ[P.T] (L→P.F) :=
  LinearMap.piMap fun _=>P.incl
def trace (X:P.Rack L):Plane P L:=X.comap P.push
lemma push_range:(P.push (L:=L)).range=lanes L P.O:=by
  ext x
  rw [mem_lanes]
  exact ⟨fun ⟨y,e⟩ i=>e ▸ P.ι_O _,fun h =>
    by choose y hy using h;exact ⟨y,funext hy⟩⟩
lemma rix_trace (X:P.Rack L):rix (P.trace X) ⊤ = rix X (lanes L P.O):=by
  rw [trace,rix_comap,Submodule.map_top,push_range]
lemma trace_crate (D:P.Pane):P.trace (lanes L (P.crate D.k D.d))=D.plinth L:=by
  ext x
  rw [trace,Submodule.mem_comap,mem_lanes,Pane.plinth,mem_lanes]
  exact forall_congr' (fun _=>P.crate_ι)
open Module
lemma rix_crate (k d):rix (P.crate k d) P.O=P.q^(k*d*finrank ℚ K):=by
  have:=P.rix_trace (lanes Unit (P.crate k d))
  rw [rix_lanes,Nat.card_unique,pow_one,P.trace_crate ⟨k,d⟩] at this
  rw [← this, ← rix_flat (RingOfIntegers.basis K),Pane.flat_plinth,flat_top,
    Pane.rix_floor,finrank_eq_nat_card_basis (integralBasis K),
    Nat.card_prod,Nat.card_unique,one_mul]
lemma crate_link (k d):Linked (P.crate k d) P.O :=
  linked_of_le (P.crate_O ..) (by rw [rix_crate];exact pow_ne_zero _ P.q_ne)
lemma length_crate (k d):P.len (P.crate k d) P.O=k*d*finrank ℚ K*P.μ:=by
  rw [P.len_pow (P.rix_crate ..)]
  push_cast
  rfl
lemma Linked.lanes {R:Type} [CommRing R] {M:Type} [AddCommGroup M] [Module R M]
    {X Y:Submodule R M} (h:Linked X Y) (L:Type) [Finite L] :
    Linked (lanes L X) (lanes L Y):=by
  simp only [Linked,rix_lanes];exact ⟨pow_ne_zero _ h.1,pow_ne_zero _ h.2⟩
end OAI.NumberTheory.RankCircuits.WPrism
end
