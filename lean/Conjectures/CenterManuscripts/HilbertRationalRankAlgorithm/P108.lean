import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P107
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Growth
variable {p:(NSA.fixed Stage)}
namespace Cube
variable (a:Cube p V)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def N (_a:Cube p V):=pop p G
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma width_bound (p:(NSA.fixed Stage)) (i:Color) :
  0<=(width p i:(NSA.fixed ℝ))/\(width p i:(NSA.fixed ℝ))<=(Nbar p)^140:=by
 (refine (ask (ad (ad start p) i) _).use ?_;rintro ⟨⟨_,p⟩,i⟩)
 exact ⟨by positivity,by rw[← p.cast_spec];exact_mod_cast p.full_hi i⟩
include a in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mod_width (i:Color):G.Mod (width p i):=by
 exact Scale.Mod.of_between (a.mod_n.pow 140) (width_bound p i).1 (width_bound p i).2
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma stage_pos (p:(NSA.fixed Stage)):0<(Nbar p):=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact p.N_pos
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma size:(Much 2 1 a.N)/\0<a.N:=by
 unfold N pop
 have hm:Much 2 1 (G.res (Nbar p)):=by
  intro h
  apply a.big
  have v : |Nbar p - (G.res (Nbar p)).val| <= |(1:Hy ℝ)| :=
   (show Much G.v (Nbar p - (G.res (Nbar p)).val) 1 from Scale.res_approx a.mod_n).abs_lt.le
  have d:Grow 2 (Nbar p - (G.res (Nbar p)).val) 1:=Grow.of_abs_le v
  have e:Grow 2 (G.res (Nbar p)).val 1:=h
  simpa only [sub_add_cancel] using d.add e
 have h:(1:G.R)<=G.res (Nbar p):=by
  rw [←G.res_one,Scale.res_le_iff G.mod_one a.mod_n]
  exact AlmostLE.of_le (a.big.le_one (stage_pos p))
 exact ⟨hm,zero_lt_one.trans_le h⟩
lemma nBound (k:ℕ):(2:G.R)^k<=a.N :=
 (a.size.1.lt_of_mod ((Grow.twoBound _).powOne k) a.size.2.le).le
lemma nOne:1<=a.N:=a.size.1.le_one a.size.2
lemma nHigh:3<=a.N:=(by norm_num:(3:G.R)<=2^2).trans (a.nBound 2)
lemma cost (m n:ℕ) (h:m+1<=n) :
  a.N^m*(a.signal/a.N^n)<=a.signal/a.N:=by
 rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos a.size.2 _) a.size.2,
  mul_comm (a.N^m),mul_assoc,←pow_succ]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.nOne h) a.signal_pos.le
lemma sig_decay {m n:ℕ} (h:m<=n) :
  a.signal/a.N^n<=a.signal/a.N^m :=
 div_le_div_of_nonneg_left a.signal_pos.le (pow_pos a.size.2 _) (pow_le_pow_right₀ a.nOne h)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma size_width (i:Color):G.res (width p i)<=a.N^141:=by
 refine le_trans ?_ (pow_le_pow_right₀ a.nOne (by decide:140<=141))
 unfold N pop
 rw [← Scale.res_pow a.mod_n]
 exact (Scale.res_le_iff (a.mod_width i) (a.mod_n.pow 140)).mpr
  (AlmostLE.of_le (width_bound p i).2)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def δ:=a.signal/a.N
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma δ_pos:0<a.δ:=div_pos a.signal_pos a.size.2
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma sends_all (s:Scene p) (i) :
  (a.edge s i).image (a.store s)<=a.store (s.push i 1):=by
 by_cases h:s.Pending i
 · exact a.sends s i h
 · rw[s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma short_all (s:Scene p) (i) :
   (a.store (s.push i 1)).dim - ((a.edge s i).image (a.store s)).dim<=a.signal/a.N^200:=by
 by_cases h:s.Pending i
 · exact a.short s i h
 · rw [s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image,sub_self]
   exact div_nonneg a.signal_pos.le (pow_pos a.size.2 _).le
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma square_all (s:Scene p) (i j) (ne:i≠j) :
   (a.edge (s.push i 1) j).comp (a.edge s i)=(a.edge (s.push j 1) i).comp (a.edge s j):=by
 by_cases hi:s.Pending i
 · by_cases hj:s.Pending j
   · exact a.square _ _ _ ne hi hj
   rw [a.fixed _ _ (mt (s.push_pending _ _ _ (Ne.symm ne)).mp hj),a.fixed _ _ hj,
    s.push_fixed j _ hj,Hom.id_comp,Hom.comp_id]
 · rw [a.fixed _ _ (mt (s.push_pending _ _ _ ne).mp hi),a.fixed _ _ hi,
    s.push_fixed i _ hi,Hom.id_comp,Hom.comp_id]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private lemma legalScene:Legal (@Scene.push p):=by
 unfold Scene.push
 exact legal_fun λ _ _ h=>plot_fun λ _ e _ hi=>plot_fun λJ g _ hk =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ J) ((h.reindex e).reindex g)) (hi.reindex g)) hk)
private lemma legalWidth:Legal (width p):=by
 unfold width
 exact legal_fun λJ _ h =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) h)
private lemma legalStages (s:Scene p) (i:Color) :
  Legal (λk=>a.store (s.push i k)) :=
 legal_fun λ _ _ h=>a.legal_store.map
  ((((legalScene (p:=p)).app (legal_auto s)).app (legal_auto i)).map h)
private lemma legalEdges (s:Scene p) (i j:Color) :
  Legal (λk=>a.edge (s.push i k) j) :=
 legal_fun λJ _ h=>Plot.app (a.legal_edge.map
  ((((legalScene (p:=p)).app (legal_auto s)).app (legal_auto i)).map h)) (legal_auto j J)
def ride (s:Scene p) (i:Color):(HX.Hom V V) :=
 Hom.advance (width p i) (a.mod_width i) (λk=>a.edge (s.push i k) i)
  (a.legalEdges s i i) (width p i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
lemma legal_ride:Legal a.ride:=by
 unfold ride
 refine legal_fun λ _ s hs=>plot_fun λJ e i hi => ?_
 have hw:=(legalWidth (p:=p)).map hi
 have he:Plot (λj k=>a.edge ((s (e j)).push (i j) k) (i j)) :=
  plot_fun λK r k hk=>Plot.app (a.legal_edge.map
   (Plot.app (Plot.app ((legalScene (p:=p)).map ((hs.reindex e).reindex r)) (hi.reindex r)) hk))
    (hi.reindex r)
 exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Hom.legal_advance J) (legal_auto V J)) hw) (plot_proof λj=>a.mod_width (i j)))
   he) (plot_proof λj=>a.legalEdges (s (e j)) (i j) (i j))) hw
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
lemma ride_in (s i):(a.ride s i).image (a.store s)<=a.store (s.fill i):=by
 have h:=Hom.advance_in _ (a.mod_width i) (λk=>a.edge (s.push i k) i)
  (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_:(_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue)×ℕ) (λρ=>Board ρ.1.1.1.2) (λρ=>Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue) (λρ=>ℕ) (legal_auto (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>Hue) Color (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto i J)) (λk=>a.store (s.push i k)) (λk _=>by
    simpa only [Scene.push_add] using a.sends_all (s.push i k) i) le_rfl (a.legalStages s i)
 rw[s.push_zero] at h;exact h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
lemma ride_short (s i) :
  (a.store (s.fill i)).dim - ((a.ride s i).image (a.store s)).dim<=a.δ:=by
 have h:=Hom.advance_short _ (a.mod_width i) (λk=>a.edge (s.push i k) i)
  (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_:(_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue)×ℕ) (λρ=>Board ρ.1.1.1.2) (λρ=>Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue) (λρ=>ℕ) (legal_auto (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>Hue) Color (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) i) J) a_1))) (legal_auto i J)) (λk=>a.store (s.push i k)) (λk _=>by
    simpa only [Scene.push_add] using a.sends_all (s.push i k) i)
  (a.signal/a.N^200)
  (λk _=>by simpa only [Scene.push_add] using a.short_all (s.push i k) i) (a.legalStages s i)
 rw [s.push_zero] at h
 refine h.trans ?_
 refine (mul_le_mul_of_nonneg_right (a.size_width i)
  (div_nonneg a.signal_pos.le (pow_pos a.size.2 200).le)).trans ?_
 exact a.cost 141 200 (by decide)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ride_natural (s t:Scene p) (i)
  (f:(NSA.fixed ℕ)->((HX.Hom V V)))
  (h:∀ k<width p i,(f (k+1)).comp (a.edge (s.push i k) i) =
   (a.edge (t.push i k) i).comp (f k))
  (hf:Legal f) :
  (f (width p i)).comp (a.ride s i)=(a.ride t i).comp (f 0) :=
 Hom.advance_square _ (a.mod_width i) _ (a.legalEdges s i i) _ (a.legalEdges t i i) _ h hf
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ride_edge (s i j) (ne:i≠j) :
  (a.edge (s.fill i) j).comp (a.ride s i) =
   (a.ride (s.push j 1) i).comp (a.edge s j):=by
 have h:=a.ride_natural s (s.push j 1) i (λk=>a.edge (s.push i k) j) (λk _=>by
  rw [← Scene.push_add,a.square_all _ _ _ ne,s.push_comm]) (a.legalEdges s i j)
 rw[s.push_zero] at h;exact h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ride_comm (s i j) (ne:i≠j) :
  (a.ride (s.fill i) j).comp (a.ride s i) =
   (a.ride (s.fill j) i).comp (a.ride s j):=by
 have h:=a.ride_natural s (s.fill j) i (λk=>a.ride (s.push i k) j) (λk _=>by
  rw [← Scene.push_add, <- a.ride_edge _ _ _ (Ne.symm ne)]
  unfold Scene.fill
  rw [s.push_comm])
  (legal_fun λJ _ hx=>Plot.app (a.legal_ride.map
   ((((legalScene (p:=p)).app (legal_auto s)).app (legal_auto i)).map hx)) (legal_auto j J))
 rw[s.push_zero] at h;exact h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def drop (s:Scene p) (i):=a.store s⊓(a.ride s i).ker
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma legal_drop:Legal a.drop:=by unfold drop;exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x_1 a_2=>Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (a.legal_store J_1) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1) (legal_auto V J_1)) (legal_auto V J_1)) (Plot.app (Plot.app (legal_ride a J_1) (Plot.app (Plot.asLegal a_1 J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_2))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma drop_bill (s i) :
  let loss:=(a.store s).dim - (a.store (s.fill i)).dim
  loss<=(a.drop s i).dim/\(a.drop s i).dim<=loss+a.δ:=by
 dsimp only
 unfold drop
 have h:=(a.ride s i).dim_inf_ker_add_image (a.store s)
 constructor <;>
  linarith only[h,Sub.dim_mono (a.ride_in s i),a.ride_short s i]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma drop_bound (s i):(a.drop s i).dim<=a.signal*a.N^3:=by
  calc
    _<=_:=(a.drop_bill s i).2
    _<=2*(a.signal*a.N^2)+a.δ:=by
      unfold N;linarith only [(abs_le.mp (a.rough s)).2,(abs_le.mp (a.rough (s.fill i))).1]
    _<=_:=by
      have d:a.δ<=a.signal*a.N^2 :=
        (div_le_self a.signal_pos.le a.nOne).trans
          (le_mul_of_one_le_right a.signal_pos.le (one_le_pow₀ a.nOne))
      have v:=mul_le_mul_of_nonneg_left a.nHigh
        (mul_nonneg a.signal_pos.le (pow_nonneg a.size.2.le 2))
      rw [pow_succ a.N 2, <-mul_assoc]
      linarith only[d,v]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma drop_in (s t:Scene p) (i) (f g:(HX.Hom V V))
  (in_store:f.image (a.store s)<=a.store t)
  (comm:g.comp (a.ride s i)=(a.ride t i).comp f) :
  f.image (a.drop s i)<=a.drop t i:=by
 refine le_inf ((f.image_mono (show a.drop s i<=a.store s from inf_le_left)).trans in_store) ?_
 rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,← comm,Hom.preimage_comp]
 exact (show a.drop s i<=(a.ride s i).ker from inf_le_right).trans
  (Hom.ker_le_preimage ..)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma edge_drop (s i j) (ne:i≠j) :
  (a.edge s i).image (a.drop s j)<=a.drop (s.push i 1) j :=
 a.drop_in _ _ _ _ _ (a.sends_all s i) (a.ride_edge s j i (Ne.symm ne))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ride_drop (s i j) (ne:i≠j) :
  (a.ride s i).image (a.drop s j)<=a.drop (s.fill i) j :=
 a.drop_in _ _ _ _ _ (a.ride_in s i) (a.ride_comm s j i (Ne.symm ne))
end Cube
end FW
namespace FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma packed {I:NSA.Obj.{0}} [G.Small I] (H D:V.Sub)
   (f g:I->((HX.Hom V V))) (clip:(HX.Hom V V))
   (h:∀ i,(f i).image H<=D)
   (recover:∀ i,(g i).comp (f i)=clip)
   (off:∀ i j,i≠j->(g i).comp (f j)=0)
   (hf:Legal f) :
   G.res (hcard I)*(clip.image H).dim<=D.dim:=by
 have t:=Sub.peel (hw:=by exact λI_1=>plot_fun λJ r x a=>legal_auto 0 J) (hU:=by exact λI_1=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto V J)) (Plot.app (hf J) a)) (legal_auto H J)) (hr:=by exact λI_1=>plot_fun λJ r x a=>legal_auto (Sub.dim (Hom.image clip H)) J) (λ _:I=>0) (λi=>(f i).image H)
   (λ _=>(clip.image H).dim) (λi=>by
    refine ⟨V,g i,?_,?_⟩
    · intro j ne _
      rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,off i j ne,Sub.le_iff]
      simp
    · rw [← Hom.image_comp,recover])
 rw [Scale.sum_const] at t
 exact t.trans (Sub.dim_mono (Sub.join_le (hU:=by exact λI_1=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto V J)) (Plot.app (hf J) a)) (legal_auto H J)) h))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev R:Color:=std red
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev B:Color:=std blue
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev M:Color:=std mark
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev F:Color:=std fog
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
@[simp] theorem red_blue:R≠B:=by exact λh=>(by decide:red≠blue) (std_inj.mp h)
namespace Cube
variable {p:(NSA.fixed Stage)} (a:Cube p V)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma pack_in (s:Scene p) (P:Pack a.toSkeleton s) (i) :
  (P.toss i 0).image (a.drop s B)<=a.drop s B:=by
 have hpt:=P.legal_toss
 exact a.drop_in s s B _ _ (P.keeps i)
  (a.ride_natural (hf:=hpt.app (legal_auto i)) s s B (P.toss i) (λk h=>(P.natural i k (by (revert h;refine (ask (ad (ad start k) p) _).use ?_;rintro ⟨⟨_,k⟩,p⟩ h);exact h)).symm))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private abbrev packBound (p:(NSA.fixed Stage)):(NSA.fixed ℕ):=by
 exact (Transfer.Prog.read ((_:PUnit.{1})×Geo.Stage) (λρ=>ℕ) (λρ=>ρ.2.n^130) (Transfer.Prog.push _ (λρ=>Geo.Stage) _ Transfer.Prog.empty (p)) _ (NSA.Tiny.zc (λw0=>(NSA.Tiny.zx (p) (NSA.Tiny.zs (Geo.Stage)) (λw1 w2=>(NSA.Tiny.zb (NSA.Tiny.zg (NSA.Tiny.zm NSA.Tiny.zk w2) (NSA.Tiny.zs (ℕ)))))))))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma small_pack:G.Small (HFin (packBound p)) ∧
   a.N^129<=G.res (hcard (HFin (packBound p))):=by
 have e:(((packBound p):(NSA.fixed ℕ)):(NSA.fixed ℝ))=(Nbar p)^130:=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);simp [Stage.N]
 have c:(hcard (HFin (packBound p)):(NSA.fixed ℝ))=(Nbar p)^130:=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);simp [Stage.N]
 unfold N pop
 constructor
 · apply Scale.small_hFin
   rw [e]
   (exact Grow.powOne a.mod_n 130)
 · rw [c]
   rw [Scale.res_pow a.mod_n]
   exact pow_le_pow_right₀ a.nOne (by decide)
set_option maxHeartbeats 180000 in
set_option maxRecDepth 4096 in
private lemma paidImage (s:Scene p) (P:Pack a.toSkeleton s) :
  a.N^129*(P.clip.image (a.drop s B⊓(a.edge s R).ker)).dim<=a.signal*a.N^3:=by
 let H:=a.drop s B⊓(a.edge s R).ker
 letI hpack:G.Small (HFin (packBound p)):=a.small_pack.1
 have leg:Legal (λi:HFin (packBound p)=>P.toss i 0) :=
  legal_fun λJ _ hx=>Plot.app (P.legal_toss.map hx) (legal_auto 0 J)
 have im (i:HFin (packBound p)):(P.toss i 0).image H<=a.drop s B :=
  ((P.toss i 0).image_mono (show H<=a.drop s B from inf_le_left)).trans (a.pack_in s P i)
 have h:=packed (I:=HFin (packBound p)) H (a.drop s B)
  (λi=>P.toss i 0) P.read P.clip im P.recover P.separates leg
 exact (mul_le_mul_of_nonneg_right a.small_pack.2 (Sub.dim_nonneg (P.clip.image H))).trans
  (h.trans (a.drop_bound s B))
set_option maxHeartbeats 180000 in
set_option maxRecDepth 4096 in
lemma joint_paid (s:Scene p) (P:Pack a.toSkeleton s) :
  (a.drop s B⊓(a.edge s R).ker).dim<=a.signal/a.N^120:=by
 let H:=a.drop s B⊓(a.edge s R).ker
 have h:a.N^129*(P.clip.image H).dim<=a.signal*a.N^3 :=
  a.paidImage s P
 have k:(H⊓P.clip.ker).dim<=a.signal/a.N^200:=by
  refine le_trans (Sub.dim_mono ?_) P.miss
  exact inf_le_inf (inf_le_inf inf_le_left le_rfl) le_rfl
 change H.dim<=_
 have im:(P.clip.image H).dim<=a.signal/a.N^126:=by
  apply (le_div_iff₀ (pow_pos a.size.2 _)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos a.size.2 3)
  rw [mul_assoc,←pow_add,mul_comm]
  exact h
 have both:=im.trans (a.sig_decay (by decide:121<=126))
 have other:=k.trans (a.sig_decay (by decide:121<=200))
 have decay:2*(a.signal/a.N^121)<=a.signal/a.N^120:=by
  apply (mul_le_mul_of_nonneg_right (a.size.1.le_two a.size.2)
   (div_nonneg a.signal_pos.le (pow_pos a.size.2 121).le)).trans
  rw [←mul_div_assoc,div_le_div_iff₀ (pow_pos a.size.2 _) (pow_pos a.size.2 _),
   mul_comm a.N a.signal,mul_assoc,←pow_succ']
 rw [← P.clip.dim_inf_ker_add_image H]
 apply (add_le_add other both).trans
 rw[← two_mul];exact decay
set_option maxHeartbeats 180000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
lemma joint (s:Scene p)
   (state:(Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>ρ.2.n red=0/\ρ.2.n blue=0/\ρ.2.n fog=ρ.1.2.spec) (Transfer.Prog.push _ (λρ=>Board ρ.2) _ (Transfer.Prog.push _ (λρ=>Stage) _ Transfer.Prog.empty p) s))) :
   (a.drop s B⊓(a.ride s R).ker).dim<=a.δ:=by
 have h:=Hom.advance_null _ (a.mod_width R) (λk=>a.edge (s.push R k) R) (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (a.legal_edge J) (Transfer.Prog.plot_read ((_:(_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue)×ℕ) (λρ=>Board ρ.1.1.1.2) (λρ=>Board.push ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_:(ρ:(_:PUnit.{1})×Stage)×Board ρ.2)×Hue) (λρ=>ℕ) (legal_auto (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>Hue) Color (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (NSA.fixed Stage) Transfer.Prog.empty p) s) R) J) a_1))) (legal_auto R J))
   (λk=>a.drop (s.push R k) B) (λk _=>by
    simpa only [Scene.push_add] using a.edge_drop (s.push R k) R B red_blue)
   (a.signal/a.N^120)
   (λk lt=>by
    obtain ⟨P⟩:=a.pack (s.push R k)
     (by (revert state lt;refine (ask (ad (ad (ad start p) s) k) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,k⟩ state lt);have he:(show Board p from s).n red=0:=state.1;change k<Stage.full p red at lt;simp [he,lt])
     (by (revert state;refine (ask (ad (ad (ad start p) s) k) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,k⟩ state);simp;exact state.2.1)
     (by (revert state;refine (ask (ad (ad (ad start p) s) k) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,k⟩ state);simp;exact state.2.2)
    exact a.joint_paid _ P)
   (legal_fun λJ _ hx=>Plot.app (a.legal_drop.map
    ((((legalScene (p:=p)).app (legal_auto s)).app (legal_auto R)).map hx)) (legal_auto B J))
 rw [s.push_zero] at h
 refine h.trans ?_
 have t:(width p R:(NSA.fixed ℝ))=(Nbar p)^100:=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact p.cast_w
 have u:G.res (width p R)<=a.N^101:=by
   unfold N pop;rw [t]
   rw [Scale.res_pow a.mod_n]
   exact pow_le_pow_right₀ a.nOne (by decide)
 exact (mul_le_mul_of_nonneg_right u (div_nonneg a.signal_pos.le (pow_pos a.size.2 120).le)).trans
   (a.cost 101 120 (by decide))
end Cube
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Scene
variable {p:(NSA.fixed Stage)}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def Fresh (s:Scene p):=(Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>ρ.2.n fog=0) (Transfer.Prog.push _ (λρ=>Board ρ.2) _ (Transfer.Prog.push _ (λρ=>Stage) _ Transfer.Prog.empty p) s))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def count (s:Scene p):(NSA.fixed ℝ):=(by refine (im (ad (ad start p) s) _).pick ?_;exact (λρ=>Shape.count ρ.2.toShape))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma count_fog (s:Scene p):(s.fill F).count=s.count:=by
 (refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩)
 simp[Shape.count]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma Fresh.fill {s:Scene p} (h:s.Fresh) {i} (ne:i≠F):(s.fill i).Fresh:=by
 (revert h ne;refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩ h ne);rwa [Board.push_off _ _ _ _ (Ne.symm ne)]
end Scene
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma red_nf:R≠F:=by exact λh=>(by decide:red≠fog) (std_inj.mp h)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma blue_nf:B≠F:=by exact λh=>(by decide:blue≠fog) (std_inj.mp h)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mark_nf:M≠F:=by exact λh=>(by decide:mark≠fog) (std_inj.mp h)
namespace Cube
variable {p:(NSA.fixed Stage)} (a:Cube p V)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma fresh_clear (s:Scene p) (h:s.Fresh) :
 |(a.store s).dim - a.unit| <= a.δ:=a.clear s h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma fog_bill (s:Scene p) (h:s.Fresh) :
  a.signal*G.res s.count - 2*a.δ<=(a.drop s F).dim ∧
  (a.drop s F).dim<=a.signal*G.res s.count+3*a.δ:=by
 have t : |(a.store (s.fill F)).dim - (a.unit - a.signal*G.res (s.fill F).count)| <= a.δ :=
  a.fogged _ (by (refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩);simp [Stage.full])
 rw [s.count_fog] at t
 constructor <;> linarith only [abs_le.mp (a.fresh_clear s h),abs_le.mp t,
  (a.drop_bill s F).1,(a.drop_bill s F).2]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ride_lower {s:Scene p} (h:s.Fresh) {i} (nf:i≠F)
  {U:V.Sub} (le:U<=a.store s) :
  U.dim - 3*a.δ<=((a.ride s i).image U).dim:=by
 have t:(U⊓(a.ride s i).ker).dim<=(a.drop s i).dim :=
  Sub.dim_mono (inf_le_inf le le_rfl)
 linarith only [t,(a.drop_bill s i).2,
  (abs_le.mp (a.fresh_clear s h)).2,
  (abs_le.mp (a.fresh_clear (s.fill i) (h.fill nf))).1,
  (a.ride s i).dim_inf_ker_add_image U]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def arm (s:Scene p) (i:Color):V.Sub:=(a.ride s i).image (a.drop s F)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma arm_bill {s:Scene p} (h:s.Fresh) {i} (nf:i≠F) :
   a.signal*G.res s.count - 5*a.δ<=(a.arm s i).dim ∧
   (a.arm s i).dim<=a.signal*G.res s.count+3*a.δ:=by
 unfold arm
 constructor
 · linarith only [(a.fog_bill s h).1,
    a.ride_lower h nf (show a.drop s F<=a.store s from inf_le_left)]
 · exact (Hom.dim_image_le ..).trans (a.fog_bill s h).2
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def double (s:Scene p) (i j):=(a.ride (s.fill i) j).comp (a.ride s i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma double_comm (s i j) (ne:i≠j) :
 a.double s i j=a.double s j i:=a.ride_comm _ _ _ ne
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma double_lower {s:Scene p} (h:s.Fresh) {i j} (hi:i≠F) (hj:j≠F)
  {U:V.Sub} (le:U<=a.store s) :
  U.dim - 6*a.δ<=((a.double s i j).image U).dim:=by
 have le':(a.ride s i).image U<=a.store (s.fill i) :=
  (Hom.image_mono _ le).trans (a.ride_in s i)
 rw [double,Hom.image_comp]
 linarith only[a.ride_lower h hi le,a.ride_lower (h.fill hi) hj le']
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma common_lower {s:Scene p} (h:s.Fresh) {i j} (hi:i≠F) (hj:j≠F)
  (ne:i≠j) :
  a.signal*G.res s.count - 8*a.δ ≤
   (a.arm (s.fill i) j⊓a.arm (s.fill j) i).dim:=by
 have incl {k} (l) (hk:k≠F) :
   (a.double s k l).image (a.drop s F)<=a.arm (s.fill k) l:=by
  rw [double,Hom.image_comp]
  exact Hom.image_mono _ (a.ride_drop s k F hk)
 refine le_trans ?_ (Sub.dim_mono (le_inf (incl j hi)
  (by rw [a.double_comm _ _ _ ne];exact incl i hj)))
 linarith only [(a.fog_bill s h).1,
  a.double_lower h hi hj (show a.drop s F<=a.store s from inf_le_left)]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def pull (s:Scene p) (i:Color) :=
 a.store s⊓(a.ride s i).preimage (a.drop (s.fill i) F)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma double_pull (s i j) :
  (a.double s i j).image (a.pull s i)<=a.arm (s.fill i) j:=by
 rw [double,Hom.image_comp]
 exact Hom.image_mono _ (Hom.image_le.mpr inf_le_right)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma pull_dim (s i j):(a.arm (s.fill i) j).dim - a.δ<=(a.pull s i).dim:=by
 refine le_trans ?_ ((a.ride s i).dim_image_le _)
 rw [pull,Hom.image_inf_preimage,arm]
 let X:=(a.ride s i).image (a.store s)
 let K:=a.drop (s.fill i) F
 have le:X⊔K<=a.store (s.fill i) :=
  sup_le (a.ride_in s i) inf_le_left
 have cost:(a.store (s.fill i)).dim - X.dim<=a.δ:=a.ride_short s i
 change ((a.ride (s.fill i) j).image K).dim - a.δ<=(X⊓K).dim
 linarith only [cost,Sub.dim_mono le,(a.ride (s.fill i) j).dim_image_le K,
  X.dim_inf_add_sup K]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma common_paid {s:Scene p} (h:s.Fresh) {i j} (hi:i≠F) (hj:j≠F)
  (ne:i≠j) :
  (a.arm (s.fill i) j⊓a.arm (s.fill j) i).dim ≤
   (a.pull s i⊓a.pull s j).dim+8*a.δ:=by
 have le:a.pull s i⊔a.pull s j<=a.store s:=sup_le inf_le_left inf_le_left
 have sup_in:(a.double s i j).image (a.pull s i⊔a.pull s j) ≤
   a.arm (s.fill i) j⊔a.arm (s.fill j) i:=by
  rw [Hom.image_sup]
  exact sup_le_sup (a.double_pull ..)
   (by rw [a.double_comm _ _ _ ne];exact a.double_pull ..)
 linarith only [a.pull_dim s i j,a.pull_dim s j i,a.double_lower h hi hj le,
  Sub.dim_mono sup_in,Sub.dim_inf_add_sup (a.pull s i) (a.pull s j),
  Sub.dim_inf_add_sup (a.arm (s.fill i) j) (a.arm (s.fill j) i)]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma fog_pull (s i) (nf:i≠F) :
  (a.ride s F).image (a.pull s i)<=a.drop (s.fill F) i:=by
 have in_store:(a.ride s F).image (a.pull s i)<=a.store (s.fill F) :=
  (Hom.image_mono _ (show a.pull s i<=a.store s from inf_le_left)).trans (a.ride_in ..)
 refine le_inf in_store ?_
 rw [Hom.image_le,Hom.ker, <- Hom.preimage_comp,
  a.ride_comm _ _ _ (Ne.symm nf),Hom.preimage_comp]
 exact le_trans (show a.pull s i<=(a.ride s i).preimage (a.drop (s.fill i) F) from inf_le_right)
  (Hom.preimage_mono _ inf_le_right)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma common_upper {s:Scene p} (h:s.Fresh) (state:(Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>ρ.2.n red=0/\ρ.2.n blue=0) (Transfer.Prog.push _ (λρ=>Board ρ.2) _ (Transfer.Prog.push _ (λρ=>Stage) _ Transfer.Prog.empty p) s))) :
  (a.arm (s.fill R) B⊓a.arm (s.fill B) R).dim ≤
   a.signal*G.res s.count+12*a.δ:=by
 refine (a.common_paid h red_nf blue_nf red_blue).trans ?_
 let J:=a.pull s R⊓a.pull s B
 have null:J⊓(a.ride s F).ker<=a.drop s F :=
  inf_le_inf ((show J<=a.pull s R from inf_le_left).trans inf_le_left) le_rfl
 have inR:(a.ride s F).image J<=a.drop (s.fill F) R :=
  (Hom.image_mono _ (show J<=a.pull s R from inf_le_left)).trans (a.fog_pull _ _ red_nf)
 have inB:(a.ride s F).image J<=a.drop (s.fill F) B :=
  (Hom.image_mono _ (show J<=a.pull s B from inf_le_right)).trans (a.fog_pull _ _ blue_nf)
 have im:((a.ride s F).image J).dim<=a.δ:=by
  refine le_trans (Sub.dim_mono ?_) (a.joint (s.fill F)
   (by (revert state;refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩ state);simp [Stage.full];exact state))
  exact le_inf inB (inR.trans inf_le_right)
 change J.dim+_<=_
 linarith only [im,Sub.dim_mono null,(a.ride s F).dim_inf_ker_add_image J,
  (a.fog_bill s h).2]
end Cube
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def terminal (p:(NSA.fixed Stage)):Scene p:=(by refine (im (ad start p) _).pick ?_;exact λρ=>Board.terminal ρ.2)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def miss (p:(NSA.fixed Stage)) (i:Color) (x:(NSA.fixed Glyph)):Scene p :=
 (by refine (im (ad (ad (ad start p) i) x) _).pick ?_;exact λρ=>Board.one ρ.1.1.2 ρ.1.2 ρ.2)
namespace Cube
variable {p:(NSA.fixed Stage)} (a:Cube p V)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def sheet:V.Sub:=a.drop (terminal p) F
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def ink (i:Color) (x:Glyph):V.Sub:=a.arm (miss p i (std x)) i
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma ink_in (i x) (nf:i≠F):a.ink i x<=a.sheet:=by
 have h:=a.ride_drop (miss p i (std x)) i F nf
 rw [show (miss p i (std x)).fill i=terminal p by
  (revert nf;refine (ask (ad (ad start i) p) _).use ?_;rintro ⟨⟨_,i⟩,p⟩ nf);exact Board.one_push p i nf x] at h
 exact h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma sheet_bound:a.sheet.dim<=a.signal*48+3*a.δ:=by
 have h:=(a.fog_bill (terminal p) (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);rfl)).2
 rw [show (terminal p).count=48 by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact Board.count_terminal p] at h
 simpa[sheet] using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mark_bound (x):(a.ink M x).dim<=a.signal+3*a.δ:=by
 have h:=(a.arm_bill (s:=miss p M (std x)) (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);rfl) mark_nf).2
 rw [show (miss p M (std x)).count=1 by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact Board.count_mark _ _ rfl] at h
 simpa[ink] using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mark_incident {i:Hue} {x y:Glyph}
  (nf:i≠fog) (h:Compat i y mark x) :
  a.signal - 8*a.δ<=(a.ink M x⊓a.ink (std i) y).dim:=by
 obtain ⟨s,fresh,count,e,f⟩ :
   ∃ s:Scene p,s.Fresh/\s.count=1 ∧
    s.fill (std i)=miss p M (std x) ∧
    s.fill M=miss p (std i) (std y):=by
  (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
  have nm:mark≠fog:=by decide
  refine ⟨Board.pair p nf nm h,?_,?_,Board.pair_push p nf nm h⟩
  · simp [Board.pair]
  · apply Board.count_mark;simp [Board.pair]
 have r:=a.common_lower fresh (i:=std i) (λe=>nf (std_inj.mp e))
  mark_nf (λe=>h.ne (std_inj.mp e))
 rw [count,e,f] at r
 simpa[ink] using r
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma contrast (x):(a.ink B x⊓a.ink R x).dim<=12*a.δ:=by
 obtain ⟨s,fresh,count,e,f,state⟩ :
   ∃ s:Scene p,s.Fresh/\s.count=0 ∧
    s.fill R=miss p B (std x) ∧
    s.fill B=miss p R (std x) ∧
    (Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>ρ.2.n red=0/\ρ.2.n blue=0) (Transfer.Prog.push _ (λρ=>Board ρ.2) _ (Transfer.Prog.push _ (λρ=>Stage) _ Transfer.Prog.empty p) s)):=by
  (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
  have hr:red≠fog:=by decide
  have hb:blue≠fog:=by decide
  have h:Compat red x blue x:=rfl
  have g:=Board.pair_push p hr hb h
  exact ⟨_,rfl,Board.count_rb _ _ rfl rfl rfl,g.1,g.2,rfl,rfl⟩
 have r:=a.common_upper fresh state
 rw [count,e,f] at r
 simpa[ink] using r
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def point (x:Glyph):V.Sub:=a.ink M x⊓a.ink B x
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma point_in (x):a.point x<=a.sheet :=
 le_trans inf_le_left (a.ink_in _ _ mark_nf)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma diagonal (x):a.signal - 20*a.δ<=(a.point x).leak (a.ink R x):=by
 have h:a.signal - 8*a.δ<=(a.point x).dim :=
  a.mark_incident (i:=blue) (by decide) (show Compat blue x mark x from rfl)
 have k:(a.point x⊓a.ink R x).dim<=12*a.δ :=
  (Sub.dim_mono (inf_le_inf (show a.point x<=a.ink B x from inf_le_right) le_rfl)).trans
   (a.contrast x)
 rw[Sub.leak];linarith only [h,k]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma off {x y} (h:Glyph.Orthogonal x y) :
  (a.point y).leak (a.ink R x)<=11*a.δ:=by
 refine (Sub.leak_mono_left (show a.point y<=a.ink M y from inf_le_left) _).trans ?_
 have l:a.signal - 8*a.δ<=(a.ink M y⊓a.ink R x).dim :=
  a.mark_incident (i:=red) (by decide) h
 rw[Sub.leak];linarith only [l,a.mark_bound y]
end Cube
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma finite_peel {ι:Type*} [Fintype ι] (D:V.Sub)
    (X Y:ι->V.Sub) (r e:G.R) (he:0<=e)
    (inD:∀ i,X i<=D)
    (diag:∀ i,r<=(X i).leak (Y i))
    (off:∀ i j,i≠j->(X j).leak (Y i)<=e) :
    Fintype.card ι*(r - Fintype.card ι*e)<=D.dim:=by
  classical
  have tiny (i) (s:Finset ι) (hi:i∉s) :
      (s.sup X).leak (Y i) <= s.card*e:=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert j s hj ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Sub.sup_leak,add_comm]
      exact add_le_add (ih (by grind))
        ((Sub.leak_anti_right _ le_sup_right).trans (off i j (by grind)))
  have big (s:Finset ι):s.card*(r - Fintype.card ι*e)<=(s.sup X).dim:=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      have k:(s.card:G.R)<=Fintype.card ι:=by exact_mod_cast Finset.card_le_univ s
      have t:=Sub.leak_triangle (X i) (s.sup X) (Y i)
      rw [Sub.leak_eq (X i) (s.sup X)] at t
      linarith only [t,diag i,ih,tiny i s hi,mul_le_mul_of_nonneg_right k he]
  exact (big Finset.univ).trans (Sub.dim_mono (Finset.sup_le (by exact λi _=>inD i)))
namespace Pattern
inductive Slot where
  | row (i:Fin 16)
  | col (i:Fin 16)
  | size (i:Fin 16)
  | base
deriving Fintype,DecidableEq
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev Book (V:C.Obj):=(HX.Obj.pi (λ _:NSA.fixed Slot=>V))
open Slot
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def slot (V:C.Obj) (i:Slot):(HX.Hom V (Book V)):=Hom.single (λ _=>V) (std i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def look (V:C.Obj) (i:Slot):(HX.Hom (Book V) V):=Hom.eval (λ _=>V) (std i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def encode (V:C.Obj) (x:Glyph):(HX.Hom V (Book V)) :=
 slot V (row x.1)+slot V (col x.2.1)+slot V (size x.2.2)+slot V base
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def decode (V:C.Obj) (x:Glyph):(HX.Hom (Book V) V) :=
 look V (row x.1)+look V (col x.2.1)+look V (size x.2.2) - look V base
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def pages (X:V.Sub):(Book V).Sub:=Sub.pi (λ _=>X)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma pages_dim (X:V.Sub):(pages X).dim=49*X.dim:=by
 have h:(hcard (NSA.fixed Slot):(NSA.fixed ℝ))=49:=by
  (refine (ask start _).use ?_;rintro _)
  have:Fintype.card Slot=49:=by decide
  simp [Nat.card_eq_fintype_card,this]
 rw [pages,Sub.dim_pi (hA:=by exact λI=>plot_fun λJ r x a=>legal_auto V J) (hU:=by exact λI=>plot_fun λJ r x a=>legal_auto X J) (λ _=>X),Scale.sum_const,h]
 simp
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma fits (X:V.Sub) (x:Glyph):(encode V x).image X<=pages X:=by
 rw [Hom.image_le_iff]
 intro z hz
 rw [encode,Hom.add_apply,Hom.add_apply,Hom.add_apply]
 have h (i):((pages X).contains (slot V i z)):=by
  rw [pages,slot,Hom.single_mem_pi (hA:=by exact λI=>plot_fun λJ r x a=>legal_auto V J) (hU:=by exact λI=>plot_fun λJ r x a=>legal_auto X J)]
  exact hz
 exact Sub.add_mem _ (Sub.add_mem _ (Sub.add_mem _ (h _) (h _)) (h _)) (h _)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma select (i j) (z:V.El ⊤):look V i (slot V j z)=if i=j then z else 0:=by
 rw [look,slot,Hom.eval_apply]
 split
 · next e=>rw [e,Hom.eval_single_self (hA:=by exact λI=>plot_fun λJ r x a=>legal_auto V J)]
 · next e=>rw[Hom.eval_single_of_ne (hA:=by exact λI=>plot_fun λJ r x a=>legal_auto V J) (mt std_inj.mp e)]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma read (x y) (z:V.El ⊤) :
  decode V x (encode V y z)=x.cross y•z - z:=by
 simp [decode,encode,select,Glyph.cross,add_nsmul]
 split_ifs <;> simp
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma closed (X:V.Sub) (x y) :
    (decode V x).image ((encode V y).image X)<=X:=by
  rw [← Hom.image_comp,Hom.image_le_iff]
  intro z hz
  rw [Hom.comp_apply,read]
  refine X.sub_mem ?_ hz
  generalize x.cross y=n
  induction n with
  | zero=>simp
  | succ n ih=>rw[succ_nsmul];exact X.add_mem ih hz
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma diagonal (inj:(Hom.id V+Hom.id V).ker = ⊥) (X:V.Sub) (x) :
  (decode V x).image ((encode V x).image X)=X:=by
 refine Sub.eq_of_le_of_dim_ge (closed ..) ?_
 have e:(decode V x).comp (encode V x)=Hom.id V+Hom.id V:=by
  apply HX.Hom.ext;intro z
  rw [Hom.comp_apply,read,Glyph.cross_self,Hom.add_apply,Hom.id_apply]
  abel
 rw[← Hom.image_comp,e,(Hom.ker_eq_bot_iff.mp inj).dim_image]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma away (X:V.Sub) {x y} (ne:x≠y) (no:¬Glyph.Orthogonal x y) :
  (decode V x).image ((encode V y).image X) <= ⊥ := by
 have t:x.cross y=1:=by
  unfold Glyph.Orthogonal at no;have:=Glyph.cross_away ne;omega
 rw [← Hom.image_comp,Hom.image_le_iff]
 intro z _
 simp[read,t]
end Pattern
open Pattern
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma Cube.absurd {p:(NSA.fixed Stage)} (a:Cube p V):False:=by
 have ee:0<=11*a.δ:=by linarith only [a.δ_pos]
 have peel:=finite_peel (pages a.sheet)
  (λx=>(encode V x).image (a.point x))
  (λx=>(decode V x).preimage (a.ink R x))
  (a.signal - 20*a.δ) _ ee
  (λx=>(Hom.image_mono _ (a.point_in x)).trans (fits _ _))
  (λx=>by
   rw [← Hom.leak_image,Pattern.diagonal a.sep]
   exact a.diagonal x)
  (λx y ne=>by
   rw [← Hom.leak_image]
   by_cases h:x.Orthogonal y
   · exact (Sub.leak_mono_left (Pattern.closed ..) _).trans (a.off h)
   · rw [Sub.leak_eq_zero.mpr ((Pattern.away _ ne h).trans bot_le)]
     exact ee)
 rw [pages_dim,show (Fintype.card Glyph:G.R)=4096 by norm_num [Glyph]] at peel
 have tiny:a.δ<a.signal/1000000:=by
  unfold Cube.δ
  apply div_lt_div_of_pos_left a.signal_pos (by norm_num)
  exact lt_of_lt_of_le (by norm_num) (a.nBound 20)
 linarith only[peel,tiny,a.sheet_bound,a.signal_pos]
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter MeasureTheory Param
open scoped BigOperators
namespace Activation
abbrev window:Set ℝ:=Set.Ioc (-(2*C0)) (2*C0)
namespace Scene
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
structure Test (J:c.Flag):Prop where
 simple:Simple J
 cap:InCap (-(2*C0)) (2*C0) J
 mask (t):c.S.Mask c.slot (cut J t)
 cost:(∫ t in window,c.dose.cost c.slot (cut J t))
  <= scale c.q*u.X^51
def targetFlag (sh:c.M->u.Γ) (J₀:c.Flag) :=
 c.P.route (λ _=>c.l.shift sh) J₀
def Tracks (J₀:c.Flag) (s:Switch d.arena c.M) (J:c.Flag):Prop :=
 ∀ ev sh,s.Realizes ev sh c.tag →
  (𝔼 w∈ev,dist (c.screen w J) (c.screen w (c.targetFlag (sh w) J₀))^2)
   <= scale c.q*u.P/u.L^(0.01:ℝ)
def Active:Prop :=
 ∃ J₀,c.Test J₀ ∧
  scale c.q/1e8<=pair J₀ (c.showFlag c.signal) ∧
  ∀ s, ∃ J,c.Test J/\c.Tracks J₀ s J
end Scene
end Activation
class ActivationTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory]:Prop where
 activate (E:Geo):∀ᶠ u in large, ∀ d:ActData E u,
  ∃ ac:Account d, ∀ c:Activation.Scene d,
   c.Tensor->ac.bill c.q c.S.fee<=21->c.Active
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped BigOperators
variable [TapeTheory] [FlagTheory.{1}]
namespace Activation.Scene
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
def Quiet (Y:c.Flag):Prop :=
 ∃ ε:FinEmb d.K d.arena.p->ℝ,
  (∀ w,0<=ε w) ∧
  (𝔼 w,ε w) <= scale c.q*u.X^10 ∧
  ∀ w a,dist (c.screen w (c.P.route (c.ripple w a) Y)) (c.screen w Y)^2 ≤
   scale c.q*u.P/u.L^(0.1:ℝ)+ε w
end Activation.Scene
class PulseTheory:Prop where
 quiet {E:Geo} {u:Param} {d:ActData E u} {c:Activation.Scene d}
  (low:(c.P.can (actSlot c.q).width).mass <= scale c.q*u.L^4)
  {Y:c.Flag} (seed:c.Pulse Y):c.Quiet Y
end RFS
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
section
open OAI.NumberTheory.RankCircuits.NSA Pin21 OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.Tropic OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
namespace Fish
variable{I:SB.{0}}[ZF I][Nonempty I]{m:G.R}
def loss(a b:(Fish V I m)):=ravg λi=>(a.cut i).leak (b.cut i)
lemma nA (a b:Fish V I m):LD (λi=>(a.cut i).leak (b.cut i)) :=
 T4 λQ _ hi=>((Sub.legal_leak.map (C4 V Q)).app
  (a.legal.map hi)).app (b.legal.map hi)
lemma nn (a b:(Fish V I m)):0<=loss a b:=by
 unfold loss;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (nA a b)) True.intro ?_;intro;exact Sub.leak_nonneg ..
instance:Preorder (Fish V I m) where
 le a b:=Small G1 m (loss a b)
 le_refl a:=by
  simp [Small,loss]
  exact ddX _
 le_trans a b c h k:=by
  have t:loss a c<=loss a b+loss b c:=by
   unfold loss;refine Sums.pointwise _ _ false (Sums.self _ _ (nA a c)) (Sums.add _ (Sums.self _ _ (nA a b)) (Sums.self _ _ (nA b c))) True.intro ?_;intro;exact Sub.leak_triangle ..
  exact(Small.plus h k).reduce (nn a c) t
lemma mono (a b:(Fish V I m)) (h:∀ i,a.cut i<=b.cut i):a<=b:=by
 have v:loss a b=0:=by
  unfold loss;refine Sums.pointwise _ _ false (Sums.self _ _ (nA a b)) (Display.probability _ _ _ rfl) True.intro ?_;intro i;simpa using h i
 change Small G1 m (loss a b)
 rw [v,Small,zero_div,T1]
 exact ddX _
def plus (a b:(Fish V I m)):(Fish V I m):=⟨_,show LD (λi=>a.cut i⊔b.cut i) from
 T4 λQ _ hi=>((Sub.legal_sup.map (C4 V Q)).app
  (a.legal.map hi)).app (b.legal.map hi)⟩
def meet (a b:(Fish V I m)):(Fish V I m):=⟨_,show LD (λi=>a.cut i⊓b.cut i) from
 T4 λQ _ hi=>((Sub.legal_inf.map (C4 V Q)).app
  (a.legal.map hi)).app (b.legal.map hi)⟩
lemma Zj {a b c d:(Fish V I m)} (h:a<=c) (k:b<=d):plus a b<=plus c d:=by
 have t:loss (plus a b) (plus c d)<=loss a c+loss b d:=by
  unfold loss;refine Sums.pointwise _ _ false (Sums.self _ _ (nA (plus a b) (plus c d))) (Sums.add _ (Sums.self _ _ (nA a c)) (Sums.self _ _ (nA b d))) True.intro ?_;intro;exact Sub.leak_sup_le ..
 change Small G1 m (loss _ _)
 change Small G1 m (loss _ _) at h k
 exact(Small.plus h k).reduce (nn ..) t
lemma meet_mono {a b c d:(Fish V I m)} (h:a<=c) (k:b<=d):meet a b <= meet c d:=by
 have t:loss (meet a b) (meet c d)<=loss a c+loss b d:=by
  unfold loss;refine Sums.pointwise _ _ false (Sums.self _ _ (nA (meet a b) (meet c d))) (Sums.add _ (Sums.self _ _ (nA a c)) (Sums.self _ _ (nA b d))) True.intro ?_;intro;exact Sub.leak_inf_le ..
 change Small G1 m (loss _ _)
 change Small G1 m (loss _ _) at h k
 exact(Small.plus h k).reduce (nn ..) t
end Fish
abbrev Shoal (V:C.Obj) (I:SB.{0}) [ZF I] [Nonempty I] (m:G.R) :=
 Antisymmetrization (Fish V I m) (· <= ·)
variable{I:SB.{0}}[ZF I][Nonempty I]{m:G.R}
namespace Shoal
open Fish
private lemma onto(x:(Shoal V I m)):∃ a,(toAntisymmetrization (α:=Fish V I m) (· <= ·)) a=x:=⟨_,toAntisymmetrization_ofAntisymmetrization _ _⟩
instance:Lattice (Shoal V I m) where
 sup:=Quotient.map₂ plus (λ _ _ h _ _ k=>⟨Zj h.1 k.1,Zj h.2 k.2⟩)
 inf:=Quotient.map₂ meet (λ _ _ h _ _ k=>⟨meet_mono h.1 k.1,meet_mono h.2 k.2⟩)
 le_sup_left a b:=by (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);exact mono _ (plus a b) (λ _=>le_sup_left)
 le_sup_right a b:=by (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);exact mono _ (plus a b) (λ _=>le_sup_right)
 sup_le a b c:=by
  (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);(obtain ⟨c,hc⟩:=onto c;rw [← hc])
  change a<=c->b<=c->plus a b<=c
  exact λh k=>(Zj h k).trans (mono _ _ (λ _=>sup_le AY AY))
 inf_le_left a b:=by (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);exact mono (meet a b) _ (λ _=>inf_le_left)
 inf_le_right a b:=by (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);exact mono (meet a b) _ (λ _=>inf_le_right)
 le_inf a b c:=by
  (obtain ⟨a,ha⟩:=onto a;rw [← ha]);(obtain ⟨b,hb⟩:=onto b;rw [← hb]);(obtain ⟨c,hc⟩:=onto c;rw [← hc])
  change a<=b->a<=c->a <= meet b c
  exact λh k=>(mono _ _ (λ _=>le_inf AY AY)).trans (meet_mono h k)
instance:BoundedOrder (Shoal V I m) where
 bot:=(toAntisymmetrization (α:=Fish V I m) (· <= ·)) ⟨λ _=>⊥, PW _⟩
 top:=(toAntisymmetrization (α:=Fish V I m) (· <= ·)) ⟨λ _=>⊤, PW _⟩
 bot_le x:=by (obtain ⟨x,hx⟩:=onto x;rw [← hx]);exact mono ⟨λ _=>⊥, PW _⟩ x (λ _=>bot_le)
 le_top x:=by (obtain⟨x,hx⟩:=onto x;rw[← hx]);exact mono x ⟨λ _=>⊤, PW _⟩ (λ _=>le_top)
lemma q_le(a b:(Fish V I m)):(toAntisymmetrization (α:=Fish V I m) (· <= ·)) a<=(toAntisymmetrization (α:=Fish V I m) (· <= ·)) b↔a<=b:=Iff.rfl
lemma qs(a b:(Fish V I m)):(toAntisymmetrization (α:=Fish V I m) (· <= ·)) a⊔(toAntisymmetrization (α:=Fish V I m) (· <= ·)) b=(toAntisymmetrization (α:=Fish V I m) (· <= ·)) (plus a b):=rfl
lemma qi(a b:(Fish V I m)):(toAntisymmetrization (α:=Fish V I m) (· <= ·)) a⊓(toAntisymmetrization (α:=Fish V I m) (· <= ·)) b=(toAntisymmetrization (α:=Fish V I m) (· <= ·)) (meet a b):=rfl
instance:IsModularLattice (Shoal V I m):=by
 constructor;intro x y z h
 rw [show x=x⊓z from (inf_eq_left.mpr h).symm]
 (obtain ⟨x,hx⟩:=onto x;rw [← hx]);(obtain ⟨y,hy⟩:=onto y;rw [← hy]);(obtain ⟨z,hz⟩:=onto z;rw [← hz])
 simp only [qi,qs,q_le]
 apply mono;intro i
 exact IsModularLattice.sup_inf_le_assoc_of_le (y.cut i) (show x.cut i⊓z.cut i<=_ from inf_le_right)
lemma fano (h:Two V) (x y z d:(Shoal V I m)):QH x y z d:=by
 (obtain ⟨x,hx⟩:=onto x;rw [← hx]);(obtain ⟨y,hy⟩:=onto y;rw [← hy]);(obtain ⟨z,hz⟩:=onto z;rw [← hz]);(obtain ⟨d,hd⟩:=onto d;rw [← hd])
 simp only [QH,qi,qs,q_le]
 apply mono;intro i;exact h.fano (x.cut i) (y.cut i) (z.cut i) (d.cut i)
lemma dual (h:Two V) (x y z d:(Shoal V I m)):QH (L:=OrderDual (Shoal V I m)) x y z d:=by
 change (x⊓y⊔z⊓d)⊓(x⊓z⊔d⊓y)⊓(x⊓d⊔y⊓z)<=x⊔y⊓z⊓d
 (obtain ⟨x,hx⟩:=onto x;rw [← hx]);(obtain ⟨y,hy⟩:=onto y;rw [← hy]);(obtain ⟨z,hz⟩:=onto z;rw [← hz]);(obtain ⟨d,hd⟩:=onto d;rw [← hd])
 simp only [qi,qs,q_le]
 apply mono;intro i;exact h.dual (x.cut i) (y.cut i) (z.cut i) (d.cut i)
def emit (m:G.R) (a:I->V.Sub) (la:LD a:=by exact J1 _):Shoal V I m :=
  toAntisymmetrization (· <= ·) ⟨a,la⟩
variable{a b:I->V.Sub}{la:LD a}{lb:LD b}
lemma nN (h:∀ i,a i<=b i):emit m a la<=emit m b lb :=
 mono ⟨a,la⟩ ⟨b,lb⟩ h
lemma bot:(⊥ : (Shoal V I m))=emit m (λ _=>⊥):=rfl
lemma top:(⊤ : (Shoal V I m))=emit m (λ _=>⊤):=rfl
instance:IsModularLattice ((Shoal V I m)×OrderDual (Shoal V I m)) :=
 ⟨λy _ h=>⟨IsModularLattice.sup_inf_le_assoc_of_le y.1 h.1,
  IsModularLattice.sup_inf_le_assoc_of_le y.2 h.2⟩⟩
end OAI.NumberTheory.RankCircuits.XTR.Reef.Shoal
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
def zCA {A I:Type} (s:Finset A) :
  Equiv.Perm ((I->A->Bool)×(I->A->Bool)):=by
 classical
 let f (z:(I->A->Bool)×(I->A->Bool)):=((λr i=>if i∈s then z.1 r i else z.2 r i),
  (λr i=>if i∈s then z.2 r i else z.1 r i))
 have g z:f (f z)=z:=by ext <;> simp [f] <;> split <;> rfl
 exact⟨f,f,g,g⟩
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
def zdt (I:SB.{0}) (s:HFinset A) :
  HPerm (ProdObj (Tape A I) (Tape A I)):=by
 refine (im (ad (ad (ad start A) I) s) _).pick ?_
 exact λρ=>zCA ρ.2
abbrev Yo(s:HFinset A):=zdt Reed s
def splice(s) (y x:Sea A):=ifst (Yo s (ipair y x))
lemma diagonal (s:HFinset A) (F:Sea A->Sea A->G.R)
  (h:∀ y x,F y x=F (splice s y x) (splice s y x))
  (l:LD F:=by exact J1 _) :
  ravg (λy=>ravg λx=>F y x)=ravg λx=>F x x:=by
 have d:=ravg_expand (Yo s) (λz=>F (ifst z) (ifst z)) (T4 λ _ _ hz =>
  (l.map (legal_ifst.map hz)).app (legal_ifst.map hz))
 rw [ravg_pair _ (T4 λ _ _ hz=>(l.map (legal_ifst.map hz)).app (legal_ifst.map hz))] at d;simp at d;rw [d]
 congr 1;funext y;congr 1;funext x;exact h y x
def Off(s a:HFinset A):=∀ i,i∈a->i∉s
private lemma zCz {U I:SB.{0}} (s:HFinset U) (y x:Tape U I) :
  ifst (zdt I s (ipair y x)) =
   ifst (OX I U s (ipair y (ipair x x))):=by
 refine (ask (ad (ad (ad (ad (ad start U) I) s) y) x) _).use ?_
 rintro⟨⟨⟨⟨⟨_,U⟩,I⟩,s⟩,y⟩,x⟩;rfl
private lemma zCy (s:HFinset A) (y x:Sea A) (r:Reed) (i:A) :
  (i∈s->splice s y x r i=y r i) ∧
  (i∉s->splice s y x r i=x r i):=by
 unfold splice Yo
 rw [zCz]
 constructor
 · intro h;rw [zCn _ _ _ _ h,ifst_ipair]
 ·intro h;rw[zCm _ _ _ _ h,isnd_ipair,ifst_ipair]
lemma Surf.zCt (h:Surf T f X m) (s y x) :
  X s (splice s y x)=X s y:=by
 exact h.reads s _ _ (λr i u=>(zCy s y x r i).1 u)
lemma Surf.xL (h:Surf T f X m) {s a} (u:Off s a) (y x) :
  X a (splice s y x)=X a x:=by
 apply h.reads;intro r i v
 have b:=u i v
 exact(zCy s y x r i).2 b
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
abbrev Trio:=Bool×Bool×Bool
abbrev Form:=Trio->Bool
namespace Trio
def basis(x y z:Form):=∀ p q,x p=x q->y p=y q->z p=z q->p=q
instance (x y z:Form):Decidable (basis x y z):=inferInstanceAs (Decidable (∀ _ _:Trio,_))
def a:Form:=λp=>p.1
def b:Form:=λp=>p.2.1
def c:Form:=λp=>p.2.2
def d:Form:=λp=>b p ^^ c p
def e:Form:=λp=>c p ^^ a p
def f:Form:=λp=>a p ^^ b p
def g:Form:=λp=>a p ^^ b p ^^ c p
variable{L:Type*}[Lattice L][IsModularLattice L][OrderBot L]
lemma slice {X A D S:L} (h:X<=A⊔D) (k:D<=S) (j:A⊓S <= ⊥) :
    (X⊔A)⊓S<=D:=calc
  _<=(D⊔A)⊓S:=inf_le_inf_right _ (sup_le (by rwa [sup_comm]) le_sup_right)
  _<=D⊔A⊓S:=IsModularLattice.sup_inf_le_assoc_of_le _ k
  _<=D:=sup_le AY (j.trans bot_le)
def low:(ND ℝ):=1/10
def mid:(ND ℝ):=3/10
def high:(ND ℝ):=8/10
lemma stop (C:Form->(ND ℝ)->L) (fan:∀ x y z w:L,QH x y z w)
  (anti:∀ x,Antitone (C x))
  (xor:∀ (w x y z:Form),basis x y z->(∀ p,w p=(x p ^^ y p)) →
    ∀ t s,low <= s->2*s+1/20<=t->C w t<=C x s⊔C y s)
  (ind:∀ x y z,basis x y z->C x low⊓(C y low⊔C z low) <= ⊥) :
  C g high <= ⊥ := by
 have k x:C x mid<=C x low:=anti x (by norm_num [low,mid])
 have major x y z (h:basis x y z) (u:∀ p,g p=(x p ^^ y p)) :
    C g high<=C x low⊔C y mid :=
  (xor _ _ _ _ h u high mid (by norm_num [low,mid]) (by norm_num [mid,high])).trans
    (sup_le_sup (k _) AY)
 have minor (w:Form) x y z (h:basis x y z) (u:∀ p,w p=(x p ^^ y p)) :
    C w mid<=C x low⊔C y low :=
  xor w _ _ _ h u mid low AY (by norm_num [low,mid])
 have D:=minor d b c a (by decide) (by decide)
 have E:=minor e c a b (by decide) (by decide)
 have F:=minor f a b c (by decide) (by decide)
 have A:=major a d b (by decide) (by decide)
 have B:=major b e c (by decide) (by decide)
 have H:=major c f a (by decide) (by decide)
 have t:C g high<=C a low⊔C b low⊔C c low:=by
  rw [sup_assoc]
  exact A.trans (sup_le_sup AY D)
 have u:C g high<=C d mid⊔C e mid⊔C f mid :=
  (le_inf AY t).trans (le_trans (fan ..) (sup_le_sup (sup_le_sup
    (slice A D (ind _ _ _ (by decide))) (slice B E (ind _ _ _ (by decide))))
    (slice H F (ind _ _ _ (by decide)))))
 have v:=u.trans (sup_le (sup_le_sup (k _) (k _))
  (minor f d e g (by decide) (by decide)))
 exact(le_inf (anti g (by norm_num[low,high])) v).trans (ind g d e (by decide))
end OAI.NumberTheory.RankCircuits.XTR.Reef.Trio
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj Housing NSA.Lift
open scoped Classical
variable{G:TD}{kx:Sig G}{C:HX G kx}
namespace Console
variable{p:(ND Stage)}{V:C.Obj}(a:Console p V)
open FW
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def prize(p:(ND Stage)):(ND ℝ):=(by refine(im (ad start p) _).pick ?_;exact λρ=>ρ.2.coin)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def B5(p:(ND Stage)):(ND ℝ):=(by refine(im (ad start p) _).pick ?_;exact λρ=>ρ.2.streak)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def moving {q:Stage} (s:Board q) (i:Hue):Step q :=
 if h:Pending s i then ⟨s,i,h⟩ else
  ⟨Board.one q i default,i,by simp[Pending,Board.one,q.full_pos]⟩
lemma wB {q:Stage} {s:Board q} {i:Hue} (h:Pending s i) :
 moving s i=⟨s,i,h⟩:=dite_eq_left h
private def hop (s:Scene p) (i:Color):Steps p :=
 (by refine(im (ad (ad (ad start p) s) i) _).pick ?_;exact λρ=>moving ρ.1.2 ρ.2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 610000 in
private lemma qNE (p:ND Stage):LD (hop (p:=p)):=by
 let E:=ad start p
 let A:=im E (obj E (λρ=>Board ρ.2))
 let B:=im E Color
 let D:=im E (Steps p)
 exact qNK A B D (λt s i=>moving s i)
def move {s:Scene p} {i:Color} (_h:s.Pending i):Steps p :=
 (by refine(im (ad (ad (ad start p) s) i) _).pick ?_;exact λρ=>moving ρ.1.2 ρ.2)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def dC(s:Scene p):V6 p:=(by refine(im (ad (ad start p) s) _).pick ?_;exact(λρ=>scene ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def zDs(s:Scene p):Window p:=(by refine(im (ad (ad start p) s) _).pick ?_;exact(λρ=>Seat (scene ρ.2)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def store(s:Scene p):=a.view (zDs s)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma legal_store:LD a.store:=by unfold store;exact λI=>A4 λJ r x a_1=>B1 (legal_view a J) (M1 ((ρ:(_:PUnit.{1})×Stage)×Board ρ.2) (λρ=>Slot ρ.1.2->Prop) (λρ=>Seat (scene ρ.2)) (X1 ((_:PUnit.{1})×Stage) (λρ=>Board ρ.2) (C4 (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (ND Stage) Transfer.Prog.empty p) J) ‹Plot x›))
section
variable(r:F3 p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def march (s:Scene p) (i:Color) :=
 if h:s.Pending i then a.run r (move h) else Hom.id V
set_option maxHeartbeats 610000 in
set_option maxRecDepth 4096 in
lemma qPu:LD (a.march r):=by
 unfold march move
 refine T4 λ _ _ hs=>A4 λJ e _ hi => ?_
 refine plot_dite (Transfer.Prog.plot_readProp _ _
   (X1 _ _ (X1 _ _ (C4 _ J) (hs.reindex e)) hi)) ?_ ?_
 · exact A4 λK g _ _ =>
    B1 (B1 (a.legal_run K) (C4 r K))
     (B1 ((qNE p).map ((hs.reindex e).reindex g)) (hi.reindex g))
 ·exact A4 λK _ _ _=>C4 (Hom.id V) K
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def Tt:Skeleton p V where
 store:=a.store
 edge:=a.march r
 unit:=G.res (prize p)
 signal:=G.res (B5 p)
variable(s:Scene p)(i:Color)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qUo (h:¬ s.Pending i):a.march r s i=Hom.id V :=
 dite_eq_right h
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma rE (h:s.Pending i):a.march r s i=a.run r (move h) :=
 dite_eq_left h
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qUp (h:s.Pending i) :
  (a.march r s i).image (a.store s)<=a.store (s.push i 1):=by
 rw [rE _ _ _ _ h]
 apply a.play_sends
 unfold move
 (revert h;refine (ask (ad (ad (ad (ad start p) s) i) r) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,i⟩,r⟩ h)
 dsimp only at h ⊢; rw [wB h]
 refine ⟨r.gate _,λz _ _ ne _ => ?_⟩
 obtain ⟨_,_,path,_⟩:=Recipe.edge ne
 exact⟨path.dst.1.false,path.dst.2⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qUq (j) (ne:i≠j) (hi:s.Pending i) (hj:s.Pending j) :
  (a.march r (s.push i 1) j).comp (a.march r s i) =
   (a.march r (s.push j 1) i).comp (a.march r s j):=by
 have hi':(s.push j 1).Pending i:=by
  (revert ne hi;refine (ask (ad (ad (ad (ad start i) j) p) s) _).use ?_;rintro ⟨⟨⟨⟨_,i⟩,j⟩,p⟩,s⟩ ne hi);exact (push_pending 1 ne).mpr hi
 have hj':(s.push i 1).Pending j:=by
  (revert ne hj;refine (ask (ad (ad (ad (ad start i) j) p) s) _).use ?_;rintro ⟨⟨⟨⟨_,i⟩,j⟩,p⟩,s⟩ ne hj);exact (push_pending 1 (Ne.symm ne)).mpr hj
 rw [a.rE r _ _ hi,a.rE r _ _ hj,a.rE r _ _ hi',a.rE r _ _ hj']
 apply a.cross
 unfold move
 (revert ne hi hj hi' hj';refine (ask (ad (ad (ad (ad start p) s) i) j) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,i⟩,j⟩ ne hi hj hi' hj')
 dsimp only at hi hj hi' hj' ⊢
 rw [wB hi,wB hj,wB hi',wB hj']
 exact Diamond.make (f:=⟨s,i,hi⟩) (g:=⟨s,j,hj⟩) rfl ne
end
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zjs (p:ND Stage):0<=prize p/\prize p<=1:=by
 (refine(ask (ad start p) _).use ?_;rintro⟨_,p⟩);exact⟨p.coin_pos.le,p.coin_rule.2⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma YO (p:ND Stage) :
   1/(Abar p)^5<= B5 p/\B5 p<=1:=by
 (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
 have l:1/(p.A:ℝ)^2<=p.signal:=by
   refine le_trans ?_ p.signalMin
   rw [p.cast_A,←pow_mul]
   exact one_div_le_one_div_of_le (pow_pos p.N_pos _) (pow_le_pow_right₀ p.N1 (by decide))
 have z:p.signal<=1:=by
   rw [p.signal_eq]
   apply div_le_one_of_le₀ _ (TZ zero_le_two (deK p.N_pos.le 40))
   have e:(Real.log 2)^3<=1 :=
    pow_le_one₀ (Real.log_pos (by norm_num)).le (by linarith [Real.log_two_lt_d9])
   linarith only [e,one_le_pow₀ p.N1 (n:=40)]
 change 1/(p.A:ℝ)^5<=p.streak/\p.streak<=1
 rw [p.streak_eq]
 constructor
 · have e:=mul_le_mul p.coin_rule.1 l (one_div_pos.mpr (pow_pos p.A_pos' _)).le p.coin_pos.le
   rw [div_mul_div_comm,FU,←pow_add] at e
   exact e
 ·exact mul_le_one₀ p.coin_rule.2 p.signal_pos.le z
lemma Fo (p:ND Stage):0< B5 p :=
 (one_div_pos.mpr (pow_pos (Track.A_pos p) _)).trans_le (YO p).1
lemma Ik (p:ND Stage) (G:TD):G.Mod (prize p) :=
 C1 G.mod_one (zjs p).1 (zjs p).2
lemma yQ (p:ND Stage) (G:TD):G.Mod (B5 p) :=
 C1 G.mod_one (Fo p).le (YO p).2
section
variable(p:ND Stage)(G:TD)[Track p G]
lemma mK:G.Mod (Nbar p):=by
 rw [Track.link p G]
 have q:G.Mod ((meter p G).q:Hy ℝ):=X5 (meter p G).q_trigger.1
 exact q.pow _
lemma Ei (p:ND Stage):1<=Nbar p:=by
 (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
 exact p.N1
lemma n_large (p:ND Stage) (G:TD) [Track p G]:Much 2 1 (Nbar p):=by
 rw [Track.link p G]
 have w:=(meter p G).q_trigger.2
 have q:0<((meter p G).q:Hy ℝ):=lt_of_le_of_ne (U5 _) (Ne.symm w.nonzero)
 exact w.trans_grow (M4 q.le (le_self_pow₀ (w.le_one q) (by decide)))
lemma Fi:¬ G.Tiny (Nbar p) :=
 λt=>t (M4 XZ (Ei p))
lemma zp0:1<=G.res (Nbar p):=by
 rw [← G.res_one,J3 G.mod_one (mK p G)]
 exact W5 (Ei p)
lemma qEs (k:ℕ):G.Mod (1/Abar p^k) :=
 C1 G.mod_one (one_div_pos.mpr (pow_pos (Track.A_pos p) k)).le
  (div_le_self XZ (one_le_pow₀ (Track.WL p)))
lemma qEw (k:ℕ):G.res (1/Abar p^k)=gap p G k:=by
 have nt:¬ G.Tiny (Abar p^k) :=
  λt=>t (M4 XZ (one_le_pow₀ (Track.WL p)))
 rw [Scale.res_div G.mod_one ((Track.A_mod p G).pow k) nt,
  dc7,Scale.res_pow (Track.A_mod p G),gap]
lemma zp3:gap p G 5<=G.res (B5 p):=by
 rw [←qEw p G,
  J3 (qEs p G _) (yQ p G)]
 exact W5 (YO p).1
lemma zyW:¬ G.Tiny (B5 p):=by
 intro h
 have inv:G.Mod (1/Abar p^5)⁻¹:=by
  rw [one_div,inv_inv];exact (Track.A_mod p G).pow _
 exact h ((Grow.inverse inv (one_div_pos.mpr (pow_pos (Track.A_pos p) 5)).ne').trans
  (M4 (one_div_pos.mpr (pow_pos (Track.A_pos p) 5)).le (YO p).1))
lemma zyT:G.Mod (B5 p/Nbar p):=by
 rw [JJ]
 exact(yQ p G).mul (dbj (Fi p G))
end
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma SX (s:Scene p):(a.store s).dim=G.res (weight (dC s)) :=
 a.NL _ (by (refine(ask (ad (ad start p) s) _).use ?_;rintro⟨⟨_,p⟩,s⟩);rfl)
variable[track:Track p G](s:Scene p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma rough :
  |(a.store s).dim - G.res (prize p)| <= G.res (B5 p)*(G.res (Nbar p))^2:=by
 have h : |weight (dC s) - prize p| <= B5 p*(Nbar p)^2:=by
  (refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩);exact stake_rough s
 have u:=Track.weight_mod (dC s) G
 have v:=Ik p G
 have w:=yQ p G
 have z:=mK p G
 have e:=(J3 (u.sub v).abs (w.mul (z.pow 2))).mpr (W5 h)
 rw [Scale.res_abs (u.sub v),Scale.res_sub u v,L3 w (z.pow 2),Scale.res_pow z] at e
 rw[a.SX];exact e
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma clear (e:(pred (ad (ad start p) s) (λ(ρ:(ρ:(_:Unit)×Stage)×Board ρ.2)=>ρ.2.n Hue.fog=0))) :
  |(a.store s).dim - G.res (prize p)| <= G.res (B5 p)/G.res (Nbar p):=by
 have h : |weight (dC s) - prize p| <= B5 p/Nbar p:=by
  (revert e;refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩ e);exact stake_clear s e
 have u:=Track.weight_mod (dC s) G
 have v:=Ik p G
 have t:=(J3 (u.sub v).abs (zyT p G)).mpr (W5 h)
 rw [Scale.res_abs (u.sub v),Scale.res_sub u v,
  Scale.res_div (yQ p G) (mK p G) (Fi p G)] at t
 rw[a.SX];exact t
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qCo (e:(pred (ad (ad start p) s) (λ(ρ:(ρ:(_:Unit)×Stage)×Board ρ.2)=>ρ.2.n Hue.fog=ρ.1.2.spec))) :
  |(a.store s).dim - (G.res (prize p) - G.res (B5 p)*G.res s.count)| ≤
   G.res (B5 p)/G.res (Nbar p):=by
 have h : |weight (dC s) - (prize p - B5 p*s.count)| <= B5 p/Nbar p:=by
  (revert e;refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩ e);exact stake_mist s e
 have u:=Track.weight_mod (dC s) G
 have v:=Ik p G
 have w:=yQ p G
 have k:G.Mod (weight (dC s) - (prize p - B5 p*s.count)):=by
  apply ddf
  rw [abs_one]
  exact h.trans ((div_le_self (Fo p).le (Ei p)).trans (YO p).2)
 have d:G.Mod (B5 p*s.count):=by
  convert k.sub (u.sub v) using 1
  ring
 have m:G.Mod s.count:=by
  have y:=(dbj (zyW p G)).mul d
  rwa [inv_mul_cancel_left₀ (Fo p).ne'] at y
 have t:=(J3 k.abs (zyT p G)).mpr (W5 h)
 rw [Scale.res_abs k,Scale.res_sub u (v.sub d),Scale.res_sub v d,L3 w m,
  Scale.res_div w (mK p G) (Fi p G)] at t
 rw[a.SX];exact t
end EllipticRank.Geo.Console
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
open scoped Classical
structure Ports (A:Type) where
 a:A
 b:A
 c:A
 ab:a≠b
 ac:a≠c
 bc:b≠c
namespace Ports
variable{A:Type}(p:Ports A)
abbrev Msg(A):=A->Bool
def key(u:Msg A):Trio:=(u p.a,u p.b,u p.c)
def set (v:Trio->Trio) (u:Msg A):Msg A :=
 let t:=v (p.key u)
 λi=>if i=p.a then t.1 else if i=p.b then t.2.1 else if i=p.c then t.2.2 else u i
@[simp] theorem qLM (v u):p.key (p.set v u)=v (p.key u):=by
 simp[key,set,p.ab.symm,p.ac.symm,p.bc.symm]
lemma ze4 (v:Equiv.Perm Trio) (u):p.set v.symm (p.set v u)=u:=by
 funext i
 rw [set];simp only [qLM,Equiv.symm_apply_apply]
 split_ifs <;> simp_all[key,set]
def perm (v:Equiv.Perm Trio):Equiv.Perm (Msg A) :=
 ⟨p.set v,p.set v.symm,p.ze4 v,p.ze4 v.symm⟩
lemma beam (x y z) (h:Trio.basis x y z) :
  ∃ v:Equiv.Perm (Msg A), ∀ u,p.key (v u)=(x (p.key u),y (p.key u),z (p.key u)):=by
 let f (i:Trio):=(x i,y i,z i)
 exact ⟨p.perm (Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
  intro i j e;simp[f] at e;exact h i j e.1 e.2.1 e.2.2))),p.qLM _⟩
def braid:Equiv.Perm (Msg A) :=
 Function.Involutive.toPerm (λu i=>if i=p.a then u p.a ^^ u p.b else u i)
  (by intro u;funext i;by_cases h:i=p.a <;> simp[h,p.ab.symm])
end Ports
def Pier(A:SB.{0}):SB.{0}:=(obj (ad start A) (λρ=>Ports ρ.2))
namespace Pier
variable{A:SB.{0}}(p:Pier A)
def fst:A:=(by refine(im (ad (ad start A) p) _).pick ?_;exact(λρ=>ρ.2.a))
def snd:A:=(by refine(im (ad (ad start A) p) _).pick ?_;exact(λρ=>ρ.2.b))
def thd:A:=(by refine(im (ad (ad start A) p) _).pick ?_;exact(λρ=>ρ.2.c))
def braid:HPerm (Packet A):=(by refine(im (ad (ad start A) p) _).pick ?_;exact(λρ=>Ports.braid ρ.2))
def pair:HFinset A:=(by refine(im (ad (ad start A) p) _).pick ?_;exact(λρ=>{ρ.2.a,ρ.2.b}))
lemma ne3:thd p∉pair p:=by (refine(ask (ad (ad start A) p) _).use ?_;rintro⟨⟨_,A⟩,p⟩);simp[p.ac.symm,p.bc.symm]
lemma pair_size:HFinset.card (pair p)=2:=by (refine(ask (ad (ad start A) p) _).use ?_;rintro⟨⟨_,A⟩,p⟩);simp[p.ab]
lemma pure:Pure (braid p) (pair p):=by
 constructor
 · intro x y
   refine (ask (ad (ad (ad (ad start A) p) x) y) _).use ?_
   rintro ⟨⟨⟨⟨_,A⟩,p⟩,x⟩,y⟩
   simp [Ports.braid,p.ab.symm]
   intro h;rw [h];simp
 · right;intro x i
   refine (ask (ad (ad (ad (ad start A) p) x) i) _).use ?_
   rintro ⟨⟨⟨⟨_,A⟩,p⟩,x⟩,i⟩
   simp [Ports.braid,p.ab.symm]
   grind
def zI (w:Form):(Arr (Sea A) (Sea A)) :=
 (by refine(im (ad (ad (ad start Reed) A) p) _).pick ?_;exact(λρ u r x=>w (Ports.key ρ.2 (u r))))
def At (w:Form) (q:HPerm (Sea A)) (i:A) :=
 ∀ u r,q u r i=zI p w u r (fst p)
private def peg (w:Form) (v:Packet A):ND Bool :=
 (by refine(im (ad (ad (ad start A) p) v) _).pick ?_;exact λρ=>w (Ports.key ρ.1.2 ρ.2))
private lemma DM (w:Form) (v:Sea A) (r:Reed) :
  zI p w v r (fst p)=peg p w (v r):=by
 refine (ask (ad (ad (ad (ad (ad start Reed) A) p) v) r) _).use ?_
 rintro⟨⟨⟨⟨⟨_,I⟩,A⟩,p⟩,v⟩,r⟩;rfl
private lemma zhM (x y z:Form) (h:Trio.basis x y z) :
  ∃ g:HPerm (Packet A), ∀ v,g v (fst p)=peg p x v/\g v (snd p)=peg p y v/\g v (thd p)=peg p z v:=by
 let g:HPerm (Packet A):=by
  refine (im (ad (ad start A) p) _).pick ?_
  exact λρ=>(Ports.beam ρ.2 x y z h).choose
 refine ⟨g,?_⟩
 intro v;unfold g
 refine (ask (ad (ad (ad start A) p) v) _).use ?_
 rintro ⟨⟨⟨_,A⟩,p⟩,v⟩
 have e:=(Ports.beam p x y z h).choose_spec v
 exact⟨HY Prod.fst e,HY (Prod.fst ∘ Prod.snd) e,HY (Prod.snd ∘ Prod.snd) e⟩
lemma beam (x y z) (h:Trio.basis x y z) :
  ∃ q,At p x q (fst p)/\At p y q (snd p)/\At p z q (thd p):=by
 obtain ⟨g,hg⟩:=zhM p x y z h
 refine ⟨align g,?_,?_,?_⟩
 · intro u r;rw [DM,fK];exact (hg _).1
 · intro u r;rw [DM,fK];exact (hg _).2.1
 ·intro u r;rw[DM,fK];exact(hg _).2.2
private lemma zOF {x y w:Form} (a b:Packet A)
  (h:a (fst p)=peg p x b) (k:a (snd p)=peg p y b)
  (e:∀ i,w i=(x i ^^ y i)):braid p a (fst p)=peg p w b:=by
 revert h k
 refine (ask (ad (ad (ad (ad start A) p) a) b) _).use ?_
 rintro ⟨⟨⟨⟨_,A⟩,p⟩,a⟩,b⟩ h k
 simp [Ports.braid,e]
 exact congrArg₂ (λa b:Bool=>a ^^ b) h k
lemma xor {x y w:Form} {q}
  (h:At p x q (fst p)) (k:At p y q (snd p)) (e:∀ i,w i=(x i ^^ y i)) :
  At p w (hetrans q (align (braid p))) (fst p):=by
 intro u r
 have a:=h u r
 have b:=k u r
 rw [DM] at a b
 rw [hetrans_apply,fK,DM]
 exact zOF p _ _ a b e
end OAI.NumberTheory.RankCircuits.XTR.Reef.Pier
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM Current Kayak
def wind:(ND ℕ):=idx^800000000
lemma CY:(wind:(ND ℝ))=(idx:(ND ℝ))^800000000:=by
 exact hnatCast_pow _ _
lemma zN6:10<=wind:=by
 have z:Grow (2:ND ℝ) 10 1 :=
  (M4 (by norm_num) (by norm_num:(10:ND ℝ)<=2^4)).trans
    ((Z5 _).powOne 4)
 have e:=(idx_growth.2.1.lt_of_mod z idx_growth.1.le).le
 have d:(10:ND ℝ)<=wind:=by
  rw [CY]
  exact e.trans (le_self_pow₀ ((by norm_num:(1:ND ℝ)<=10).trans e) (by decide))
 apply (dbJ (α:=ℝ)).mp
 rw[hnatCast_ofNat];exact d
def H3(n:(ND ℕ)):(ND ℝ):=(n:(ND ℝ))^wind
lemma SN (n:(ND ℕ)):(n:(ND ℝ))<= H3 n:=by
 have p:0<wind:=lt_of_lt_of_le (by norm_num) zN6
 unfold H3;(revert p;refine (ask (ad (ad start wind) n) _).use ?_;rintro ⟨⟨_,cap0⟩,n⟩ p)
 exact_mod_cast Nat.le_self_pow p.ne' n
lemma qBG:H3 1=1:=by unfold H3;(refine(ask (ad start wind) _).use ?_;rintro⟨_,cap0⟩);simp
lemma qBF (m n):H3 (m*n)=H3 m*H3 n:=by
 unfold H3;(refine(ask (ad (ad (ad start m) n) wind) _).use ?_;rintro⟨⟨⟨_,m⟩,n⟩,cap2⟩);simp[mul_pow]
lemma qBE {m n} (h:m<=n):H3 m<= H3 n:=by
 unfold H3;(revert h;refine(ask (ad (ad (ad start m) n) wind) _).use ?_;rintro⟨⟨⟨_,m⟩,n⟩,cap3⟩ h);gcongr
set_option maxHeartbeats 450000 in
lemma qBB (n:(ND ℕ)):H3 (n/4)*1000000<= H3 n:=by
 have a:1000000<= H3 4:=by
   have p:=zN6
   unfold H3;(revert p;refine (ask (ad start wind) _).use ?_;rintro ⟨_,cap0⟩ p);push_cast;exact le_trans (by norm_num)
     (pow_le_pow_right₀ (by norm_num) p)
 exact le_trans (mul_le_mul_of_nonneg_left a (by (linarith only [trop_hnatCast (n/4),SN (n/4)])))
   (by rw[← qBF];exact qBE (by (refine(ask (ad start n) _).use ?_;rintro⟨_,n⟩);exact Nat.div_mul_le_self ..))
lemma qBC (n:(ND ℕ)) (h:(0:(ND ℝ))<n) :
  H3 n=hexp (wind*hlog n):=by
 unfold H3;(revert h;refine (ask (ad (ad start n) wind) _).use ?_;rintro ⟨⟨_,n⟩,cap2⟩ h)
 rw[Real.exp_nat_mul,Real.exp_log h]
lemma qBA:(Much ledgerD.v 1 (H3 bank)):=by
 rw [qBC bank (by (linarith only [base_cast,(Slack_growth 700000000).1])),show (bank:(ND ℝ))=Slack 700000000 from rfl]
 have a:=hexp_gap (hlog (Q 510000000)) (wind*hlog (Slack 700000000))
  (by rw [hlog_Q,Q_exp];exact ((Q_large _).2.lt_of_mod (Z5 _) (Q_large _).1.le).le)
  (by
   have h:(1:ND ℝ)<=hlog (Slack 700000000):=by
    have k:∀ x:ND ℝ,2*2<=x->hlog 2+hlog 2<=hlog x:=by
      (refine (ask start _).use ?_;intro)
      intro x e
      rw [←Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) e
    exact (by linarith only [hlog_two.1]:(1:ND ℝ)<=hlog 2+hlog 2).trans
      (k _ ((by norm_num:(2:ND ℝ)*2<=2^128).trans qM))
   rw [CY]
   exact PU (pow_pos idx_growth.1 _) (zero_lt_one.trans_le h))
  (by
   have k:∀ x:ND ℝ,2*2<=x->hlog 2+hlog 2<=hlog x:=by
    (refine (ask start _).use ?_;intro)
    intro x e
    rw [←Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) e
   have e:(1:ND ℝ)<=hlog (Slack 700000000) :=
    (by linarith only [hlog_two.1]:(1:ND ℝ)<=hlog 2+hlog 2).trans
      (k _ ((by norm_num:(2:ND ℝ)*2<=2^128).trans qM))
   have j:=pow_pos idx_growth.1 700000000
   have w:=(deC j).mp (ln_Slack_bound 700000000).2
   have v:=(idx_growth.2.1.mul_cancel_right j.ne')
   rw [FU,←pow_succ'] at v
   have y:Much 2 ((idx:ND ℝ)^700000000) wind:=by
    rw [CY]
    exact v.trans_grow (M4 (deK idx_growth.1.le _)
      (pow_le_pow_right₀ (idx_growth.2.1.le_one idx_growth.1) (by decide)))
   have q:=(y.mul_cancel_right (zero_lt_one.trans_le e).ne').mul_bounded (Z5 _)
   exact q.of_bound (logQ_large _).1.le (by nlinarith only [w,e,j]))
 rw [hlog_Q,Q_exp] at a
 unfold ledgerD;(exact Much.shrink a ((QS_cmp 510000000).1))
lemma zOe:(Grow ((idx:(ND ℝ))) ((wind:(ND ℝ))) 1):=by
 rw [CY]
 refine ⟨800000000,?_⟩
 rw[abs_pow,abs_one,XU,max_eq_right ((idx_growth.2.1.le_two idx_growth.1).trans (le_abs_self _))]
private lemma qBy (i:ℕ) :
   Much 2 ((wind:ND ℝ)*hlog (Q i)) (hlog (Q (i+1))):=by
 have b:hlog (Q 0)<=hlog (Q i):=by
   rcases (Nat.zero_le i).eq_or_lt with h|h
   · rw [h]
   · (exact (Much.lt_of_mod (logQ_gap h) (dbG _) (((logQ_large i).1).le)).le)
 have y:=idx_growth.2.2.trans_grow (M4 (logQ_large _).1.le b)
 have t:Grow (hlog (Q i)) (idx:ND ℝ) 1 :=
   ((y.scaleLess.grow).expand (Z5 _)).trans (dbG _)
 exact ((logQ_gap (show i < i+1 by omega)).lower
   ((zOe.expand t).mulOne (dbG _))).toWeaker
lemma qBz (i:ℕ):H3 (QN i)<=Q (i+1)/2:=by
 have p:(0:ND ℝ)<QN i:=by rw [QN_cast];exact (Q_large i).1
 have u:H3 (QN i)=hexp (wind*hlog (Q i)):=by
  simpa only [QN_cast] using qBC (QN i) p
 have d:2<=hexp (wind*hlog (Q i)):=by
  rw [← u]
  exact ((Q_large i).2.le_two (Q_large i).1).trans ((QN_cast i).symm.trans_le (SN _))
 have a:=hexp_gap _ _ d (logQ_large _).1 (qBy i)
 rw [hlog_Q (i+1),Q_exp, <- u] at a
 rw [le_div_iff₀ zero_lt_two]
 apply le_of_lt
 exact a.lt_of_mod ((dbG _).mulOne (Z5 _)) (Q_large _).1.le
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj Housing NSA.Lift
open scoped Classical
variable{G:TD}{kx:Sig G}{C:HX G kx}
namespace Console
variable{p:(ND Stage)}{V:C.Obj}(a:Console p V)
open FW
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def SA(r:F3 p):=∀ f,a.loss r f<=gap p G 19
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def toll(p:(ND Stage)) (G:TD):=G.res (B5 p)/(G.res (Nbar p))^200
variable[track:Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma SA.allowance {r} (h:a.SA r) (f:Steps p) :
  a.loss r f+gap p G 30<=toll p G:=by
 unfold toll
 refine (ddI (h f) _).trans ?_
 have h₁:gap p G 19+gap p G 30<=gap p G 6:=by
  have g:=Track.te p G 18
  have d:=Track.kE p G (show 19<=30 by decide)
  have e:=Track.kE p G (show 6<=18 by decide)
  linarith only [g,d,e,Track.gap_nonneg p G 19]
 apply h₁.trans
 have h₂:(G.res (Nbar p))^200<=G.res (Abar p):=by
  rw [Track.A_rule,Scale.res_pow (mK p G)]
  exact pow_le_pow_right₀ (zp0 p G) (by decide)
 apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (zp0 p G)) _)).mpr
 rw [WU]
 refine (GX h₂ (Track.gap_nonneg p G _)).trans ?_
 have e:=Track.kQ p G 1 5
 rw [pow_one] at e
 exact e.le.trans (zp3 p G)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma SA.single {r} (h:a.SA r) (f:Steps p) :
  a.loss r f<=toll p G :=
 le_trans (YZ (Track.gap_nonneg p G 30))
  (SA.allowance a h f)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qG0 (s:Scene p) (i:Color) (hi:s.Pending i) :
  (a.store (s.push i 1)).dim<=(a.head (move hi)).dim+gap p G 30:=by
 let m:V6 p:=(by refine (im (ad (ad start p) (move hi)) _).pick ?_;exact λρ=>Step.head ρ.2)
 have e:weight (dC (s.push i 1))<=weight m+1/(Abar p)^30:=by
  unfold m
  unfold move
  (revert hi;refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩ hi)
  dsimp only at hi ⊢; rw [wB hi]
  exact Step.head_stake ⟨s,i,hi⟩
 rw [a.SX,head,a.NL m (by
  unfold m
  (refine (ask (ad (ad start p) (move hi)) _).use ?_;rintro ⟨⟨_,p⟩,f⟩)
  rfl)]
 have wm:=Track.weight_mod m G
 have ws:=Track.weight_mod (dC (s.push i 1)) G
 have d:=qEs p G 30
 rw [←qEw p G,←ddt wm d,J3 ws (wm.add d)]
 exact W5 e
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma short {r} (h:a.SA r) (s:Scene p) (i:Color) (hi:s.Pending i) :
  (a.store (s.push i 1)).dim - ((a.march r s i).image (a.store s)).dim<=toll p G:=by
 let f:=move hi
 have sub:a.head f<=a.store s:=by
  unfold f
  apply a.view_mono
  unfold move
  (revert hi;refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩ hi)
  dsimp only at hi ⊢; rw [wB hi]
  exact λ _ h=>⟨h.1,h.2.1⟩
 have sm:=Sub.dim_mono ((a.run r f).image_mono sub)
 have rk:a.loss r f+((a.run r f).image (a.head f)).dim=(a.head f).dim :=
  Hom.dim_inf_ker_add_image ..
 rw [a.rE r _ _ hi]
 refine le_trans ?_ (SA.allowance a h f)
 linarith only[a.qG0 s i hi,rk,sm]
end Geo.Console
end OAI.NumberTheory.EllipticRank
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
lemma RS {F:Frame} (v:V F) (j:(letters F).Key) (i d)
  (P:Ports):
  (temper v (j.rename i d)).dawn (P:=P)=(temper v j).dawn.shift (δ v d):=by
 simp [Slab.dawn,temper,seed,Alphabet.Key.rename]
 rw[Slab.reveals_shift _ (λ _=>δ v j.time) (δ v d)]
lemma zIf {F:Frame} {X:Material F} (p:Assign X) (v:V F) (j:(letters F).Key)
  (i:(letters F).Socket) (d:ℝ)
  (b:X.Timely (temper v (j.rename i d)) (p (j.rename i d))):
  (X.late (-δ v d)).Timely (temper v j) ((p.inner i d) j):=by
 intro P
 have l:=Test.shift_mono (b P) (-δ v d)
 rw [Test.pull_shift,RS,Test.shift_shift,add_neg_cancel,Test.shift_zero] at l
 rw[Slab.dawn_late];exact l
lemma zIg {F:Frame} {X:Material F} (p:Assign X) (v:V F) (j:(letters F).Key)
  (i:(letters F).Socket) (d:ℝ)
  (b:X.Timely (temper v j) (p j)):
  (X.late (δ v d)).Timely (temper v (j.rename i d)) (p.outer i d (j.rename i d)):=by
 intro P
 rw [Slab.dawn_late,RS,← Test.pull_shift,Assign.outer_rename]
 exact Test.shift_mono (b P) _
lemma zIe {F:Frame} {X:Material F} (p:Assign X) (v:V F) (j:(letters F).Key)
  (f i:(letters F).Socket) (d:ℝ) (l:0<=d)
  (h:X.Timely (temper v (j.rename i d)) (p (j.rename i d))):
  X.Timely (temper v (j.rename f 0)) ((p.inner i d).outer f 0 (j.rename f 0)):=by
 intro P
 rw [RS,(δ v).map_zero,Test.shift_zero,Assign.outer_rename]
 refine le_trans ?_ (h P)
 rw [RS]
 exact Test.pull_mono (Test.le_shift _ (δ_nn _ l)) _
namespace Firing
variable{z:Input}{ω:Oracle.Eye}{v:Mode z}{x y:Bed z}
lemma like {a b:Bed z} {f:Link x y} {g:Link a b}
  (s:f.Sink ω) (ha:a.Ready) (hb:b.Ready)
  (e:b.stage=y.stage)
  (m:g.mix.Marginal f.mix)
  (t:f.Timely -> g.Timely):
  g.Sink ω:=by
 refine ⟨ha,hb,t s.timely,?_⟩
 rw [Scan.marginal ω _ _ (ha.prod hb).sound m,Bed.rate,e]
 exact s.bound
def stepIn (p:Firing x) (v:Mode z) (i:Socket (abc z)) (d:(ND ℝ)):
  Firing (x.late (-gap v d)) :=
 (by refine(im (GB (fgI z (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) i (KF C3)) d C2) _ (d:=?_)).pick ?_;(constructor;(apply Q2;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));(apply K1;(iterate 3 apply Y1);apply W1;exact KF (KF (KF C3));exact KF (KF C3);(apply mapV;(apply K1;(iterate 3 apply Y1);apply W1;exact KF (KF (KF C3));exact C3;exact UF;rfl;rfl));rfl;rfl)));exact(λρ=>Assign.inner ρ.1.1.1.2 ρ.1.2 ρ.2))
def stepOut (p:Firing x) (v:Mode z) (i:Socket (abc z)) (d:(ND ℝ)):
  Firing (x.late (gap v d)) :=
 (by refine(im (GB (fgI z (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) i (KF C3)) d C2) _ (d:=?_)).pick ?_;(constructor;(apply Q2;apply Y1;apply Y1;apply W1;exact KF (KF (KF C3));(apply K1;(iterate 3 apply Y1);apply W1;exact KF (KF (KF C3));exact KF (KF C3);(apply K1;(iterate 3 apply Y1);apply W1;exact KF (KF (KF C3));exact C3;exact UF;rfl;rfl);rfl;rfl)));exact(λρ=>Assign.outer ρ.1.1.1.2 ρ.1.2 ρ.2))
variable{p:Firing x}(i:Socket (abc z)){d:(ND ℝ)}
private lemma zDN {j:Key (abc z)}
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {V0:∀ i,V (F i)} {D:Γ->ℝ} {J:∀ i,(letters (F i)).Key} {I:∀ i,(letters (F i)).Socket} {P:∀ i,Assign (X i)}
   (hF:Val C z.f F) (hx:Val C x X) (hv:Val C v V0) (hd:Val C d D) (hj:Val C j J) (hi:Val C i I) (hp:Val C p P):
   (fuel v j).stage=(fuel v (j.rename i d)).stage ∧
   ((p.stepIn v i d).send v j).mix.Marginal (p.send v (j.rename i d)).mix ∧
   ((p.send v (j.rename i d)).Timely->((p.stepIn v i d).send v j).Timely) ∧
   ((p.stepOut v i d).send v (j.rename i d)).mix.Marginal (p.send v j).mix ∧
   ((p.send v j).Timely->((p.stepOut v i d).send v (j.rename i d)).Timely) ∧
   (j.store∉i.range->(p.stepOut v i d).send v j=0):=by
 have hG:Val C (gap v d) (a:=λt=>ℝ) (λt=>δ (V0 t) (D t)):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hd;rfl;rfl)
 have hR:Val C (j.rename i d) (a:=λt=>(letters (F t)).Key) (λt=>(J t).rename (I t) (D t)):=by
   (apply K1;(iterate 4 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;exact hj;rfl;rfl)
 have hL:Val C (fuel v j) (a:=λt=>Material (F t)) (λt=>temper (V0 t) (J t)):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hj;rfl;rfl)
 have hB:Val C (fuel v (j.rename i d)) (a:=λt=>Material (F t)) (λt=>temper (V0 t) ((J t).rename (I t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hR;rfl;rfl)
 have hM:Val C (x.late (-gap v d)) (a:=λt=>Material (F t)) (λt=>(X t).late (-δ (V0 t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;(apply mapV;exact hG);rfl;rfl)
 have hN:Val C (x.late (gap v d)) (a:=λt=>Material (F t)) (λt=>(X t).late (δ (V0 t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hG;rfl;rfl)
 have hP:Val C (p.stepIn v i d) (a:=λt=>Assign (X t)) (λt=>(P t).inner (I t) (D t)):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hi;exact hd;rfl;rfl)
 have hQ:Val C (p.stepOut v i d) (a:=λt=>Assign (X t)) (λt=>(P t).outer (I t) (D t)):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hi;exact hd;rfl;rfl)
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hL;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hB;rfl;rfl)));intro t);rfl
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hM;exact hL;rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hB;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hM;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hM;exact hP;exact hv;exact hj;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hR;rfl;rfl);rfl;rfl)));intro t);exact ⟨_,.refl _,λ _ _ => .rfl⟩
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hR;rfl;rfl));(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hM;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hM;exact hP;exact hv;exact hj;rfl;rfl))));intro t)
   exact zIf (P t) (V0 t) (J t) (I t) (D t)
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hN;exact hB;rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hL;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hN;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hN;exact hQ;exact hv;exact hR;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hj;rfl;rfl);rfl;rfl)));intro t)
   try dsimp only
   rw [Assign.outer_rename]
   exact ⟨_,.refl _,λ _ _ => .rfl⟩
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hj;rfl;rfl));(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hN;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hN;exact hQ;exact hv;exact hR;rfl;rfl))));intro t)
   exact zIg (P t) (V0 t) (J t) (I t) (D t)
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply negV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hi;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hj;rfl;rfl)));(apply eqV;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hN;exact hQ;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hN;exact hL;rfl;rfl))));intro t b)
   simp[Assign.outer,b] <;> rfl
private lemma steps (p:Firing x) (v:Mode z) (d:(ND ℝ)) (j:Key (abc z)):
  (fuel v j).stage=(fuel v (j.rename i d)).stage ∧
  ((p.stepIn v i d).send v j).mix.Marginal (p.send v (j.rename i d)).mix ∧
  ((p.send v (j.rename i d)).Timely->((p.stepIn v i d).send v j).Timely) ∧
  ((p.stepOut v i d).send v (j.rename i d)).mix.Marginal (p.send v j).mix ∧
  ((p.send v j).Timely->((p.stepOut v i d).send v (j.rename i d)).Timely) ∧
  (j.store∉i.range->(p.stepOut v i d).send v j=0):=by
 let C:=(GB (fgI z (fgK z (GB (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) v (Q2 (Y1 W1 L2))) d C2) j (KF C3)) i (KF (KF C3))) p (Q2 (Y1 (Y1 W1 (KF (KF (KF C3)))) (KF (KF C3)))))
 exact zDN i (z:=z) (p:=p) (v:=v) (d:=d) (j:=j) (C:=C) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma Ok.stepIn (hp:p.Ok ω v) (md:z.G.Mod d):
  (p.stepIn v i d).Ok ω v:=by
 have a:(x.late (-gap v d)).Ready:=hp.1.late (cO v md).neg
 refine ⟨a,λj k => ?_⟩
 have s:=hp.2 _ (((stock z).qK i md j).mpr k)
 have e:=steps i p v d j
 exact like s a (uB ω v k).ready e.1 e.2.1 e.2.2.1
lemma zo8 (d:(ND ℝ)) (j:Key (abc z)):
  j.store∈i.range -> ∃ u:Key (abc z),u.rename i d=j:=by
 (refine (askWire (GB (fgK z (fgI z (GB MB z.f C2) i UF) j L2) d C2) _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (KF C3);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF C3);exact C3;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF C3);exact L2;rfl;rfl));(apply someV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (KF C3)));(case q=>exact λρ=>ρ.2.rename ρ.1.1.1.2 ρ.1.2=ρ.1.1.2);(case k=>intro;apply laterV;(apply eqV;(apply K1;(iterate 4 apply Y1);apply W1;exact u0 z (KF (KF C3));exact KF C3;exact L2;exact UF;rfl;rfl);exact C3);rfl))));intro ρ)
 exact Alphabet.Key.mem_range ρ.1.1.2 ρ.2 ρ.1.2
lemma Ok.stepOut (hp:p.Ok ω v) (md:z.G.Mod d):
   (p.stepOut v i d).Ok ω v:=by
 have a:(x.late (gap v d)).Ready:=hp.1.late (cO v md)
 refine ⟨a,λj k => ?_⟩
 by_cases h:j.store∈i.range
 · obtain ⟨j,rfl⟩:∃ u:Key (abc z),u.rename i d=j:=by
    exact zo8 i d j h
   have s:=hp.2 _ (((stock z).qK i md j).mp k)
   have e:=steps i p v d j
   exact like s a (uB ω v k).ready e.1.symm e.2.2.2.1 e.2.2.2.2.1
 · rw [(steps i p v d j).2.2.2.2.2 h]
   exact Link.sink_zero a (uB ω v k).ready
private lemma zDS {g:Guard (abc z)}
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {V0:∀ i,V (F i)} {D:Γ->ℝ} {G:∀ i,(letters (F i)).Guard} {I:∀ i,(letters (F i)).Socket} {P:∀ i,Assign (X i)}
   (hF:Val C z.f F) (hx:Val C x X) (hv:Val C v V0) (hd:Val C d D) (hg:Val C g G) (hi:Val C i I) (hp:Val C p P):
   P2 ((p.panel v (g.move i d)).late (-gap v d)) ((p.stepIn v i d).panel v g) ∧
   P2 ((p.panel v g).late (gap v d)) ((p.stepOut v i d).panel v (g.move i d)):=by
 have hG:Val C (gap v d) (a:=λt=>ℝ) (λt=>δ (V0 t) (D t)):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hd;rfl;rfl)
 have hM:Val C (x.late (-gap v d)) (a:=λt=>Material (F t)) (λt=>(X t).late (-δ (V0 t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;(apply mapV;exact hG);rfl;rfl)
 have hN:Val C (x.late (gap v d)) (a:=λt=>Material (F t)) (λt=>(X t).late (δ (V0 t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hG;rfl;rfl)
 have hP:Val C (p.stepIn v i d) (a:=λt=>Assign (X t)) (λt=>(P t).inner (I t) (D t)):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hi;exact hd;rfl;rfl)
 have hQ:Val C (p.stepOut v i d) (a:=λt=>Assign (X t)) (λt=>(P t).outer (I t) (D t)):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hi;exact hd;rfl;rfl)
 constructor
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hM;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hd;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;rfl;rfl);exact hg;rfl;rfl);rfl;rfl);rfl;rfl);(apply mapV;exact hG);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hM;exact hP;exact hv;exact hg;rfl;rfl)));intro t)
   have e:=((P t).zc6 (V0 t) (G t) (I t) (D t)).shift (-δ (V0 t) (D t))
   rw [Test.shift_shift,add_neg_cancel,Test.shift_zero] at e
   exact e
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hN;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hg;rfl;rfl);exact hG;rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hN;exact hQ;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hd;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;rfl;rfl);exact hg;rfl;rfl);rfl;rfl);rfl;rfl)));intro t)
   have e:=((P t).outer (I t) (D t)).zc6 (V0 t) (G t) (I t) (D t)
   rw [Assign.inner_outer] at e
   exact e.symm
private lemma zDR (p:Firing x) (v:Mode z) (d:(ND ℝ)) (g:Guard (abc z)):
  P2 ((p.panel v (g.move i d)).late (-gap v d)) ((p.stepIn v i d).panel v g) ∧
  P2 ((p.panel v g).late (gap v d)) ((p.stepOut v i d).panel v (g.move i d)):=by
 let C:=(GB (fgI z (fgG z (GB (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) v (Q2 (Y1 W1 L2))) d C2) g (KF C3)) i (KF (KF C3))) p (Q2 (Y1 (Y1 W1 (KF (KF (KF C3)))) (KF (KF C3)))))
 exact zDS i (z:=z) (p:=p) (v:=v) (d:=d) (g:=g) (C:=C) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
variable(ω v)
lemma move {g} (hg:(stock z).Ok g) (md:z.G.Mod d):
   charge ω v (g.move i d)=charge ω v g:=by
 have hm:=hg.move i md
 have m:z.G.Mod (gap v d):=cO v md
 apply UJ
 · have a:=(j8 ω v hm).ok
   refine le_trans ?_ ((a.stepIn i md).le hg)
   rw [charge,← Song.price_late ω (n3 _ v a.1 hm) m.neg]
   refine le_of_eq (price_eq ω ((n3 _ v a.1 hm).late m.neg)
    (n3 _ v (a.stepIn i md).1 hg) ?_)
   exact (zDR i (back v (g.move i d)) v d g).1
 · have a:=(j8 ω v hg).ok
   refine le_trans ?_ ((a.stepOut i md).le hm)
   rw [charge,← Song.price_late ω (n3 _ v a.1 hg) m]
   refine le_of_eq (price_eq ω ((n3 _ v a.1 hg).late m)
    (n3 _ v (a.stepOut i md).1 hm) ?_)
   exact(zDR i (back v g) v d g).2
end EllipticRank.Forge.Firing
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
open scoped BigOperators
open ShelfModel Transfer Transfer.Prog
private lemma invM:z.G.Tiny z.M⁻¹ :=
 (z.g_size.2.1.trans_grow (M4 z.g_size.1 z.g_size.2.2)).invTiny
def dust(z:Input):(ND ℝ):=(by refine(imB1 (adB1 start z.2) _).pick ?_;exact(λρ=>Inv.Scale.dust ρ.2.s))
lemma zIz:z.G.Tiny (dust z):=by
 have:0<=dust z/\dust z<=z.M⁻¹:=by
  have h:1<=z.M:=(z.g_size.2.1.lt_of_mod (Q6 _) z.g_size.1).le.trans z.g_size.2.2
  obtain ⟨j,A,r⟩:=exists_rep_hy z.f
  have hm:XB j z.M (λi=>((A i).s.M:ℝ)) :=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
  have hd:XB j (dust z) (λi=>Inv.Scale.dust (A i).s) :=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
  refine (tr_and _ _ _ _ (ple (rep_std j (0:ℝ)) hd) (ple hd (pii hm))).mpr ?_
  filter_upwards [(ple (rep_std j (1:ℝ)) hm).mp h] with i h
  let F:=A i
  unfold Inv.Scale.dust Inv.Scale.H
  refine ⟨by positivity,inv_anti₀ (by positivity) (le_self_pow₀ h ?_)⟩
  have:0<F.s.J:=lt_of_lt_of_le (by decide) F.s.large
  positivity
 exact(M4 this.1 this.2).trans_much invM
namespace Quote
variable(m:Mill z){a b c:z.Reg}[z.G.Small z.Ω]
lemma WP:0<z.G.res (hcard z.Ω):=by
 have h:1<=(hcard z.Ω:(ND ℝ)):=by
  obtain ⟨j,A,r⟩:=exists_rep_hy z.f
  have ra:XB j z.Ω (λi=>(A i).roll.Ω) :=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
  apply (ple (rep_std j (1:ℝ)) (phnat (rep_hcard ra))).mpr
  refine Filter.Eventually.of_forall λi => ?_
  exact_mod_cast (Nat.card_pos (α:=(A i).roll.Ω))
 have l:1<=z.G.res (hcard z.Ω):=by
  rw [← z.G.res_one]
  exact (J3 z.G.mod_one (z.G.small_mod z.Ω)).mpr (W5 h)
 exact zero_lt_one.trans_le l
private lemma qzh {Γ:Type 2} {C:Context Γ} (d:Image C (ND ℝ))
 (f:∀ t,d.ty t) {j:Stage} (s:Sample->Γ) (g:C.valid j s):
 XB j (d.pick f) (λi=>f (s i)):=rep_read _ _ _ _ _ _ _ (C.sound g)
def tG (f:Arr z.Ω (ND ℝ)):ND ℝ :=
 (by refine(imB1 (adB1 (adB1 start z.f) f) _).pick ?_;exact(λρ=>𝔼 i,ρ.2 i))
private def Zk (x:z.Ore a) (test:Arr z.Ω (z.Map a b)):Arr z.Ω Oracle.Read:=by
 refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) b.val) x) test) _).pick ?_
 exact λρ i=>Frame.feeMap ρ.1.1.1.1.2 ρ.1.2 (ρ.2 i)
private lemma zk1 {j:Stage} {F:Sample->Frame} {A B:∀ i,Shape (F i).g}
  {x:z.Ore a} {test:Arr z.Ω (z.Map a b)}
  {X:∀ i,Bundle (F i).C (A i)} {T:∀ i,(F i).roll.Ω->(A i).Hom (B i)}
  (f:XB j z.f F) (g:XB j a.val A) (h:XB j b.val B)
  (u:XB j x X) (v:XB j test T):
  XB j (Zk x test) (λi l=>(F i).feeMap (X i) (T i l)) :=
 rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 (W2 (W2 Y4 f) g) h) u) v)
private lemma zk0 (x:z.Ore a) (test:Arr z.Ω (z.Map a b)) (i:z.Ω):
  Zk x test i=z.feeMap x (test i):=by
 obtain ⟨j,d,w⟩:=(adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) b.val) x) test) i).ok
 let F (l:Sample):=(d l).1.1.1.1.1.2
 let A (l:Sample):=(d l).1.1.1.1.2
 let B (l:Sample):=(d l).1.1.1.2
 have hF:XB j z.f F:=w.1.1.1.1.1.2
 have ha:XB j a.val A:=w.1.1.1.1.2
 have hb:XB j b.val B:=w.1.1.1.2
 have hx:XB j x (λl=>(d l).1.1.2):=w.1.1.2
 have ht:XB j test (λl=>(d l).1.2):=w.1.2
 have hi:XB j i (λl=>(d l).2):=w.2
 have hf:XB j z.Ω (λl=>(F l).roll.Ω):=Tiny.zt (W2 Y4 hF)
 have hm:XB j (z.Map a b) (λl=>(A l).Hom (B l)) :=
  Tiny.zt (W2 (W2 (W2 Y4 hF) ha) hb)
 have hh:=P8 hf hm ht hi
 have he:XB j (z.feeMap x (test i))
   (λl=>(F l).feeMap (d l).1.1.2 ((d l).1.2 (d l).2)) :=
  rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 (W2 (W2 Y4 hF) ha) hb) hx) hh)
 exact NSA.Rep.unique (P8 hf (Oracle.rep_read _) (zk1 hF ha hb hx ht) hi) he
private lemma zk2 {j:Stage} {F:Sample->Frame}
  {g:Arr z.Ω (ND ℝ)} {G:∀ i,(F i).roll.Ω->ℝ}
  (hf:XB j z.f F) (h:XB j g G):
  XB j (tG g) (λi=>𝔼 l,G i l):=by
 let C:Context ((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):=ad (adB1 start z.f) g
 let d:Image C (ND ℝ):=im C (ND ℝ)
 let v:Sample->((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):=λi=>⟨⟨(),F i⟩,G i⟩
 have hv:C.valid j v:=⟨⟨rfl,hf⟩,h⟩
 let e0 (ρ:(ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):ℝ:=𝔼 l,ρ.2 l
 exact @qzh ((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)) C d e0 j v hv
set_option maxHeartbeats 400000 in
lemma qVw (f:(Arr z.Ω (ND ℝ))) (g:z.Ω->z.G.R) (h:∀ i,(AlmostEq z.G.v (f i) ((g i).val))):
   (AlmostEq z.G.v ((tG f)) ((z.meanRoll g).val)):=by
 have:=z.G.small_hFinite z.Ω
 have e:(tG f)=hsum f/hcard z.Ω:=by
   rw [hsum,hsumOn,heval_arr]
   obtain ⟨j,A,r⟩:=exists_rep_hy z.f
   have ra:XB j z.Ω (λi=>(A i).roll.Ω):=by
     exact rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
   obtain ⟨s,u,hf⟩:=(TQ ra (rep_std j ℝ)).exists_rep f
   have f':=ra.reidx s
   have hc:=HMeasure.rep_count f'
     (HFinset.rep_allS f' (z.G.small_hFinite z.Ω).out (λ _=>inferInstance))
   let C:Context ((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):=ad (adB1 start z.f) f
   let d:Image C (ND ℝ):=im C (ND ℝ)
   let v:Sample->((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):=λi=>⟨⟨(),A (s i)⟩,u i⟩
   have hv:C.valid s.stage v:=⟨⟨rfl,r.reidx s⟩,hf⟩
   let e0 (ρ:(ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)):ℝ:=𝔼 j,ρ.2 j
   have h0 := @qzh ((ρ:(_:Unit)×Frame)×(ρ.2.roll.Ω->ℝ)) C d e0 s.stage v hv
   have hx:XB s.stage (tG f) (λi=>𝔼 j,u i j):=h0
   apply (hx.eq_iff (pd (HMeasure.rep_eval f' hc hf) (phnat (rep_hcard f')))).mpr
   refine Filter.Eventually.of_forall λi => ?_
   simp [ddO,Finset.expect_eq_sum_div_card,Nat.card_eq_fintype_card]
   congr 2 <;> first | exact HV _ _ | (ext;simp)
 rw [e]
 unfold Input.meanRoll
 exact Shine.div (a:=Scale.sum g) (ddV (G4 f) h)
   (Shine.of_mod (z.G.small_mod z.Ω)) WP.ne'
omit [z.G.Small z.Ω] in
private lemma qZK
  (S N A H:(ND ℝ)) (d a h:z.G.R)
  (hS:2*z.L*A<=z.L*(N+z.M⁻¹) - H+dust z - S)
  (hn:(AlmostEq z.G.v N d.val)) (ha:(AlmostEq z.G.v A a.val)) (hh:(AlmostLE z.G.v h.val H)):
  (AlmostLE z.G.v S ((m.lip*d - 2*m.lip*a - h).val)):=by
 have l:Shine z.L m.lip:=m.lip_eq.symm ▸ Shine.of_mod (by (exact (dbR z).right.right.right.right))
 have v:Shine (N+z.M⁻¹) d:=by
  unfold Shine
  simpa only [add_zero] using hn.add (C5 (invM (z:=z)))
 have e:=l.mul v
 have e':=(Shine.two.mul l).mul (show Shine A a from ha)
 have b:AlmostLE z.G.v (-H) (-h.val):=by
  simpa only [AlmostLE,neg_sub_neg] using hh
 have k:=(AlmostEq.le (e.sub e')).add b
 have hk:=k.add (C5 (zIz (z:=z))).le
 rw [add_zero] at hk
 simp only [da7,dcT] at hk ⊢
 apply dd3 _ hk
 apply W5
 linear_combination hS
variable{y:z.Ore b}{test:(Arr z.Ω (z.Map (z.pair a b) c))}
def score (y:z.Ore b) (test:(Arr z.Ω (z.Map (z.pair a b) c)))
  (U:m.C.Zone a) (r:z.G.R):z.G.R :=
 m.lip*U.dim -
  2*m.lip*z.gaugeAsk m.toQGauge U (m.ingot y) test - r*m.ht U
private lemma qH7 {j:Stage} {σ:Hy Oracle.Form} {k:Hy Oracle.Ticket}
  {o:Sample->Oracle.Form} {u:Sample->Oracle.Ticket} {v:Sample->ℝ}
  (h:XB j σ o) (b:XB j k u) (d:XB j Oracle.width v):
  Tr j (Oracle.coreHonors σ (Oracle.oneSet k)) (λi =>
   Oracle.Supports (o i) (λt=>(t.card:ℝ)<=v i/\({u i}:Finset Oracle.Ticket) ⊆ t)) :=
 rep_truth (Lift.rep_map₂ (λ(s:Oracle.Form) (t:ℝ×Oracle.World) =>
  Oracle.Supports s (λw=>(w.card:ℝ)<=t.1/\t.2 ⊆ w)) h
   (Lift.rep_map₂ Prod.mk d (Lift.rep_map (λt:Oracle.Ticket=>({t}:Finset Oracle.Ticket)) b)))
private def sG (y:z.Ore b) (test:Arr z.Ω (z.Map (z.pair a b) c)) (S:ND ℝ)
  (x:z.Ore a) (k:Hy Oracle.Ticket):Prop :=
 (Transfer.Prog.readProp ((_:(ρ:(_:(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)))×ℝ)×Bundle (((((((ρ.1).1).1).1).1).1).2).C ((((((ρ.1).1).1).1).1).2))×Oracle.Ticket) (λρ=>Cert (((((((((ρ.1).1).1).1).1).1).1).1).2) (((((ρ.1).1).1).1).2) ((((ρ.1).1).1).2) (((ρ.1).1).2) ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((ρ:(_:(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)))×ℝ)×Bundle (((((((ρ.1).1).1).1).1).1).2).C ((((((ρ.1).1).1).1).1).2)) (λρ=>Oracle.Ticket) (ND Oracle.Ticket) (Transfer.Prog.push ((_:(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)))×ℝ) (λρ=>Bundle (((((((ρ.1).1).1).1).1).1).2).C ((((((ρ.1).1).1).1).1).2)) (Input.Ore z a) (Transfer.Prog.push ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2))) (λρ=>ℝ) (ND ℝ) (Transfer.Prog.push ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2)) (λρ=>(((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g) (λρ=>Bundle ((((ρ.1).1).1).2).C ((ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g) (λρ=>Shape (((ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g) (λρ=>Shape ((ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>Shape (ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (z.2)) (a.1)) (b.1)) (c.1)) y) test) S) x) k))
set_option maxHeartbeats 630000 in
lemma upper (hy:z.Fine y) {S:(ND ℝ)} {x:z.Ore a} (hx:z.Fine x)
   {k:Hy Oracle.Ticket}
   (cert:(sG y test S x k)):
   (AlmostLE z.G.v S ((score m y test (m.ingot x) 1).val)):=by
 let f:=Zk (z.prodOre x y) test
 have:=E2 z.G z.Ω
 obtain ⟨s,hs,mem⟩:=Oracle.fits_range (Oracle.asReaders f)
 obtain ⟨σ,_,hsupp,ev⟩:=Oracle.master.realize s _ hs (Oracle.fits_singleton k)
 let g:Arr z.Ω (ND ℝ):=(by
   refine (imB1 (adB1 (adB1 (adB1 start z.f) σ) f) _).pick ?_
   exact λρ i=>ρ.1.2 (ρ.2 i))
 have ge (i):g i=Oracle.master.eval (f i):=by
   rw [ev (f i) ((mem _).mpr ⟨i,Oracle.asReaders_apply f i⟩)]
   obtain ⟨j,A,r⟩:=exists_rep_hy z.f
   have ra:XB j z.Ω (λi=>(A i).roll.Ω) :=
    rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty r)
   obtain ⟨u,W,hw⟩:=(rep_std j Oracle.Form).exists_rep σ
   obtain ⟨v,T,ht⟩:=(TQ (ra.reidx u) (Oracle.rep_read _)).exists_rep f
   obtain ⟨q,I,hi⟩:=((ra.reidx u).reidx v).exists_rep i
   have hf:=ht.reidx q
   have hr:=((ra.reidx u).reidx v).reidx q
   have hm:=(hw.reidx v).reidx q
   have hg:XB q.stage g (λl d=>W (v (q l)) (T (q l) d)) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 (((r.reidx u).reidx v).reidx q)) hm) hf)
   exact ((P8 hr (rep_std _ ℝ) hg hi).eq_iff
    (Lift.rep_map₂ (λ(s:Oracle.Form) (r:Oracle.Reader)=>s r) hm
     (Oracle.repr_reader (P8 hr (Oracle.rep_read _) hf hi)))).mpr
      (Filter.Eventually.of_forall λ _=>rfl)
 rw [score,FU]
 apply qZK m S _ (tG g) _ _ _ _ _ (m.dim_ingot hx) _ (m.ht_ingot hx)
 · have sw:=hsupp z.ready
   have wid:=z.width
   suffices step:∀ (j:Stage) (F:Sample->Frame) (a0 b0 c0:∀ i,Shape (F i).g)
    (Y:∀ i,Bundle (F i).C (b0 i)) (T:∀ i,(F i).roll.Ω->((a0 i).prod (b0 i)).Hom (c0 i))
    (s0:Sample->ℝ) (X:∀ i,Bundle (F i).C (a0 i)) (k0:Sample->Oracle.Ticket)
    (O:Sample->Oracle.Form) (W:Sample->ℝ),
    XB j z.f F →
    XB j a.val a0 →
    XB j b.val b0 →
    XB j c.val c0 →
    XB j y Y →
    XB j test T →
    XB j S s0 →
    XB j x X →
    XB j k k0 →
    XB j σ O →
    XB j Oracle.width W →
    2*z.L*tG g<=z.L*(z.normOre x+z.M⁻¹) - z.feeOre x+dust z - S by
    let C:=(adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) b.val) c.val) y) test) S) x) k) σ) Oracle.width)
    obtain ⟨j,d,w⟩:=C.ok
    exact step j (λi=>(d i).1.1.1.1.1.1.1.1.1.1.2) (λi=>(d i).1.1.1.1.1.1.1.1.1.2) (λi=>(d i).1.1.1.1.1.1.1.1.2) (λi=>(d i).1.1.1.1.1.1.1.2) (λi=>(d i).1.1.1.1.1.1.2) (λi=>(d i).1.1.1.1.1.2) (λi=>(d i).1.1.1.1.2) (λi=>(d i).1.1.1.2) (λi=>(d i).1.1.2) (λi=>(d i).1.2) (λi=>(d i).2) w.1.1.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
   intro j F a0 b0 c0 Y T s0 X k0 O W hF ha hb hc hy ht hS hx hk ho hw
   have tc:Tr j (sG y test S x k) (λi=>Cert (F i) (Y i) (T i) (s0 i) (X i) (k0 i)):=by
    unfold sG
    exact Tiny.zq (W2 (W2 (W2 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hF) ha) hb) hc) hy) ht) hS) hx) hk)
   have htS:=qH7 ho hk hw
   have hM:XB j z.M (λi=>((F i).s.M:ℝ)):=rep_read _ _ _ _ _ _ _ (W2 Y4 hF)
   have hL:XB j z.L (λi=>(F i).s.L):=rep_read _ _ _ _ _ _ _ (W2 Y4 hF)
   have hN:XB j (z.normOre x) (λi=>(F i).normOre (X i)) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 hF) ha) hx)
   have hH:XB j (z.feeOre x) (λi=>(F i).feeOre (X i)) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 hF) ha) hx)
   have hd:XB j (dust z) (λi=>(F i).s.dust):=rep_read _ _ _ _ _ _ _ (W2 Y4 hF)
   have hp:XB j (z.pair a b).val (λi=>(a0 i).prod (b0 i)) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 hF) ha) hb)
   have hp':XB j (z.prodOre x y) (λi=>(X i).prod (Y i)) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 (W2 (W2 Y4 hF) ha) hb) hx) hy)
   have hf:XB j f (λi l=>(F i).feeMap ((X i).prod (Y i)) (T i l)) :=
    zk1 hF hp hc hp' ht
   have hg:XB j g (λi l=>O i ((F i).feeMap ((X i).prod (Y i)) (T i l))) :=
    rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 hF) ho) hf)
   have hA:XB j (tG g) (λi=>𝔼 l,O i ((F i).feeMap ((X i).prod (Y i)) (T i l))) :=
    zk2 hF hg
   refine (ple (pm (pm (rep_std _ (2:ℝ)) hL) hA)
    (ps (pa (ps (pm hL (pa hN (pii hM))) hH) hd) hS)).mpr ?_
   filter_upwards [tc.mp cert,htS.mp sw,(ple hw hM).mp wid] with i hi hsw hwid
   refine hi (O i) (hsw.mono ?_)
   intro w hw
   exact ⟨by exact_mod_cast hw.1.trans hwid,hw.2 (by simp)⟩
 · unfold Input.gaugeAsk
   apply qVw g
   intro i
   rw [ge,show f i=z.feeMap (z.prodOre x y) (test i) from zk0 _ _ _]
   erw [←m.prod_ingot hx hy]
   exact m.fee_ingot (z.fine_prodOre hx hy) (test i)
structure Sandwich (y:z.Ore b) (test:(Arr z.Ω (z.Map (z.pair a b) c))) (S:(ND ℝ)):Prop where
 mod:z.G.Mod S
 lower (U:m.C.Zone a):score m y test U (1+m.δ)<=z.G.res S
 upper:∃ W:m.C.Zone a,z.G.res S<=score m y test W 1
def FJ (y:z.Ore b) (test:(Arr z.Ω (z.Map (z.pair a b) c))) (S:(ND ℝ)) :=
 Transfer.Prog.readProp ((_:(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)))×ℝ) (λρ=>Posted (((((((ρ.1).1).1).1).1).1).2) (((ρ.1).1).2) ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2))×((((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2))) (λρ=>ℝ) (ND ℝ) (Transfer.Prog.push ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g)×Bundle ((((ρ.1).1).1).2).C ((ρ.1).2)) (λρ=>(((((ρ.1).1).1).1).2).roll.Ω->Shape.Hom (Shape.prod ((((ρ.1).1).1).2) (((ρ.1).1).2)) ((ρ.1).2)) (Arr (Input.Ω z) (Input.Map z (Input.pair z a b) c)) (Transfer.Prog.push ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g)×Shape (((ρ.1).1).2).g) (λρ=>Bundle ((((ρ.1).1).1).2).C ((ρ.1).2)) (Input.Ore z b) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Shape ((ρ.1).2).g) (λρ=>Shape (((ρ.1).1).2).g) (Input.shapes z) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g) (λρ=>Shape ((ρ.1).2).g) (Input.shapes z) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>Shape (ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (ND Frame) Transfer.Prog.empty (z.2)) (a.1)) (b.1)) (c.1)) y) test) S)
set_option maxHeartbeats 1050000 in
private lemma zLa {S:ND ℝ} (p:FJ y test S):
  z.Accept y test S /\ ∃ x:z.Ore a,z.countOre x=1 /\ ∃ k:Hy Oracle.Ticket,sG y test S x k:=by
 suffices step:∀ (j:Stage) (F:Sample->Frame) (a0 b0 c0:∀ i,Shape (F i).g)
  (Y:∀ i,Bundle (F i).C (b0 i)) (T:∀ i,(F i).roll.Ω->((a0 i).prod (b0 i)).Hom (c0 i))
  (s0:Sample->ℝ),
  XB j z.f F →
  XB j a.val a0 →
  XB j b.val b0 →
  XB j c.val c0 →
  XB j y Y →
  XB j test T →
  XB j S s0 →
  z.Accept y test S /\ ∃ x:z.Ore a,z.countOre x=1 /\ ∃ k:Hy Oracle.Ticket,sG y test S x k by
  obtain ⟨j,d,w⟩:=(adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) b.val) c.val) y).ok
  have hF:=w.1.1.1.1.2
  have ha:=w.1.1.1.2
  have hb:=w.1.1.2
  have hc:=w.1.2
  have hy:=w.2
  have hΩ:XB j z.Ω (λi=>(d i).1.1.1.1.2.roll.Ω):=Tiny.zt (W2 Y4 hF)
  have hp:XB j (z.pair a b).val (λi=>(d i).1.1.1.2.prod (d i).1.1.2) :=
   J4 (W2 (W2 (W2 Y4 hF) ha) hb)
  have hm:XB j (z.Map (z.pair a b) c)
    (λi=>((d i).1.1.1.2.prod (d i).1.1.2).Hom (d i).1.2) :=
   Tiny.zt (W2 (W2 (W2 Y4 hF) hp) hc)
  obtain ⟨r,T,ht⟩:=(TQ hΩ hm).exists_rep test
  obtain ⟨q,W,hS⟩:=(rep_std r.stage ℝ).exists_rep S
  exact step q.stage (λi=>(d (r (q i))).1.1.1.1.2) (λi=>(d (r (q i))).1.1.1.2)
   (λi=>(d (r (q i))).1.1.2) (λi=>(d (r (q i))).1.2) (λi=>(d (r (q i))).2)
   (λi=>T (q i)) W ((hF.reidx r).reidx q) ((ha.reidx r).reidx q)
   ((hb.reidx r).reidx q) ((hc.reidx r).reidx q) ((hy.reidx r).reidx q) (ht.reidx q) hS
 intro j F a0 b0 c0 Y T s0 hF ha hb hc hy ht hS
 have ph:Tr j (FJ y test S) (λi=>Posted (F i) (Y i) (T i) (s0 i)) :=
  Tiny.zq (W2 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hF) ha) hb) hc) hy) ht) hS)
 have ha':Tr j (z.Accept y test S) (λi=>(F i).accept ⟨a0 i,b0 i,Y i,λ _=>c0 i,T i,s0 i⟩) :=
  Tiny.zq (W2 (W2 (W2 (W2 (W2 (W2 (W2 Y4 hF) ha) hb) hy) hc) ht) hS)
 refine ⟨ha'.mpr ((ph.mp p).mono λi h=>h.1), ?_⟩
 have hx0:XB j (z.Ore a) (λi=>Bundle (F i).C (a0 i)):=Tiny.zt (W2 (W2 Y4 hF) ha)
 obtain ⟨r,_,hr⟩:=reindex_of_eventually (ph.mp p)
 let X i:=(hr i).2.choose
 have he i:(X i).l.size=1 /\ ∃ k,Cert (F (r i)) (Y (r i)) (T (r i)) (s0 (r i)) (X i) k :=
  (hr i).2.choose_spec
 let K i:=(he i).2.choose
 obtain ⟨x,hx⟩:=(hx0.reidx r).exists_represented X
 obtain ⟨k,hk⟩:=(rep_std r.stage Oracle.Ticket).exists_represented K
 have h:XB r.stage (z.countOre x) (λi=>((X i).l.size:ℝ)) :=
  rep_read _ _ _ _ _ _ _ (W2 (W2 (W2 Y4 (hF.reidx r)) (ha.reidx r)) hx)
 have h':Tr r.stage (sG y test S x k)
   (λi=>Cert (F (r i)) (Y (r i)) (T (r i)) (s0 (r i)) (X i) (K i)):=by
  unfold sG
  exact Tiny.zq (W2 (W2 (W2 (W2 (W2 (W2 (W2 (W2 (W2
   Y4 (hF.reidx r)) (ha.reidx r)) (hb.reidx r)) (hc.reidx r)) (hy.reidx r)) (ht.reidx r)) (hS.reidx r)) hx) hk)
 have count:z.countOre x=1:=(h.eq_iff (rep_std r.stage (1:ℝ))).mpr (Filter.Eventually.of_forall λi =>
  by rw [(he i).1,Nat.cast_one])
 have tc:=h'.mpr (Filter.Eventually.of_forall λi=>(he i).2.choose_spec)
 exact⟨x,count,k,tc⟩
set_option maxHeartbeats 500000 in
lemma sandwich (hy:z.Fine y) {S:(ND ℝ)} (p:FJ y test S):
   Sandwich m y test S:=by
 obtain ⟨acc,x,count,k,cert⟩:=zLa p
 have hx:z.Fine x:=by unfold Input.Fine;rw [count];exact z.G.mod_one
 have up:=upper m hy (x:=x) hx (k:=k) cert
 have lo (U:m.C.Zone a):(AlmostLE z.G.v ((score m y test U (1+m.δ)).val) S) :=
   m.cash hy acc U
 have sm:z.G.Mod S:=by
   rcases le_total 0 S with h | h
   · let a:=score m y test (m.ingot x) 1
     have b:z.G.Mod (max (S - a.val) 0):=Much.grow up
     apply (M4 h _).trans (a.mod.add b)
     linarith only [KJ (S - a.val) 0]
   · let a:=score m y test (m.ingot x) (1+m.δ)
     have b:z.G.Mod (max (a.val - S) 0):=Much.grow (lo (m.ingot x))
     have l: -S <= max (a.val - S) 0 - a.val:=by linarith [KJ (a.val - S) 0]
     have c:z.G.Mod (-S):=(M4 (neg_nonneg.mpr h) l).trans (b.sub a.mod)
     simpa using c.neg
 refine ⟨sm,λU => ?_,m.ingot x,?_⟩
 · exact Scale.R.le_iff.mpr ((lo U).trans (A1 sm).le)
 ·exact Scale.R.le_iff.mpr ((A1 sm).symm.le.trans up)
end EllipticRank.Flux.Quote
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
namespace Firing
variable{z:Input}{x:Bed z}{ω:Oracle.Eye}{v:Mode z}{p q r:Firing x}
instance:Zero (Firing x):=⟨(by refine(im (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) _).pick ?_;exact(λρ=>0))⟩
lemma ok_zero (a:x.Ready):Ok ω v (0:Firing x):=by
 refine ⟨a,λj k => ?_⟩
 rw [show (0:Firing x).send v j=0 from by (refine (askWire (fgK z (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) v (Q2 (Y1 W1 L2))) j C3) _ (d:=?_)).use ?_;(constructor;(apply eqV;(apply K1;(iterate 5 apply Y1);apply W1;exact KF C3;exact C3;(apply K1;apply Y1;apply Y1;apply W1;exact KF C3;exact C3;rfl;rfl);exact L2;exact UF;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact KF C3;exact C3;(apply K1;(iterate 3 apply Y1);apply W1;exact KF C3;exact L2;exact UF;rfl;rfl);rfl;rfl)));rintro ⟨⟨⟨⟨_,cap0⟩,x⟩,v⟩,j⟩);rfl]
 exact Link.sink_zero a (uB ω v k).ready
def tern(p q r:Firing x):Firing x:=(by refine(im (GB (GB (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) q (Q2 (Y1 (Y1 W1 C3) L2))) r (Q2 (Y1 (Y1 W1 (KF C3)) C3))) _).pick ?_;exact(λρ=>ρ.1.1.2 - ρ.1.2+ρ.2))
private lemma zGG {s:HFinset (keys (abc z))} {y:Bed z} {a:Firing y} {f d e:Link x y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {S:∀ i,Finset (letters (F i)).Key} {A:∀ i,Assign (Y i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (X i)} {R:∀ i,Assign (X i)} {F0:∀ i,Slab.Hom (X i) (Y i)} {D:∀ i,Slab.Hom (X i) (Y i)} {E:∀ i,Slab.Hom (X i) (Y i)}
  (hF:Val C z.f F) (hx:Val C x X) (hy:Val C y Y) (hs:Val C s S) (ha:Val C a A) (hp:Val C p P) (hq:Val C q Q) (hr:Val C r R) (hf:Val C f F0) (hd:Val C d D) (he:Val C e E):
  Agree s (a.pre f) p->Agree s (a.pre d) q->Agree s (a.pre e) r →
  Agree s (a.pre (f.tern d e)) (p.tern q r):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hs;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hx;exact ha;exact hf;rfl;rfl);exact hp);(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hs;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hx;exact ha;exact hd;rfl;rfl);exact hq);(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hs;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hx;exact ha;exact he;rfl;rfl);exact hr);(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hs;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hx;exact ha;(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hy;exact hf;exact hd;exact he;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hq;exact hr;rfl;rfl))))));intro t l m n)
 intro j u
 change (A t j).comp (F0 t - D t+E t)=P t j - Q t j+R t j
 dsimp only at l m n
 rw [← l j u,← m j u,← n j u]
 simp[Assign.pre,AddMonoidHom.comp_add,AddMonoidHom.comp_sub]
private lemma zGH {s:HFinset (keys (abc z))} {y:Bed z} {a:Firing y} {f d e:Link x y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {S:∀ i,Finset (letters (F i)).Key} {A:∀ i,Assign (Y i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (X i)} {R:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hx:Val C x X) (hy:Val C y Y) (hs:Val C s S) (ha:Val C a A) (hp:Val C p P) (hq:Val C q Q) (hr:Val C r R):
  Agree s (a.pre f) p->Agree s (a.pre d) q->Agree s (a.pre e) r →
  Agree s (a.pre (f.tern d e)) (p.tern q r):=by
 let Z:=(GB (GB (GB C f (Q2 (Y1 (Y1 (Y1 W1 hF) hx) hy))) d (Q2 (Y1 (Y1 (Y1 W1 (KF hF)) (KF hx)) (KF hy)))) e (Q2 (Y1 (Y1 (Y1 W1 (KF (KF hF))) (KF (KF hx))) (KF (KF hy)))))
 exact zGG (z:=z) (x:=x) (y:=y) (p:=p) (q:=q) (r:=r) (s:=s) (a:=a) (f:=f) (d:=d) (e:=e) (C:=Z) (KF (KF (KF hF))) (KF (KF (KF hx))) (KF (KF (KF hy))) (KF (KF (KF hs))) (KF (KF (KF ha))) (KF (KF (KF hp))) (KF (KF (KF hq))) (KF (KF (KF hr))) C3 L2 UF
private lemma zGF {s:HFinset (keys (abc z))} {y:Bed z} {a:Firing y} {f d e:Link x y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {S:∀ i,Finset (letters (F i)).Key} {A:∀ i,Assign (Y i)} {P:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hx:Val C x X) (hy:Val C y Y) (hs:Val C s S) (ha:Val C a A) (hp:Val C p P):
  Agree s (a.pre f) p->Agree s (a.pre d) q->Agree s (a.pre e) r →
  Agree s (a.pre (f.tern d e)) (p.tern q r):=by
 let Z:=(GB (GB C q (Q2 (Y1 (Y1 W1 hF) hx))) r (Q2 (Y1 (Y1 W1 (KF hF)) (KF hx))))
 exact zGH (z:=z) (x:=x) (y:=y) (p:=p) (q:=q) (r:=r) (s:=s) (a:=a) (f:=f) (d:=d) (e:=e) (C:=Z) (KF (KF hF)) (KF (KF hx)) (KF (KF hy)) (KF (KF hs)) (KF (KF ha)) (KF (KF hp)) L2 UF
private lemma ziy {s:HFinset (keys (abc z))} {y:Bed z} {a:Firing y} {f d e:Link x y}:
  Agree s (a.pre f) p->Agree s (a.pre d) q->Agree s (a.pre e) r →
  Agree s (a.pre (f.tern d e)) (p.tern q r):=by
 let Z:=(GB (GB (fgS z (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) y (Q2 (Y1 W1 L2))) s C3) a (Q2 (Y1 (Y1 W1 (KF C3)) L2))) p (Q2 (Y1 (Y1 W1 (KF (KF C3))) (KF C3))))
 exact zGF (z:=z) (x:=x) (y:=y) (p:=p) (q:=q) (r:=r) (s:=s) (a:=a) (f:=f) (d:=d) (e:=e) (C:=Z) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma zGI {g} (hg:(stock z).Ok g)
  (hp:p.Ok ω v) (hq:q.Ok ω v) (hr:r.Ok ω v):
  ((p.tern q r).panel v g).price ω<=charge ω v g:=by
 have a:=j8 ω v hg
 obtain ⟨f,hf,s⟩:=a.lifts p hp
 obtain ⟨d,hd,t⟩:=a.lifts q hq
 obtain ⟨e,he,u⟩:=a.lifts r hr
 have h:Agree (root g) ((back v g).pre (f.tern d e)) (p.tern q r):=by
  exact ziy s t u
 rw [← panel_agree v h AY,panel_pre]
 exact Song.tern ω hf hd he a.mirror (n3 _ v a.ok.1 hg)
def cross (p:Firing x) (f i:Socket (abc z)) (d:(ND ℝ)):Firing x :=
 (by refine(im (fgI z (GB (fgI z (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) p (Q2 (Y1 (Y1 W1 L2) UF))) i C3) d C2) f (KF (KF C3))) _).pick ?_;exact(λρ=>Assign.outer (Assign.inner ρ.1.1.1.2 ρ.1.1.2 ρ.1.2) ρ.2 0))
variable(f i:Socket (abc z)){d:(ND ℝ)}
private lemma qqF {j:Key (abc z)}
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {V0:∀ i,V (F i)} {F0:∀ i,(letters (F i)).Socket} {J:∀ i,(letters (F i)).Key} {I:∀ i,(letters (F i)).Socket} {D:Γ->ℝ} {P:∀ i,Assign (X i)}
   (hF:Val C z.f F) (hx:Val C x X) (hv:Val C v V0) (hf:Val C f F0) (hj:Val C j J) (hi:Val C i I) (hd:Val C d D) (hp:Val C p P):
   (fuel v (j.rename f 0)).stage=(fuel v (j.rename i d)).stage ∧
   ((p.cross f i d).send v (j.rename f 0)).mix.Marginal (p.send v (j.rename i d)).mix ∧
   (0<=d->(p.send v (j.rename i d)).Timely->((p.cross f i d).send v (j.rename f 0)).Timely) ∧
   (j.store∉f.range->(p.cross f i d).send v j=0):=by
 have hR:Val C (j.rename i d) (a:=λt=>(letters (F t)).Key) (λt=>(J t).rename (I t) (D t)):=by
   (apply K1;(iterate 4 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;exact hj;rfl;rfl)
 have hZ:Val C (j.rename f 0) (a:=λt=>(letters (F t)).Key) (λt=>(J t).rename (F0 t) 0):=by
   (apply K1;(iterate 4 apply Y1);apply W1;exact u0 z hF;exact hf;exact C2;exact hj;rfl;rfl)
 have hL:Val C (fuel v (j.rename f 0)) (a:=λt=>Material (F t)) (λt=>temper (V0 t) ((J t).rename (F0 t) 0)):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hZ;rfl;rfl)
 have hB:Val C (fuel v (j.rename i d)) (a:=λt=>Material (F t)) (λt=>temper (V0 t) ((J t).rename (I t) (D t))):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hR;rfl;rfl)
 have hP:Val C (p.cross f i d) (a:=λt=>Assign (X t)) (λt=>((P t).inner (I t) (D t)).outer (F0 t) 0):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hi;exact hd;exact hf;rfl;rfl)
 refine ⟨?_,?_,?_,?_⟩
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply eqV;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hL;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hB;rfl;rfl)));intro t);rfl
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hL;rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hB;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hP;exact hv;exact hZ;rfl;rfl);rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hR;rfl;rfl);rfl;rfl)));intro t)
   try dsimp only
   rw [Assign.outer_rename]
   exact ⟨_,.refl _,λ _ _ => .rfl⟩
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply leAt;exact C2;exact hd);(apply impV;(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hB;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hR;rfl;rfl));(apply W4;(iterate 4 apply Y1);apply W1;exact hF;exact hx;exact hL;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hP;exact hv;exact hZ;rfl;rfl)))));intro t)
   exact zIe (P t) (V0 t) (J t) (F0 t) (I t) (D t)
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;(apply negV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hf;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hj;rfl;rfl)));(apply eqV;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hP;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hj;rfl;rfl);rfl;rfl))));intro t)
   intro h;simp[Assign.outer,h]
private lemma Ky (p:Firing x) (v:Mode z) (d:(ND ℝ)) (j:Key (abc z)):
  (fuel v (j.rename f 0)).stage=(fuel v (j.rename i d)).stage ∧
  ((p.cross f i d).send v (j.rename f 0)).mix.Marginal (p.send v (j.rename i d)).mix ∧
  (0<=d->(p.send v (j.rename i d)).Timely->((p.cross f i d).send v (j.rename f 0)).Timely) ∧
  (j.store∉f.range->(p.cross f i d).send v j=0):=by
 let C:=(GB (GB (fgI z (fgK z (fgI z (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) v (Q2 (Y1 W1 L2))) f C3) j (KF C3)) i (KF (KF C3))) d C2) p (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF C3))))) (KF (KF (KF C3))))))
 exact qqF f i (z:=z) (p:=p) (v:=v) (d:=d) (j:=j) (C:=C) (KF (KF (KF (KF (KF C3))))) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma Ok.cross (hp:p.Ok ω v) (md:z.G.Mod d) (l:0<=d):
   (p.cross f i d).Ok ω v:=by
 refine ⟨hp.1,λj k => ?_⟩
 by_cases h:j.store∈f.range
 · obtain ⟨j,rfl⟩:∃ u:Key (abc z),u.rename f 0=j:=by
    exact zo8 f 0 j h
   have t:=((stock z).qK f z.G.mod_zero j).mp k
   have s:=hp.2 _ (((stock z).qK i md j).mpr t)
   have e:=Ky f i p v d j
   exact like s hp.1 (uB ω v k).ready e.1 e.2.1 (e.2.2.1 l)
 · rw [(Ky f i p v d j).2.2.2 h]
   exact Link.sink_zero hp.1 (uB ω v k).ready
private lemma zpe {F:Frame} {X:Material F} (p:Assign X)
 (f i:(letters F).Socket) (d:ℝ) (a) (x:(letters F).Expr a):
 p.render (x+Alphabet.post i d _ (Alphabet.peek f _ x))=(p - 0+(p.inner i d).outer f 0).render x:=by simp
private lemma zpd {F:Frame} {X:Material F} (p:Assign X)
 (f i:(letters F).Socket) (d:ℝ) (a) (x:(letters F).Expr a):
 p.render (x - Alphabet.post i d _ (Alphabet.peek f _ x))=(p - (p.inner i d).outer f 0+0).render x:=by simp
private lemma zxB {g:Guard (abc z)}
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {X:∀ i,Material (F i)} {V0:∀ i,V (F i)} {F0:∀ i,(letters (F i)).Socket} {G:∀ i,(letters (F i)).Guard} {I:∀ i,(letters (F i)).Socket} {D:Γ->ℝ} {P:∀ i,Assign (X i)}
   (hF:Val C z.f F) (hx:Val C x X) (hv:Val C v V0) (hf:Val C f F0) (hg:Val C g G) (hi:Val C i I) (hd:Val C d D) (hp:Val C p P):
   P2 (p.panel v (Op.load (1+post i d*peek f) g)) ((p.tern 0 (p.cross f i d)).panel v g) ∧
   P2 (p.panel v (Op.load (1 - post i d*peek f) g)) ((p.tern (p.cross f i d) 0).panel v g):=by
 have hP:Val C (p.cross f i d) (a:=λt=>Assign (X t)) (λt=>((P t).inner (I t) (D t)).outer (F0 t) 0):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hi;exact hd;exact hf;rfl;rfl)
 constructor
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply W1;exact u0 z hF;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hf;rfl;rfl);rfl;rfl);rfl;rfl);exact hg;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hx;rfl;rfl);exact hP;rfl;rfl);exact hv;exact hg;rfl;rfl)));intro t)
   apply Assign.zc4
   exact zpe (P t) (F0 t) (I t) (D t)
 · (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply W1;exact u0 z hF;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;exact hi;exact hd;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hf;rfl;rfl);rfl;rfl);rfl;rfl);exact hg;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hP;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hx;rfl;rfl);rfl;rfl);exact hv;exact hg;rfl;rfl)));intro t)
   apply Assign.zc4
   exact zpd (P t) (F0 t) (I t) (D t)
private lemma zxC (p:Firing x) (v:Mode z) (d:(ND ℝ)) (g:Guard (abc z)):
  P2 (p.panel v (Op.load (1+post i d*peek f) g)) ((p.tern 0 (p.cross f i d)).panel v g) ∧
  P2 (p.panel v (Op.load (1 - post i d*peek f) g)) ((p.tern (p.cross f i d) 0).panel v g):=by
 let C:=(GB (GB (fgI z (fgG z (fgI z (GB (GB (GB MB z.f C2) x (Q2 (Y1 W1 UF))) v (Q2 (Y1 W1 L2))) f C3) g (KF C3)) i (KF (KF C3))) d C2) p (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF C3))))) (KF (KF (KF C3))))))
 exact zxB f i (z:=z) (p:=p) (v:=v) (d:=d) (g:=g) (C:=C) (KF (KF (KF (KF (KF C3))))) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
variable(ω v)
lemma zaj {g} (hg:(stock z).Ok g) (md:z.G.Mod d):
  (stock z).Ok ((EllipticRank.Engine.Op.load ((1+post i d*peek f)) g)) :=
 hg.load _ λ _ _ h=>by
  rw [Op.add_act,Op.one_act,Op.mul_act]
  exact h.add ((h.peek _).post _ md)
lemma zxE {g} (hg:(stock z).Ok g) (md:z.G.Mod d) (l:0<=d):
  charge ω v ((EllipticRank.Engine.Op.load ((1+post i d*peek f)) g))<=charge ω v g:=by
 have h:=zaj f i hg md
 have hp:=(j8 ω v h).ok
 have hq:=hp.cross f i md l
 refine le_trans ?_ (zGI hg hp (ok_zero hp.1) hq)
 refine le_of_eq (price_eq ω (n3 _ _ hp.1 h) (n3 _ _ hp.1 hg) ?_)
 exact(zxC f i (back v (Op.load (1+post i d*peek f) g)) v d g).1
lemma zah {g} (hg:(stock z).Ok g) (md:z.G.Mod d):
  (stock z).Ok ((EllipticRank.Engine.Op.load ((1 - post i d*peek f)) g)) :=
 hg.load _ λ _ _ h=>by
  rw [Op.sub_act,Op.one_act,Op.mul_act]
  exact h.sub ((h.peek _).post _ md)
lemma zxD {g} (hg:(stock z).Ok g) (md:z.G.Mod d) (l:0<=d):
  charge ω v ((EllipticRank.Engine.Op.load ((1 - post i d*peek f)) g))<=charge ω v g:=by
 have h:=zah f i hg md
 have hp:=(j8 ω v h).ok
 have hq:=hp.cross f i md l
 refine le_trans ?_ (zGI hg hp hq (ok_zero hp.1))
 refine le_of_eq (price_eq ω (n3 _ _ hp.1 h) (n3 _ _ hp.1 hg) ?_)
 exact(zxC f i (back v (Op.load (1 - post i d*peek f) g)) v d g).2
end EllipticRank.Forge.Firing
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> hH,NSA.Scale-> sC
namespace OAI.NumberTheory.RankCircuits
open RankCircuits.NSA Pin21
namespace Square
open NSA Growth HX HX.Obj
section
open ScaleSeq
open SaleRow
variable{n:ℕ}
section
variable{G:sC}{κ:Sig G}{C:HX G κ}
 {X Y Z:C.Obj} {V:X.Sub} {W:Z.Sub}
lemma qpq(f:Fin (n+1)->((hH X Z)))(h:∀i,(f i).image V<=W):
   (stripe f).image (cut n V)<=W:=by
 induction n with
 | zero=>exact h 0
 | succ n ih=>
   change((f 0).copair (stripe (λi=>f i.succ))).image (V.prod (cut n V))<=W;rw[G6];intro x hx;obtain⟨a,b⟩:=Sub.mem_prod.mp hx;rw[Hom.copair_apply];exact W.add_mem (Hom.map_mem (h 0) a) (Hom.map_mem (ih _ (λ _=>h _)) b)
lemma both_inside{U:Y.Sub}{f:(hH X Z)}{g:(hH Y Z)}(h:f.image V<=W)(e:g.image U=W):
   (f.copair g).image (V.prod U)=W:=by
 subst W;apply UJ
 · rw[G6]
   intro a b;obtain⟨x,y⟩:=Sub.mem_prod.mp b;rw[Hom.copair_apply];exact(g.image U).add_mem (Hom.map_mem h x) (g.mem_image_of_mem y)
 · intro _ z m
   obtain⟨y,u,rfl⟩:=dbB.mp m;exact dbB.mpr ⟨El.pair 0 y,by simp[u],by simp⟩
end
end
end OAI.NumberTheory.RankCircuits.Square
end
