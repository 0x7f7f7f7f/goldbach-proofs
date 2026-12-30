import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P089
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P090
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
open OAI.NumberTheory.RankCircuits.NSA
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Params
variable (z:Params)
def credit:=z.logSize z.bookingNum
lemma bookingNum_pos:0<z.bookingNum:=by
  (refine (askAt (ad (ad (ad start z.primes) (floorWide z)) z.n) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
  exact Finset.prod_pos (fun p _=>pow_pos p.prop.pos _)
lemma bookingNum_dvd (p) (hp:z.Has p) :
    ∃ m:(fixed ℕ),z.bookingNum=p.nat^z.booking*m:=by
  (revert hp;refine (askAt (ad (ad (ad (ad start z.primes) p) (floorWide z)) z.n) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,p⟩,cap3⟩,cap4⟩ hp)
  exact Finset.dvd_prod_of_mem (fun q:Nat.Primes=>q.val ^ ⌈cap3*(cap4:ℝ)⌉₊) hp
lemma credit_eq :
    z.credit=hsumOn z.primes (fun p=>z.fare p z.booking):=by
  unfold credit
  (refine (askBooking (ad (ad (ad start z.toSettings.primes) (floorWide z)) z.toSettings.n) _).use ?_;dsimp only [askBooking,im];rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
  push_cast
  rw [FMeasure.eval_count,Real.log_prod,Finset.sum_div]
  · simp_rw [Real.log_pow]
  · intro p _;exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
set_option maxHeartbeats 540000 in
lemma booking_load :
    z.floorWide≤((z.booking:(fixed ℤ)):(fixed ℝ))/z.n∧z.d.Mod (z.load z.booking):=by
  have p:0≤z.floorWide*z.n:=by (nlinarith only [(Settings.on_n z.toSettings).left,(gaps_floorWide z).left])
  have e:z.floorWide*z.n≤z.booking ∧
      (z.booking:(fixed ℝ))<z.floorWide*z.n+1:=by
    (revert p;refine (OAI.NumberTheory.RankCircuits.NSA.Pin21.ask (ad (ad start (floorWide z)) z.n) _).use ?_;dsimp only [OAI.NumberTheory.RankCircuits.NSA.Pin21.ask,im];rintro ⟨⟨_,cap0⟩,cap1⟩ p)
    exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  unfold load
  rw [hintCast_hnatCast]
  refine ⟨(le_div_iff₀ z.on_n.1).mpr e.1, ?_⟩
  have hw:z.d.Mod z.floorWide:=Scale.le_def.mp
    (show z.u.mid z.basic≤z.d from le_of_lt z.gaps_floorWide.2.2)
  refine B35.down (hw.add z.n29) (div_nonneg (trop_hnatCast _) z.on_n.1.le) ?_
  have u:=div_le_div_of_nonneg_right e.2.le z.on_n.1.le
  rwa [add_div,mul_div_cancel_right₀ _ z.on_n.1.ne'] at u
lemma legalBooking:Legal (fun p=>z.fare p z.booking) :=
  legal_fun fun _ _ h =>
    Lift.plot_map₂ (· / ·)
      (Lift.plot_map₂ (· * ·) (legal_all ((z.booking:Hy ℤ):Hy ℝ)).plot
        (Lift.plot_map Real.log (Lift.plot_map (fun n:ℕ=>(n:ℝ))
          (Lift.plot_map (fun q:Nat.Primes=>q.val) h))))
      (legal_all (z.n:Hy ℝ)).plot
lemma credit_ok :
    0≤z.credit∧z.d.Mod z.credit:=by
  constructor
  · exact (z.ht_nonneg _).trans (z.ht_natMat _)
  rw [credit_eq]
  have:z.d.Light z.primes:=⟨(z.u.light_mod z.primes).mono z.gaps_d.1.le⟩
  have:=z.d.count_slim z.primes
  apply heval_mod
  · exact z.legalBooking
  · intro p hp
    have:z.Has p:=by simpa using hp
    exact z.fare29 this z.booking_load.2
abbrev bank:=z.natMat z.bookingNum
lemma bank_ht:z.ht z.bank≤z.credit:=z.ht_natMat _
lemma bank_cheap:z.Cheap z.bank:=by
  have h:z.price z.bank≤z.credit:=z.price_natMat _
  exact B35.down z.credit_ok.2 (z.price_nonneg _) h
lemma bank_full:z.Full z.bank:=by
  apply z.full_scalar
  have p:=z.bookingNum_pos
  (revert p;refine (askAt (ad (ad (ad (ad start z.primes) (floorWide z)) z.n) z.k) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap4⟩ p)
  exact_mod_cast p.ne'
lemma natMat_mul (a b):z.natMat (a*b)=z.natMat a*z.natMat b:=by
  rw [natMat,natMat,natMat,← scalar_mul]
  congr 1
  (refine (askAt (ad (ad (ad start z.k) a) b) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,a⟩,b⟩);simp
end Params
lemma Plates.bank_flies {plain} (z:Plates plain) [FlightPage z] (s p n) (hp:z.Has p) :
    z.FliesV s p (n.twist (-z.booking)) n z.bank:=by
  obtain ⟨m,e⟩:=z.bookingNum_dvd p hp
  unfold Params.bank
  rw [e,Params.natMat_mul,← Params.powMat_ofNat]
  refine z.fliesV_mul ?_ ((z.ok_natMat m).flies ..)
  simpa only [neg_neg] using z.flies_twist_neg s p n (-z.booking)
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
  {s t:Slot} {x y:(fixed ℝ)} {p:HPrime} {M N:Swatch}
variable {A:z.branch}
def Route (s:Slot) (M N:Swatch) (A:z.branch):Prop :=
  ∀ p,z.Has p→z.FliesB s p (M p) (N p) A
variable {z}
lemma Route.twist (h:z.Route s M N A) (p e) :
    z.Route s (M.twist p e) (N.twist p e) A:=by
  intro q hq
  rw [Swatch.twist_at,Swatch.twist_at];split
  · exact z.twist_flies (h q hq) e
  · exact h q hq
lemma OkB.route_sep (h:z.OkB A) (s:Slot):z.Route s .sep .sep A :=
  fun p _=>z.flies_sep (h.okLocal p) le_rfl (by simp [Mode.IsSep]) le_rfl s
variable (z)
def advance (M:Swatch):Swatch where
  atP p:=(M p).twist (-z.booking)
  legal:=by
    refine legal_fun fun I p h => ?_
    exact Lift.plot_map₂ (fun (u:Gauge) (t:ℤ)=>(⟨u.shape,u.shift+t⟩:Gauge))
      (M.legal.map h) (legal_all (-z.booking:fixed ℤ)).plot
lemma worn_advance (hm:z.Worn M):z.Worn (z.advance M) :=
  fun p hp=>(hm p hp).twist (by
    unfold load
    rw [hintCast_neg,neg_div]
    exact z.booking_load.2.neg)
lemma index_advance (hs:z.Live s) (hm:z.Worn M) :
    (AlmostEq z.G.v (((z.index s (z.advance M) - z.index s M:z.G.R):(fixed ℝ))) (s.nu*z.credit)):=by
  have costOk (Q:Swatch):Legal (fun p=>z.cost s p (Q p)) :=
    legal_fun fun _ _ h=>((z.legal_cost.map (legal_all s).plot).app h).app (Q.legal.map h)
  have fares:Legal (fun p=>s.nu*z.fare p z.booking) :=
    legal_fun fun _ _ h=>Lift.plot_map₂ (· * ·) (legal_all s.nu).plot (z.legalBooking.map h)
  rw [Params.credit_eq,index,index,← Scale.sumOn_sub z.primes (costOk _) (costOk _)]
  unfold hsumOn
  have:=z.u.count_slim z.primes
  rw [← heval_mul _ _ z.legalBooking]
  apply AlmostEq.symm
  refine Scale.sumOn_approx z.primes fares ?_
  intro p hp
  have hneg:z.d.Mod (z.load (-z.booking)):=by
    unfold load
    rw [hintCast_neg,neg_div]
    exact z.booking_load.2.neg
  change AlmostEq _ _ (((z.cost _ _ ((M p).twist (-z.booking)) - _:z.G.R):Hy ℝ))
  rw [z.cost_twist hs hp (hm p hp) hneg,z.fare_neg_exp,neg_mul,mul_comm (z.fare p _),
      Scale.res_neg,sub_neg_eq_add,add_sub_cancel_left]
  exact Scale.res_approx (((z.nu29 hs).mul (z.fare29 hp z.booking_load.2)).mono z.dg35)
variable {z}
namespace Ticket
variable {i:(fixed ℕ)} (a:z.Ticket s x i) (b:z.Ticket s y i)
end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G:Scale} {a c x:(fixed ℝ)}
lemma Legal.nat_step {F:(fixed ℕ)→G.R} (lf:Legal F) {n:(fixed ℕ)}
    (p:0<n) (m:G.Mod n) :
    ∃ i:(fixed ℕ),i<n∧G.res n*(F (i+1) - F i)≤F n - F 0:=by
  obtain ⟨f,mf,w⟩:=lf.liftNat (n:=n) (Grow.expand m (Grow.of_not_flip G.below))
  have h:∃ i:(fixed ℕ),i<n∧(n:(fixed ℝ))*(f (i+1) - f i)≤f n - f 0:=by
    (revert p;refine (ask (ad (ad start n) f) _).use ?_;rintro ⟨⟨_,n⟩,f⟩ p)
    obtain ⟨i,hi,low⟩:=Finset.exists_min_image (Finset.range n)
      (fun i=>f (i+1)-f i) ⟨0,Finset.mem_range.mpr p⟩
    refine ⟨i,Finset.mem_range.mp hi,?_⟩
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub] using Finset.sum_le_sum low
  obtain ⟨i,e,low⟩:=h
  refine ⟨i,e,?_⟩
  have k (j:(fixed ℕ)) (l:j≤n):F j=G.res (f j):=by rw [w,min_eq_left l]
  rw [k (i+1) (by (revert e;refine (ask (ad (ad start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ e);omega),k i e.le,k n le_rfl,k 0 (by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);omega)]
  rw [← Scale.res_sub (mf _) (mf _), ← Scale.res_mul m ((mf _).sub (mf _)),
      ← Scale.res_sub (mf _) (mf _)]
  exact (Scale.res_le_iff (m.mul ((mf _).sub (mf _))) ((mf _).sub (mf _))).mpr (.of_le low)
lemma telescope_nat {f:(fixed ℕ)→G.R} (hG:g≤G)
    {n:(fixed ℕ)} (m:g.Mod n)
    (step:∀ i:(fixed ℕ),i<n→(AlmostLE g.v ((f i).val+x) ((f (i+1)).val)))
    (lf:Legal f:=by exact byPlot f) :
    (AlmostLE g.v ((f 0).val+n*x) ((f n).val)):=by
  rcases eq_or_lt_of_le (show 0≤n by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);exact n.zero_le) with rfl|p
  · rw [hnatCast_zero];(apply AlmostLE.of_le;linarith only [])
  obtain ⟨i,e,low⟩:=lf.nat_step p (by (exact Grow.expand m hG))
  have s:(AlmostLE g.v x ((f (i+1) - f i).val)):=by
    rw [Scale.R.val_sub]
    apply (step i e).balance;linarith only
  have nn:(0:(fixed ℝ))≤n:=by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);positivity
  have s':(AlmostLE g.v (n*x) ((n:(fixed ℝ))*(f (i+1) - f i).val)):=s.mul_left_nonneg nn m
  have f1:=(Scale.res_approx (m.mono hG)).mul_right (f (i+1) - f i).mod
  have f2:=Scale.R.val_le.mpr low
  rw [Scale.R.val_mul,Scale.R.val_sub (f n)] at f2
  apply (s'.trans ((f1.shrink hG).le.trans (.of_le f2))).balance
  linarith only
lemma slope_upper {f:(fixed ℕ)→G.R} (hG:g≤G)
    (cm:g.Mod c)
    (bound:∀ n:(fixed ℕ),g.Mod n →
      (AlmostLE g.v ((f n).val) ((f 0).val+n*a+c)))
    (step:∀ n:(fixed ℕ),g.Mod n →
      (AlmostLE g.v ((f n).val+x) ((f (n+1)).val)))
    (lf:Legal f:=by exact byPlot f) :
    (AlmostLE g.v x a):=by
  by_contra bad
  let r:=(|c|+1)/(x-a)
  have gap:0<x-a:=sub_pos.mpr (lt_of_not_ge (fun e=>bad (.of_le e)))
  have mg:Grow g.v 1 (x-a):=by
    by_contra e
    apply bad
    unfold AlmostLE
    rw [max_eq_left gap.le]
    exact e
  have p:0≤r:=div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) gap.le
  have m:g.Mod r:=Grow.divBound (cm.abs.add g.mod_one) mg
  obtain ⟨n,l,u⟩:∃ n:(fixed ℕ),r≤n∧(n:(fixed ℝ))<r+1:=by
    (revert p;refine (ask (ad (ad (ad start c) x) a) _).use ?_;rintro ⟨⟨⟨_,c⟩,x⟩,a⟩ p);exact ⟨_,Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  have nm:g.Mod n:=Grow.boundedBy (m.add g.mod_one) (p.trans l) u.le
  have h:=telescope_nat hG nm (x:=x) (fun i hi=>step i (by
    have:0≤(i:(fixed ℝ))∧(i:(fixed ℝ))≤n:=by (revert hi;refine (ask (ad (ad start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ hi);exact_mod_cast And.intro i.zero_le hi.le
    exact Grow.boundedBy nm this.1 this.2)) lf
  have:c+1≤n*x - n*a:=by linarith [(div_le_iff₀ gap).mp l,le_abs_self c]
  have e:AlmostLE g.v 1 0:=(h.trans (bound n nm)).balance (by linarith only [this])
  exact e (Grow.of_nonneg_le zero_le_one (by rw [sub_zero];exact le_max_left _ _))
lemma slope_lower {f:(fixed ℕ)→G.R} (hG:g≤G)
    (cm:g.Mod c)
    (bound:∀ n:(fixed ℕ),g.Mod n →
      (AlmostLE g.v ((f 0).val+n*a - c) ((f n).val)))
    (step:∀ n:(fixed ℕ),g.Mod n →
      (AlmostLE g.v ((f (n+1)).val) ((f n).val+x)))
    (lf:Legal f:=by exact byPlot f) :
    (AlmostLE g.v a x):=by
  suffices (AlmostLE g.v (-x) (-a)) by (apply AlmostLE.balance this;linarith only [])
  refine slope_upper (f:=fun n => -f n) hG cm ?_ ?_ (legal_fun fun _ _ hx=>Scale.legal_neg.map (lf.map hx))
  · intro n m;rw [mul_neg,Scale.R.val_neg,Scale.R.val_neg];apply (bound n m).balance;linarith only
  · intro n m;rw [Scale.R.val_neg,Scale.R.val_neg];apply (step n m).balance;linarith only
lemma slope_sandwich {f:(fixed ℕ)→G.R} (hG:g≤G)
    {a b c d x:G.R} (cm:g.Mod c.val) (dm:g.Mod d.val)
    (zero:f 0=0)
    (bound:∀ n:(fixed ℕ),g.Mod n →
      G.res n*a - c≤f n∧f n≤G.res n*b+d)
    (step:∀ n:(fixed ℕ),g.Mod n→(AlmostEq g.v ((f (n+1)).val) ((f n+x).val)))
    (lf:Legal f:=by exact byPlot f) :
    (AlmostLE g.v a.val x.val)∧(AlmostLE g.v x.val b.val):=by
  constructor
  · refine slope_lower (f:=f) hG cm ?_ ?_ lf
    · intro n m
      have l:=Scale.R.val_le.mpr (bound n m).1
      rw [Scale.R.val_sub,Scale.R.val_mul] at l
      rw [zero,Scale.R.val_zero,zero_add]
      have e:=((Scale.res_approx (m.mono hG)).mul_right a.mod).shrink hG
      apply e.le.balance;linarith only [l]
    · intro n m;(exact AlmostEq.le (step n m))
  · refine slope_upper (f:=f) hG dm ?_ ?_ lf
    · intro n m
      have l:=Scale.R.val_le.mpr (bound n m).2
      rw [Scale.R.val_add,Scale.R.val_mul] at l
      rw [zero,Scale.R.val_zero,zero_add]
      have e:=((Scale.res_approx (m.mono hG)).mul_right b.mod).shrink hG
      apply e.symm.le.balance;linarith only [l]
    · intro n m;(exact AlmostEq.le (AlmostEq.symm (step n m)))
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq
namespace Sigma
variable {I:Obj.{0}}
lemma nn (v w:Temp I):0 ≤ sigma v w:=by (refine (ask (ad (ad (ad start I) v) w) _).use ?_;rintro ⟨⟨⟨_,I⟩,v⟩,w⟩);positivity
variable [HFinite I]
lemma bound (v w:Temp I) :
    sigma v w=0 ∨ ∃ i,(sigma v w)^2≤hlog 2*(hcard I*(v i - w i)^2):=by
  have fin:HFinite I:=inferInstance
  (revert fin;refine (ask (ad (ad (ad start I) v) w) _).use ?_;rintro ⟨⟨⟨_,I⟩,v⟩,w⟩ fin)
  let:=Fintype.ofFinite I
  simp only [tsum_fintype,Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty I
  · simp
  right
  obtain ⟨i,k⟩:=Finite.exists_max (fun i=>(v i - w i)^2)
  use i
  rw [Real.sq_sqrt (by positivity)]
  gcongr
  · simp
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>k j)
lemma mild {v w:Temp I} {A:Scale} (card:A.Mod (hcard I))
    (mv:∀ i,A.Mod (v i)) (mw:∀ i,A.Mod (w i)) :
    A.Mod (sigma v w):=by
  rcases bound v w with h | ⟨i,h⟩
  · rw [h];exact A.mod_zero
  · have t:=(Player.log2Mod A).mul (card.mul (((mv i).sub (mw i)).pow 2))
    exact Grow.sqrtBound (Scale.Mod.of_between t (sq_nonneg _) h) (nn v w)
      (max_eq_left (sq_nonneg _)).symm
open NSA.ShelfModel NSA.Transfer
private def sigRealR {T:Type} (v w:T→ℝ) :=
  Real.sqrt (Real.log 2 * ∑' i,(v i - w i)^2)
private lemma sigLipR {I:Type} [Finite I] (v w v' w':I→ℝ) :
    sigRealR v w=sigRealR v' w' ∨ ∃ i,
    |sigRealR v w^2 - sigRealR v' w'^2| ≤
      Real.log 2*(Nat.card I * |(v i - w i)^2 - (v' i - w' i)^2|):=by
  unfold sigRealR
  let:=Fintype.ofFinite I
  simp only [tsum_fintype,Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty I
  · simp
  right
  obtain ⟨i,k⟩:=Finite.exists_max (fun i => |(v i - w i)^2 - (v' i - w' i)^2|)
  use i
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ←mul_sub,abs_mul,abs_of_nonneg (show 0≤Real.log 2 from Real.log_nonneg (by norm_num)),← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>k j)
open NSA.Tiny in
private lemma repSigR {j:NSA.ShelfModel.Stage} {T:Sample→Type}
    {v w:Temp I} {V W:∀ i,T i→ℝ} (hi:NSA.Rep j I T)
    (hv:NSA.Rep j v V) (hw:NSA.Rep j w W) :
    NSA.Rep j (sigma v w) (fun i=>sigRealR (V i) (W i)):=by
  exact zr (zm (zm (zm zk hi) hv) hw)
private lemma absSqR {j:NSA.ShelfModel.Stage} {x y:fixed ℝ} {X Y:Sample→ℝ}
    (hx:NSA.Rep j x X) (hy:NSA.Rep j y Y) :
    NSA.Rep j (|x^2-y^2|) (fun i => |X i^2 - Y i^2|):=by
  have h:=ps (Lift.rep_map (fun a:ℝ=>a^2) hx) (Lift.rep_map (fun a:ℝ=>a^2) hy)
  simp only [abs_eq_max_neg]
  exact pmax h (pn h)
lemma lip_sq (v w v' w':Temp I) :
    sigma v w=sigma v' w' ∨ ∃ i,
    |sigma v w^2 - sigma v' w'^2| ≤
      hlog 2*(hcard I * |(v i - w i)^2 - (v' i - w' i)^2|):=by
  have fin:HFinite I:=inferInstance
  obtain ⟨j,T,hI⟩:=exists_rep_hy I
  have ha:=rep_arr hI (rep_std j ℝ)
  obtain ⟨r,V,hv⟩:=ha.exists_rep v
  obtain ⟨s,W,hw⟩:=(ha.reidx r).exists_rep w
  obtain ⟨t,V',hv'⟩:=((ha.reidx r).reidx s).exists_rep v'
  obtain ⟨u,W',hw'⟩:=(((ha.reidx r).reidx s).reidx t).exists_rep w'
  have ht:=(((hI.reidx r).reidx s).reidx t).reidx u
  have h₁:=((hv.reidx s).reidx t).reidx u
  have h₂:=(hw.reidx t).reidx u
  have h₃:=hv'.reidx u
  have hx:=repSigR ht h₁ h₂
  have hy:=repSigR ht h₃ hw'
  have hd:=absSqR hx hy
  have hc:=phnat (α:=ℝ) (rep_hcard ht)
  have hl:=Lift.rep_map Real.log (rep_std u.stage (2:ℝ))
  refine (tr_or _ _ _ _ (hx.eq_iff hy) (tr_ex _ _ _
    (fun k i =>
      |sigRealR (V (s (t (u k)))) (W (t (u k)))^2 - sigRealR (V' (u k)) (W' k)^2| ≤
      Real.log 2*(Nat.card (T (r (s (t (u k))))) *
        |(V (s (t (u k))) i - W (t (u k)) i)^2 - (V' (u k) i - W' k i)^2|)) ht
    (fun i e _ he=>ple (hd.reidx e) (pm (hl.reidx e) (pm (hc.reidx e)
      (absSqR (ps (rep_ieval (ht.reidx e) (rep_std _ ℝ) (h₁.reidx e) he)
                   (rep_ieval (ht.reidx e) (rep_std _ ℝ) (h₂.reidx e) he))
              (ps (rep_ieval (ht.reidx e) (rep_std _ ℝ) (h₃.reidx e) he)
                   (rep_ieval (ht.reidx e) (rep_std _ ℝ) (hw'.reidx e) he)))))))).mpr ?_
  refine ((rep_finite ht).mp fin.out).mono fun i h => ?_
  letI:=h
  exact sigLipR (V (s (t (u i)))) (W (t (u i))) (V' (u i)) (W' i)
lemma stable {v w v' w':Temp I} {A:Scale} (card:A.Mod (hcard I))
    (mv:∀ i,A.Mod (v i)) (mw:∀ i,A.Mod (w i))
    (ev:∀ i,(AlmostEq A.v (v i) (v' i))) (ew:∀ i,(AlmostEq A.v (w i) (w' i))) :
    (AlmostEq A.v (sigma v w) (sigma v' w')):=by
  rcases lip_sq v w v' w' with h | ⟨i,h⟩
  · (exact AlmostEq.fromEq h)
  · have g:=((ev i).sub (ew i)).pow ((mv i).sub (mw i)) 2
    have q:A.Tiny ((v i - w i)^2 - (v' i - w' i)^2):=g
    have t:=Much.tiny_by (Much.tiny_by q.abs card) (Player.log2Mod A)
    have a:=Much.of_abs_bound t h
    have s:A.Tiny ((sigma v w - sigma v' w')^2):=by
      apply Much.of_bound (Much.absLeft a) (sq_nonneg _)
      rcases le_total (sigma v w) (sigma v' w') with e|e
      · refine le_trans ?_ (neg_le_abs _)
        nlinarith only [mul_le_mul_of_nonneg_left e (nn v w)]
      refine le_trans ?_ (le_abs_self _)
      nlinarith only [mul_le_mul_of_nonneg_left e (nn v' w')]
    intro d
    exact s (by simpa only [one_pow] using Grow.pow d 2)
end Sigma
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
def liftS (S:Ferries p):=a.chip (by refine (imFast (adFast (adFast start p) S) _).pick ?_;exact (fun ρ=>Switch.op ρ.2))
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
def backS (S:Ferries p):=a.chip (by refine (imFast (adFast (adFast start p) S) _).pick ?_;exact (fun ρ=>Switch.op (Switch.rev ρ.2)))
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma legal_liftS:Legal a.liftS:=by unfold liftS;exact fun I=>plot_fun fun J r x a_1=>Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Switch ρ.2) (fun ρ=>ChipScalar ρ.1.2) (fun ρ=>Switch.op ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (fun ρ=>Switch ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
variable (S:Ferries p) {P Q:Window p}
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma lift_range (h:(by refine (pred (adFast (adFast (adFast start p) S) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),Switch.dst ρ.1.2 i→ρ.2 i))):(a.liftS S).range≤a.view Q:=by
  rw [←Hom.image_top,←a.view_top (P:=(by refine (imFast (adFast start p) _).pick ?_;exact (fun ρ x=>True))) (by (refine (askFast (adFast start p) _).use ?_;rintro ⟨_,p⟩);simp)]
  apply a.chip_sends
  (revert h;refine (askFast (adFast (adFast (adFast start p) S) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,S⟩,Q⟩ h)
  exact ⟨S.scalar,fun j _ e _=>h j (S.op_ne'.mp e).1⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma back_range (h:(by refine (pred (adFast (adFast (adFast start p) S) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),Switch.src ρ.1.2 i→ρ.2 i))):(a.backS S).range≤a.view P:=by
  have eq:a.backS S=a.liftS (by refine (imFast (adFast (adFast start p) S) _).pick ?_;exact (fun ρ=>Switch.rev ρ.2)):=by
    unfold backS liftS;congr 1;(refine (askFast (adFast (adFast start p) S) _).use ?_;rintro ⟨⟨_,p⟩,S⟩);rfl
  rw [eq]
  apply a.lift_range
  (revert h;refine (askFast (adFast (adFast (adFast start p) S) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,S⟩,P⟩ h);exact h
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma back_lift (h:(by refine (pred (adFast (adFast (adFast start p) S) P) ?_);exact (fun ρ=>Switch.src ρ.1.2=ρ.2))) :
    (a.backS S).comp (a.liftS S)=a.proj P:=by
  symm
  apply a.chip_mul
  (revert h;refine (askFast (adFast (adFast (adFast start p) S) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,S⟩,P⟩ h)
  dsimp only at h
  subst P
  exact ⟨S.rev.scalar,S.scalar,S.undo.symm⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma lift_back (h:(by refine (pred (adFast (adFast (adFast start p) S) Q) ?_);exact (fun ρ=>Switch.dst ρ.1.2=ρ.2))) :
    (a.liftS S).comp (a.backS S)=a.proj Q:=by
  symm
  apply a.chip_mul
  (revert h;refine (askFast (adFast (adFast (adFast start p) S) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,S⟩,Q⟩ h)
  dsimp only at h
  subst Q
  exact ⟨S.scalar,S.rev.scalar,S.redo.symm⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma separates (T:Ferries p) (h:(by refine (pred (adFast (adFast (adFast start p) S) T) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),Switch.dst ρ.1.2 i→Switch.dst ρ.2 i→False))) :
    (a.backS S).comp (a.liftS T)=0:=by
  rw [← a.chip_zero (u:=(by refine (imFast (adFast start p) _).pick ?_;exact (fun ρ=>0))) (by (refine (askFast (adFast start p) _).use ?_;rintro ⟨_,p⟩);rfl)]
  symm
  apply a.chip_mul
  (revert h;refine (askFast (adFast (adFast (adFast start p) S) T) _).use ?_;rintro ⟨⟨⟨_,p⟩,S⟩,T⟩ h)
  refine ⟨S.rev.scalar,T.scalar,?_⟩
  symm
  funext z x
  change _=(0:ℤ)
  by_contra e
  obtain ⟨i,g,k⟩:=Stock.edge_mul e
  exact h i (S.rev.op_ne.mp g).1 (T.op_ne'.mp k).1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma trade (h:(by refine (pred (adFast (adFast (adFast start p) P) Q) ?_);exact (fun ρ=>∃ S,Switch.src S=ρ.1.2∧Switch.dst S=ρ.2))) :
    (a.view P).dim=(a.view Q).dim:=by
  obtain ⟨T,h,g⟩:∃ T:Ferries p,(by refine (pred (adFast (adFast (adFast start p) T) P) ?_);exact (fun ρ=>Switch.src ρ.1.2=ρ.2))∧(by refine (pred (adFast (adFast (adFast start p) T) Q) ?_);exact (fun ρ=>Switch.dst ρ.1.2=ρ.2)):=by
    (revert h;refine (askFast (adFast (adFast (adFast start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩ h);exact h
  apply le_antisymm
  · rw [view,← a.back_lift T h, ← Hom.image_top,Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.lift_range T
      (by (revert g;refine (askFast (adFast (adFast (adFast start p) T) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,T⟩,Q⟩ g);rw [g];simp)))
  · rw [view,← a.lift_back T g, ← Hom.image_top,Hom.image_comp,Hom.image_top]
    exact (Hom.dim_image_le ..).trans (Sub.dim_mono (a.back_range T
      (by (revert h;refine (askFast (adFast (adFast (adFast start p) T) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,T⟩,P⟩ h);rw [h];simp)))
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square
namespace Square
structure Shell (q:Params) where
  motor:Motor q
  liner:Liner true ⟨q,motor⟩
  printing:Printing (plain:=true) ⟨⟨q,motor⟩,liner⟩
abbrev Shell.plates {q} (s:Shell q):Plates true :=
  ⟨⟨⟨q,s.motor⟩,s.liner⟩,s.printing⟩
structure Moor (t:Plates true) where
  pages:Pages t
  unit_eq:t.unit=1
  discount:(Much t.h.v t.rate.val 1)
  price_page:PricePage t
  anchor:Anchorage ⟨⟨t,pages⟩,unit_eq,discount,price_page⟩
  grid:GridAction t.toSheets
structure Dock (q:Params) where
  shell:Shell q
  moor:Moor shell.plates
abbrev Dock.station {q} (s:Dock q):Station :=
  ⟨⟨⟨s.shell.plates,s.moor.pages⟩,s.moor.unit_eq,s.moor.discount,s.moor.price_page⟩,s.moor.anchor,s.moor.grid⟩
end Square
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
open Classical in
def queue (p:Concert):Menu p.I :=
 (by refine (im (ad (ad start p.I) p.menu) _).pick ?_
     exact λρ=>if h:Finite ρ.1.2 then
      letI := @Fintype.ofFinite _ h
      ρ.2 ∪ Finset.univ.image (λe:ρ.1.2 ≃ ρ.1.2=>Equiv.arrowCongr e (Equiv.refl Bool))
     else ρ.2)
abbrev Queue (p:Concert):=ISub (HFinset.pred (queue p))
lemma queue_card :
  hcard (Queue p)<=HFinset.card p.menu+(hcard p.I)^(hcard p.I):=by
 rw [Queue,HFinset.hcard_sub]
 unfold queue
 have i:=p.finite
 (revert i;refine (ask (ad (ad start p.I) p.menu) _).use ?_;rintro ⟨⟨_,I⟩,L⟩ i)
 classical
 let := @Fintype.ofFinite _ i
 rw [dif_pos i]
 refine (Finset.card_union_le ..).trans (add_le_add le_rfl
  (Finset.card_image_le.trans ?_))
 rw [Finset.card_univ, <- Nat.card_eq_fintype_card, <- Nat.card_fun]
 exact Nat.card_le_card_of_injective _ Equiv.coe_fn_injective
lemma menu_queue (g) (m:g∈p.menu):g∈queue p:=by
 unfold queue;have i:=p.finite
 (revert i m;refine (ask (ad (ad (ad start p.I) p.menu) g) _).use ?_;rintro ⟨⟨⟨_,I⟩,L⟩,g⟩ i m)
 classical
 simp [i,m]
lemma sew_queue (g:HPerm p.I):sew g∈queue p:=by
 unfold queue;have i:=p.finite
 (revert i;refine (ask (ad (ad (ad start p.I) p.menu) g) _).use ?_;rintro ⟨⟨⟨_,I⟩,L⟩,g⟩ i)
 classical
 rw [dif_pos i]
 simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
 exact .inr ⟨g,rfl⟩
lemma id_queue:(1:HPerm (Packet p.I))∈queue p:=by
 have e:sew (1:HPerm p.I)=1:=by (refine (ask (ad start p.I) _).use ?_;rintro ⟨_,cap0⟩);rfl
 rw [← e];exact sew_queue _
scoped instance:Testable (Queue p):=by
 apply test_of_exp _ (hlog (HFinset.card p.menu+1)+hcard p.I*(hcard p.I:(fixed ℝ)))
 · refine (show (hcard (Queue p):(fixed ℝ)) ≤
      ((HFinset.card p.menu+(hcard p.I)^(hcard p.I):(fixed ℕ)):(fixed ℝ)) from
      by exact (hnatCast_le (α:=ℝ)).mpr queue_card).trans ?_
   suffices s:∀ a n:(fixed ℕ),((a+n^n:(fixed ℕ)):(fixed ℝ))<=hexp (hlog (a+1)+n*(n:(fixed ℝ))) from s _ _
   intro a n
   refine (ask (ad (ad start a) n) _).use ?_
   rintro ⟨⟨_,a⟩,n⟩
   change ((a+n^n:ℕ):ℝ)<=Real.exp (Real.log ((a:ℝ)+1)+n*(n:ℝ))
   rw [Real.exp_add,Real.exp_log (by positivity)]
   push_cast
   have l:=Real.add_one_le_exp ((n:ℝ)*n)
   have t:(n:ℝ)^n<=Real.exp ((n:ℝ)*n):=by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _
   rw [add_mul,one_mul]
   exact add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith)) t
 · exact (p.bound.add (p.size.mul p.size)).mono precRec
scoped instance:Nonempty (Queue p) :=
 ⟨isub _ (HFinset.mem_pred.mpr id_queue)⟩
abbrev Trial (p:Concert):=(ProdObj (((ProdObj (((ProdObj Bit Key))) (Queue p)))) (((ProdObj (Pad p) (Pad p)))))
variable {I:NSA.Obj.{0}} [HFinite I]
def permitted (menu:Menu I) (b:Bit) (g:HPerm (Packet I)) (v w:Temp I):Prop :=
 (b=off/\g=1) ∨
  b≠off/\(
   (∃ f,g=sew f/\v=spin f w) ∨
   (g∈menu/\v=w /\ ∃ s,
    (v=indicator s/\Preserves g s) ∨
    (v=indicator s (-1)/\Preserves g (oppSet s))))
open Classical in
def ideal (b:Bit) (a:Key) (v w:Pad p):(fixed ℝ) :=
 if b=off then Normal.htail (sigma (play v) (play w)) (note a)^2 else 0
private lemma musicSigma:Legal (@sigma p.I):=by
 let B:Arr (Temp p.I) (Arr (Temp p.I) (fixed ℝ)):=by
  refine (im (ad start p.I) _).pick ?_
  exact λρ f g=>Real.sqrt (Real.log 2 * ∑' i,(f i - g i)^2)
 have e : @sigma p.I=λf g=>B f g:=by
  funext f g
  refine (ask (ad (ad (ad start p.I) f) g) _).use ?_
  intro;rfl
 rw [e]
 refine legal_fun λ _ _ a=>plot_fun λI r _ b => ?_
 exact (((legal_ieval.map (legal_auto (Temp p.I) I)).app (legal_auto (fixed ℝ) I)).app
  ((legal_ieval_const B).map (a.reindex r))).app b
lemma legal_ideal:Legal (@ideal p):=by
 classical
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ t _ c=>plot_fun λI u _ d => ?_
 have z:=((legal_internal_eq.map (legal_auto Bit I)).app (((a.reindex r).reindex t).reindex u)).app (legal_auto off I)
 have y:=((musicSigma (p:=p)).map (musicPlay.map (c.reindex u))).app (musicPlay.map d)
 have h:=Lift.plot_map₂ Normal.tail y (musicNote.map ((b.reindex t).reindex u))
 exact plot_ite z (Lift.plot_map (λx:ℝ=>x^2) h) (legal_auto 0 I)
lemma tailBound {A:Scale} {x y:fixed ℝ} (a:A.Mod x) (b:A.Mod y) :
  A.Mod (Normal.htail x y) :=
 Scale.Mod.of_between (a.abs.add b.abs) (Normal.htail_bounds ..).1 (Normal.htail_bounds ..).2
lemma resPriceNN:0<=G.res price:=by
 rw [← G.res_zero]
 exact (Scale.res_le_iff G.mod_zero (priceMod.mono (accRec.trans Big.bound))).mpr (.of_le (Q_pos _).le)
lemma ideal_mod (b a) (v w:Pad p) :
  accuracy.Mod (ideal b a v w):=by
 have h:=Sigma.mild (p.size.mono precAcc) (play_mod v) (play_mod w)
 unfold ideal;split
 · exact (tailBound h (noteMod _)).pow _
 exact accuracy.mod_zero
open Classical in
def hear (b:Bit) (a:G.R) (X Y:V.Flag):G.R :=
 if b=off then X.tail Y a^2 else X.d Y^2
omit [Big G] in
lemma legal_hear:Legal (@hear G k C):=by unfold hear;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>plot_fun λJ_4 r_3 x_4 a_4=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_4) (legal_auto Bit J_4)) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto off J_4)) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_tail J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4))
def sound (G:Scale) (a:Key):G.R:=G.res (note a)
lemma legal_sound:Legal (sound G):=by
 refine legal_fun λI x h => ?_
 exact (G.legal_res'.map (musicNote.map h)).app
  (plot_proof λi=>(noteMod (x i)).mono (accRec.trans Big.bound))
def report (X:Sheet p V) (b:Bit) (a:Key)
  (g:HPerm (Packet p.I)) (v w:Pad p) :=
 ravg λl=>hear b (sound G a) (X v (relay g l)) (X w l)
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
private lemma musicRelay:Legal (λ(g:HPerm (Packet p.I)) (l:Track p)=>relay g l):=by
 refine legal_fun λ _ _ a=>plot_fun λI r _ b => ?_
 have h:Legal (λg:HPerm (Packet p.I)=>relay (n:=lanes) g) :=
  legal_fun λJ _ h=>plot_read _ _ _ (plot_push _ _ (plot_push _ _
   (plot_push _ _ (legal_auto empty J) (legal_auto p.I J)) (legal_auto lanes J)) h)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto empty I) (legal_auto (Track p) I)) (legal_auto (Track p) I)) (h.map (a.reindex r))) b)
lemma legal_report:Legal (@report p G k C):=by
 refine legal_fun λ _ _ h₀=>plot_fun λ _ r _ h₁=>plot_fun λ _ s _ h₂ =>
  plot_fun λ _ t _ h₃=>plot_fun λ _ u _ h₄=>plot_fun λ _ v _ h₅ =>
  plot_fun λI w _ z => ?_
 have V₀:=(((((h₀.reindex r).reindex s).reindex t).reindex u).reindex v).reindex w
 have X:=((((h₁.reindex s).reindex t).reindex u).reindex v).reindex w
 have b:=(((h₂.reindex t).reindex u).reindex v).reindex w
 have a:=((h₃.reindex u).reindex v).reindex w
 have g:=(h₄.reindex v).reindex w
 have y:=h₅.reindex w
 have input:=((legal_hear.map V₀).app b).app (legal_sound.map a)
 have i:=X.app y
 have j:=X.app z
 have l:=musicRelay.map g
 refine ((((legal_ravg.map (legal_auto (Track p) I)).app (plot_proof λ _=>inferInstanceAs (Testable (Track p)))).app
  (plot_proof λ _=>inferInstanceAs (HFinite (Track p)))).app
  (plot_proof λ _=>inferInstanceAs (Nonempty (Track p)))).app (plot_fun λJ q _ k => ?_)
 exact ((input.reindex q).app ((i.reindex q).app ((l.reindex q).app k))).app ((j.reindex q).app k)
def defect (X:Sheet p V) (b:Bit) (a:Key) (g:HPerm (Packet p.I)) (v w:Pad p) :=
 report X b a g v w - G.res (ideal b a v w)*V.dim
lemma legal_defect:Legal (@defect p G k C):=by
 change Legal (λ{V} (X:Sheet p V) b a g v w =>
  report X b a g v w - G.res' (ideal b a v w) ((ideal_mod ..).mono (accRec.trans Big.bound))*V.dim)
 refine legal_fun λ _ _ h₀=>plot_fun λ _ r _ h₁=>plot_fun λ _ s x₂ h₂ =>
  plot_fun λ _ t x₃ h₃=>plot_fun λ _ u _ h₄=>plot_fun λ _ v x₅ h₅ =>
  plot_fun λI w x₆ z => ?_
 have V₀:=(((((h₀.reindex r).reindex s).reindex t).reindex u).reindex v).reindex w
 have X:=((((h₁.reindex s).reindex t).reindex u).reindex v).reindex w
 have b:=(((h₂.reindex t).reindex u).reindex v).reindex w
 have a:=((h₃.reindex u).reindex v).reindex w
 have g:=(h₄.reindex v).reindex w
 have y:=h₅.reindex w
 have y₀:=((((((legal_report.map V₀).app X).app b).app a).app g).app y).app z
 have i:=(((legal_ideal.map b).app a).app y).app z
 have j:=(G.legal_res'.map i).app (plot_proof λn =>
  (ideal_mod (x₂ (t (u (v (w n))))) (x₃ (u (v (w n)))) (x₅ (w n)) (x₆ n)).mono (accRec.trans Big.bound))
 exact (Scale.legal_sub.map y₀).app ((Scale.legal_mul.map j).app (HX.Obj.legal_dim.map V₀))
open Classical in
def charge (X:Sheet p V) (b:Bit) (a:Key) (g:HPerm (Packet p.I)) (v w:Pad p) :=
 (G.res price) *
  (if permitted p.menu b g (play v) (play w) then |defect X b a g v w| else 0) - V.dim
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {j:Stage} {D:Sample->Type} {s:HFinset I} {S:∀ i,Finset (D i)}
 {g:HPerm (Packet I)} {F:∀ i,Equiv.Perm (D i->Bool)}
private def respects {L:Type} (f:Equiv.Perm (L->Bool)) (s:Finset L) :=
 ∀ x y,(∀ u∈s,f x u=f y u)↔(∀ u∈s,x u=y u)
private lemma musicAgree {x y:Packet I} {X Y:∀ i,D i->Bool}
  (d:Rep j I D) (u:Rep j s S) (a:Rep j x X) (b:Rep j y Y) :
  Tr j (∀ i∈s,x i=y i) (λk=>∀ i∈S k,X k i=Y k i):=by
 refine tr_all _ _ _ _ d ?_
 intro l r L h
 exact tr_arrow _ _ _ _ (HFinset.rep_mem (d.reidx r) (u.reidx r) h)
  ((rep_ieval (d.reidx r) (rep_std _ Bool) (a.reidx r) h).eq_iff
   (rep_ieval (d.reidx r) (rep_std _ Bool) (b.reidx r) h))
private lemma musicRespects (d:Rep j I D) (u:Rep j s S) (v:Rep j g F) :
  Tr j (Preserves g s) (λk=>respects (F k) (S k)):=by
 have p:=rep_arr d (rep_std _ Bool)
 refine tr_all _ _ _ _ p ?_
 intro x r X h
 refine tr_all _ _ _ _ (p.reidx r) ?_
 intro y t Y b
 have a:=h.reidx t
 have l:=(d.reidx r).reidx t
 have z:=(u.reidx r).reidx t
 have f:=(v.reidx r).reidx t
 have q:=(p.reidx r).reidx t
 exact tr_iff _ _ _ _ (musicAgree l z (rep_hevalEq q q f a) (rep_hevalEq q q f b))
  (musicAgree l z a b)
open Classical in
private def permitNum {D:Type} (h:Finite D) (M:Finset (Equiv.Perm (D->Bool)))
  (b:Bool) (g:Equiv.Perm (D->Bool)) (v w:D->ℝ):Prop :=
 letI:=h
 (b=false/\g=Equiv.refl _)\/b≠false ∧
  ((∃ f:Equiv.Perm D,g=Equiv.arrowCongr f (Equiv.refl Bool)/\v=λi=>w (f.symm i)) ∨
   (g∈M/\v=w /\ ∃ s:Finset D,
    (v=(λi=>if i∈s then 1 else 0)/\respects g s) ∨
    (v=(λi=>if i∈s then -1 else 0)/\respects g (((s:Set D)ᶜ).toFinite.toFinset))))
open Classical in
set_option maxHeartbeats 450000 in
private lemma musicPermit {m:Menu I} {M:∀ i,Finset (Equiv.Perm (D i->Bool))}
   {a:Bit} {b:Sample->Bool} {x y:Temp I} {X Y:∀ i,D i->ℝ}
   (d:Rep j I D) (h:∀ i,Finite (D i)) (u:Rep j m M) (v:Rep j g F)
   (e:Rep j a b) (hx:Rep j x X) (hy:Rep j y Y) :
   Tr j (permitted m a g x y) (λi=>permitNum (h i) (M i) (b i) (F i) (X i) (Y i)):=by
 have p:=rep_arr d (rep_std _ Bool)
 have t:=e.eq_iff (rep_std j false)
 refine tr_or _ _ _ _ (tr_and _ _ _ _ t (v.eq_iff (rep_heRefl p)))
   (tr_and _ _ _ _ (tr_not _ _ t) (tr_or _ _ _ _ ?_ ?_))
 · refine tr_ex _ _ _ _ (rep_equiv d d) ?_
   intro f r A q
   refine tr_and _ _ _ _ ((v.reidx r).eq_iff (rep_sew (d.reidx r) q)) ((hx.reidx r).eq_iff ?_)
   exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r.stage))
     (d.reidx r)) (hy.reidx r)) q)
 · refine tr_and _ _ _ _ (HFinset.rep_mem (rep_equiv p p) u v) (tr_and _ _ _ _ (hx.eq_iff hy)
    (tr_ex _ _ _ _ (rep_hFinset d) ?_))
   intro l r L q
   have z:=d.reidx r
   have k:=v.reidx r
   have ind (a:fixed ℝ) (c:ℝ) (w:Rep r.stage a (λ _=>c)):Rep r.stage (indicator l a) (λi w=>if w∈L i then c else 0) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
     (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r.stage))
      z) q) w)
   exact tr_or _ _ _ _ (tr_and _ _ _ _ ((hx.reidx r).eq_iff (ind 1 1 (po _))) (musicRespects z q k))
    (tr_and _ _ _ _ ((hx.reidx r).eq_iff (ind (-1) (-1) (pn (po _))))
     (musicRespects z (rep_oppCore z q ((inferInstance:HFinite I).out) (λi=>h (r i))) k))
end
set_option maxHeartbeats 320000 in
lemma legal_permitted:Legal (@permitted I _):=by
 suffices h:∀ (J:Probe) (menu:J->Menu I),Plot menu -> ∀ (b:J->Bit),Plot b →
   ∀ (g:J->HPerm (Packet I)),Plot g -> ∀ (v:J->Temp I),Plot v →
   ∀ (w:J->Temp I),Plot w->Plot (λi=>permitted (menu i) (b i) (g i) (v i) (w i))
   from λ _=>plot_fun λ _ _ x a=>plot_fun λ _ r y b=>plot_fun λ _ t z c =>
    plot_fun λ _ u v d=>plot_fun λJ q w e=>h J _
     ((((a.reindex r).reindex t).reindex u).reindex q) _
     (((b.reindex t).reindex u).reindex q) _ ((c.reindex u).reindex q) _ (d.reindex q) w e
 intro J menu hm b hb g hg v hv w hw
 obtain ⟨menu,rfl⟩:=hm.internal
 obtain ⟨b,rfl⟩:=hb.internal
 obtain ⟨g,rfl⟩:=hg.internal
 obtain ⟨v,rfl⟩:=hv.internal
 obtain ⟨w,rfl⟩:=hw.internal
 rw [plot_prop,IsPredicate]
 let c:=ad (ad (ad (ad (ad (ad (ad start J.obj) I) menu) b) g) v) w
 obtain ⟨j,t,h⟩:=c.ok
 let K:Sample->Type 3:=λi=>(t i).1.1.1.1.1.1.2
 let D:Sample->Type:=λi=>(t i).1.1.1.1.1.2
 let M:∀ i,K i->Finset (Equiv.Perm (D i->Bool)):=λi=>(t i).1.1.1.1.2
 let B:∀ i,K i->Bool:=λi=>(t i).1.1.1.2
 let F:∀ i,K i->Equiv.Perm (D i->Bool):=λi=>(t i).1.1.2
 let X:∀ i,K i->D i->ℝ:=λi=>(t i).1.2
 let Y:∀ i,K i->D i->ℝ:=λi=>(t i).2
 have k:Rep j J.obj K:=h.1.1.1.1.1.1.2
 have d:Rep j I D:=h.1.1.1.1.1.2
 have m:Rep j menu M:=h.1.1.1.1.2
 have a:Rep j b B:=h.1.1.1.2
 have f:Rep j g F:=h.1.1.2
 have x:Rep j v X:=h.1.2
 have y:Rep j w Y:=h.2
 obtain ⟨r,_,fd⟩:=reindex_of_eventually ((rep_finite d).mp (inferInstance:HFinite I).out)
 let W:∀ i,K (r i)->Prop:=λi u =>
  permitNum (fd i) (M (r i) u) (B (r i) u) (F (r i) u) (X (r i) u) (Y (r i) u)
 obtain ⟨P,u⟩:=(rep_arr (k.reidx r) (rep_std _ Prop)).exists_represented W
 refine ⟨P,λz => ?_⟩
 obtain ⟨s,Z,l⟩:=(k.reidx r).exists_rep z
 have v:=(k.reidx r).reidx s
 have i:=(d.reidx r).reidx s
 have n:=rep_arr i (rep_std _ Bool)
 have q:=rep_equiv n n
 have o:=rep_arr i (rep_std _ ℝ)
 exact (musicPermit i (λe=>fd (s e))
  (rep_ieval v (rep_hFinset q) ((m.reidx r).reidx s) l)
  (rep_ieval v q ((f.reidx r).reidx s) l)
  (rep_ieval v (rep_std _ Bool) ((a.reidx r).reidx s) l)
  (rep_ieval v o ((x.reidx r).reidx s) l) (rep_ieval v o ((y.reidx r).reidx s) l)).trans
  (rep_truth (rep_ieval v (rep_std _ Prop) (u.reidx s) l)).symm
lemma legal_charge:Legal (@charge p G k C):=by
 classical
 refine legal_fun λ _ _ h₀=>plot_fun λ _ r _ h₁=>plot_fun λ _ s _ h₂ =>
  plot_fun λ _ t _ h₃=>plot_fun λ _ u _ h₄=>plot_fun λ _ v _ h₅ =>
  plot_fun λI w _ z => ?_
 have V₀:=(((((h₀.reindex r).reindex s).reindex t).reindex u).reindex v).reindex w
 have X:=((((h₁.reindex s).reindex t).reindex u).reindex v).reindex w
 have b:=(((h₂.reindex t).reindex u).reindex v).reindex w
 have a:=((h₃.reindex u).reindex v).reindex w
 have g:=(h₄.reindex v).reindex w
 have y:=h₅.reindex w
 have d:=((((((legal_defect.map V₀).app X).app b).app a).app g).app y).app z
 have q:=((((legal_permitted.map (legal_auto p.menu I)).app b).app g).app (musicPlay.map y)).app (musicPlay.map z)
 have e:=plot_ite q (Scale.legal_abs.map d) (legal_auto (0:G.R) I)
 exact (Scale.legal_sub.map ((Scale.legal_mul.map (legal_auto (G.res price) I)).app e)).app
  (HX.Obj.legal_dim.map V₀)
def test (X:Sheet p V) (t:Trial p) :=
 charge X (ifst (ifst (ifst t))) (isnd (ifst (ifst t))) (ival (isnd (ifst t)))
  (ifst (isnd t)) (isnd (isnd t))
lemma legal_test:Legal (@test p G k C):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λI s _ c => ?_
 have v:=(a.reindex r).reindex s
 have x:=b.reindex s
 have i:=legal_ifst.map c
 have j:=legal_ifst.map i
 have g:=HMeasure.legal_ival.map (legal_isnd.map i)
 have q:=legal_isnd.map c
 exact ((((((legal_charge.map v).app x).app (legal_ifst.map j)).app
  (legal_isnd.map j)).app g).app (legal_ifst.map q)).app (legal_isnd.map q)
scoped instance:Nonempty (Trial p) :=
 ⟨ipair (ipair (ipair off Classical.ofNonempty) Classical.ofNonempty)
  (ipair Classical.ofNonempty Classical.ofNonempty)⟩
lemma max_test {X:Sheet p V} (lx:Legal X) :
  ∃ t, ∀ s,test X s<=test X t :=
 Legal.exists_max (by exact λI=>Plot.app (Plot.app (legal_test I) (legal_auto V I)) (lx I))
open Classical in
def fine (X:Sheet p V) :=
 if h:Legal X then test X (max_test h).choose else 0
lemma test_le {X:Sheet p V} (lx:Legal X) (t):test X t<=fine X:=by
 rw [fine,dite_eq_left lx]
 exact (max_test lx).choose_spec t
lemma fine_le {X:Sheet p V} (lx:Legal X) {z} (h:∀ t,test X t<=z) :
 fine X<=z:=by rw [fine,dite_eq_left lx];exact h _
lemma legal_fine:Legal (@fine p G _ k C):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λJ bR1 X hx => ?_;let W:=λj=>bX0 (bR1 j);have hw:Plot W:=(bH0.reindex bR1)
 obtain ⟨t,lt,h⟩:=Legal.choose_max (f:=λj=>test (X j)) (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (Plot.app (legal_test J_1) (Plot.app (Plot.asLegal hw J_1) a)) (Plot.app (Plot.asLegal hx J_1) a)) (by exact λI=>plot_fun λJ_1 r x a=>legal_auto (Trial p) J_1)
 have e (j):fine (X j)=test (X j) (t j) :=
  le_antisymm (fine_le (hx.legal _) (h j)) (test_le (hx.legal _) _)
 rw [funext e]
 exact Plot.app (Plot.app (Plot.app (legal_test J) hw) hx) (Plot.app (lt J) (plot_id J))
lemma allowed {X:Sheet p V} (lx:Legal X) {b a g v w}
    (ok:permitted p.menu b g (play v) (play w)) :
    G.res price * |defect X b a g v w| - V.dim<=fine X:=by
  have mem:g∈queue p:=by
    rcases ok with ⟨_,rfl⟩ | ⟨_,⟨f,rfl,_⟩ | ⟨m,_⟩⟩
    · exact id_queue
    · exact sew_queue f
    · exact menu_queue _ m
  have t:=test_le lx
    (ipair (ipair (ipair b a) (isub g (HFinset.mem_pred.mpr mem))) (ipair v w))
  simp only [test,ifst_ipair,isnd_ipair,ival_isub] at t
  simpa only [charge,ite_eq_left ok] using t
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
open Tally
omit [Big G] in
lemma frame_mass (F:V.Frame) (i) :
  F.mass i=(F.low i).dim - (F.low i⊓F.high i).dim:=by
 have t:=Sub.dim_inf_add_sup (F.low i) (F.pre i)
 rw [sup_comm,F.join] at t
 have m:F.low i⊓F.pre i=F.low i⊓F.high i:=by
  rw [← F.meet,← inf_assoc,inf_of_le_left (F.low_le_post i)]
 rw [m] at t
 unfold Frame.mass Frame.step
 linarith
omit [Big G] in
lemma corner (a b c d:V.Sub) (u:c<=a) (v:d<=b) :
  ((a⊓b)⊓(c⊔d)).dim=(c⊓b).dim+(a⊓d).dim - (c⊓d).dim:=by
 rw [Flag.Rect.corner u v]
 have h:=Sub.dim_inf_add_sup (c⊓b) (a⊓d)
 rw [inf_inf_inf_comm c b,inf_of_le_left u,inf_of_le_right v] at h
 linarith
abbrev Tile:=(ProdObj Pitch Pitch)
abbrev row (i:Tile):=weight (ifst i)
abbrev col (i:Tile):=weight (isnd i)
abbrev after:=Flag.above (grid receipt)
def both (X Y:V.Flag) (a b:(fixed ℝ)):=((X.cut a)⊓(Y.cut b)).dim/V.dim
def portion (X Y:V.Flag) (i:Tile) :=
 both X Y (row i) (col i) -
 (both X Y (after (row i)) (col i) +
  both X Y (row i) (after (col i)) -
  both X Y (after (row i)) (after (col i)))
omit [Big G] in
lemma legal_both:Legal (@both G k C V):=by
 unfold both;simp only [div_eq_mul_inv];exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>Plot.app (Plot.app (Scale.legal_mul J_3) (Plot.app (Plot.app (Sub.legal_dim J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_3) (legal_auto V J_3)) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex a_2 r_2))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_3) (legal_auto V J_3)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) a_3)))) (legal_auto (dim V)⁻¹ J_3)
omit [Big G] in
lemma legal_portion:Legal (@portion G k C V):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λI s _ c => ?_
 have l:=(legal_both.map ((a.reindex r).reindex s)).app (b.reindex s)
 have wt:=Grain.legal_weight (grid receipt)
 have x:=wt.map (legal_ifst.map c)
 have y:=wt.map (legal_isnd.map c)
 have p:=HX.Obj.Flag.legal_above.map (legal_auto (grid receipt) I)
 have u:=p.app x
 have v:=p.app y
 exact (Scale.legal_sub.map ((l.app x).app y)).app
  ((Scale.legal_sub.map ((Scale.legal_add.map ((l.app u).app y)).app ((l.app x).app v))).app ((l.app u).app v))
variable {X Y:V.Flag}
lemma portion_eq (hx:X.On (grid G)) (hy:Y.On (grid G)) (i:Tile) :
  (Flag.Rect.frame hx hy).mass i/V.dim=portion X Y i:=by
 erw [frame_mass (Flag.Rect.frame hx hy) i]
 change ((_:V.Sub).dim - ((X.cut (row i)⊓Y.cut (col i)) ⊓
  (X.after (row i)⊔Y.after (col i))).dim)/_=_
 rw [corner _ _ _ _ Flag.after_le_cut Flag.after_le_cut,hx.after,hy.after,
  sub_div,sub_div,add_div]
 rfl
open Classical in
def priceTag (G:Scale) (b:Bit) (a:Key) (i:Tile) :=
 let x:=G.res (row i)
 let y:=G.res (col i)
 ((if b=off then max (x+sound G a) y else x) - y)^2
lemma row_mod (i:Tile):receipt.Mod (row i) :=
 Grain.weight_mod _
lemma col_mod (i:Tile):receipt.Mod (col i) :=
 Grain.weight_mod _
open Classical in
lemma legal_priceTag:Legal (priceTag G):=by
 change Legal (λb a i =>
  let x:=G.res' (row i) ((row_mod _).mono Big.bound)
  let y:=G.res' (col i) ((col_mod _).mono Big.bound)
  ((if b=off then max (x+sound G a) y else x) - y)^2)
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λI s j c => ?_
 have w:=Grain.legal_weight (grid receipt)
 have x:=(G.legal_res'.map (w.map (legal_ifst.map c))).app
  (plot_proof λi=>(row_mod (j i)).mono (Big.bound (G:=G)))
 have y:=(G.legal_res'.map (w.map (legal_isnd.map c))).app
  (plot_proof λi=>(col_mod (j i)).mono (Big.bound (G:=G)))
 have t:=(Scale.legal_add.map x).app ((legal_sound (G:=G)).map (b.reindex s))
 have h:=((legal_internal_eq.map (legal_auto Bit I)).app ((a.reindex r).reindex s)).app (legal_auto off I)
 exact (Scale.legal_pow 2).map ((Scale.legal_sub.map (plot_ite h ((Scale.legal_max.map t).app y) x)).app y)
lemma hear_calc (hx:X.On (grid G)) (hy:Y.On (grid G)) (b a) :
    hear b (sound G a) X Y/V.dim =
      Scale.sum (λi:Tile=>priceTag G b a i*portion X Y i):=by
  let F:=Flag.Rect.frame hx hy
  have s:∀ f:F.index->G.R,Legal f →
      (∀ i:Tile,f i=priceTag G b a i*F.mass i) →
      Scale.sum f/V.dim =
        Scale.sum (λi:Tile=>priceTag G b a i*portion X Y i):=by
    intro f l h
    change Scale.sum (λi:Tile=>f i)/_=_
    have law:Legal (λi:Tile=>priceTag G b a i*portion X Y i):=by
      refine legal_fun λI _ h => ?_
      have u:=((((legal_priceTag (G:=G)).map (legal_auto b I)).app (legal_auto a I)).app h)
      have v:=(((legal_portion.map (legal_auto X I)).app (legal_auto Y I)).app h)
      exact (Scale.legal_mul.map u).app v
    refine Sums.pointwise _ _ false (Sums.div _ _ (Sums.self _ _ l)) (Sums.self _ _ law) True.intro ?_
    intro i;rw [h,mul_div_assoc,portion_eq]
  let x:=Flag.Rect.left hx hy
  let y:=Flag.Rect.right hx hy
  unfold hear
  split
  next h =>
    rw [Flag.tail_eq_val,((x.shift _ _).sup y).d_sq y]
    refine s _ (by exact λI=>plot_fun λJ r x_1 a_1=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res (Frame.Code.sup (Frame.Code.shift x (↑(sound G a)) (Scale.R.mod (sound G a))) y) J) a_1)) (Plot.app (Frame.Code.legal_res y J) a_1)))) (Plot.app (Frame.legal_mass (Flag.Rect.frame hx hy) J) a_1)) ?_
    intro i
    erw [Frame.Code.res_sup (x.shift (sound G a).val (sound G a).mod) y i,
      Frame.Code.res_shift x (sound G a).val (sound G a).mod i,Scale.res_val]
    simp only [priceTag,ite_eq_left h]
    rfl
  next h =>
    rw [x.d_sq y]
    refine s _ (by exact λI=>plot_fun λJ r x_1 a=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res x J) a)) (Plot.app (Frame.Code.legal_res y J) a)))) (Plot.app (Frame.legal_mass (Flag.Rect.frame hx hy) J) a)) ?_
    intro i
    simp only [priceTag,ite_eq_right h]
    rfl
lemma priceTag_eq (b a i) :
  (AlmostEq receipt.v ((priceTag G b a i).val) ((priceTag receipt b a i).val)):=by
 unfold priceTag sound
 dsimp only
 have sqstable:∀ (x:G.R) (y:receipt.R),((AlmostEq receipt.v x.val y.val)) →
   ((AlmostEq receipt.v ((x^2).val) ((y^2).val))):=by
  intro x y h
  rw [Scale.R.val_pow,Scale.R.val_pow]
  exact h.pow (h.bounded y.mod) 2
 have q {x:fixed ℝ} (m:receipt.Mod x) :
   AlmostEq receipt.v (G.res x).val (receipt.res x).val :=
  ((Scale.res_approx (m.mono (Big.bound (G:=G)))).symm.shrink Big.bound).trans
   (Scale.res_approx m)
 split <;> apply sqstable
 · exact (((q (row_mod i)).add (q ((noteMod a).mono accRec))).max (q (col_mod i))).sub (q (col_mod i))
 exact (q (row_mod i)).sub (q (col_mod i))
lemma cross {I:NSA.Obj.{0}} [Testable I] (μ:HMeasure I)
  [HMeasure.SlimSupport μ] [G.ModMass μ] [receipt.ModMass μ]
  {f:I->G.R} {g:I -> receipt.R} (l:Legal f)
  (h:∀ i,(AlmostEq receipt.v ((f i).val) ((g i).val))) :
  (AlmostEq receipt.v ((reval μ f).val) ((reval μ g).val)):=by
 obtain ⟨y,e⟩:=l.approxRes
 exact ((reval_approx μ (legal_ieval_const y) e).symm.shrink Big.bound).trans
  (reval_approx μ (g:=y) (f:=g) (legal_ieval_const y)
   (λi=>((e i).shrink Big.bound).trans (h i)))
variable {k':HX.Sig receipt} {C':HX receipt k'} {W:C'.Obj}
lemma cross_hear (hx:X.On (grid G)) (hy:Y.On (grid G))
    {X' Y':W.Flag} (gx:X'.On (grid receipt)) (gy:Y'.On (grid receipt))
    (h:∀ a b,(AlmostEq receipt.v ((both X Y a b).val) ((both X' Y' a b).val)))
    (b a) :
    (AlmostEq receipt.v ((hear b (sound G a) X Y/V.dim).val) ((hear b (sound receipt a) X' Y'/W.dim).val)):=by
  have t (i):(AlmostEq receipt.v ((portion X Y i).val) ((portion X' Y' i).val)):=by
    unfold portion
    exact (h _ _).sub (((h _ _).add (h _ _)).sub (h _ _))
  rw [hear_calc hx hy,hear_calc gx gy]
  apply cross _ (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Plot.app (legal_priceTag J) (legal_auto b J)) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_portion J) (legal_auto X J)) (legal_auto Y J)) a_1))
  intro i
  have stable:∀ (x y:G.R) (s t:receipt.R),((AlmostEq receipt.v x.val s.val)) →
      ((AlmostEq receipt.v y.val t.val))->((AlmostEq receipt.v ((x*y).val) ((s*t).val))):=by
    intro x y s u ex ey
    exact ex.mul ey (ex.bounded s.mod) (ey.bounded u.mod)
  exact stable _ _ _ _ (priceTag_eq b a i) (t i)
lemma cross_report {X:Sheet p V} {Y:Sheet p W}
  (hx:∀ v l,(X v l).On (grid G)) (hy:∀ v l,(Y v l).On (grid receipt))
  (lx:Legal X) (ly:Legal Y)
  (h:∀ v l w m a b,(AlmostEq receipt.v ((both (X v l) (X w m) a b).val) ((both (Y v l) (Y w m) a b).val))) (b a g v w) :
  (AlmostEq receipt.v ((report X b a g v w/V.dim).val) ((report Y b a g v w/W.dim).val)):=by
 unfold report
 rw [div_eq_inv_mul,div_eq_inv_mul, <- ravg_mul _ (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto V J)) (legal_auto b J)) (legal_auto (sound G a) J)) (Plot.app (Plot.app (lx J) (legal_auto v J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app (lx J) (legal_auto w J)) a_1)), <- ravg_mul _ (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto W J)) (legal_auto b J)) (legal_auto (sound receipt a) J)) (Plot.app (Plot.app (ly J) (legal_auto v J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app (ly J) (legal_auto w J)) a_1))]
 apply cross _ (by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (dim V)⁻¹ J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto V J)) (legal_auto b J)) (legal_auto (sound G a) J)) (Plot.app (Plot.app (lx J) (legal_auto v J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app (lx J) (legal_auto w J)) a_1)))
 intro
 rw [← div_eq_inv_mul, <- div_eq_inv_mul]
 exact cross_hear (hx ..) (hx ..) (hy ..) (hy ..) (h _ _ _ _) b a
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
open Tally
variable {I:NSA.Obj.{0}} [G.Small I] {A:I->C.Obj}
variable (h:Legal A) (e:(HX.Obj.Iso (((HX.Obj.pi (λi=>A i)))) V))
omit [Big G] in
lemma hear_move {W:C.Obj} (j:(HX.Obj.Iso V W)) (b a) (X Y) :
   hear b a (j.move X) (j.move Y)=hear b a X Y:=by
 unfold hear
 split
 · simp only [Flag.tail_eq_val,← Iso.move_shift,← Iso.move_sup]
   simp only [Flag.d_sq_pair,Iso.pair_move]
 simp [Flag.d_sq_pair]
omit [Big G] in
lemma hear_sum {X Y:∀ i,(A i).Flag} {lx:Legal X} {ly:Legal Y} (b a) :
  hear b a (Flag.pi X h lx) (Flag.pi Y h ly)=Scale.sum (λi=>hear b a (X i) (Y i)):=by
 unfold hear
 by_cases z:b=off <;> simp [z,Flag.d_sq_pi,Flag.tail_sq_pi]
omit [Big G] in
include h in
private lemma musicGrid {J:NSA.Obj.{0}} (U:∀ i,J->(A i).Sub)
  (l:Legal U):Legal (λj=>Sub.pi (λi=>U i j)):=by
 refine legal_fun λK _ a=>((((Sub.legal_pi.map (legal_auto I K)).app
  (plot_proof λ _ => ‹Scale.Small G I›)).app (h K)).app (plot_fun λ _ r _ b => ?_))
 exact (l.map b).app (a.reindex r)
omit [Big G] in
include h in
lemma pi_join {J:NSA.Obj.{0}} [G.Small J] (U:∀ i,J->(A i).Sub)
   (l:Legal U) :
   Sub.pi (λi=>(HX.Obj.Sub.join (λj=>U i j)))=(HX.Obj.Sub.join (λj=>Sub.pi (λi=>U i j))):=by
 have lj (j:J):Legal (λi=>U i j) :=
   legal_fun λK _ a=>(l.map a).app (legal_auto j K)
 have lt:Legal (λi=>Sub.join (U i)) :=
   legal_fun λK _ a=>(((Sub.legal_join.map (legal_auto J K)).app
     (plot_proof λ _ => ‹Scale.Small G J›)).app (h.map a)).app (l.map a)
 apply le_antisymm
 · rw [Sub.pi_eq_join h lt]
   refine Sub.join_le (λi => ?_) (legal_fun λK _ a => ?_)
   · rw [Hom.image_le]
     refine Sub.join_le (λj => ?_) (λK=>(l K).app (legal_auto i K))
     rw [← Hom.image_le]
     refine le_trans ?_ (Sub.le_join _ j)
     rw [Hom.image_le,Hom.preimage_single_pi h (lj j)]
   · have f:=(((Hom.legal_single.map (legal_auto I K)).app
      (plot_proof λ _ => ‹Scale.Small G I›)).app (h K)).app a
     exact (((Hom.legal_image.map (h.map a)).app (legal_auto (HX.Obj.pi A) K)).app f).app (lt.map a)
 · exact Sub.join_le (λj=>Sub.pi_mono (λi=>Sub.le_join (U i) j) h lt) (musicGrid h U l)
variable {u:∀ i,Note p->(A i).Sub}
def put (u:∀ i,Note p->(A i).Sub) (j) :=
 e.hom.image (Sub.pi λi=>u i j)
variable (lu:Legal u)
include h lu
omit [Big G] in
lemma legal_put:Legal (put e u):=by
 refine legal_fun λK _ a=>(((Hom.legal_image.map (legal_auto (HX.Obj.pi A) K)).app
  (legal_auto V K)).app (legal_auto e.hom K)).app ((musicGrid h u lu).map a)
private lemma legalMusicStack:Legal (λi=>decode (u i)) :=
 legal_fun λ _ _ a=>(legal_decode.map (h.map a)).app (lu.map a)
private lemma musicSheetAt (v l):Legal (λi=>decode (u i) v l) :=
 legal_fun λK _ a=>(((legalMusicStack h lu).map a).app (legal_auto v K)).app (legal_auto l K)
lemma write_put (v l) :
   decode (put e u) v l=e.move (Flag.pi (λi=>decode (u i) v l) h (musicSheetAt h lu v l)):=by
 classical
 apply HX.Obj.Flag.ext;intro t
 have lm (i):Legal (u i):=by exact λI_1=>Plot.app (lu I_1) (legal_auto i I_1)
 rw [decode_cut (legal_put h e lu),Iso.cut_move,Flag.cut_pi]
 simp only [decode_cut (lm _),ink]
 split
 · simp only [Flag.cut_zero]
   split <;> simp [Sub.pi_top h]
 split
 · simp [Sub.pi_top h]
 have x:Legal (λi=>inkLine (u i) v l t) :=
   legal_fun λK _ a=>((((legal_inkLine.map (h.map a)).app (lu.map a)).app
    (legal_auto v K)).app (legal_auto l K)).app (legal_auto t K)
 change _=e.hom.image (Sub.pi (λi=>Sub.join (inkLine (u i) v l t)))
 rw [pi_join h _ x,Hom.image_join _ (musicGrid h _ x)]
 congr 1
 funext i
 unfold inkLine
 split
 · rfl
 · simp
lemma emit_put (j) :
  emit (put e u) j=e.hom.image (Sub.pi (λi=>emit (u i) j)):=by
 unfold emit encode
 rw [write_put h e lu,Iso.cut_move,Flag.cut_pi]
lemma report_put (b a g v w) :
  report (decode (put e u)) b a g v w =
   Scale.sum (λi=>report (decode (u i)) b a g v w):=by
 simp only [report,write_put h e lu,hear_move,hear_sum]
 have:=G.small_hFinite I
 have:=G.count_slim (HFinset.univ I)
 refine reval_comm _ _ (legal_fun λ _ _ a₁=>plot_fun λJ r _ a₂ => ?_)
 have d:=(legalMusicStack h lu).map a₂
 have l:=(musicRelay.map (legal_auto g J)).app (a₁.reindex r)
 exact ((((legal_hear.map (h.map a₂)).app (legal_auto b J)).app (legal_auto (sound G a) J)).app
  ((d.app (legal_auto v J)).app l)).app ((d.app (legal_auto w J)).app (a₁.reindex r))
lemma defect_put (b a g v w) :
  defect (decode (put e u)) b a g v w =
   Scale.sum (λi=>defect (decode (u i)) b a g v w):=by
 unfold defect
 rw [report_put h e lu, <- e.dim_eq,HX.Obj.dim_pi A h]
 have m:Legal (λi=>report (decode (u i)) b a g v w) :=
  legal_fun λK _ a₀=>((((((legal_report.map (h.map a₀)).app ((legalMusicStack h lu).map a₀)).app
   (legal_auto b K)).app (legal_auto a K)).app (legal_auto g K)).app (legal_auto v K)).app (legal_auto w K)
 have n:Legal (λi=>(A i).dim):=legal_fun λ _ _ x=>HX.Obj.legal_dim.map (h.map x)
 have j:Legal (λi=>G.res (ideal b a v w)*(A i).dim) :=
  legal_fun λK _ a₀=>(Scale.legal_mul.map (legal_auto (G.res (ideal b a v w)) K)).app (n.map a₀)
 rw [Scale.sum_sub m j,Scale.sum_mul _ n]
lemma charge_put (b a g v w) :
   charge (decode (put e u)) b a g v w ≤
     Scale.sum (λi=>charge (decode (u i)) b a g v w):=by
 simp only [charge,defect_put h e lu]
 rw [← e.dim_eq,HX.Obj.dim_pi A h]
 have n:Legal (λi=>(A i).dim):=legal_fun λ _ _ x=>HX.Obj.legal_dim.map (h.map x)
 have d:Legal (λi=>defect (decode (u i)) b a g v w) :=
   legal_fun λK _ a₀=>((((((legal_defect.map (h.map a₀)).app ((legalMusicStack h lu).map a₀)).app
     (legal_auto b K)).app (legal_auto a K)).app (legal_auto g K)).app (legal_auto v K)).app (legal_auto w K)
 have e:Legal (λi => |defect (decode (u i)) b a g v w|) :=
   legal_fun λ _ _ t=>Scale.legal_abs.map (d.map t)
 have mul {f:I->G.R} (t:Legal f):Legal (λi=>G.res price*f i) :=
   legal_fun λK _ x=>(Scale.legal_mul.map (legal_auto (G.res price) K)).app (t.map x)
 split
 · rw [Scale.sum_sub (mul e) n,Scale.sum_mul _ e]
   refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ resPriceNN) le_rfl
   apply abs_le.mpr
   constructor
   · rw [← neg_one_mul,← Scale.sum_mul _ e]
     refine Scale.sum_mono ?_ d (λi => ?_)
     · exact legal_fun λK _ t=>(Scale.legal_mul.map (legal_auto (-1:G.R) K)).app (e.map t)
     · rw [neg_one_mul]
       exact neg_abs_le _
   · exact Scale.sum_mono d e (λ _=>le_abs_self _)
 · have c:Legal (λ _:I=>(0:G.R)):=legal_fun λK _ _=>legal_auto (0:G.R) K
   rw [Scale.sum_sub (mul c) n,Scale.sum_mul _ c,Scale.sum_const]
   simp
lemma fine_put :
   fine (decode (put e u))<=Scale.sum (λi=>fine (decode (u i))):=by
 have l:=legal_put h e lu
 have f₀:Legal (λi=>fine (decode (u i))) :=
   legal_fun λ _ _ x=>(legal_fine.map (h.map x)).app ((legalMusicStack h lu).map x)
 have lt (t:Trial p):Legal (λi=>test (decode (u i)) t) :=
   legal_fun λK _ x=>((legal_test.map (h.map x)).app ((legalMusicStack h lu).map x)).app (legal_auto t K)
 refine fine_le (by exact λI_1=>Plot.app (Plot.app (legal_decode I_1) (legal_auto V I_1)) (l I_1)) (λt=>le_trans ?_ (show
   Scale.sum (λi=>test (decode (u i)) t)<=_ from ?_))
 · exact charge_put h e lu ..
 · exact Scale.sum_mono (lt _) f₀ λi =>
    test_le (λK=>(legalMusicStack h lu K).app (legal_auto i K)) _
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
open Arena Tally
section
variable {G:Scale}
lemma shake_tail {A:Arena G} {U:A.Obj} {S D:G.R}
    {X Y X' Y':U.Pt} (bx:X.box S) (by':Y.box S)
    (ex:X.shift (-D)<=X'∧X'≤X.shift D)
    (ey:Y.shift (-D)<=Y'∧Y'≤Y.shift D)
    (d:0<=D) (s:D<=S)
    {a b:G.R} (al : |a| <= S) (eb : |a-b| <= D) :
    |X.tail Y a^2 - X'.tail Y' b^2| <= 40*S*D*U.mass:=by
  have lo:=pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.1 ey.2
    (le_refl b)) 2
  have hi:=pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.2 ey.1
    (le_refl b)) 2
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_sub_left lo _).trans ?_
    (suffices q0:∀ (x y:Scale.R G), |x| <= S -> |y| <= S->max (x - y+a) 0^2 - max (x + -D - (y+D)+b) 0^2<=40*S*D*1 from (by have q1 := @Joint.rep_X G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q2 := @Joint.rep_Y G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q3:=Joint.stat_tail _ b (Joint.rep_shift _ (-D) q1) (Joint.rep_shift _ D q2);have q4 := @Joint.stat_mass G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q10:=λ(q6:Scale.R G) (q7:Scale.R G) (q8 : |q6| <= S) (q9 : |q7| <= S)=>q0 _ _ q8 q9;have q11:=Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ X _ S q1) bx) (@Joint.last _ A U X Y (Pt.joint X Y) _ q10);have q12:=Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ Y _ S q2) by') q11;exact Joint.stat_le _ (Joint.stat_sub _ (Joint.stat_tail _ a q1 q2) q3) (Joint.stat_mul _ (40*S*D) q4) q12);intro _ _ _ _)
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1=(10*S)*(4*D) by ring]
    apply mul_le_mul <;> (first | (grind;done) | (linarith;done))
  · refine (sub_le_sub_right hi _).trans ?_
    (suffices q0:∀ (x y:Scale.R G), |x| <= S -> |y| <= S->max (x+D - (y + -D)+b) 0^2 - max (x - y+a) 0^2<=40*S*D*1 from (by have q1 := @Joint.rep_X G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q2 := @Joint.rep_Y G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q3:=Joint.stat_tail _ b (Joint.rep_shift _ D q1) (Joint.rep_shift _ (-D) q2);have q4 := @Joint.stat_mass G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y);have q10:=λ(q6:Scale.R G) (q7:Scale.R G) (q8 : |q6| <= S) (q9 : |q7| <= S)=>q0 _ _ q8 q9;have q11:=Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ X _ S q1) bx) (@Joint.last _ A U X Y (Pt.joint X Y) _ q10);have q12:=Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ Y _ S q2) by') q11;exact Joint.stat_le _ (Joint.stat_sub _ q3 (Joint.stat_tail _ a q1 q2)) (Joint.stat_mul _ (40*S*D) q4) q12);intro _ _ _ _)
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1=(10*S)*(4*D) by ring]
    apply mul_le_mul <;> (first | (grind;done) | (linarith;done))
end
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
lemma accG:accuracy<=G:=accRec.trans Big.bound
lemma precG:precision<=G:=precRec.trans Big.bound
lemma sndPos:0<=G.res step:=by
 rw [← G.res_zero];exact (Scale.res_le_iff G.mod_zero stepMod).mpr (.of_le stepPos.le)
lemma absRes {u:fixed ℝ} (m:accuracy.Mod u) : |G.res u| <= G.res certRadius:=by
 rw [← Scale.res_abs (m.mono accG)]
 exact (Scale.res_le_iff (m.abs.mono accG) certMod).mpr (.of_le
  ((underQ (by decide:503000000<508000000)).lt_of_mod m.abs (Q_pos _).le).le)
lemma nearRes {u:fixed ℝ} (m:precision.Mod u) : |G.res u - sound G (find u)| <= G.res step:=by
 have a:=m.mono (precG (G:=G))
 have c:=(noteMod (find u)).mono (accG (G:=G))
 rw [sound,← Scale.res_sub a c,← Scale.res_abs (a.sub c)]
 exact (Scale.res_le_iff (a.sub c).abs stepMod).mpr (.of_le (finds m))
lemma closeValue {T:Scale} {u:fixed ℝ} (h:T<=G) (m:T.Mod u) :
  AlmostEq T.v u (G.res u).val :=
 (Scale.res_approx (m.mono h)).shrink h
lemma tinyPrice:accuracy.Tiny (80*G.res certRadius*G.res step).val:=by
 let H:=QS 508000000
 have u:H<=G:=(Player.lowSlack (by decide:508000000<=509999999) 600000000).trans
   (show receipt<=G from Big.bound)
 have h:H.Tiny step:=(underQ (by decide:508000000<508500000)).invTiny
 have k:H.Tiny (G.res step).val:=by
   have v:=(closeValue u h.mod).symm.trans (AlmostEq.ofTiny h)
   rwa [AlmostEq,sub_zero] at v
 have q:H.Mod (G.res certRadius).val :=
   (closeValue u (show H.Mod certRadius from (QS_cmp _).2)).grow (QS_cmp _).2
 have n:H.Mod 80:=(Grow.of_nonneg_le (by norm_num)
   (by norm_num:(80:fixed ℝ)<=2^7)).trans ((Grow.twoBound _).powOne _)
 exact Scale.Tiny.mono (Much.tiny_by k (n.mul q))
   (QS_strictMono.monotone (by decide:503000000<=508000000))
def Close (X Y:V.Flag) :=
 X.box certRadius/\X.finePt.shift (-(G.res step))<=Y.finePt ∧
  Y.finePt<=X.finePt.shift (G.res step)
lemma close_self {X:V.Flag} (hx:X.box certRadius):Close X X:=by
 have d:0<=G.res step:=sndPos
 refine ⟨hx, ?_, ?_⟩
 · simpa only [Pt.shift_zero] using
    (Pt.shift_mono (le_refl X.finePt) (neg_nonpos.mpr d))
 · simpa only [Pt.shift_zero] using Pt.shift_mono (le_refl X.finePt) d
lemma close_round {X:V.Flag} (hx:X.box certRadius) :
  Close X (X.round (grid G).ends):=by
 have box:X.Within (grid G).lo (grid G).hi:=by rw [mesh.lo,mesh.hi];exact hx
 obtain ⟨l,r⟩:=box.round_bounds (grid G).ends mesh.fine stepMod
 have e:=Flag.finePt_mono l
 have d:=Flag.finePt_mono r
 rw [Flag.finePt_shift,Scale.res_neg] at e
 rw [Flag.finePt_shift] at d
 exact ⟨hx,e,d⟩
lemma shake {X Y X' Y':V.Flag}
    (cx:Close X X') (cy:Close Y Y')
    {a b:G.R} (al : |a| <= G.res certRadius) (eb : |a-b| <= G.res step) (k) :
    |hear k a X Y - hear k b X' Y'| ≤
      80*G.res certRadius*G.res step*V.dim:=by
  have d:0<=G.res step:=sndPos
  have s:G.res step<=G.res certRadius :=
    (le_abs_self _).trans (absRes stepSmall.mod)
  have sx:=cx.1.finePt certMod
  have sy:=cy.1.finePt certMod
  rw [← mass_fine]
  unfold hear
  split
  · refine le_trans (shake_tail sx sy cx.2 cy.2 d s al eb) ?_
    gcongr <;> (first | (rw [mass_fine];exact V.dim_nonneg) | linarith)
  · have e (U W:V.Flag):U.d W^2 =
        U.finePt.tail W.finePt 0^2+W.finePt.tail U.finePt 0^2:=by
      simpa using! (U.finePt.tail_sum W.finePt 0).symm
    have z : |(0:G.R)| <= G.res certRadius:=by (simp only [abs_le,abs_lt] at *; constructor <;> linarith )
    have w : |(0:G.R)-0| <= G.res step:=by (simp only [abs_le,abs_lt] at *; constructor <;> linarith )
    rw [e,e]
    (rw [abs_le];constructor <;> linarith [abs_le.mp (shake_tail sx sy cx.2 cy.2 d s z w),abs_le.mp (shake_tail sy sx cy.2 cx.2 d s z w)])
omit [Big G] in
private lemma musicClose {T:Scale} {x y z:G.R} (h : |x-y| <= z) (u:T.Tiny z.val) :
  AlmostEq T.v x.val y.val:=by
 have t:=Scale.R.val_le.mpr h
 rw [Scale.R.val_abs,Scale.R.val_sub] at t
 exact Much.of_abs_bound u t
omit [Big G] in
private lemma musicPriceClose {T:Scale} {x y z:G.R} (h:z * |x-y| <= 2)
   (k:0<=z) (d:Much T.v 1 z.val):AlmostEq T.v x.val y.val:=by
 have p:0<z:=lt_of_le_of_ne k (λe=>d.nonzero (by rw [← e,Scale.R.val_zero]))
 refine musicClose (T:=T) (z:=2/z) ?_ ?_
 · rw [le_div_iff₀ p,mul_comm]
   exact h
 · rw [Scale.R.val_div,Scale.R.val_ofNat]
   exact d.divTiny (Grow.twoBound _)
set_option maxHeartbeats 480000 in
lemma shake_avg (pos:0<V.dim)
  {X Y X' Y':Track p->V.Flag}
  (cx:∀ l,Close (X l) (X' l)) (cy:∀ l,Close (Y l) (Y' l))
  {a b:G.R} (al : |a| <= G.res certRadius) (eb : |a-b| <= G.res step) (k)
  (lx:Legal X) (ly:Legal Y)
  (mx:Legal X') (my:Legal Y') :
  (AlmostEq accuracy.v (((ravg λl=>hear k a (X l) (Y l))/V.dim).val) (((ravg λl=>hear k b (X' l) (Y' l))/V.dim).val)):=by
 have h : |(ravg λl=>hear k a (X l) (Y l))/V.dim -
    (ravg λl=>hear k b (X' l) (Y' l))/V.dim| ≤
    80*G.res certRadius*G.res step:=by
  rw [← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
  have i:Legal (λl=>hear k a (X l) (Y l)) :=
    legal_fun λI _ h=>((((legal_hear.map (legal_auto V I)).app (legal_auto k I)).app
     (legal_auto a I)).app (lx.map h)).app (ly.map h)
  have j:Legal (λl=>hear k b (X' l) (Y' l)) :=
    legal_fun λI _ h=>((((legal_hear.map (legal_auto V I)).app (legal_auto k I)).app
     (legal_auto b I)).app (mx.map h)).app (my.map h)
  have d:Legal (λl=>hear k a (X l) (Y l) - hear k b (X' l) (Y' l)) :=
    legal_fun λ _ _ t=>(Scale.legal_sub.map (i.map t)).app (j.map t)
  have c (z:G.R):Legal (λ _:Track p=>z):=legal_fun λI _ _=>legal_auto z I
  rw [← ravg_sub i j]
  constructor
  · rw [← ravg_const (I:=Track p) (-(80*G.res certRadius*G.res step*V.dim))]
    exact ravg_mono (c _) d λl=>(abs_le.mp (shake (cx l) (cy l) al eb k)).1
  · rw [← ravg_const (I:=Track p) (80*G.res certRadius*G.res step*V.dim)]
    exact ravg_mono d (c _) λl=>(abs_le.mp (shake (cx l) (cy l) al eb k)).2
 exact musicClose (T:=accuracy) h (tinyPrice (G:=G))
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
abbrev Full (p:Concert) (V:C.Obj):=Cert V accuracy certRadius lanes p.menu
def exactSheet (c:Full p V):Sheet p V :=
 λv l=>c.flag (play v) l
def printed (c:Full p V):Sheet p V :=
 λv l=>(exactSheet c v l).round (grid G).ends
omit [Big G] in
lemma legal_exactSheet (c:Full p V):Legal (exactSheet c) :=
 legal_fun λ _ _ t=>c.legal.map (musicPlay.map t)
lemma legal_printed (c:Full p V):Legal (printed c):=by unfold printed;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_round J_1) (legal_auto V J_1)) (legal_auto (grid G) J_1)) (Plot.app (Plot.app (legal_exactSheet c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto (Grain.ends (grid G)) J_1)
lemma printed_id (c:Full p V) :
  decode (encode (printed c))=printed c:=by
 refine id_decode (λ _ _=>Flag.round_on ..) ?_ (by exact λI=>legal_printed c I)
 intro v l h
 unfold printed exactSheet
 rw [h,c.zero,(Flag.on_zero grid_zero).round]
omit [Big G] in
lemma relay_id (l:Track p):relay 1 l=l:=by (refine (ask (ad (ad (ad start (SlackN 690000000)) p.I) l) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,l⟩);rfl
omit [Big G] in
lemma exact_good (c:Full p V) {b g v w}
    (ok:permitted p.menu b g (play v) (play w)) (a) :
    (AlmostEq accuracy.v ((report (exactSheet c) b a g v w/V.dim).val) (ideal b a v w)):=by
  unfold report hear exactSheet ideal
  rcases ok with ⟨rfl,rfl⟩ | ⟨e,k⟩
  · simp only [↓reduceIte,relay_id]
    exact c.law (play_mod v) (play_mod w) (noteMod a)
  · simp only [ite_eq_right e]
    apply AlmostEq.ofTiny
    rcases k with ⟨f,rfl,m⟩ | ⟨m,r,s,t⟩
    · rw [m]
      exact c.cov (play_mod w) f
    · rw [← r]
      rcases t with ⟨a,q⟩ | ⟨a,q⟩ <;> rw [a]
      · exact c.keep_pos s g m q
      · exact c.keep_neg s g m q
set_option maxHeartbeats 480000 in
lemma printed_good (c:Full p V) (pos:0<V.dim) {b g v w}
  (ok:permitted p.menu b g (play v) (play w)) (a) :
  (AlmostEq accuracy.v ((report (printed c) b a g v w/V.dim).val) (ideal b a v w)):=by
 have h:(AlmostEq accuracy.v ((report (exactSheet c) b a g v w/V.dim).val) ((report (printed c) b a g v w/V.dim).val)) :=
  shake_avg pos (λ _=>close_round (c.box ..)) (λ _=>close_round (c.box ..))
   (absRes (noteMod a)) (by rw [sound,sub_self,abs_zero];exact sndPos) b
   (legal_fun λJ _ t=>((legal_exactSheet c J).app (legal_auto v J)).app
    ((musicRelay.map (legal_auto g J)).app t))
   (λJ=>(legal_exactSheet c J).app (legal_auto w J))
   (legal_fun λJ _ t=>((legal_printed c J).app (legal_auto v J)).app
    ((musicRelay.map (legal_auto g J)).app t))
   (λJ=>(legal_printed c J).app (legal_auto w J))
 exact h.symm.trans (exact_good c ok a)
set_option maxHeartbeats 480000 in
lemma printed_charge (c:Full p V) (pos:0<V.dim) (b a g v w) :
  charge (printed c) b a g v w<=0:=by
 unfold charge
 split
 next ok =>
  rw [sub_nonpos, <- div_le_one pos,mul_div_assoc,
   <- abs_of_pos pos, <- abs_div]
  unfold defect
  rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
  have q:=(printed_good c pos ok a).trans (closeValue (G:=G) accG (ideal_mod b a v w))
  have k:=(closeValue (G:=G) accG priceMod).grow priceMod
  have d:=Much.tiny_by (Much.absLeft q) k
  exact (Scale.R.val_le).mp d.tinyBound.2.le
 linarith
lemma printed_lift (p:Concert) (P:Recipient C) (o:Output P) :
   ∃ (W:C.Obj) (ok:W.Sub->Prop) (u:Note p->W.Sub),
    P W ok/\Legal u/\(∀ j,ok (emit u j))/\fine (decode u)<=0:=by
 obtain ⟨W,ok,c,input,pos,issue⟩ :=
   o p.I (p.size.mono precAcc) p.menu (p.bound.mono precAcc)
 refine ⟨W,ok,encode (printed c),input,by exact λI=>Plot.app (Plot.app (legal_encode I) (legal_auto W I)) (legal_printed c I),λj => ?_,?_⟩
 · rw [emit,printed_id,encode,printed,exactSheet]
   have lim (v l):(c.flag v l).Within (grid G).lo (grid G).hi:=by
    rw [mesh.lo,mesh.hi];exact c.box ..
   rw [(lim _ _).cut_round]
   exact issue ..
 · rw [printed_id]
   exact fine_le (by exact λI=>legal_printed c I) (λ _=>printed_charge c pos ..)
end Music
end Desk
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
variable {p:Concert}
variable {G:Scale} [Big G] {k:HX.Sig G} {C:HX G k} {V:C.Obj}
def Plays (X:Sheet p V) :=
 ∀ b a g v w,permitted p.menu b g (play v) (play w) →
  (AlmostEq precision.v ((report X b a g v w/V.dim).val) (ideal b a v w))
set_option maxHeartbeats 480000 in
lemma plays_of_fine {X:Sheet p V} (lx:Legal X)
  (pos:0<V.dim) (cost:fine X<=V.dim/100):Plays X:=by
 intro b a g v w h
 have t:G.res price *
   |report X b a g v w/V.dim - G.res (ideal b a v w)| <= 2:=by
  have s:G.res price * |defect X b a g v w| <= 2*V.dim:=by
   linarith [allowed lx (a:=a) h]
  rw [← div_le_iff₀ pos,mul_div_assoc,← abs_of_pos pos,← abs_div,
   defect,sub_div,mul_div_cancel_right₀ _ pos.ne'] at s
  exact s
 have y:=closeValue (G:=G) accG priceMod
 have d:Much precision.v 1 (G.res price).val:=λz =>
  precPrice ((y.shrink precAcc).bounded z)
 have q:=musicPriceClose (T:=precision) t (resPriceNN (G:=G)) d
 exact q.trans ((closeValue (G:=G) accG (ideal_mod b a v w)).symm.shrink precAcc)
lemma Plays.keep {X:Sheet p V} (h:Plays X) {g v w}
  (ok:permitted p.menu onBit g (play v) (play w)) :
  precision.Tiny ((ravg λl =>
   (X v (relay g l)).d (X w l)^2)/V.dim).val:=by
 have t:=h _ (find 0) _ _ _ ok
 simp only [report,hear,ideal,ite_eq_right off_ne] at t
 rwa [AlmostEq,sub_zero] at t
variable {X:Sheet p V}
lemma ideal_law {v w:Temp p.I} {a}
  (mv:∀ i,precision.Mod (v i))
  (mw:∀ i,precision.Mod (w i))
  (ma:precision.Mod a) :
  (AlmostEq precision.v (ideal off (find a) (round v) (round w)) (Normal.htail (sigma v w) a^2)):=by
 have s:=Sigma.stable p.size mv mw (round_play _ mv) (round_play _ mw)
 rw [ideal,ite_eq_left rfl]
 have d:=Sigma.mild p.size mv mw
 have g:=tailBound d ma
 have k:precision.Tiny (a - note (find a)):=Much.of_abs_bound (stepSmall.mono precAcc) (finds ma)
 exact (AlmostEq.pow (Much.of_abs_bound (Much.add (Much.absLeft s) k.abs)
  (Normal.htail_lip (sigma v w) a
   (sigma (play (round v)) (play (round w))) (note (find a)))) g 2).symm
set_option maxHeartbeats 480000 in
lemma Plays.law (h:Plays X) (lx:Legal X) (box:∀ v l,(X v l).box certRadius)
  (pos:0<V.dim)
  {v w:Temp p.I} {a}
  (mv:∀ i,precision.Mod (v i))
  (mw:∀ i,precision.Mod (w i))
  (ma:precision.Mod a) :
  (AlmostEq precision.v (((ravg λl =>
   (X (round v) l).tail (X (round w) l) (G.res a)^2)/V.dim).val) (Normal.htail (sigma v w) a^2)):=by
 have m : |G.res a - sound G (find a)| <= G.res step:=by
  exact nearRes ma
 have t:=shake_avg pos (λl=>close_self (box (round v) l))
  (λl=>close_self (box (round w) l)) (absRes (ma.mono precAcc)) m off
  (λJ=>(lx J).app (legal_auto (round v) J)) (λJ=>(lx J).app (legal_auto (round w) J))
  (λJ=>(lx J).app (legal_auto (round v) J)) (λJ=>(lx J).app (legal_auto (round w) J))
 have p:=h off (find a) 1 (round v) (round w) (.inl ⟨rfl,rfl⟩)
 simp only [hear,report,relay_id,↓reduceIte] at p t
 exact ((t.shrink precAcc).trans p).trans (ideal_law mv mw ma)
private lemma musicRound:Legal (@round p):=by
 refine legal_fun λI _ h=>plot_opack (legal_auto p.I I) (legal_auto Key I)
  (plot_fun λJ r _ b => ?_)
 have v:=(((legal_ieval.map (legal_auto p.I J)).app (legal_auto (fixed ℝ) J)).app (h.reindex r)).app b
 have z:=Lift.plot_map₂ (λa b:ℝ=>a/b)
  (Lift.plot_map₂ (λa b:ℝ=>a+b) v (legal_auto limit J)) (legal_auto step J)
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) z)
def toBook (h:Plays X) (lx:Legal X)
  (zero:∀ l,X (round (tempZero p.I)) l=0)
  (box:∀ v l,(X v l).box certRadius)
  (pos:0<V.dim):p.Book V where
 flag v:=X (round v)
 legal:=legal_fun λ _ _ t=>lx.map (musicRound.map t)
 zero:=zero
 box _ l:=box _ l
 law:=h.law lx box pos
 cov {v} _ g:=h.keep (.inr ⟨off_ne,.inl ⟨g,rfl,spin_eq ..⟩⟩)
 keep_pos s g want k:=h.keep (.inr ⟨off_ne,
  .inr ⟨want,rfl,s,.inl ⟨play_indicator s (.inl rfl),k⟩⟩⟩)
 keep_neg s g want k:=h.keep (.inr ⟨off_ne,
  .inr ⟨want,rfl,s,.inr ⟨play_indicator s (.inr rfl),k⟩⟩⟩)
variable {k':HX.Sig receipt} {C':HX receipt k'} {W:C'.Obj}
variable {u:Note p->V.Sub} {y:Note p->W.Sub}
lemma forward_grain (lu:Legal u) (h:Forwards (emit u) y) (v l) :
  Grained (λa=>y (choose v l a)) (grid receipt) where
 le r:=h.mono (by rw [key_emit lu,key_emit lu];exact (decode_grid lu v l).le r)
 full r:=h.top (by rw [key_emit lu];exact (decode_grid lu v l).full r)
 empty r:=h.bot (by rw [key_emit lu];exact (decode_grid lu v l).empty r)
set_option maxHeartbeats 480000 in
lemma read (lu:Legal u) (pos:0<V.dim)
   (cost:fine (decode u)<=V.dim/100)
   (ly:Legal y) (unit:W.dim=1)
   (h:Forwards (emit u) y) :
   ∃ (book:p.Book W) (sel:Temp p.I->Track p->(fixed ℝ)->Note p),
    Legal sel /\ ∀ v l a,y (sel v l a)=(book.flag v l).cut a:=by
 have L (v:Pad p) (l:Track p):Legal (λa=>y (choose v l a)) :=
   legal_fun λI _ t=>ly.map (((legal_choose.map (legal_auto v I)).app (legal_auto l I)).app t)
 let Y:Sheet p W:=λv l=>Flag.make _ _ (forward_grain lu h v l) (L v l)
 have hy:Legal Y:=by unfold Y;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_make J_1) (legal_auto W J_1)) (legal_auto (grid receipt) J_1)) (plot_fun λJ_2 r_1 x_2 a=>Plot.app (ly J_2) (Plot.app (Plot.app (Plot.app (legal_choose J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (plot_proof λi=>forward_grain lu h (x (ieval r i)) (x_1 i))) (plot_proof λi I=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (ly J_2) (Plot.app (Plot.app (Plot.app (legal_choose J_2) (legal_auto (x (ieval r i)) J_2)) (legal_auto (x_1 i) J_2)) ‹Plot x_2›))
 have grain (v l):(Y v l).On (grid receipt):=Flag.make_on ..
 have matchLen (v l w m a b) :
    (AlmostEq receipt.v ((both (decode u v l) (decode u w m) a b).val) ((both (Y v l) (Y w m) a b).val)):=by
   rw [both, <- key_emit lu, <- key_emit lu]
   exact (h.dim _ _).symm
 have plays:Plays Y:=by
   intro b a g v w ok
   have r:=cross_report (decode_grid lu) grain (by exact λI=>Plot.app (Plot.app (legal_decode I) (legal_auto V I)) (lu I)) hy matchLen b a g v w
   exact (r.symm.shrink precRec).trans (plays_of_fine (λI=>(legal_decode.map (legal_auto V I)).app (lu I)) pos cost b a g v w ok)
 refine ⟨toBook plays hy ?_ ?_ (by rw [unit];exact zero_lt_one),
   (λv=>choose (round v)),legal_fun (λ _ _ t=>legal_choose.map (musicRound.map t)),λ _ _ _=>rfl⟩
 · intro l
   apply HX.Obj.Flag.ext;intro a;change y _=_
   rw [Flag.cut_zero]
   split
   · apply h.top;rw [key_emit lu,decode_zero lu play_zero,Flag.cut_zero,ite_eq_left ‹_›]
   · apply h.bot;rw [key_emit lu,decode_zero lu play_zero,Flag.cut_zero,ite_eq_right ‹_›]
 · intro v l;simpa only [mesh.lo,mesh.hi] using (grain v l).within
end Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
open Music
variable {G:Scale} [Big G] {k:HX.Sig G}
def transcript (C:HX G k) (p:Concert):Flux.Template C where
 N:=Note p
 emit:=emit
 penalty u:=fine (decode u)
 legal_emit:=legal_emit
 legal_penalty:=legal_fun λ _ _ a=>plot_fun λ _ r _ b =>
  (Music.legal_fine.map (a.reindex r)).app ((legal_decode.map (a.reindex r)).app b)
 stack:=by
  intro _ _ _ h _ lu _ e
  exact ⟨emit_put h e lu,fine_put h e lu⟩
 lift:=printed_lift p
lemma reads (C:HX G k) (p:Concert):Reads p (transcript C p):=by
 intro V u lu d cost _ _ _ y ly unit h
 exact Music.read lu (zero_lt_one.trans_le d) cost ly unit h
omit [Big G] in
lemma sheet_music:SheetMusic:=by
 intro S m _ C p
 have:Big S:=⟨m⟩
 exact ⟨_,reads C p⟩
end Desk
end EllipticRank
end NumberTheory
end OAI
end
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
private lemma idx_both {H:Stage} {M:H.Motion} {T:Tower M}
  (U:T.Sub) (K L:T.Lat) (s) :
  U.idx (K.down s) (L.down s)=U.idx K L:=by
 have a:=U.idx_add K (K.down s) (L.down s)
 have b:=U.idx_add K L (L.down s)
 rw [U.idx_down] at a b
 linarith
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:FinSum D)
lemma heat_cadd (u) {x y:S.State} (hx:SimpleOn S.cheapLattice x)
  (hy:SimpleOn S.cheapLattice y) :
  (S.heater u).heat (cadd x y) 0 =
   (S.heater u).heat y ((S.heater u).heat x 0) :=
 (S.heater u).heat_cadd hx hy S.basis_cheap.1
  (λ _ ha _ hb=>S.tape.red_cheap u ha hb)
variable {p:Nat.Primes}
variable {Q R:VPlace D.K p->S.State} {g:Levels}
lemma bid_cadd (h:∀ v,g.Supports (Q v))
  (hQ:∀ v,SimpleOn S.cheapLattice (Q v))
  (hR:∀ v,SimpleOn S.cheapLattice (R v)) (X) :
  S.bid (λv=>cadd (Q v) (R v)) X =
   S.bid Q X+S.gain R (S.charges g Q) X:=by
 rw [bid,bid,add_assoc]
 congr 1
 rw [gain,gain,gain, <- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl λv _ => ?_
 rw [← mul_add]
 congr 1
 rw [rise,rise,rise, <- List.append_nil (S.charges g Q),S.lat_charges h,
  S.tape.lat_nil,S.heat_cadd _ (hQ _) (hR _),
  Heater.heat_down _ (hR _).simple,idx_both,add_comm,
  Tower.Sub.idx_add]
lemma le_bid_cadd (hQ:∀ v,SimpleOn S.cheapLattice (Q v))
  (hR:∀ v,SimpleOn S.cheapLattice (R v)) (X:S.states) :
  S.bid Q X + ∑ v,v.weight*pair (R v) (indic X) ≤
   S.bid (λv=>cadd (Q v) (R v)) X:=by
 obtain ⟨g,h⟩:=exists_common_levels (λv=>(hQ v).simple)
 rw [S.bid_cadd h hQ hR]
 exact add_le_add le_rfl (S.le_gain (λv=>(hR v).simple) _ X)
lemma gain_le_rev (h:∀ v,g.Supports (Q v))
  (hQ:∀ v,SimpleOn S.cheapLattice (Q v))
  (hR:∀ v,SimpleOn S.cheapLattice (R v))
  {T:VPlace D.K p->S.State}
  (hT:∀ v,SimpleOn S.cheapLattice (T v))
  (hr:∀ v,cadd (cadd (Q v) (R v)) (T v)=Q v)
  (X:S.states) :
  S.gain R (S.charges g Q) X <= -∑ v,v.weight*pair (T v) (indic X):=by
 have k:=S.le_bid_cadd (λv=>(hQ v).cadd (hR v) S.basis_cheap.1) hT X
 rw [S.bid_cadd h hQ hR,funext hr] at k
 linarith
lemma gain_far {q:Nat.Primes} (hpq:p≠q)
  (R:VPlace D.K p->S.State) (g:Levels) (T:VPlace D.K q->S.State) (X) :
  S.gain R (S.charges g T) X=S.gain R [] X:=by
 unfold gain
 refine Finset.sum_congr rfl λv _ => ?_
 rw [rise,rise, <- List.append_nil (S.charges g T),
  S.lat_charges_else _ _ _ (v:=⟨p,v⟩) hpq]
lemma gain_nil_le_rev (hQ:∀ v,SimpleOn S.cheapLattice (Q v))
  (hR:∀ v,SimpleOn S.cheapLattice (R v))
  (hr:∀ v,cadd (Q v) (R v)=0) (X:S.states) :
  S.gain Q [] X <= -∑ v,v.weight*pair (R v) (indic X):=by
 have k:=S.le_bid_cadd hQ hR X
 have e:(λv=>cadd (Q v) (R v))=0:=funext hr
 rw [e,S.bid_zero,bid] at k
 linarith
end FinSum
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Geo
open scoped Classical
namespace Rise
variable {p:Stage} (r:Rise p)
variable {a b:r.Pass} {x y:Fin p.e.d->ℝ} {S:Suite p} {σ:Design p}
 {m:ℕ} {j l:RID p} {s:StateSpace p} {i:Fin p.e.d}
variable {t:Fin p.tests}
set_option maxRecDepth 4096 in
private lemma scan_some (hx:r.Good S a x) (hy:r.Good S b y)
  (e:r.scan (S t) i a x=r.scan (S t) i b y)
  (h : |r.boosted a x i - r.boosted b y i| <= p.precision⁻¹)
  (f:r.scan (S t) (i.val+1) a x=some s) :
  r.scan (S t) (i.val+1) b y=some s:=by
 obtain ⟨probe,near⟩:=r.boosted_probe hx hy h
 obtain ⟨j,hj,rfl⟩:=r.of_scan f
 have hj':r.Partial (S t) a x i j:=λm lt=>hj m (by omega)
 obtain ⟨l,hl,c⟩:=r.of_scan (e.symm.trans (r.scan_code i.isLt.le hj'))
 have cs:r.state b l i=r.state a j i:=congrArg Fin.val c
 obtain ⟨l',hl',k,prev⟩:=r.extend (i:=i) (k:=j i) hl (by
  rw [cs]
  exact r.robust hx.2.1 (r.code a j i).isLt near (hj i (Nat.lt_succ_self _)))
 rw [r.scan_code i.isLt hl']
 refine congrArg some (Fin.ext ?_)
 unfold code
 dsimp only
 rw [state_succ,state_succ,probe,k,prev,cs]
set_option maxRecDepth 4096 in
lemma scan_next (hx:r.Good S a x) (hy:r.Good S b y)
    (e:r.scan (S t) i a x=r.scan (S t) i b y)
    (h : |r.boosted a x i - r.boosted b y i| <= p.precision⁻¹) :
    r.scan (S t) (i.val+1) a x=r.scan (S t) (i.val+1) b y:=by
  cases fx:r.scan (S t) (i.val+1) a x with
  | some s=>exact (r.scan_some hx hy e h fx).symm
  | none =>
    cases fy:r.scan (S t) (i.val+1) b y with
    | none=>rfl
    | some s=>exact fx.symm.trans (r.scan_some hy hx e.symm (by rwa [abs_sub_comm]) fy)
end Rise
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
abbrev cap:=QN 503600000
abbrev Cell:=HFin (cap+cap+1+1)
def variance:Cell:=(by refine (im (ad start (QN 503600000)) _).pick ?_;exact (λρ=>Fin.last (ρ.2+ρ.2+1)))
def val (c:Cell):(fixed ℤ):=(by refine (im (ad (ad start (QN 503600000)) c) _).pick ?_;exact (λρ=>Nat.cast ρ.2.val - Nat.cast ρ.1.2))
def entr (x:(fixed ℤ)):Cell :=
 (by refine (im (ad (ad start (QN 503600000)) x) _).pick ?_;exact (λρ=>⟨min (Int.toNat (ρ.2+Nat.cast ρ.1.2)) (ρ.1.2+ρ.1.2),Nat.lt_succ_of_le (Nat.le_succ_of_le (min_le_right ..))⟩))
private lemma valueFinite (n:ℕ) (i:Fin (n+n+1+1)) :
 |(i.val:ℤ) - n| <= (n:ℤ)+1:=by rw [abs_le];omega
lemma val_le (c) : |val c| <= (cap:(fixed ℤ))+1:=by (refine (ask (ad (ad start (QN 503600000)) c) _).use ?_;rintro ⟨⟨_,cap0⟩,c⟩);exact valueFinite cap0 c
private lemma entryFinite (n:ℕ) (x:ℤ) (h : |x| <= (n:ℤ)) :
  ((min (x+(n:ℤ)).toNat (n+n):ℕ):ℤ) - (n:ℤ)=x:=by
 rw [abs_le] at h
 have p:0<=x+n:=by omega
 have q:(x+(n:ℤ)).toNat<=n+n:=by omega
 rw [min_eq_left q,Int.toNat_of_nonneg p]
 ring
lemma val_entr {x} (h : |x| <= (cap:(fixed ℤ))):val (entr x)=x:=by
 (revert h;refine (ask (ad (ad start x) (QN 503600000)) _).use ?_;rintro ⟨⟨_,x⟩,cap1⟩ h);exact entryFinite cap1 x h
@[simp] theorem entr_ne (x):entr x≠variance:=by
 (refine (ask (ad (ad start (QN 503600000)) x) _).use ?_;rintro ⟨⟨_,cap0⟩,x⟩);simp only [Fin.last,Fin.mk.injEq];omega
abbrev Page:=(Arr Bank Cell)
abbrev EndPos:=HFin (N+1)
abbrev Row:=(ProdObj Bit ((ProdObj Page EndPos)))
abbrev Weights:=(Arr Bank (fixed ℤ))
def Valid (v:Weights):Prop:=∀ i, |v i| <= (cap:(fixed ℤ))
lemma pageBank:Testable Bank :=
 (Fits.of (A:=Bank) (by rw [card_fin_cast];exact poundN)).test
lemma pageEntr:Legal entr:=by
 refine legal_fun λQ _ hx => ?_
 let A:=(_:Unit)×ℕ
 exact Transfer.Prog.plot_read ((_:A)×ℤ) (λρ=>Fin (ρ.1.2+ρ.1.2+1+1))
  (λρ=>⟨min (Int.toNat (ρ.2+Nat.cast ρ.1.2)) (ρ.1.2+ρ.1.2),
   Nat.lt_succ_of_le (Nat.le_succ_of_le (min_le_right ..))⟩)
  (Transfer.Prog.plot_push A (λ _=>ℤ) (legal_auto _ Q) hx)
def linear (v:Weights):Page:=ipack (λi:Bank=>entr (v i))
@[simp] theorem linear_apply (v i):linear v i=entr (v i):=by
 have:=pageBank
 exact ipack_apply (A:=Bank) (B:=Cell) (f:=λi=>entr (v i)) (legal_fun λ _ _ hi=>pageEntr.map ((legal_ieval_const v).map hi)) i
def spread:Page:=ipack (λ _:Bank=>variance)
@[simp] theorem spread_apply (i):spread i=variance:=by
 have:=pageBank
 exact ipack_apply (A:=Bank) (B:=Cell) (f:=λ _=>variance) (legal_fun λQ _ _=>legal_auto variance Q) i
def endPos (n:(fixed ℕ)):EndPos :=
 (by refine (im (ad (ad start (QN 506000000)) n) _).pick ?_;exact (λρ=>⟨min ρ.2 ρ.1.2,Nat.lt_succ_of_le (min_le_right ..)⟩))
lemma fits_page:Fits Page:=by
 have m:pound.Mod cap:=poundQ (by decide:503600000<=509999999)
 have e:pound.Mod (hcard Cell):=by
  rw [card_fin_cast];simp only [hnatCast_add,hnatCast_one];exact ((m.add m).add pound.mod_one).add pound.mod_one
 exact (Fits.of e).arr (by rw [card_fin_cast];exact poundN)
lemma fits_row:Fits Row:=fits_bit.prod (fits_page.prod
 (.of (by rw [card_fin_cast];simp only [hnatCast_add,hnatCast_one];exact poundN.add pound.mod_one)))
scoped instance:Testable Row:=fits_row.test
abbrev Name:=(ProdObj Bit ((ProdObj Reads Row)))
abbrev Tok:=(ProdObj Name Bit)
def route (β:Type*) (base:Reads->β) (path:Row->β) (t:Name):β :=
 open Classical in if ifst t=plus then base (ifst (isnd t)) else path (isnd (isnd t))
def readName (r:Reads):Name :=
 ipair plus (ipair r (ipair live (ipair spread (endPos 0))))
def pathName (b:Bit) (q:Page) (t:(fixed ℕ)):Name :=
 ipair minus (ipair ∅ (ipair b (ipair q (endPos t))))
lemma legal_read:Legal readName :=
 legal_fun λQ _ hr=>((legal_ipair Q).app (legal_auto plus Q)).app
  (((legal_ipair Q).app hr).app (legal_auto (ipair live (ipair spread (endPos 0))) Q))
lemma legal_endPos:Legal endPos:=by
 refine legal_fun λQ _ ht => ?_
 let A:=(_:Unit)×ℕ
 let B:=(_:A)×(ℕ)
 exact Transfer.Prog.plot_read B (λρ=>Fin (ρ.1.2+1))
  (λρ=>⟨min ρ.2 ρ.1.2,Nat.lt_succ_of_le (min_le_right ..)⟩)
  (Transfer.Prog.plot_push A (λ _=>ℕ)
   (legal_auto _ Q) ht)
lemma legal_path:Legal pathName :=
 legal_fun λ _ _ hb=>plot_fun λ _ u _ hq=>plot_fun λQ v _ ht =>
  ((legal_ipair Q).app (legal_auto minus Q)).app
   (((legal_ipair Q).app (legal_auto (∅ : Reads) Q)).app
    (((legal_ipair Q).app ((hb.reindex u).reindex v)).app
     (((legal_ipair Q).app (hq.reindex v)).app (legal_endPos.map ht))))
lemma fits_tok:Fits Tok:=(fits_bit.prod (fits_reads.prod fits_row)).prod fits_bit
scoped instance:Testable Tok:=fits_tok.test
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {I U:NSA.Obj.{0}}
def raise (e:Patch I U) (p:HPerm I):HPerm U :=
 (by refine (im (ad (ad (ad (ad start I) U) p) e) _).pick ?_;exact (λρ=>Equiv.Perm.viaEmbedding ρ.1.2 ρ.2))
lemma raise_hit (e:Patch I U) (p i):raise e p (e i)=e (p i):=by
 (refine (ask (ad (ad (ad (ad (ad start U) I) p) e) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,U⟩,I⟩,p⟩,e⟩,i⟩);exact Equiv.Perm.viaEmbedding_apply ..
lemma raise_miss {e:Patch I U} (p) {u} (k:∀ i,u≠e i) :
  raise e p u=u:=by
 (revert k;refine (ask (ad (ad (ad (ad (ad start I) U) u) e) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,U⟩,u⟩,e⟩,p⟩ k)
 exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i,h⟩;exact k i h.symm)
abbrev Seats (I:NSA.Obj.{0}):=FieldPatch J I Bank
abbrev Tags (I:NSA.Obj.{0}):=(ProdObj (HFin J) I)
abbrev spanN (I:NSA.Obj.{0}):=J*hcard I
structure Seating (e:Seats I):Prop where
 size:accuracy.Mod (hcard I)
 early (t):hval (e t)<spanN I
lemma spanLe (small:accuracy.Mod (hcard I)):spanN I<=N:=by
 apply (hnatCast_le (α:=ℝ)).mp
 rw [spanN,hnatCast_mul]
 exact ((gapQ (by decide:505000000<506000000)).lt_of_mod
   (Scale.Mod.mul (QS_cmp _).2 (small.mono
    (QS_strictMono.monotone (by decide:503000000<=505000000)))) (Q_pos _).le).le
private lemma seatCore (j n:fixed ℕ) (k:j*hcard I<=n) (fin:HFinite I) :
    ∃ e:FieldPatch j I (HFin n), ∀ t,hval (e t)<j*hcard I:=by
  (revert k fin;refine (ask (ad (ad (ad start j) I) n) _ (by
    constructor
    repeat' first
      | apply here | apply hereD | apply here1 | apply here2
      | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
      | apply constV | apply emptyV | apply pushV
      | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV
      | apply impV | apply factV | apply inhabitedV | apply everyV
      | apply someV
      | (intro;apply laterV)
      | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
    all_goals try first | exact prev here | exact prev (prev here) | rfl
    case val.k.k.q=>exact λρ=>∀ t,(ρ.2 t).val<ρ.1.1.1.2*Nat.card ρ.1.1.2
    all_goals rfl)).use ?_;rintro ⟨⟨⟨_,j⟩,I⟩,cap2⟩ k fin)
  let:=Fintype.ofFinite I
  let e:Fin j×I ≃ Fin (j*Nat.card I) :=
    Fintype.equivFinOfCardEq (by simp [Nat.card_eq_fintype_card])
  exact ⟨e.toEmbedding.trans (Fin.castLEEmb k),λt=>(e t).isLt⟩
lemma seat [fin:HFinite I] (small:accuracy.Mod (hcard I)) :
  ∃ e:Seats I,Seating e:=by
 suffices ∃ e:Seats I, ∀ t,hval (e t)<spanN I by
  exact ⟨_,small,this.choose_spec⟩
 have k:=spanLe small
 exact seatCore J N k fin
def reindex (p:HPerm I):HPerm (Tags I) :=
 (by refine (im (ad (ad (ad start (QN 505000000)) I) p) _).pick ?_;exact (λρ=>Equiv.prodCongr (Equiv.refl (Fin ρ.1.1.2)) ρ.2))
@[simp] theorem reindex_apply (p:HPerm I) (j i) :
 reindex p (ipair j i)=ipair j (p i):=by (refine (ask (ad (ad (ad (ad (ad start (QN 505000000)) I) p) j) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,I⟩,p⟩,j⟩,i⟩);rfl
def bankSpin (e:Seats I) (p:HPerm I):HPerm Bank:=raise e (reindex p)
abbrev IV (I:NSA.Obj.{0}):=(Arr I (fixed ℤ))
private def stampCore {j:fixed ℕ} {U:NSA.Obj.{0}} (e:FieldPatch j I U) (v:IV I):IV U :=
 (by refine (im (ad (ad (ad (ad (ad start j) I) U) e) v) _).pick ?_;exact (λρ=>Function.extend (DFunLike.coe ρ.1.2) (λt=>ρ.2 (t.2)) λx=>0))
private lemma stampCore_hit {j:fixed ℕ} {U:NSA.Obj.{0}} (e:FieldPatch j I U) (v t) :
  stampCore e v (e t)=v (isnd t):=by
 (refine (ask (ad (ad (ad (ad (ad (ad start U) j) I) e) v) t) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,I⟩,e⟩,v⟩,t⟩);exact e.injective.extend_apply (λz=>v z.2) (λ _=>0) t
private lemma stampCore_miss {j:fixed ℕ} {U:NSA.Obj.{0}} (e:FieldPatch j I U)
  (v b) (k:∀ t,b≠e t):stampCore e v b=0:=by
 (revert k;refine (ask (ad (ad (ad (ad (ad (ad start j) I) U) b) e) v) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,I⟩,cap2⟩,b⟩,e⟩,v⟩ k)
 exact Function.extend_apply' (f:=⇑e) (λz=>v z.2) (λ _=>0) b (by rintro ⟨t,h⟩;exact k t h.symm)
private lemma bankCore {j:fixed ℕ} {U:NSA.Obj.{0}} (e:FieldPatch j I U) (b) :
   (∃ j i,b=e (ipair j i)) \/ ∀ t,b≠e t:=by
 by_cases h:∃ t,b=e t
 · obtain ⟨t,rfl⟩:=h
   exact .inl ⟨ifst t,isnd t,by rw [ipair_eta]⟩
 · exact .inr (λt p=>h ⟨t,p⟩)
def stamp (e:Seats I) (v:IV I):Weights :=
 stampCore e v
variable (e:Seats I)
@[simp] theorem stamp_hit (v t):stamp e v (e t)=v (isnd t):=by
 exact stampCore_hit e v t
lemma stamp_miss (v b) (k:∀ t,b≠e t):stamp e v b=0:=by
 exact stampCore_miss e v b k
lemma bank_cases (b) :
  (∃ j i,b=e (ipair j i)) \/ ∀ t,b≠e t:=by
 exact bankCore e b
lemma stamp_spin (p:HPerm I) (v w:IV I)
    (h:∀ i,v (p i)=w i) (b) :
    stamp e v (bankSpin e p b)=stamp e w b:=by
  unfold bankSpin
  rcases bank_cases e b with ⟨j,i,rfl⟩ | k
  · rw [raise_hit];simp [h]
  · rw [raise_miss _ k,stamp_miss e _ _ k,stamp_miss e _ _ k]
variable {e}
lemma Seating.le (h:Seating e):spanN I<=N:=by
 exact spanLe h.size
lemma Seating.span (h:Seating e) :
  (Grow accuracy.v ((spanN I:(fixed ℝ))) J):=by
 rw [spanN,hnatCast_mul];exact Grow.rightOne h.size _
lemma Seating.short (h:Seating e) (v b) (le:spanN I<=hval b) :
  stamp e v b=0 :=
 stamp_miss e v b (by rintro t rfl;exact (h.early t).not_ge le)
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
open Flow
namespace Frame
variable (F:Frame) {a b:Shape F.g}
lemma feeMap_capped (x) (f:a.Hom b):Capped (F.feeMap x f) :=
 F.reader.fresh_capped _
lemma meter_capped (p x) {r:Voice a} (t:F.Cmd r):Capped (F.meter p x t) :=
 Capped.sum (λ _=>(F.reader.fresh_capped _).const_mul _) _
lemma joint_capped (x) (r:Voice a):Capped (F.joint x r) :=
 F.reader.fresh_capped _
end Frame
namespace Input
variable (z:Input) {a b:z.Reg}
lemma feeMap_bounded (x:z.Ore a) (f:z.Map a b):Oracle.Bounded (z.feeMap x f):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
 let d5:=Pin21.extend d4 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))) (prev here)))
 refine (askWire d5 _ (d := ?_)).use ?_
 · constructor
   apply boundedWire
   (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)
 rintro ⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩,f⟩
 exact F.feeMap_capped x f
lemma meter_bounded (p:z.P) (x:z.Ore a) {r} (t:z.Cmd r) :
   Oracle.Bounded (z.meter p x t):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 p (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 x (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
 let d5:=Pin21.extend d4 r (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))))
 let d6:=Pin21.extend d5 t (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev (prev here)))) here))
 refine (askWire d6 _ (d := ?_)).use ?_
 · constructor
   apply boundedWire
   (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)
 rintro ⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,p⟩,x⟩,r⟩,t⟩
 exact F.meter_capped p x t
lemma joint_bounded (x:z.Ore a) (r:z.Voices a) :
   Oracle.Bounded (z.joint x r):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 x (typeV (pushV (pushV emptyV (prev here)) here))
 let d4:=Pin21.extend d3 r (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
 refine (askWire d4 _ (d := ?_)).use ?_
 · constructor
   apply boundedWire
   (apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl)
 rintro ⟨⟨⟨⟨_,F⟩,a⟩,x⟩,r⟩
 exact F.joint_capped x r
lemma clear_of {x:z.Ore a} (hx:z.Fine x) {r}
  (h:∀ w,z.Good w->(AlmostLE z.G.v (z.joint x r w) (z.normOre x))) :
  z.Clear x r :=
 ⟨hx,λω=>z.eval_le ω (z.joint_bounded x r) h⟩
end Input
end FQ
open Gems OAI.NumberTheory.RankCircuits Flow NSA
namespace FQ.Frame.Valid
variable {F:Frame} {a b:Shape F.g} {r:Voice a}
lemma zero:F.Valid (0:F.Cmd r):=by intro v;simp
lemma add {t u:F.Cmd r} (h:F.Valid t) (k:F.Valid u):F.Valid (t+u) :=
 λv=>⟨(h v).1.add (k v).1,
  Test.bounded_add.mpr ⟨(h v).2.1,(k v).2.1⟩,
  (h v).2.2.add (k v).2.2⟩
lemma shift {t:F.Cmd r} (h:F.Valid t) {d} (hd:0<=d) :
  F.Valid (r:=r) (λv=>(t v).shift (-d)) :=
 λv=>⟨(h v).1.shift _,((h v).2.1.shift _).mono (by simpa using hd),(h v).2.2.shift⟩
lemma tap (f:a.Hom b):F.Valid (F.tap r f) :=
 λ _=>⟨Test.additive_exact _ ((f.compLeft F.g.Rep).toAddMonoidHom.comp r.cast),
  Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
lemma blind (mask):F.Valid (F.blind r mask):=by
 intro v
 unfold Frame.blind
 split
 · exact ⟨Test.additive_exact _ r.cast,Test.bounded_exact.mpr le_rfl,Qualified.exact⟩
 · simp
lemma stereo {s:Voice b} {t:F.Cmd r} {u:F.Cmd s} (h:F.Valid t) (k:F.Valid u) :
  F.Valid (F.stereo t u) :=
 λv=>⟨((h v).1.pull (AddMonoidHom.fst r.Band s.Band)).add
   ((k v).1.pull (AddMonoidHom.snd r.Band s.Band)),
  Test.bounded_add.mpr
   ⟨Test.bounded_pull.mpr (h v).2.1,Test.bounded_pull.mpr (k v).2.1⟩,
  (h v).2.2.pull.add (k v).2.2.pull⟩
end Frame.Valid
namespace Input
variable {z:Input} {a b:z.Reg} {r:z.Voices a}
lemma valid_zero:z.Valid (0:z.Cmd r):=by (refine (askWire (adB1 (adB1 (adB1 start z.f) a.val) r) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,r⟩);exact Frame.Valid.zero
lemma Valid.add {t u:z.Cmd r} (h:z.Valid t) (k:z.Valid u):z.Valid (t+u):=by
 (revert h k;refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) r) t) u) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,r⟩,t⟩,u⟩ h k);exact h.add k
lemma Valid.waitCmd {t:z.Cmd r} (h:z.Valid t) {d} (hd:0<=d) :
   z.Valid (z.waitCmd t d):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 r (typeV (pushV (pushV emptyV (prev here)) here))
 let d4:=Pin21.extend d3 t (typeV (pushV (pushV (pushV emptyV (prev (prev here))) (prev here)) here))
 let d5:=Pin21.extend d4 d constV
 revert h hd
 refine (askWire d5 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl));(apply impV;(apply leAt;apply constV;(apply hereD <;> rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl))))
 rintro ⟨⟨⟨⟨⟨_,F⟩,a⟩,r⟩,t⟩,d⟩ h hd
 exact h.shift hd
lemma Valid.stereo {s:z.Voices b} {t:z.Cmd r} {u:z.Cmd s}
   (h:z.Valid t) (k:z.Valid u):z.Valid (z.stereo t u):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 a.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 b.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 r (typeV (pushV (pushV emptyV (prev (prev here))) (prev here)))
 let d5:=Pin21.extend d4 s (typeV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)))
 let d6:=Pin21.extend d5 t (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev (prev here)))) (prev here)))
 let d7:=Pin21.extend d6 u (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here)))))) (prev (prev (prev here)))) (prev here)))
 revert k
 revert h
 refine (askWire d7 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl));(apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl));(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl))))
 rintro ⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,r⟩,s⟩,t⟩,u⟩ h k
 exact h.stereo k
lemma valid_tap (f:z.Map a b):z.Valid (z.tap r f):=by
 (refine (askWire (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) a.val) r) b.val) f) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,r⟩,cap3⟩,f⟩);exact Frame.Valid.tap _
lemma valid_blind (mask):z.Valid (z.blind r mask):=by
 (refine (askWire (adB1 (adB1 (adB1 (adB1 start z.f) a.val) r) mask) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,r⟩,mask⟩);exact Frame.Valid.blind _
end Input
end FQ
end EllipticRank
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
structure Zoom (z:Input) where
 scale:Scale
 le:z.G <= scale
 big:(Much scale.v 1 z.Gbig)
namespace Zoom
variable {z:Input} (r:Zoom z)
abbrev high:Input :=
 { z with G:=r.scale
          L_mod:=by (exact Grow.expand z.L_mod r.le)
          g_large:=r.big
          marks_light:=⟨Scale.Mod.mono z.marks_light.1 r.le⟩ }
abbrev up (a:z.Reg):r.high.Reg :=
 ⟨a.val,by
  change r.scale.Mod (z.vol a)
  (exact Grow.expand a.property r.le)⟩
lemma legal_up:Legal r.up:=by
 refine legal_fun λJ a ha => ?_
 exact ha
lemma fine_up {a} {x:z.Ore a} (h:z.Fine x):r.high.Fine (a:=r.up a) x:=by
 change r.scale.Mod (z.countOre x)
 (exact Grow.expand h r.le)
variable {I:NSA.Obj.{0}}
abbrev upFamily (a:I->z.Reg):=λi=>r.up (a i)
def fold (a:I->z.Reg) :
  r.high.Map (r.high.many (r.upFamily a)) (r.up (z.many a)) :=
 (by refine (im (ad (ad (ad start z.2) ((Input.many (high r) (upFamily r a)).1)) ((Input.many z a).1)) _).pick ?_;exact (λρ=>Input.want (Shape.Hom ρ.1.2 ρ.2) (LinearMap.id:ρ.1.2.Hom ρ.1.2)))
def spread (a:I->z.Reg) :
  r.high.Map (r.up (z.many a)) (r.high.many (r.upFamily a)) :=
 (by refine (im (ad (ad (ad start z.2) ((Input.many z a).1)) ((Input.many (high r) (upFamily r a)).1)) _).pick ?_;exact (λρ=>Input.want (Shape.Hom ρ.1.2 ρ.2) (LinearMap.id:ρ.1.2.Hom ρ.1.2)))
instance [h:z.G.Small I]:r.high.G.Small I:=h.mono r.le
variable [z.G.Small I]
set_option maxHeartbeats 320000 in
lemma many_val {a:I->z.Reg} (ha:Legal a) :
  (r.high.many (r.upFamily a)).val=(z.many a).val:=by
 have hu:Legal (r.upFamily a):=legal_fun λ _ _ t=>r.legal_up.map (ha.map t)
 exact (r.high.many_base (r.upFamily a) hu).trans (z.many_base a ha).symm
abbrev upMap {a b:z.Reg} (f:z.Map a b):r.high.Map (r.up a) (r.up b):=f
lemma spread_fold {a:I->z.Reg} (ha:Legal a:=by first | assumption | exact λ _=>plot_fun λJ _ _ _=>legal_auto _ J) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.spread a) (r.fold a)=Knobs.id _:=by
  have e:=r.many_val ha
  (revert e;refine (askWire (adB1 (adB1 (adB1 start z.f) (r.high.many (r.upFamily a)).val) (z.many a).val) _).use ?_;rintro ⟨⟨⟨_,F⟩,A⟩,B⟩ e)
  change Shape F.g at B
  change A=B at e
  cases e;simp
set_option maxHeartbeats 430000 in
lemma eval_fold {a:I->z.Reg} (i:I) (ha:Legal a:=by first | assumption | exact λ _=>plot_fun λJ _ _ _=>legal_auto _ J) :
    @Knobs.Arr.comp r.high.knobs _ _ _ (r.upMap (z.eval a i)) (r.fold a) =
    @Knobs.eval r.high.knobs I (r.upFamily a) i:=by
  have:Testable I:=Scale.Small.testable z.G I
  obtain ⟨a,h,rfl⟩:=z.unpack ha
  have e:=r.many_val ha
  let d1:=Pin21.extend start z.f constV
  let d2:=Pin21.extend d1 I constV
  let d3:=Pin21.extend d2 a (typeV (pushV (pushV emptyV here) (typeV (pushV emptyV (prev here)))))
  let d4:=Pin21.extend d3 i (prev here)
  let d5:=Pin21.extend d4 (r.high.many (r.upFamily (z.reg a h))).val
    (typeV (pushV emptyV (prev (prev (prev here)))))
  let d6:=Pin21.extend d5 (z.many (z.reg a h)).val
    (typeV (pushV emptyV (prev (prev (prev (prev here))))))
  revert e
  refine (askWire d6 _ (d := ?_)).use ?_
  · constructor
    (apply impV;(apply eqV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl));(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply hereD <;> rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev here)));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev here)));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl)));(case hf=>intro;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply hereD <;> rfl);rfl;rfl));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl)))
  rintro ⟨⟨⟨⟨⟨⟨_,F⟩,I⟩,a⟩,i⟩,A⟩,B⟩ e
  change Shape F.g at B
  change A=B at e
  cases e;simp
end Zoom
set_option maxHeartbeats 320000 in
abbrev Zoom.pairZone {z:Input} (r:Zoom z) (m':Mill r.high) {a b:z.Reg}
  (U:m'.C.Zone (r.up a)) (V:m'.C.Zone (r.up b)) :
  m'.C.Zone (r.up (z.pair a b)):=by
 have v:=U.prod V
 exact v
abbrev Zoom.upOre {z:Input} (r:Zoom z) {a:z.Reg} (x:z.Ore a):r.high.Ore (r.up a):=x
set_option maxHeartbeats 1400000 in
structure Chute {z:Input} (r:Zoom z) (m:Mill z) (m':Mill r.high) where
 drop {a:z.Reg}:m'.C.Zone (r.up a)->m.C.Zone a
 legal_drop:Legal (@drop)
 dim_drop {a} (U:m'.C.Zone (r.up a)) :
  (AlmostEq z.G.v U.dim.val ((drop U).dim.val))
 ht_drop {a} (U:m'.C.Zone (r.up a)) :
  letI:r.high.G.Light r.high.marks:=r.high.marks_light
  (AlmostEq z.G.v ((m'.ht U).val) ((m.ht (drop U)).val))
 onto {P:Probe} {a:P->z.Reg} (ha:Legal a)
  {V:∀ i,m.C.Zone (a i)} (h:Legal V) :
  ∃ U:∀ i,m'.C.Zone (r.up (a i)),Legal U /\ ∀ i,drop (U i)=V i
 drop_image {a b} (U:m'.C.Zone (r.up a)) (f:z.Map a b) :
  @drop b (U.image (r.upMap f))=(drop U).image f
 drop_ker {a b} (U:m'.C.Zone (r.up a)) (f:z.Map a b) :
  @drop a (U.ker (r.upMap f))=(drop U).ker f
 drop_prod {a b} (U:m'.C.Zone (r.up a)) (V:m'.C.Zone (r.up b)) :
  @drop (z.pair a b) (r.pairZone m' U V)=(drop U).prod (drop V)
 drop_ingot {a} {x:z.Ore a} (hx:z.Fine x) :
  @drop a (m'.ingot (a:=r.up a) (r.upOre x))=m.ingot x
 drop_bot {a} : @drop a ⊥ = ⊥
 drop_sup {a} (U V:m'.C.Zone (r.up a)) :
  drop (U⊔V)=drop U⊔drop V
 drop_inf {a} (U V:m'.C.Zone (r.up a)) :
  drop (U⊓V)=drop U⊓drop V
 drop_pi {I:NSA.Obj.{0}} [z.G.Small I] {a:I->z.Reg} (ha:Legal a)
  {U:∀ i,m'.C.Zone (r.up (a i))} (hU:Legal U) :
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  @drop (z.many a) ((Zone.pi U).image (r.fold a))=Zone.pi (λi=>drop (U i))
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
structure Plant (z:Input) extends Mill z where
 clear_prod {a b} {r:z.Voices a} {s:z.Voices b} {x y}
  (hr:z.Clear x r) (hs:z.Clear y s) :
  z.Clear (z.prodOre x y) (z.prodVoice r s)
 mute (p:z.P) {a:z.Reg} (x:z.Ore a) {r:z.Voices a} (t:z.Cmd r) :
  H.Zone a
 legal_mute:Legal (λp a x r t (_:z.Clear x r) (_:z.Valid t) => @mute p a x r t)
 mute_le (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t) :
  mute p x t<=red p (ingot x)
 mute_price {p} (hp:p∈z.marks) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t) :
  (AlmostEq z.G.v (Oracle.master.eval (z.meter p x t)) (((red p (ingot x)).dim - (mute p x t).dim).val))
 mute_zero (p) {a} {r:z.Voices a} {x} (h:z.Clear x r) :
  mute p x (0:z.Cmd r)=red p (ingot x)
 mute_add (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t u:z.Cmd r} (ht:z.Valid t) (hu:z.Valid u) :
  mute p x (t+u)=mute p x t⊓mute p x u
 mute_stereo (p) {a b} {r:z.Voices a} {s:z.Voices b} {x y}
   (hr:z.Clear x r) (hs:z.Clear y s)
   {t:z.Cmd r} {u:z.Cmd s} (ht:z.Valid t) (hu:z.Valid u) :
  mute p (z.prodOre x y) (z.stereo t u)=(mute p x t).prod (mute p y u)
 mute_wait (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   {t:z.Cmd r} (ht:z.Valid t) {d} (hd:0<=d) (md:z.G.Mod d) :
  mute p x (z.waitCmd t d)=(red p (ingot x)).rollPre (z.G.res d) (mute p x t)
 mute_tap (p) {a} {r:z.Voices a} {x} (h:z.Clear x r) {b} (f:z.Map a b) :
  mute p x (z.tap r f)=(red p (ingot x)).ker f
 mute_split (p) {a} {r:z.Voices a} {x} (h:z.Clear x r)
   (mask:IPred z.loc) (W:H.Zone a) (hw:W<=red p (ingot x)) :
  (W⊓mute p x (z.blind r mask))⊔(W⊓mute p x (z.blind r (z.flip mask)))=W
namespace Plant
variable {z:Input} (o:Plant z)
abbrev silence (p) {a} (x:z.Ore a) {r} (t:z.Cmd r)
  (_:z.Clear x r) (_:z.Valid t) :=
 o.mute p x t
lemma legal_silence:Legal (@silence z o):=o.legal_mute
end Plant
structure Yield (z:Input) extends Plant z where
 compiler:Low.Pairing C H (@red) (@ht)
 budget:compiler.cold.A=z.A
structure Delivery where
 gives (z):Yield z
 chute {z} (r:Zoom z):Chute r (gives z).toMill (gives r.high).toMill
end FQ
end EllipticRank
end NumberTheory
end OAI
section
open OAI.NumberTheory.RFS OAI.NumberTheory.RFS.FinSum
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} (s:S.menu)
variable (b) in
lemma OAI.NumberTheory.RFS.FinSum.Bin.stable_vLo_pr (A):((S.slot s).pr A).Stable (b.vLo s) :=
 (S.tie.split s b.fine_lo.good).pr A
variable (b) in
lemma OAI.NumberTheory.RFS.FinSum.Bin.stable_vHi_pr (A):((S.slot s).pr A).Stable (b.vHi s) :=
 (S.tie.split s b.fine_hi.good).pr A
end
namespace OAI.NumberTheory.RFS.FinSum.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 (h:b.Respects e) (s:S.menu)
private lemma rank_slot {T:D.R} (hp:T.Pure) (hr:T.Rat D.n) :
  len ((h.slot s).vert T).range=(h.slot s).obj.vol*T.rank:=by
 have kl:SpecAction.Stable D.n (S.slot s).vert (b.vLo s):=by
  intro A r p;rw [← Op.rename_pure e p];exact h.stable_vLo_vert s r
 have kh:SpecAction.Stable D.n (S.slot s).vert (b.vHi s):=by
  intro A r p;rw [← Op.rename_pure e p];exact h.stable_vHi_vert s r
 have m:=b.len_pre s ⊤
 rw [pre,Cut.pre_top] at m
 have vol:len (b.vHi s)=(h.slot s).obj.vol+len (b.vLo s):=m
 rw [h.slot_vert_intervalMap s hr]
 erw [Hom.len_interval_range]
 rw [Op.rename_pure e hp,gap,((S.full s).specRank.len_map kh hr hp).1,
  (S.full s).specRank.map_eq_inf kh hr hp,inf_comm _ (b.vLo s),← inf_assoc,
  inf_eq_left.mpr (b.vLe s),((S.full s).specRank.len_map kl hr hp).2,vol]
 ring
lemma slot_pr_intervalMap (A) :
  (h.slot s).pr A=((S.slot s).pr A).intervalMap _ _ _ _
   (b.stable_vLo_pr s A) (b.stable_vHi_pr s A):=by
 rw [h.slot_pr]
 exact Hom.patch_eq _ _
private lemma sep_pr (σ w) :
  ((h.slot s).sep w).Integral ((h.slot s).sep w) ((h.slot s).pr {σ}):=by
 have xl:=(S.good_apart b.H s (b.a+w)).mpr (b.fine_lo.good_view s)
 have xh:=(S.good_apart b.H s (b.a+w)).mpr (b.fine_hi.good_view s)
 rw [h.slot_pr_intervalMap]
 exact (b.valid.current.integral_pr s σ (b.a+w)).intervalMap
  _ _ (b.vLe s) xl xh _ _ (b.vLe s) xl xh _ _
lemma full:(h.slot s).Full where
 rank_vert:=h.rank_slot s
 integral k _ _ hw:=h.integral_vert s k hw
 integral_pr:=h.sep_pr s
 enf_maps k u i:=h.sends_patch s k u
  (b.valid.current.sends_enfs s (k.rename h.inj) (h.honors_rename k u) (i.rename h.inj))
 base_maps k u i bc:=h.sends_patch s k u
  (b.valid.current.sends_bases s (k.rename h.inj) (h.honors_rename k u) (i.rename h.inj) bc.rename)
end Bin.Respects
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
structure Cable (_:Chute r m M) (A:r.high.sig.Wire) (a:z.sig.Wire) where
 out:r.high.sig.Arr A (r.up a)
 back:r.high.sig.Arr (r.up a) A
 clean (p:M.C.Pin ⊤ A):M.C.act back (M.C.act out p)=p
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
namespace Cable
variable {A B:r.high.sig.Wire} {a b:z.sig.Wire} (p:Cable c A a) (q:Cable c B b)
def zip (U:M.C.Zone A):=c.drop (U.image p.out)
lemma legal_zip:Legal p.zip:=by unfold zip;exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (c.legal_drop J) (legal_auto a J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto A J)) (legal_auto (Zoom.up r a) J)) a_1) (legal_auto p.out J))
@[simp] theorem zOW:p.zip ⊥ = ⊥ := by simp [zip,c.drop_bot]
@[simp] theorem zO1 (U V:M.C.Zone A) :
   p.zip (U⊔V)=p.zip U⊔p.zip V:=by
 unfold zip;rw [← c.drop_sup];congr 1
 apply Zone.ext;intro z0
 simp only [Zone.mem_image,Zone.mem_sup]
 constructor
 · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
   exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by simp⟩
 · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
   exact ⟨_,⟨x,hx,y,hy,rfl⟩,by simp⟩
@[simp] theorem zOX (U V:M.C.Zone A) :
   p.zip (U⊓V)=p.zip U⊓p.zip V:=by
 unfold zip;rw [← c.drop_inf];congr 1
 apply Zone.ext;intro z0
 simp only [Zone.mem_image,Zone.mem_inf]
 constructor
 · rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨x,hx,rfl⟩,x,hy,rfl⟩
 · rintro ⟨⟨x,hx,rfl⟩,y,hy,h⟩
   have:=congrArg (M.C.act p.back) h
   rw [p.clean,p.clean] at this
   subst y;exact ⟨x,⟨hx,hy⟩,rfl⟩
lemma mono:Monotone p.zip:=λ _ _ h=>inf_eq_left.mp (by rw [←zOX,inf_eq_left.mpr h])
lemma qx1 {w:∀ {B},M.C.Zone B -> r.high.G.R} (hw:IsWeight (@w)) (U:M.C.Zone A) :
  w (U.image p.out)=w U:=by
 have h:(U.image p.out).image p.back=U:=by
  apply Zone.ext;intro z0;simp [Zone.mem_image,p.clean]
 apply le_antisymm (hw.image_le ..)
 simpa only [h] using hw.image_le (U.image p.out) p.back
lemma quR (U:M.C.Zone A) :
  (AlmostEq z.G.v U.dim.val ((p.zip U).dim.val)):=by
 rw [←p.qx1 dim_isWeight U]
 exact c.dim_drop _
lemma qIL (U:M.C.Zone A) :
  letI:r.high.G.Light r.high.marks:=r.high.marks_light
  (AlmostEq z.G.v ((M.ht U).val) ((m.ht (p.zip U)).val)):=by
 have:r.high.G.Light r.high.marks:=r.high.marks_light
 rw [←p.qx1 M.ht_isWeight U]
 exact c.ht_drop _
set_option maxHeartbeats 625000 in
def prod:Cable c (Knobs.prod A B) (Knobs.prod a b) where
 out:=by have v:=p.out.prod q.out;exact v
 back:=by have v:=p.back.prod q.back;exact v
 clean x:=by
  change M.C.act (p.back.prod q.back) (M.C.act (p.out.prod q.out) x)=x
  erw [act_prod,act_prod];simp only [Pin.fst_pair,Pin.snd_pair,p.clean,q.clean,Pin.eta]
set_option maxHeartbeats 620000 in
@[simp] theorem zO0 (U:M.C.Zone A) (V:M.C.Zone B) :
  (p.prod q).zip (U.prod V)=(p.zip U).prod (q.zip V):=by
 unfold zip
 rw [← c.drop_prod]
 have h:=Zone.image_prod U V p.out q.out
 exact congrArg (@c.drop (z.pair a b)) h
def plain (c:Chute r m M) (a):Cable c (r.up a) a where
 out:=Knobs.id _
 back:=Knobs.id _
 clean _:=by simp
@[simp] theorem zOY (U:M.C.Zone (r.up a)) :
 (plain c a).zip U=c.drop U:=by simp [zip,plain]
def pow (I:NSA.Obj.{0}) [z.G.Small I] :
  Cable c (Knobs.pi (λ _:I=>A)) (Knobs.pi (λ _:I=>a)) where
 out:=Knobs.Arr.comp (r.fold (λ _=>a)) (Knobs.block (λ _=>p.out))
 back:=(Knobs.block (λ _=>p.back)).comp (r.spread (λ _=>a))
 clean x:=by
  erw [M.C.act_comp,M.C.act_comp]
  erw [←M.C.act_comp (g:=r.spread (λ _:I=>a)),r.spread_fold (ha:=by exact λI_1=>plot_fun λJ r x a_1=>legal_auto a J),act_id]
  have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  have hA:Legal (λ _:I=>A):=λ _=>plot_fun λJ _ _ _=>legal_auto A J
  have hu:Legal (λ _:I=>r.up a):=λ _=>plot_fun λJ _ _ _=>legal_auto _ J
  have hb:Legal (λ _:I=>p.back):=λ _=>plot_fun λJ _ _ _=>legal_auto _ J
  have ho:Legal (λ _:I=>p.out):=λ _=>plot_fun λJ _ _ _=>legal_auto _ J
  refine Pin.pi_ext (hW:=hA) λi => ?_
  erw [Pin.eval_act_block hu hA hb,Pin.eval_act_block hA hu ho]
  exact p.clean _
@[simp] theorem zOZ {U:I->M.C.Zone A} (hU:Legal U:=by assumption) :
    letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).zip (Zone.pi U)=Zone.pi (λi=>p.zip (U i)):=by
  have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  have ha:Legal (r.up a):=r.legal_up.app (by exact λI=>legal_auto a I)
  unfold zip pow
  dsimp only
  erw [Zone.image_comp]
  erw [Zone.image_block (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>legal_auto A J) (hZ:=by exact λI_1=>plot_fun λJ r x a=>ha J) (hU:=by exact λI=>hU I)
    (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>legal_auto p.out J) _ _,c.drop_pi (by exact λI_1=>plot_fun λJ r x a_1=>legal_auto a J)
    (by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto A J)) (plot_subtype_mk (plot_val (legal_auto a J)))) (Plot.app (hU J) a_1)) (legal_auto p.out J))]
end Cable
end OAI.NumberTheory.EllipticRank.FQ
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
namespace Core
open Finset
open scoped Classical
lemma extend {U:Type} [Finite U] (P:U->Prop) (f:U->U)
  (h:∀ i j,P i->P j->f i=f j->i=j) :
  ∃ q:Equiv.Perm U, ∀ i,P i->q i=f i:=by
 obtain ⟨q,e⟩:=Equiv.Perm.exists_extending_pair (λx:Subtype P=>x.val)
  (λx=>f x.val) Subtype.val_injective
  (λx y m=>Subtype.ext (h _ _ x.2 y.2 m))
 exact ⟨q,λi m=>e ⟨i,m⟩⟩
variable {n:ℕ}
lemma zh9 (S:Finset (Fin n)) :
   ∃ q:Equiv.Perm (Fin n), ∀ i,i∈S↔(q i).val<S.card:=by
 let e:=S.orderIsoOfFin rfl
 let f:Fin S.card ↪ (Fin n):=Fin.castLEEmb (by simpa using S.card_le_univ)
 obtain ⟨q,h⟩:=Equiv.Perm.exists_extending_pair (λi=>(e i).val) f
   (Subtype.val_injective.comp e.injective) f.injective
 refine ⟨q,λi=>⟨λm => ?_,λm => ?_⟩⟩
 · have b:=h (e.symm ⟨i,m⟩)
   simp only [OrderIso.apply_symm_apply] at b
   rw [b]
   exact (e.symm ⟨i,m⟩).isLt
 · have b:=h ⟨_,m⟩
   rw [← q.injective (show q (e ⟨_,m⟩).val=q i from b)]
   exact Subtype.property _
def slot (S:Finset (Fin n)):Equiv.Perm (Fin n):=(zh9 S).choose
lemma relabel (S T:Finset (Fin n)) (p:Equiv.Perm (Fin n))
   (h:S.map p.toEmbedding ⊆ T) :
   ∃ q:Equiv.Perm (Fin n),(∀ i∈S,q (p i)=i) ∧
     ∀ i,i∉T->q i∉S/\slot S (q i)=slot T i:=by
 let g i:=(slot S).symm (slot T i)
 have m:S.card<=T.card:=by simpa using card_le_card h
 have spec R i:i∈R↔(slot (n:=n) R i).val<R.card:=(zh9 R).choose_spec _
 have ok i (e:i∉T):g i∉S:=by
   rw [spec] at e ⊢
   unfold g
   rw [Equiv.apply_symm_apply];omega
 let f i:=if i∈T then p.symm i else g i
 obtain ⟨q,e⟩:=extend (λi=>i∈T->p.symm i∈S) f (by
   intro i j a b
   unfold f;split <;> split
   · exact λr=>p.symm.injective r
   · exact λr=>False.elim (ok j (by assumption) (r ▸ a (by assumption)))
   · exact λr=>False.elim (ok i (by assumption) (r.symm ▸ b (by assumption)))
   · exact λr=>(slot T).injective ((slot S).symm.injective r))
 · refine ⟨q,λi mi => ?_,λi u => ?_⟩
   · have inT:p i∈T:=h (mem_map.mpr ⟨i,mi,rfl⟩)
     rw [e (p i) (by simp [mi])]
     simp [f,inT]
   · rw [e i (by simp [u])]
     simp only [f,ite_eq_right u]
     exact ⟨ok i u,(slot S).apply_symm_apply _⟩
end Core
end Kayak
end XTR
end RankCircuits
end NumberTheory
end OAI
end
end
