import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F007
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2

open WdB118


section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
namespace Playhouse
variable (z : Playhouse)
section
open ShelfModel
universe u v
variable {A:Type u}
private theorem ds8 {s:Hy A} {F:A→Type v} {I:Obj.{v}} {x:I} {e:I=mapH s F}
 {j:Stage} {a:Sample→Sigma F} (h:Rep j (pairH s F x e) a):
 Rep j s (fun i=>(a i).1) ∧ Rep j x (fun i=>(a i).2):=by
 obtain ⟨u,k,b,r,w⟩:=(WdB121.pHx s F x e).choose_spec
 refine ⟨u ▸ WdB121.mHr h Sigma.fst,Eq.trans w ?_⟩
 exact congrArg (GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2)) ((rep_hy.mp r).symm.trans (rep_hy.mp h))
private theorem zs8 {B:Type v} {x:Hy A} {y:Hy B} {j:Stage} {a:Sample→A×B}
 (h:Rep j (zipH x y) a):Rep j x (fun i=>(a i).1) ∧ Rep j y (fun i=>(a i).2):=by
 obtain ⟨k,t,u,r,w⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 have d:=rep_hy.mp h
 rw [zipH,Equiv.apply_symm_apply,←r,←w] at d
 exact ⟨rep_hy.mpr (r.symm.trans (congrArg (GermKit.G.map Prod.fst) d)),
  rep_hy.mpr (w.symm.trans (congrArg (GermKit.G.map Prod.snd) d))⟩
end
open Transfer.Prog ShelfModel
private theorem env8.{u} {A:Type u} {j:Stage} {x:Hy A} {a:Sample→A} (h:Rep j x a):
 Models j (push Unit (fun _=>A) (fixed A) empty x) (fun i=>⟨(),a i⟩):=
 models_push _ _ _ _ _ _ _ models_empty h
private theorem pod8 {j:Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.Pod (fun i=>(a i).Pad):=WdB121.mHr h (fun p=>p.Pad)
set_option maxHeartbeats 900000 in
private theorem col8 {j:Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.Col (fun i=>((a i).K ≃ₐ[ℚ] (a i).K)→Matrix (a i).L (a i).L (a i).K):=by
 have e:=env8 (WdB121.mHr h (fun p=>p.toScenery))
 have k:Rep j z.k (fun i=>(a i).toStationField):=rep_read _ _ _ _ _ _ _ e
 have l:Rep j z.high.L (fun i=>(a i).L):=rep_readType _ _ _ _ e
 exact rep_arr (rep_readType _ _ _ _ (env8 k)) (rep_readType _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (env8 k) l) l))
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.HouseFull
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Advert
variable {z : Playhouse} (f : Advert z)

set_option synthInstance.maxSize 2048 in
def boxOffice : (fixed Real) := (mapH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (fun ρ => ρ.2.boxOffice))

set_option synthInstance.maxSize 2048 in
def slop :=
  z.high.overhead + 100 * hlog (4 + (z.high.overhead + z.n*f.y) +
    2 * (1*(z.n*f.s.t+1)))

variable {f}

open ShelfModel Transfer.Prog
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostEq)
private lemma high118 : StageSize.R ≤ Ceiling := by
  have t : Q 300000000 ≤ Ej 50 := (Q_strictMono (by decide : 300000000<510000000)).le.trans
    ((Ej_trigger 50).2.1.symm.le.trans (Ej_trigger 50).1)
  exact Scale.le_def.mpr (((QS_cmp 300000000).1.change (Grow.base_of_le
    (by rw [abs_of_pos (Q_pos _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le _))];exact t))).change (EjS_cmp 50).2)
private lemma big118 (z : Playhouse) : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much Ceiling.v 1 (z.n : Hy ℝ) ∧ 0 < (z.n : Hy ℝ) := by
  rw [z.facts.2.1]
  refine ⟨?_,Q_pos _⟩
  intro h
  exact (Ej_trigger 50).2.2 ((K36.rise (Q_pos _).le
    (Q_strictMono (by decide : 510000001<1000000000)).le).trans (Grow.change h (EjS_cmp 50).1))
private lemma log118 (n : ℕ) : Ceiling.Mod (hlog (Q n)) :=
  Scale.Mod.mono (B35.down (Scale.Mod.mono (show (QS 0).Mod (Q 0) from (QS_cmp 0).2) (QS_strictMono.monotone (by decide:0≤300000000))) (logQ_large n).1.le
    (K36.cap (K36.same _) (logQ_large n).2.2 (Q_pos _)).le) high118
private lemma mod118 {x : Hy ℝ} (h : Ceiling.Mod x) : x ≤ (z.n:Hy ℝ) := by
  have w := (Grow.trans_much h (big118 z).1).abs_lt
  rw [abs_of_pos (big118 z).2] at w
  exact (le_abs_self _).trans w.le
set_option maxHeartbeats 1600000 in
lemma Fit.slop (h : f.Fit) : Ceiling.Tiny (f.slop / z.n) := by
  let x := 4 + (z.high.overhead + z.n*f.y) + 2 * (1*(z.n*f.s.t+1))
  have oh := z.high.overhead_mod
  have a : Ceiling.Mod z.high.overhead := oh.2.mono ((QS_strictMono.monotone (by decide:200000000≤300000000)).trans high118)
  have m : Ceiling.Mod z.master := by
    unfold Playhouse.master
    rw [z.facts.1]
    exact ((B35.selfMod _).mono high118).pow 2
  have p := (big118 z).2
  have n : 1 ≤ (z.n:Hy ℝ) := mod118 Ceiling.mod_one
  have r : 1 ≤ x := by
    unfold x
    linarith only [oh.1,mul_nonneg p.le h.span.1,mul_nonneg p.le f.s.t_pos.le]
  have u : x ≤ (z.n:Hy ℝ)^2 := by
    have y := m.of_between h.span.1 h.span.2.1
    have v := m.of_between f.s.t_pos.le h.span.2.2.1
    have six : Ceiling.Mod 6 := by
      have b := B35.twoMod Ceiling
      convert (b.mul b).add b using 1
      norm_num
    have k : 6+z.high.overhead+f.y+2*f.s.t ≤ (z.n:Hy ℝ) :=
      mod118 (((six.add a).add y).add ((B35.twoMod _).mul v))
    have l := mul_le_mul_of_nonneg_left k p.le
    have e := mul_le_mul_of_nonneg_right n (show 0 ≤ 6+z.high.overhead by linarith only [oh.1])
    unfold x
    linarith only [l,e]
  have b : 0 ≤ hlog x ∧ hlog x ≤ 2*hlog z.n := by
    obtain ⟨j,X,N,v,w⟩ := pair_rep_hy x (z.n : Hy ℝ)
    have i := Lift.rep_map Real.log v
    have k := Lift.rep_map Real.log w
    refine ⟨(ple (pz _) i).mpr (((ple (po _) v).mp r).mono fun _ h => Real.log_nonneg h),?_⟩
    apply (ple i (pm (rep_std _ (2:ℝ)) k)).mpr
    filter_upwards [(ple (po _) v).mp r,(ple v (pnp 2 w)).mp u] with t l e
    simpa using Real.log_le_log (zero_lt_one.trans_le l) e
  rw [z.facts.2.1] at b
  have v := ((B35.twoMod Ceiling).mul (log118 _)).of_between b.1 b.2
  have c : Ceiling.Mod 100 := by
    have d := B35.twoMod Ceiling
    convert (((d.mul d).mul d).add d).pow 2 using 1
    norm_num
  change Ceiling.Tiny ((z.high.overhead + 100 * hlog x) / z.n)
  rw [div_eq_mul_inv,mul_comm]
  exact Scale.Tiny.mul_mod (K36.inv (big118 z).1) (a.add (c.mul v))
set_option maxHeartbeats 110000 in
private lemma surcharge118 {x:Params} {j:Stage} {K:Sample→StationField}
    (k:Rep j x.k K) {U:∀i,Square.Kit (K i).K} (u:Rep j x.kit U):
    Rep j x.overhead (fun i=>Square.Kit.surcharge (U i)):=by
  let e:=models_push (Σ _:Unit,StationField) (fun t=>Square.Kit t.2.K)
     _ _ x.kit (fun i=>⟨(),K i⟩) U (Playhouse.env8 k) u
  let R := rep_read (Σ t:Σ _:Unit,StationField,Square.Kit t.2.K) (fun _=>ℝ)
    (fun t=>Square.Kit.surcharge t.2) _ (fixed ℝ) (by exact fits _ _ _ _ _ _ e (rep_std j ℝ)) _ e
  exact R
private abbrev scene118 (f : Advert z) := pairH z.p (fun P => Flyer P.toScenery) f rfl
set_option maxHeartbeats 1900000 in
lemma Fit.house (h : f.Fit) (y : f.s.mu ≤ f.y) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq Ceiling.v (f.boxOffice / z.n) f.earn := by
  have e : f.boxOffice = z.n * f.total + hcard z.Pod * 2 +
      (max 0 (z.n * f.y - z.n*f.s.mu) + f.slop) := by
    obtain ⟨j,t,w⟩ := exists_rep_hy f.scene118
    have d := (Playhouse.ds8 w).1
    have g := Playhouse.env8 (WdB121.mHr d (fun p=>p.toScenery))
    have n : Rep j z.n (fun i=>(t i).1.n) := rep_read _ _ _ _ _ _ _ g
    have k : Rep j z.k (fun i=>(t i).1.toStationField) := rep_read _ _ _ _ _ _ _ g
    have kit : Rep j z.kit (fun i=>(t i).1.kit) := rep_read _ _ _ _ _ _ _ g
    have a := surcharge118 (x:=z.high) (K:=fun i=>(t i).1.toStationField) (U:=fun i=>(t i).1.kit) k kit
    have p := Playhouse.pod8 (z:=z) d
    have l := WdB121.mHr w (fun q => ∑ i, q.2.x i)
    have r := WdB121.mHr w (fun q => q.2.s)
    have v := Lift.rep_map Stamp.t r
    have m := pm v (Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand r))
    have c := phnat (α:=ℝ) n
    have b := rep_std j (2:ℝ)
    have u := pm c (WdB121.mHr w (fun q => q.2.y))
    have q := pa a (pm (rep_std j (100:ℝ)) (Lift.rep_map Real.log
      (pa (pa (rep_std j (4:ℝ)) (pa a u)) (pm b (pm (po _) (pa (pm c v) (po _)))))))
    have e := pa (pa (pm c l) (pm (phnat (rep_hcard p)) b)) (pa (pmax (pz _) (ps u (pm c m))) q)
    apply ((WdB121.mHr w (fun q => q.2.boxOffice)).eq_iff e).mpr
    exact Filter.Eventually.of_forall fun i => by rw [Finset.mul_sum]; rfl
  have p := (big118 z).2
  rw [e,max_eq_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left y p.le))]
  simp only [add_div, sub_div,mul_div_cancel_left₀ _ p.ne']
  have u : Ceiling.Mod (hcard z.Pod:Hy ℝ) := (z.pod_small .high).mod
  have t : Ceiling.Tiny (hcard z.Pod * 2 / (z.n:Hy ℝ)) := by
    rw [div_eq_mul_inv,mul_comm]
    exact Scale.Tiny.mul_mod (K36.inv (big118 z).1) (u.mul (B35.twoMod _))
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq Advert.earn
  convert Scale.Tiny.add t h.slop using 1
  ring
end Advert
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Masks
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Advert
variable {z : Playhouse} (f : Advert z)

set_option synthInstance.maxSize 2048 in
def Ready (t : (fixed Real)) := (Truth (mapH (zipH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (t)) (fun ρ => ∃ d, ρ.1.2.room d ρ.2)))
set_option synthInstance.maxSize 2048 in
def clear := (Truth (mapH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (fun ρ => ρ.2.A = 0)))

variable [z.OffBook] [PrismAPI] {f}

open Filter ShelfModel Transfer Transfer.Prog
private lemma backed118 {j:Stage} {t:Sample→Σ P:Production,Flyer P.toScenery}
    (w:Rep j f.scene118 t) {r p:Hy ℝ} {u v:Sample→ℝ}
    (a:Rep j r u) (b:Rep j p v) :
    Tr j (Truth (mapH (zipH (zipH f.scene118 r) p) (fun q=>q.1.1.2.Backed q.1.2 q.2)))
      (fun i=>(t i).2.Backed (u i) (v i)) :=
  rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk w a) b)
    (fun q=>q.1.1.2.Backed q.1.2 q.2))
omit [z.OffBook] [PrismAPI] in
private lemma num118 {j:Stage} {x:Sample→Production} (a:Rep j z.p x) :
    Rep j z.n (fun i=>(x i).n) :=
  rep_read _ _ _ _ _ _ _ (Playhouse.env8 (WdB121.mHr a (fun p=>p.toScenery)))
set_option maxHeartbeats 650000 in
private lemma free118 (a:f.clear) :
    Truth (mapH (zipH (zipH f.scene118
      (mapH z.p (fun P=>P.rods)*mapH f.scene118 (fun q=>∑ i,q.2.u i))) (0:Hy ℝ))
      (fun q=>q.1.1.2.Backed q.1.2 q.2)) := by
  obtain ⟨j,t,w⟩:=exists_rep_hy f.scene118
  have d:=(Playhouse.ds8 w).1
  apply (backed118 w (pm (WdB121.mHr d (fun P=>P.rods))
    (WdB121.mHr w (fun q=>∑ i,q.2.u i))) (pz _)).mpr
  filter_upwards [(rep_truth (WdB121.mHr d (fun P=>Score P.theater.P P.K0))).mp z.score,
    (rep_truth (WdB121.mHr w (fun q=>q.2.A=0))).mp a] with i g e
  have := g.laws
  exact (t i).2.cube_back e
set_option maxHeartbeats 850000 in
private lemma mask118 {v:Hy ℝ} (a:f.Ready v) (m:0<f.s.m z.n) (n:1≤z.fader) :
    Truth (mapH (zipH (zipH f.scene118
      (mapH z.p (fun P=>P.rods)*mapH f.scene118 (fun q=>q.2.entry)))
      (mapH z.p (fun P=>P.rods)*mapH (zipH f.scene118 v) (fun q=>q.1.2.due q.2)))
      (fun q=>q.1.1.2.Backed q.1.2 q.2)) := by
  obtain ⟨j,t,h⟩:=exists_rep_hy (zipH f.scene118 v)
  have w:=(Playhouse.zs8 h).1
  have d:=(Playhouse.ds8 w).1
  have k:=WdB121.mHr d (fun P=>P.rods)
  have u:=Lift.rep_map₂ Stamp.m (WdB121.mHr w (fun q=>q.2.s)) (num118 (z:=z) d)
  apply (backed118 w (pm k (WdB121.mHr w (fun q=>q.2.entry)))
    (pm k (WdB121.mHr h (fun q=>q.1.2.due q.2)))).mpr
  filter_upwards [(rep_truth (WdB121.mHr d (fun P=>Score P.theater.P P.K0))).mp z.score,
    (rep_truth (WdB121.mHr h (fun q=>∃ e,q.1.2.room e q.2))).mp a,
    (plt (pz _) u).mp m,(ple (po _) (WdB121.mHr d (fun P=>(P.N:ℝ)))).mp n] with i g e r l
  have := g.laws
  obtain ⟨_,b⟩:=e
  exact (t i).1.2.generic_back g.packets r l b
set_option synthInstance.maxSize 2048 in
theorem free (fit : f.Fit) (a : f.clear) : f.Stock f.total 0 := by
  refine stock fit (r:=z.rods*f.vsum) (p:=0) (free118 a) fit.normal.2.2.1 Ceiling.mod_zero ?_ ?_
  · rw [z.unit_par]; exact AlmostEq.le (AlmostEq.symm f.units.1)
  · rw [zero_div]; exact AlmostLE.refl _

set_option synthInstance.maxSize 2048 in
theorem mask (fit : f.Fit) {t : (fixed Real)} (ready : f.Ready t) (size : StageSize.R.Mod t) :
    f.Stock f.earn (f.fare t) := by
  have b : f.Backed (z.rods * f.entry) (z.rods * f.due t) :=
    mask118 ready (z.order_pos f.s) z.wax.1
  refine stock fit b fit.normal.2.2.2 ((fit.mild size).mono high118) ?_ ?_
  · rw [z.unit_par]; exact AlmostEq.le (AlmostEq.symm fit.entry)
  · rw [z.unit_rent]; exact AlmostEq.le (fit.due (size.mono high118))

end Advert

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Clearance
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Advert
variable {z : Playhouse} (f : Advert z)

set_option synthInstance.maxSize 2048 in
def AllClear := (Truth (mapH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (fun ρ => ρ.2.room 1 ρ.2.y)))

set_option synthInstance.maxSize 2048 in
def cash := f.y*f.s.nu + z.coeff*f.s.self

variable {f} in
set_option synthInstance.maxSize 2048 in
lemma Fit.cash (fit : f.Fit) : StageSize.R.Mod f.cash := by
  obtain ⟨⟨_,a,b⟩,y⟩:=fit.regional
  have n:StageSize.R.Mod f.s.nu:=by
    apply (b.mul a).of_between f.s.nu_pos.le
    refine f.s.nu_bounds.2.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right f.s.t_pos.le f.s.ell_lt.le)
      (inv_pos.mpr f.s.a_pos).le
  have l:StageSize.R.Mod f.s.self:=by
    refine (b.mul ((b.mul (B35.twoMod _)).mul a)).of_between f.s.self_pos.le ?_
    rw [←div_eq_mul_inv]
    exact f.s.self_bounds.2
  have c:StageSize.R.Mod z.coeff:=z.coefficient.weaken
  exact (y.mul n).add (c.mul l)

set_option synthInstance.maxSize 2048 in
def Saves (p : HPrime) (r : (fixed Real)) :=
  (Truth (mapH (zipH (zipH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (p)) (r)) (fun ρ => ρ.1.1.2.cash ρ.1.2 ρ.2)))

set_option synthInstance.maxSize 2048 in
def Discount (d : (fixed Real)) :=
  (Truth (mapH (zipH (pairH (z.p) (fun P => Flyer P.toScenery) (f) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id])) (d)) (fun ρ => ∃ save : Nat.Primes → ℝ,
    (∀ p ∈ ρ.1.1.primes, ρ.1.2.cash p (save p)) ∧
      ρ.2 = ∑ p ∈ ρ.1.1.primes, save p)))

variable [z.OffBook] {f}

section
open Filter ShelfModel Transfer Transfer.Prog
variable [PrismAPI]
omit [z.OffBook] [PrismAPI] in
private lemma primes118 {j:Stage} {p:Sample→Production} (a:Rep j z.p p) :
    Rep j z.primes (fun i=>(p i).primes) := by
  have k:=Playhouse.env8 (WdB121.mHr a (fun P=>P.toScenery))
  exact rep_read (Σ _:Unit,Scenery) (fun _=>Finset Nat.Primes)
    (fun q=>q.2.primes) _ (HFinset hPrimes) _ _ k
private lemma xs118 {j:Stage} {p:Sample→Σ P:Production,Flyer P.toScenery}
    (w:Rep j f.scene118 p) (fit:f.Fit) :
    ∀ᶠ i in base j, ∀ k, 0 ≤ (p i).2.x k := by
  have d:=Playhouse.pod8 (z:=z) (Playhouse.ds8 w).1
  have r:Rep j f.x (fun i=>(p i).2.x) :=
    rBy w (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x) (rep_arr d (rep_std j ℝ))
  have l:=Transfer.tr_all z.Pod (fun i=>(p i).1.Pad) (fun x=>0≤f.x x)
    (fun i x=>0≤(p i).2.x x) d (by
      intro x q y hy
      exact ple (pz _) (rep_ieval (d.reidx q) (rep_std _ ℝ) (r.reidx q) hy))
  exact l.mp fun i=>(fit.range i).1
set_option maxHeartbeats 820000 in
private lemma rebate118 (fit:f.Fit) (m:0<f.s.m z.n) (n:1≤z.fader)
    (room:f.AllClear) {d:Hy ℝ} (cp:f.Discount d) (x:0≤2*z.bar*(z.n:Hy ℝ)) :
    let rods := mapH z.p (fun P=>P.rods)
    let entry := mapH f.scene118 (fun q=>q.2.entry)
    let price := mapH (zipH f.scene118 f.y) (fun q=>q.1.2.due q.2)
    Truth (mapH (zipH (zipH f.scene118 (rods*entry))
      (rods*(price+(HFinset.card z.primes:Hy ℝ)*((2*z.bar*(z.n:Hy ℝ))*(f.boxOffice-entry)))-d*mapH z.p (fun P=>P.rent)))
      (fun q=>q.1.1.2.Backed q.1.2 q.2)) := by
  obtain ⟨j,t,h⟩:=exists_rep_hy (zipH f.scene118 d)
  obtain ⟨w,r⟩:=Playhouse.zs8 h
  have a:=(Playhouse.ds8 w).1
  have N:=num118 (z:=z) a
  have b:Rep j z.bar (fun i=>(t i).1.1.bar) :=
    rep_read _ _ _ _ _ _ _ (Playhouse.env8 (WdB121.mHr a (fun P=>P.toScenery)))
  have k:=WdB121.mHr a (fun P=>P.rods)
  have Y:=WdB121.mHr w (fun q=>q.2.y)
  have depth:=pm (pm (rep_std j (2:ℝ)) b) (phnat N)
  have E:=WdB121.mHr w (fun q=>q.2.entry)
  have u:=Lift.rep_map₂ Stamp.m (WdB121.mHr w (fun q=>q.2.s)) N
  have C:=phnat (α:=ℝ) (HFinset.rep_card (rep_std _ Nat.Primes) (primes118 (z:=z) a))
  have price:=WdB121.mHr (Lift.rep_map₂ Prod.mk w Y) (fun q=>q.1.2.due q.2)
  have e:=pm C (pm depth (ps (WdB121.mHr w (fun q=>q.2.boxOffice)) E))
  apply (backed118 w (pm k E) (ps (pm k (pa price e)) (pm r (WdB121.mHr a (fun P=>P.rent))))).mpr
  have q:=(rep_truth (WdB121.mHr h (fun t=>∃ save:Nat.Primes→ℝ,
    (∀ p∈t.1.1.primes,t.1.2.cash p (save p)) ∧ t.2=∑ p∈t.1.1.primes,save p))).mp cp
  filter_upwards [(rep_truth (WdB121.mHr a (fun P=>Score P.theater.P P.K0))).mp z.score,
    (rep_truth (WdB121.mHr w (fun q=>q.2.room 1 q.2.y))).mp room,
    (plt (pz _) u).mp m,(ple (po _) (WdB121.mHr a (fun P=>(P.N:ℝ)))).mp n,
    xs118 w fit,(ple (pz _) Y).mp fit.span.1,(ple (pz _) depth).mp x,q] with i score e m' g l y v cp'
  have := score.laws
  have := score.harvest
  obtain ⟨save,hb,he⟩:=cp'
  rw [he]
  exact (t i).1.2.rebate_back score.packets m' g e l y v hb
set_option maxHeartbeats 1500000 in
private lemma direct118 (a:f.clear) (m:0<f.s.m z.n) (n:1≤z.fader)
    (v:0 ≤ mapH f.scene118 (fun q=>q.2.v)) :
    let m' := (f.s.m z.n : Hy ℝ)
    let c := mapH z.p (fun P=>P.coeff)
    let v' := mapH f.scene118 (fun q=>q.2.v)
    let rods := mapH z.p (fun P=>P.rods)
    let tax := m'*f.s.ell + 1*m'*hexp (-z.fader)
    let dew := m'*(f.s.a⁻¹-f.s.b⁻¹) *
      (v'+m'*(0+c*hlog (2/f.s.ell))+c*z.fader^6/f.s.ell)
    Truth (mapH (zipH (zipH f.scene118
      (rods*(mapH f.scene118 (fun q=>∑ i,q.2.u i)+(v'-tax)))) (rods*dew))
      (fun q=>q.1.1.2.Backed q.1.2 q.2)) := by
  obtain ⟨j,t,w⟩:=exists_rep_hy f.scene118
  have d:=(Playhouse.ds8 w).1
  have k:=WdB121.mHr d (fun P=>P.rods)
  have s:=WdB121.mHr w (fun q=>q.2.s)
  have g:=WdB121.mHr d (fun P=>(P.N:ℝ))
  have C:=WdB121.mHr d (fun P=>P.coeff)
  have b:=WdB121.mHr w (fun q=>q.2.v)
  have u:=Lift.rep_map₂ Stamp.m s (num118 (z:=z) d)
  have M:=phnat (α:=ℝ) u
  have l:=Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand s)
  have A:=ps (Lift.rep_map Inv.inv (Lift.rep_map Band.a (Lift.rep_map Stamp.toBand s)))
    (Lift.rep_map Inv.inv (Lift.rep_map Band.b (Lift.rep_map Stamp.toBand s)))
  have x:=pa (pm M l) (pm (pm (po _) M) (Lift.rep_map Real.exp (pn g)))
  have y:=pm (pm M A) (pa (pa b (pm M (pa (pz _) (pm C
    (Lift.rep_map Real.log (pd (rep_std j (2:ℝ)) l)))))) (pd (pm C (pnp 6 g)) l))
  apply (backed118 w (pm k (pa (WdB121.mHr w (fun q=>∑ i,q.2.u i)) (ps b x))) (pm k y)).mpr
  filter_upwards [(rep_truth (WdB121.mHr d (fun P=>Score P.theater.P P.K0))).mp z.score,
    (rep_truth (WdB121.mHr w (fun q=>q.2.A=0))).mp a,
    (plt (pz _) u).mp m,(ple (po _) g).mp n,(ple (pz _) b).mp v] with i score e r l h
  have := score.laws
  exact (t i).2.direct_back score.packets r l e h
end
set_option synthInstance.maxSize 2048 in
theorem direct [PrismAPI] (fit : f.Fit) (a : f.clear) (y : 1 ≤ f.y) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * (f.vsum + (f.vo - z.tax f.s 1)))
      (z.rods * z.due f.s f.vo 0) := by
    have v:0≤f.vo:=by
      have e:=f.units.2.abs_lt
      rw [abs_one,abs_lt] at e
      have l:0≤f.vo/(z.n:Hy ℝ):=by linarith only [y,e.1]
      have w := mul_nonneg l z.np.le
      rwa [div_mul_cancel₀ _ z.np.ne'] at w
    exact direct118 a (z.order_pos f.s) z.wax.1 v
  refine stock fit b fit.normal.2.2.2 (fit.cash.mono high118) ?_ ?_
  · rw [z.unit_par,add_div,sub_div,←add_sub_assoc]
    exact AlmostEq.le (AlmostEq.symm (AlmostEq.sub (AlmostEq.add f.units.1 f.units.2)
      (z.tax_value f.s fit.normal.1 (D:=1) (by rw [abs_one];exact z.k.dg_ge))))
  · rw [z.unit_rent,cash]
    have g:=z.due_value f.s fit.normal.1 (d:=0) Ceiling.mod_zero fit.normal.2.1 f.units.2
    rw [mul_zero,add_zero] at g
    exact AlmostEq.le g

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
lemma Fit.adjust (fit : f.Fit) (y : f.s.mu ≤ f.y) :
    Ceiling.Tiny ((HFinset.card z.primes : Hy ℝ) *
      ((2*z.bar*(z.n:Hy ℝ))*(f.boxOffice - f.entry)) / (z.n : (fixed Real))^2) := by
  have n := z.np
  have c : Ceiling.Mod (HFinset.card z.primes : (fixed Real)) :=
    by
      have : Ceiling.Light z.primes := z.sound.light_raw .high
      exact Ceiling.light_mod _
  rw [show (HFinset.card z.primes : Hy ℝ) *
      ((2*z.bar*(z.n:Hy ℝ))*(f.boxOffice - f.entry)) / (z.n : (fixed Real))^2 =
      (HFinset.card z.primes : Hy ℝ) * (2*z.bar*(f.boxOffice/z.n - f.entry/z.n)) by
        field_simp <;> ring]
  have h:Ceiling.Tiny (f.boxOffice/z.n - f.entry/z.n) :=
    AlmostEq.trans (fit.house y) (AlmostEq.symm fit.entry)
  rw [mul_comm (2*z.bar),mul_comm (HFinset.card z.primes:Hy ℝ)]
  exact Scale.Tiny.mul_mod (Scale.Tiny.mul_mod h ((B35.twoMod _).mul (z.upper.2.1.mono high118))) c

omit [z.OffBook] in
private lemma balance118 {x y a b d:Hy ℝ}
    (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq Ceiling.v x (a+b))
    (t:Ceiling.Tiny y)
    (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v b d) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v (x+y-d) a := by
  have l : AlmostEq Ceiling.v y 0 := by
    unfold AlmostEq
    rw [sub_zero]
    exact t
  have m := AlmostEq.add e l
  rw [add_zero] at m
  have w : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v (x+y) (a+d) :=
    AlmostLE.trans (AlmostEq.le m) (AlmostLE.add (AlmostLE.refl a) h)
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at w ⊢
  rw [show x+y-d-a=x+y-(a+d) by ring]
  exact w

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem clearance [PrismAPI] (fit : f.Fit) (y : f.s.mu ≤ f.y)
    (dyad : z.high.Dyad f.s) (room : f.AllClear)
    {d} (cp : f.Discount d)
    (full : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v (f.s.t*f.s.nu*(z.k.rd/2)) d)) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * f.entry)
      (z.rods * (f.due f.y + (HFinset.card z.primes:Hy ℝ) *
        ((2*z.bar*(z.n:Hy ℝ))*(f.boxOffice - f.entry))) - d*z.rent) := by
    have k:=mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans z.upper.1)) z.np.le
    exact rebate118 fit (z.order_pos f.s) z.wax.1 room cp k
  refine stock fit b fit.normal.2.2.2 (fit.cash.mono high118) ?_ ?_
  · rw [z.unit_par]; exact AlmostEq.le (AlmostEq.symm fit.entry)
  · rw [sub_div,z.unit_rent,mul_div_cancel_right₀ _ z.rent_pos.ne',add_div]
    have e := fit.due fit.normal.2.1
    rw [fare,f.exact_factor dyad,one_mul] at e
    exact balance118 (a:=f.y*f.s.nu + z.coeff*f.s.self) e (fit.adjust y) full

end Advert

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Headliner
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 2048 in
def Flyer.single (z : Scenery) (s : Stamp) (x y : ℝ) (A : z.Col) :
    Flyer z where
  s := s
  x j := if j = 0 then x else 0
  y := y
  A _ := A

namespace Playhouse
variable (z : Playhouse) (s : Slot) (x y : (fixed Real)) (A : z.Col)

set_option synthInstance.maxSize 2048 in
def Spot :=
  s.t ≤ z.master ∧ s.b ≤ z.master ∧ s.a⁻¹ ≤ z.master

set_option synthInstance.maxSize 2048 in
def Size (x : (fixed Real)) :=
  0 ≤ x ∧ x ≤ z.master

set_option synthInstance.maxSize 2048 in
def Handy := z.high.priceB A ≤ z.master

open ShelfModel
private abbrev tri118 := zipH (zipH (zipH z.p s) x) y
private theorem first118 {B : Type 1} (g : Production → B) :
    mapH (z.tri118 s x y) (fun q => g q.1.1.1) = mapH z.p g :=
  (mapH_fst (zipH (zipH z.p s) x) y (fun q => g q.1.1)).trans
    ((mapH_fst (zipH z.p s) x (fun q => g q.1)).trans (mapH_fst z.p s g))
private theorem col118 : z.Col = mapH z.p (fun P => P.Col) := by
  obtain ⟨j,t,h⟩ := exists_rep_hy z.p
  exact (col8 (z:=z) h).unique (WdB121.mHr h _)
private abbrev arg118 := pairH (z.tri118 s x y) (fun q => q.1.1.1.Col) A
  (z.col118.trans (z.first118 s x y (fun P => P.Col)).symm)
private theorem fld118 : z.Adverts = mapH (z.arg118 s x y A) (fun q => Flyer q.1.1.1.1.toScenery) :=
  ((WdB121.mHp (z.tri118 s x y) (fun q => q.1.1.1.Col) A
   (z.col118.trans (z.first118 s x y (fun P => P.Col)).symm)
   (fun q => Flyer q.1.1.1.toScenery)).trans
   (z.first118 s x y (fun P => Flyer P.toScenery))).symm
def card : Advert z :=
  readH (z.arg118 s x y A) (fun q => Flyer q.1.1.1.1.toScenery)
    (fun q => Flyer.single q.1.1.1.1.toScenery q.1.1.1.2 q.1.1.2 q.1.2 q.2) (z.fld118 s x y A)
set_option maxHeartbeats 2200000 in
private theorem card118 :
    let f := z.card s x y A
    f.s = s ∧ f.y = y ∧ (∀ j, f.A j = A) ∧ f.total = x ∧
    f.x 0 = x ∧ ∀ j, j ≠ 0 → f.x j = 0 := by
  let f := z.card s x y A
  obtain ⟨j,t,h⟩ := exists_rep_hy (z.arg118 s x y A)
  obtain ⟨h1,hA⟩ := ds8 h
  obtain ⟨h2,hy⟩ := zs8 h1
  obtain ⟨h3,hx⟩ := zs8 h2
  obtain ⟨hp,hs⟩ := zs8 h3
  have r := WdB121.rHr (s:=z.arg118 s x y A) (fun q => Flyer q.1.1.1.1.toScenery)
    (fun q => Flyer.single q.1.1.1.1.toScenery q.1.1.1.2 q.1.1.2 q.1.2 q.2)
    (z.fld118 s x y A) h
  have w := WdB121.pHr (s:=z.p) (fun P => Flyer P.toScenery) (I:=z.Adverts) (x:=f) rfl hp r
  have pd := pod8 (z:=z) hp
  have u := col8 (z:=z) hp
  have tx : Rep j f.x (fun i => fun k : (t i).1.1.1.1.Pad => if k = 0 then (t i).1.1.2 else 0) :=
    rBy w (fun q => q.1.Pad → ℝ) (fun q => q.2.x) (rep_arr pd (rep_std _ ℝ))
  have ta : Rep j f.A (fun i => fun _ => (t i).2) :=
    rBy w (fun q => q.1.toScenery.Cols) (fun q => q.2.A) (rep_arr pd u)
  have zero : Rep j (0 : z.Pod) (fun i => (0 : (t i).1.1.1.1.Pad)) :=
    WdB121.rHr (s:=z.p) (fun P : Production => P.Pad) (fun P => 0) rfl hp
  refine ⟨(WdB121.mHr w (fun q => q.2.s)).unique hs, (WdB121.mHr w (fun q => q.2.y)).unique hy,
    ?_, ?_, ?_, ?_⟩
  · have e : f.A = iconst z.Pod A := ta.unique (rep_iconst pd u hA)
    intro k
    rw [e,iconst_apply]
  · apply ((WdB121.mHr w (fun q => ∑ k, q.2.x k)).eq_iff hx).mpr
    exact Filter.Eventually.of_forall fun i => by simp [Flyer.single]
  · apply ((rep_ieval pd (rep_std _ ℝ) tx zero).eq_iff hx).mpr
    exact Filter.Eventually.of_forall fun i => by simp
  · intro k hn
    obtain ⟨q,b,hb⟩ := pd.exists_rep k
    apply ((rep_ieval (pd.reidx q) (rep_std _ ℝ) (tx.reidx q) hb).eq_iff (pz _)).mpr
    exact ((Transfer.tr_not _ _ (hb.eq_iff (zero.reidx q))).mp hn).mono fun i e => ite_eq_right e
theorem card_s : (z.card s x y A).s = s := (z.card118 s x y A).1
theorem card_x : (z.card s x y A).x 0 = x := (z.card118 s x y A).2.2.2.2.1
theorem card_x' {j} (h : j ≠ 0) : (z.card s x y A).x j = 0 := (z.card118 s x y A).2.2.2.2.2 _ h
theorem card_y : (z.card s x y A).y = y := (z.card118 s x y A).2.1
theorem card_A (j) : (z.card s x y A).A j = A := (z.card118 s x y A).2.2.1 j
theorem card_total : (z.card s x y A).total = x := (z.card118 s x y A).2.2.2.1
theorem card_earn : (z.card s x y A).earn = x + y - s.mu := by
  rw [Advert.earn,card_total,card_y,card_s]
set_option synthInstance.maxSize 2048 in
theorem size_zero : z.Size 0 := ⟨le_rfl,sq_nonneg _⟩

set_option synthInstance.maxSize 2048 in
theorem size_master : z.Size z.master := ⟨sq_nonneg _,le_rfl⟩

set_option synthInstance.maxSize 2048 in
theorem master_min : 2 ≤ z.master := by  
  unfold master
  rw [z.facts.1]
  exact StageSize.R.two_le.trans (le_self_pow₀ (one_le_two.trans StageSize.R.two_le) (by decide))

set_option synthInstance.maxSize 2048 in
theorem handy_zero : z.Handy 0 := by
  rw [Handy,z.high.priceB_zero]; exact sq_nonneg _

set_option synthInstance.maxSize 2048 in
theorem handy_one : z.Handy 1 := by
  rw [Handy,z.high.priceB_one]; exact sq_nonneg _

variable {s x y A}

set_option synthInstance.maxSize 2048 in
theorem card_fit (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Fit := by
  simp only [Advert.Fit,card_s,card_y,card_A]
  refine ⟨fun j => ?_,hy.1,hy.2,hs.1,hs.2.1,hs.2.2,fun _ => ha⟩
  by_cases h : j = 0
  · rw [h,card_x]; exact hx
  · rw [card_x' _ _ _ _ _ h]; exact z.size_zero

set_option synthInstance.maxSize 2048 in
def cube (x : (fixed Real)) := z.card default x 0 0

set_option synthInstance.maxSize 2048 in
theorem cube_fit (hx : z.Size x) : (z.cube x).Fit := by
  refine z.card_fit ?_ hx z.size_zero z.handy_zero
  have ht : (default : Slot).t = 1 := by
    obtain ⟨j,a,w⟩ := exists_rep_hy (default : Slot)
    exact (Lift.rep_map Stamp.t (rep_std j (default : Stamp))).unique (po _)
  have hb : (default : Slot).b = 2 := by
    obtain ⟨j,a,w⟩ := exists_rep_hy (default : Slot)
    have h := Lift.rep_map Band.b (Lift.rep_map Stamp.toBand (rep_std j (default : Stamp)))
    exact h.unique (rep_std _ (2:ℝ)) |>.trans (std_ofNat _)
  have ha : (default : Slot).a = 1 := by
    obtain ⟨j,a,w⟩ := exists_rep_hy (default : Slot)
    exact (Lift.rep_map Band.a (Lift.rep_map Stamp.toBand (rep_std j (default : Stamp)))).unique (po _)
  unfold Spot
  rw [ht,hb,ha,inv_one]
  exact ⟨one_le_two.trans z.master_min,z.master_min,one_le_two.trans z.master_min⟩
set_option synthInstance.maxSize 2048 in
def tab := z.master + 2*z.master
open ShelfModel Transfer.Prog
private lemma readyStd118 (P : Production) (s : Stamp) (x y : ℝ) (A : P.Col)
    (hx : x ≤ P.bar^2) (hy : y ≤ P.bar^2)
    (ha : commonPrice A / P.n ≤ P.bar^2) (p : (0:ℝ) < P.n) (m : 0 < P.bar^2) :
    ∃ d, (Flyer.single P.toScenery s x y A).room d (P.bar^2 + 2*P.bar^2) := by
  let q := P.bar^2
  have q0 : 0 < q := m
  obtain ⟨d,h⟩ := commonPrice_exists (F:=A)
    (show commonPrice A < 2*q*P.n by rw [← div_lt_iff₀ p]; exact ha.trans_lt (by linarith only [q0]))
  refine ⟨⟨d,(h 1).whole⟩, ⟨?_,fun _ σ => (h σ).integral⟩,?_,?_,?_⟩
  · exact fun e => (h 1).ne (congrArg Subtype.val e)
  · change 0 ≤ P.n * (q + 2*q : ℝ)
    positivity
  · intro j σ
    have t : (if j = 0 then x else 0) ≤ q := by split; exact hx; exact q0.le
    refine le_trans (add_le_add le_rfl (h σ).row) ?_
    change P.n * ((if j = 0 then x else 0) - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have hp : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    nlinarith only [mul_nonneg p.le hp,mul_le_mul_of_nonneg_left t p.le]
  · refine le_trans (add_le_add le_rfl (h 1).house) ?_
    change P.n * (y - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have hp : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    have u : y ≤ q := hy
    nlinarith only [mul_nonneg p.le hp,mul_le_mul_of_nonneg_left u p.le]

set_option maxHeartbeats 2500000 in
theorem card_ready (s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Ready z.tab := by
  let f := z.card s x y A
  obtain ⟨j,t,h⟩ := exists_rep_hy (z.arg118 s x y A)
  obtain ⟨h1,hA⟩ := ds8 h
  obtain ⟨h2,ry⟩ := zs8 h1
  obtain ⟨h3,rx⟩ := zs8 h2
  obtain ⟨hp,hs⟩ := zs8 h3
  have r := WdB121.rHr (s:=z.arg118 s x y A) (fun q => Flyer q.1.1.1.1.toScenery)
    (fun q => Flyer.single q.1.1.1.1.toScenery q.1.1.1.2 q.1.1.2 q.1.2 q.2)
    (z.fld118 s x y A) h
  have w := WdB121.pHr (s:=z.p) (fun P => Flyer P.toScenery) (I:=z.Adverts) (x:=f) rfl hp r
  have d := env8 (WdB121.mHr hp (fun p => p.toScenery))
  let P := fun i => (t i).1.1.1.1
  have n : Rep j z.n (fun i => (P i).n) := rep_read _ _ _ _ _ _ _ d
  have k : Rep j z.k (fun i => (P i).toStationField) := rep_read _ _ _ _ _ _ _ d
  have l : Rep j z.high.L (fun i => (P i).L) := rep_readType _ _ _ _ d
  have b : Rep j z.bar (fun i => (P i).bar) := rep_read _ _ _ _ _ _ _ d
  have mb : Rep j z.master (fun i => (P i).bar^2) := pnp 2 b
  have pr := NF.rep_total k l l (NF.rep_Gal k) hA
  have hn : 0 < (z.n:Hy ℝ) := by rw [z.facts.2.1]; exact Q_pos _
  have hm : 0 < z.master := zero_lt_two.trans_le z.master_min
  have tabRep : Rep j z.tab (fun i => (P i).bar^2+2*(P i).bar^2) := pa mb (pm (rep_std _ (2:ℝ)) mb)
  apply (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk w tabRep) (fun q => ∃ d,q.1.2.room d q.2))).mpr
  filter_upwards [(ple rx mb).mp hx.2,(ple ry mb).mp hy.2,(ple (pd pr (phnat n)) mb).mp ha,
    (plt (pz _) (phnat n)).mp hn,(plt (pz _) mb).mp hm] with i a c e g m
  exact readyStd118 (P i) _ _ _ _ a c e g m

set_option maxHeartbeats 850000 in
private theorem clear118 (f : Advert z) (u : ∀ i, f.A i = 0) : f.clear := by
  obtain ⟨j,t,w⟩ := exists_rep_hy (pairH z.p (fun P=>Flyer P.toScenery) f rfl)
  have d := (ds8 w).1
  have g := env8 (WdB121.mHr d (fun p=>p.toScenery))
  have k : Rep j z.k (fun i=>(t i).1.toStationField) := rep_read _ _ _ _ _ _ _ g
  have l : Rep j z.high.L (fun i=>(t i).1.L) := rep_readType _ _ _ _ g
  have pd := pod8 (z:=z) d
  have c := col8 (z:=z) d
  have ta : Rep j f.A (fun i => (t i).2.A) :=
    rBy w (fun q => q.1.toScenery.Cols) (fun q => q.2.A) (rep_arr pd c)
  have co := rep_iconst (NF.rep_Gal k) (NF.rep_mat k l l) (NF.rep_matrixZero k l l)
  have b := rep_iconst pd c co
  apply (rep_truth (WdB121.mHr w (fun q => q.2.A = 0))).mpr
  apply (ta.eq_iff b).mp
  apply arr_ext
  intro i
  rw [u,iconst_apply]
  rfl
private theorem tiny118 : StageSize.R.Mod z.tab := by
  have e : StageSize.R.Mod z.master := by
    unfold master
    rw [z.facts.1]
    exact (B35.selfMod _).pow 2
  exact e.add ((B35.twoMod _).mul e)
private theorem cc118 (x : Hy ℝ) : (z.cube x).clear := by
  apply z.clear118
  intro i
  rw [cube,card_A]
variable [PrismAPI] [z.OffBook]

set_option synthInstance.maxSize 2048 in
theorem cube_stock (hx : z.Size x) : (z.cube x).Stock x 0 := by
  simpa only [cube,card_total] using Advert.free (z.cube_fit hx) (z.cc118 x)

set_option synthInstance.maxSize 2048 in
theorem opened : z.Open := (z.cube_stock z.size_zero).choose

set_option synthInstance.maxSize 2048 in
theorem card_stock (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Stock (x+y-s.mu) ((z.card s x y A).fare z.tab) := by
  rw [← z.card_earn s x y A]
  exact Advert.mask (z.card_fit hs hx hy ha) (z.card_ready s hx hy ha)
    z.tiny118

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Groove
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open DeskTheory
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

variable [PrismAPI]

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma one118 {k g} {l : Flyer P.toScenery}
    (m : Projects x (F.lot k) g)
    (stamp : l.Print (P.item k).sku P.tix)
    {s : Stamp} {A : P.Col} (hs : l.s = s) (hA : l.A 0 = A)
    (nz : ∀ i ≠ 0, l.x i = 0) (cover : P.Curtained)
    {d} (ready : P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt A (F.dye x ((F.spool (.inl 0)).comp g)) ∈ F.wash d s := by
  subst s
  subst A
  intro j
  obtain ⟨i,r,h,y,b⟩ := F.active m stamp cover j
  convert (P.shade l.s).carry y.flicker ((ready i).comp (fun a => l.flicker (r a))) using 1
  funext t
  simp only [dye,belt,Pi.sub_apply,b]
  exact (y.linear 0 nz _).symm
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
lemma groove {k g s u v A}
    (m : Projects x (F.lot k) g)
    (stamp : (Flyer.single P.toScenery s u v A).Print (P.item k).sku P.tix)
    (cover : P.Curtained)
    {d} (ready : P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt A (F.dye x ((F.spool (.inl 0)).comp g)) ∈ F.wash d s := by
  have h : ∀ i ≠ 0, (Flyer.single P.toScenery s u v A).x i = 0 := by
    intro i hn
    change (if i = 0 then u else 0) = 0
    exact ite_eq_right hn
  exact one118 (P:=P) (S:=S) F (B:=B) x (k:=k) (g:=g) (l:=Flyer.single P.toScenery s u v A) m stamp (s:=s) (A:=A) rfl rfl h cover ready
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Repertoire
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Playhouse
variable (z : Playhouse) {s : Slot} {x : (fixed Real)} {A : z.Col}

private lemma top118 {v : View} {r : Scale} {x : fixed ℝ}
    (h : r.Mod x)
    (g : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much r.v 1 (z.raw v).bar) :
    x ≤ z.master := by
  have l : |x| < |z.bar| := (Growth.Grow.trans_much h g).abs_lt
  have h2 : 2 ≤ z.bar := z.facts.1.symm ▸ StageSize.R.two_le
  rw [abs_of_pos (zero_lt_two.trans_le h2)] at l
  exact ((le_abs_self _).trans l.le).trans (le_self_pow₀ (one_le_two.trans h2) (by decide))
theorem width_size (v : View) (hx : (z.raw v).Width x) : z.Size x :=
  ⟨hx.1,z.top118 hx.2 (z.raw v).gaps_d.2⟩
theorem cheap_handy (v : View) (ha : (z.raw v).CheapB A) : z.Handy A :=
  z.top118 ha (z.raw v).gaps_d.2
private lemma cap118 (v : View) : (z.raw v).slotCap ≤ z.master := by
  have l : (z.raw v).u.mid ((z.raw v).u.mid (z.raw v).basic) < (z.raw v).u.mid (z.raw v).basic :=
    (z.raw v).gaps_slotCap.2.2
  have r : (z.raw v).u.mid (z.raw v).basic < (z.raw v).d := (z.raw v).gaps_floorWide.2.2
  exact z.top118 (Scale.le_def.mp (l.trans r).le) (z.raw v).gaps_d.2
theorem live_spot (v : View) (h : (z.raw v).Live s) : z.Spot s :=
  ⟨h.2.2.trans (z.cap118 v),h.1.trans (z.cap118 v),h.2.1.trans (z.cap118 v)⟩
theorem extra_spot (v : View) (h : (z.raw v).Extra s) : z.Spot s := by
  have u : (z.raw v).bigger.Mod (z.raw v).loft :=
    Scale.le_def.mp (show (z.raw v).basic.mid (z.raw v).bigger < (z.raw v).bigger from (Scale.mid_gap (z.raw v).gaps_bigger.1).2).le
  exact ⟨h.1.trans (z.top118 u (z.raw v).gaps_bigger.2),h.2.2.trans (z.cap118 v),h.2.1⟩
set_option synthInstance.maxSize 2048 in
def ticketNo : (NSA.Arr (z.Pod) (Quota)) :=
  (readH (cutH (zipH (z.p) (EjN 14)) (fun ρ => ρ.1.pad = ρ.2)
    (ticket_match z.p (fun P => P.pad) (EjN 14) z.pad)) (fun ρ => ρ.1.1.Pad → Fin ρ.1.2) (fun ρ => Fin.cast ρ.2)
    (ticket_types z.p (fun P => P.pad) (EjN 14) z.pad (I := z.Pod) rfl).1)

set_option synthInstance.maxSize 2048 in
def seat : (NSA.Arr (Quota) (z.Pod)) :=
  (readH (cutH (zipH (z.p) (EjN 14)) (fun ρ => ρ.1.pad = ρ.2)
    (ticket_match z.p (fun P => P.pad) (EjN 14) z.pad)) (fun ρ => Fin ρ.1.2 → ρ.1.1.Pad) (fun ρ => Fin.cast ρ.2.symm)
    (ticket_types z.p (fun P => P.pad) (EjN 14) z.pad (I := z.Pod) rfl).2)

set_option synthInstance.maxSize 2048 in
theorem ticket_seat (j) : z.ticketNo (z.seat j) = j :=
  (ticket_inverse z.p (fun P => P.pad) (EjN 14) z.pad (I := z.Pod) rfl).1 j
set_option synthInstance.maxSize 2048 in
theorem seat_ticket (j) : z.seat (z.ticketNo j) = j :=
  (ticket_inverse z.p (fun P => P.pad) (EjN 14) z.pad (I := z.Pod) rfl).2 j

variable (c : Quote) (a : z.high.Cart)

def cart : Advert z :=
  Advert.mk c.s (iconst z.Pod c.x) c.y (icomp a z.ticketNo)
theorem cart_x (j) : (z.cart c a).x j = c.x := by rw [cart,Advert.x_mk,iconst_apply]
theorem cart_y : (z.cart c a).y = c.y := Advert.y_mk .. 
theorem cart_s : (z.cart c a).s = c.s := Advert.s_mk ..
theorem cart_A (j) : (z.cart c a).A j = a (z.ticketNo j) := by rw [cart,Advert.A_mk,icomp_apply]
variable {c a}

set_option synthInstance.maxSize 2048 in
theorem cart_fit (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).Fit := by
  simp only [Advert.Fit, cart_x, cart_y, cart_s, cart_A]
  have s := z.live_spot .high hc.live
  obtain ⟨x,y⟩ := hc.wide rfl
  have sy := z.width_size .high y.1
  exact ⟨fun _ => z.width_size .high x.1, sy.1,sy.2,s.1,s.2.1,s.2.2,
    fun _ => z.cheap_handy .high ((ha _).cheap hc y)⟩

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Boxcar
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Playhouse
variable {z : Playhouse} {c : Quote} {a : z.high.Cart}
open NumberField

open Filter ShelfModel Transfer Transfer.Prog
private lemma ok118 {x:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
    {A:x.branch} {a:∀ i,((k i).K ≃ₐ[ℚ] (k i).K)→Matrix (L i) (L i) (k i).K}
    (g:Rep j x.k k) (l:Rep j x.L L) (u:Rep j A a) :
    Tr j (x.OkB A) (fun i=>∀ σ i' j',IsIntegral ℤ (a i σ i' j')) :=
  tr_all _ _ (fun σ=>x.OK (A σ)) (fun i σ=>Integral (a i σ)) (NF.rep_Gal g)
    (fun _ r _ w=>NF.rep_OK (g.reidx r) (l.reidx r) (l.reidx r)
      (rep_ieval ((NF.rep_Gal g).reidx r) ((NF.rep_mat g l l).reidx r) (u.reidx r) w))
set_option maxHeartbeats 500000 in
private lemma roomStd118 (P:Production) (l:Flyer P.toScenery)
    (p:0<(P.n:ℝ)) (y:0≤l.y)
    (h:∀ j,(∀ σ i k,IsIntegral ℤ (l.A j σ i k)) ∧
      l.x j + (⨆ σ,rowHt (l.A j σ))/(P.n:ℝ) ≤ l.y) :
    l.room 1 l.y := by
  have short (x:ℝ) : P.raw x ≤ P.n * x := by
    unfold Scenery.raw
    gcongr
    apply sub_le_self
    unfold Scenery.fold
    positivity
  refine ⟨⟨one_ne_zero,fun j σ=>?_⟩,mul_nonneg (Nat.cast_nonneg _) y,fun j σ=>?_,?_⟩
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    exact (h j).1 σ
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    have a:=(h j).2
    rw [←le_sub_iff_add_le',div_le_iff₀' p] at a
    refine (add_le_add (short _) ((le_ciSup
      (Set.finite_range (fun i=>rowHt (l.A j i))).bddAbove σ).trans a)).trans_eq ?_
    change P.n * l.x j + P.n * (l.y - l.x j) = P.n * l.y
    ring
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,house_one,add_zero]
    exact short _
set_option maxHeartbeats 1200000 in
private lemma all118 (f:Advert z) (y:0≤f.y)
    (h:∀ j,z.high.OkB (f.A j) ∧ f.x j+z.high.htB (f.A j)≤f.y) : f.AllClear := by
  obtain ⟨j,t,w⟩:=exists_rep_hy f.scene118
  have d:=(ds8 w).1
  have e:=env8 (WdB121.mHr d (fun P=>P.toScenery))
  have g:Rep j z.k (fun i=>(t i).1.toStationField):=rep_read _ _ _ _ _ _ _ e
  have l:Rep j z.high.L (fun i=>(t i).1.L):=rep_readType _ _ _ _ e
  have n:=Advert.num118 (z:=z) d
  have p:=pod8 (z:=z) d
  have c:=col8 (z:=z) d
  have ta:Rep j f.A (fun i=>(t i).2.A) :=
    rBy w (fun q=>q.1.toScenery.Cols) (fun q=>q.2.A) (rep_arr p c)
  have tx:Rep j f.x (fun i=>(t i).2.x) :=
    rBy w (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x) (rep_arr p (rep_std j ℝ))
  have ty:=WdB121.mHr w (fun q=>q.2.y)
  have tr:=tr_all z.Pod (fun i=>(t i).1.Pad)
    (fun k=>z.high.OkB (f.A k) ∧ f.x k+z.high.htB (f.A k)≤f.y)
    (fun i k=>(∀ σ l m,IsIntegral ℤ ((t i).2.A k σ l m)) ∧
      (t i).2.x k+(⨆ σ,rowHt ((t i).2.A k σ))/((t i).1.n:ℝ) ≤ (t i).2.y) p (by
      intro k r u b
      have a:=rep_ieval (p.reidx r) (c.reidx r) (ta.reidx r) b
      have x:=rep_ieval (p.reidx r) (rep_std _ ℝ) (tx.reidx r) b
      exact tr_and _ _ _ _ (ok118 (x:=z.high) (g.reidx r) (l.reidx r) a)
        (ple (pa x (pd (NF.rep_heightAll (g.reidx r) (l.reidx r) a) (phnat (n.reidx r)))) (ty.reidx r)))
  apply (rep_truth (WdB121.mHr w (fun q=>q.2.room 1 q.2.y))).mpr
  filter_upwards [(plt (pz _) (phnat n)).mp (Advert.big118 z).2,
    (ple (pz _) ty).mp y,tr.mp h] with i u v r
  exact roomStd118 (t i).1 (t i).2 u v r
set_option synthInstance.maxSize 2048 in
lemma cart_kind (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).clear ∨ (z.high.Dyad c.s ∧ (z.cart c a).AllClear) := by
  have step (A : z.Col) (b : z.high.Buys c A) :
      A = 0 ∨ (z.high.Dyad c.s ∧ c.x + z.high.htB A ≤ c.y) := by
    rcases b with e | ⟨B,rfl,d,_,l⟩
    · exact .inl e
    · exact .inr ⟨d,by linarith [z.high.booking_ht B, show 0 < (Ej 0)⁻¹ by exact inv_pos.mpr (zero_lt_two.trans_le (Ej_two_le 0))]⟩
  by_cases h : ∀ i, a i = 0
  · left
    apply z.clear118
    intro j
    rw [cart_A,h]
  right
  obtain ⟨i,h⟩ := not_forall.mp h
  obtain ⟨dyad,l⟩ := (step _ (ha i)).resolve_left h
  refine ⟨dyad,?_⟩
  have xy : c.x ≤ c.y := (le_add_of_nonneg_right (z.high.htB_nonneg _)).trans l
  have ok (i) := (ha i).ok
  have fit i : c.x + z.high.htB (a i) ≤ c.y := by
    rcases step _ (ha i) with e|d
    · rwa [e,z.high.htB_zero,add_zero]
    · exact d.2
  apply all118
  · rw [cart_y];exact (hc.wide rfl).2.1.1
  intro j
  rw [cart_A,cart_x,cart_y]
  exact ⟨ok _,fit _⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma blur {p : HPrime} {m : (fixed Nat)} (hp : z.high.Has p) (mb : m ≤ z.high.booking)
    {A : z.Col} (b : z.high.Buys c A) :
    (Truth (mapH (zipH (zipH (pairH (z.p) (fun P => P.Col) (A) z.col118) (p)) (m)) (fun ρ => ∀ σ, Rect.Blurred (ρ.1.1.2 σ) (ρ.1.2.val ^ ρ.2)))) := by
  rcases b with rfl|⟨B,rfl,_,ok,_⟩
  · obtain ⟨j,t,h⟩:=exists_rep_hy (zipH (zipH z.p p) m)
    obtain ⟨u,l⟩:=zs8 h
    obtain ⟨v,k⟩:=zs8 u
    have e:=env8 (WdB121.mHr v (fun p=>p.toScenery))
    have g:Rep j z.k (fun i=>(t i).1.1.toStationField):=rep_read _ _ _ _ _ _ _ e
    have r:Rep j z.high.L (fun i=>(t i).1.1.L):=rep_readType _ _ _ _ e
    have a:Rep j (0:z.Col) _:=rep_iconst (NF.rep_Gal g) (NF.rep_mat g r r) (NF.rep_matrixZero g r r)
    have d:=WdB121.pHr (s:=z.p) (fun P=>P.Col) (I:=z.Col) z.col118 v a
    apply (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk d k) l)
      (fun q=>∀ σ,Rect.Blurred (q.1.1.2 σ) (q.1.2.val^q.2)))).mpr
    exact Eventually.of_forall fun _ _=>Rect.blurred_zero _
  obtain ⟨D,eq⟩:=z.high.bookingNum_dvd p hp
  let q:=pairH z.p (fun P=>P.Col) B z.col118
  obtain ⟨j,t,h⟩:=exists_rep_hy (zipH (zipH q (zipH p m)) (zipH z.high.booking D))
  obtain ⟨u,l⟩:=zs8 h
  obtain ⟨v,k⟩:=zs8 u
  obtain ⟨a,b⟩:=ds8 v
  obtain ⟨bp,bm⟩:=zs8 k
  obtain ⟨E,M⟩:=zs8 l
  have e:=env8 (WdB121.mHr a (fun p=>p.toScenery))
  let P:=fun i=>(t i).1.1.1
  have g:Rep j z.k (fun i=>(P i).toStationField):=rep_read _ _ _ _ _ _ _ e
  have r:Rep j z.high.L (fun i=>(P i).L):=rep_readType _ _ _ _ e
  have d:=pm (ppow (Lift.rep_map (fun p:Nat.Primes=>p.val) bp) E) M
  change Rep j (p.nat^z.high.booking*D) _ at d
  rw [←eq] at d
  have c:=rep_iconst (NF.rep_Gal g) (NF.rep_mat g r r)
    (NF.rep_matrixSMul g r r (NF.rep_nn g d) (NF.rep_matrixOne g r))
  have x:Rep j (z.high.booked B) _:=FlightRep.mulB g r c b z.high.finite.out
    (fun i=>inferInstanceAs (Finite (P i).L))
  have y:=WdB121.pHr (s:=z.p) (fun P=>P.Col) (I:=z.Col) z.col118 a x
  apply (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk y bp) bm)
    (fun q=>∀ σ,Rect.Blurred (q.1.1.2 σ) (q.1.2.val^q.2)))).mpr
  filter_upwards [(ok118 (x:=z.high) g r b).mp ok,(ple bm E).mp mb] with i ok' l'
  intro σ
  classical
  letI:=Fintype.ofFinite (P i).L
  let d':=(t i).1.2.1.val ^ (t i).2.1 * (t i).2.2
  have dv:(t i).1.2.1.val ^ (t i).1.2.2 ∣ d' :=
    (pow_dvd_pow _ l').trans (dvd_mul_right _ _)
  convert Rect.blurred_multiple (ok' σ) dv using 1
  change ((d' : (P i).K) • (1:Matrix (P i).L (P i).L (P i).K)) * (t i).1.1.2 σ = _
  rw [smul_mul_assoc,one_mul]
set_option maxHeartbeats 1550000 in
private lemma saves118 (f:Advert z) (p:HPrime) (m:Hy ℕ) (r:Hy ℝ)
    (sale:Truth (mapH (zipH (zipH (zipH (zipH z.p f.s) p) m) r)
      (fun q=>q.1.1.1.1.sale q.1.1.1.2 q.1.1.2 q.1.2 q.2)))
    (l:m*p.log ≤ z.n*f.y)
    (b:∀ i,Truth (mapH (zipH (zipH (pairH z.p (fun P=>P.Col) (f.A i) z.col118) p) m)
      (fun q=>∀ σ,Rect.Blurred (q.1.1.2 σ) (q.1.2.val^q.2)))) :
    f.Saves p r := by
  obtain ⟨j,t,h⟩:=exists_rep_hy (zipH (zipH (zipH f.scene118 p) m) r)
  obtain ⟨h1,R⟩:=zs8 h
  obtain ⟨h2,M⟩:=zs8 h1
  obtain ⟨w,H⟩:=zs8 h2
  have a:=(ds8 w).1
  have s:=WdB121.mHr w (fun q=>q.2.s)
  have k:=Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk a s) H) M) R
  have v:=(rep_truth (WdB121.mHr k (fun q=>q.1.1.1.1.sale q.1.1.1.2 q.1.1.2 q.1.2 q.2))).mp sale
  have x:=pm (phnat M) (Lift.rep_map Real.log (phnat (Lift.rep_map (fun p:Nat.Primes=>p.val) H)))
  have u:=pm (phnat (Advert.num118 (z:=z) a)) (WdB121.mHr w (fun q=>q.2.y))
  have P:=pod8 (z:=z) a
  have C:=col8 (z:=z) a
  have A:Rep j f.A (fun i=>(t i).1.1.1.2.A) :=
    rBy w (fun q=>q.1.toScenery.Cols) (fun q=>q.2.A) (rep_arr P C)
  have y:=tr_all z.Pod (fun i=>(t i).1.1.1.1.Pad)
    (fun i=>Truth (mapH (zipH (zipH (pairH z.p (fun P=>P.Col) (f.A i) z.col118) p) m)
      (fun q=>∀ σ,Rect.Blurred (q.1.1.2 σ) (q.1.2.val^q.2))))
    (fun i k=>∀ σ,Rect.Blurred ((t i).1.1.1.2.A k σ) ((t i).1.1.2.val^(t i).1.2)) P (by
      intro l r u h
      have g:=rep_ieval (P.reidx r) (C.reidx r) (A.reidx r) h
      have d:=WdB121.pHr (s:=z.p) (fun P=>P.Col) (I:=z.Col) z.col118 (a.reidx r) g
      exact rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk d (H.reidx r)) (M.reidx r))
        (fun q=>∀ σ,Rect.Blurred (q.1.1.2 σ) (q.1.2.val^q.2))))
  apply (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk h2 R) (fun q=>q.1.1.2.cash q.1.2 q.2))).mpr
  filter_upwards [v,(ple x u).mp l,y.mp b] with i g e b'
  exact ⟨_,g,e,b'⟩
set_option synthInstance.maxSize 2048 in
lemma cart_coupon (hc : z.high.Client c) (ha : z.high.Filled c a)
    {p : HPrime} (hp : z.high.Has p) {r : (fixed Real)} (cp : z.coupon c.s p r) :
    (z.cart c a).Saves p r := by
  obtain ⟨m,g,mb,l⟩ := cp
  apply saves118 _ _ m
  · rw [cart_s];exact g
  · rw [cart_y]
    exact l.trans (mul_le_mul_of_nonneg_left (hc.wide rfl).2.2 (Advert.big118 z).2.le)
  intro i
  rw [cart_A]
  exact blur hp mb (ha _)
set_option maxHeartbeats 900000 in
private lemma discount118 (f:Advert z) (save:NSA.Arr hPrimes (fixed ℝ))
    (b:∀ p,z.high.Has p→ f.Saves p (save p)) :
    f.Discount (hsumOn z.primes (fun p=>save p)) := by
  obtain ⟨j,t,h⟩:=exists_rep_hy f.scene118
  obtain ⟨r,g,d⟩:=(rep_arr (rep_std j Nat.Primes) (rep_std j ℝ)).exists_rep save
  have a:=(h.reidx r)
  have K:=Advert.primes118 (z:=z) ((ds8 h).1.reidx r)
  have k:=rep_std r.stage Nat.Primes
  have l:=tr_all hPrimes (fun _=>Nat.Primes) (fun p=>z.high.Has p→f.Saves p (save p))
    (fun i p=>p∈(t (r i)).1.primes→(t (r i)).2.cash p (g i p)) k (by
      intro p u y v
      have c:=rep_ieval (k.reidx u) (rep_std _ ℝ) (d.reidx u) v
      exact tr_arrow _ _ _ _ (HFinset.rep_mem (k.reidx u) (K.reidx u) v)
        (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (a.reidx u) v) c)
          (fun q=>q.1.1.2.cash q.1.2 q.2))))
  have w:=rep_heval k (HMeasure.rep_count k K) (fun p=>save p) g (by
    intro p u y v
    exact rep_ieval (k.reidx u) (rep_std _ ℝ) (d.reidx u) v)
  apply (rep_truth (WdB121.mHr (Lift.rep_map₂ Prod.mk a w) (fun q=>∃ s:Nat.Primes→ℝ,
    (∀ p∈q.1.1.primes,q.1.2.cash p (s p)) ∧ q.2=∑ p∈q.1.1.primes,s p))).mpr
  filter_upwards [l.mp b] with i v
  exact ⟨g i,v,FMeasure.eval_count ..⟩
set_option synthInstance.maxSize 2048 in
lemma cart_cash : (z.cart c a).cash = z.high.cashBound c := by
  rw [Advert.cash,cart_y,cart_s,z.coeff_eq]
  rfl

set_option synthInstance.maxSize 2048 in
theorem cart_stock [z.OffBook] [PrismAPI] (sale : z.NilSale)
    (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).Stock (z.cart c a).earn (z.high.cashBound c) := by
  rw [← cart_cash (a := a)]
  have y := (hc.wide rfl).2.2
  have fit := z.cart_fit hc ha
  rcases cart_kind hc ha with clear | ⟨d,ok⟩
  · refine Advert.direct fit clear ?_
    rw [cart_y]; exact z.high.gaps_floorWide.1.le.trans y
  · obtain ⟨save,cp,due⟩ := sale _ hc.live d
    refine Advert.clearance fit ?_ ?_ ok
      (d := hsumOn z.primes (fun p => save p)) ?_ ?_
    · rw [cart_s,cart_y]; exact hc.live.lt.le.trans y
    · rw [cart_s]; exact d
    · exact discount118 _ save (fun p hp=>cart_coupon hc ha hp (cp p hp))
    · rwa [cart_s]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB119
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq Square
open Growth.Grow renaming of_abs_le→ ga9,trans_much→ gt9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open Lift renaming plot_map₂→lp2
open NSA.Transfer.Prog renaming models_push→mpu
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→ Gm,AlmostLE→ Gl,AlmostEq→ Geq9
namespace EllipticRank.Casting
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Reservations
section
namespace Advert
variable {z:Playhouse}(f:Advert z)
structure Keeps (v:View) (k:z.Ticket) (e h:(fixed Real)):Prop where
 stamp:f.Print k
 rate:(Gl v.level.v e ((z.showing v).rate ((z.showing v).mask k)))
 cost:(Gl v.level.v ((z.showing v).cost ((z.showing v).mask k)) h)
variable [PrismAPI] [z.OffBook]
def look(e h:(fixed Real)):z.Ticket:=f.index e h z.opened
set_option maxHeartbeats 1350000 in
theorem Stock.keeps{f:Advert z} {e h}(s:f.Stock e h)(v:View):f.Keeps v (f.look e h) e h:=by
 let k:=f.look e h
 have both:z.rate k≤ (z.showing v).rate ((z.showing v).mask k)+z.fader⁻¹∧ (z.showing v).cost ((z.showing v).mask k)≤z.fee k+z.fader⁻¹:=by
   obtain⟨j,x,hx⟩:=er9 z.p
   have ht:Rep j z.Tickets (fun i=>(x i).U):=mHR hx (fun P=>P.U)
   obtain⟨r,y,hy⟩:=ht.exists_rep k
   have hp:=hx.reidx r
   have hu:=pHR (fun P:Production=>P.U) (I:=z.Tickets) rfl hp hy
   have env:=mpu Unit (fun _=>Production) (fixed Production) _ z.p _ _ Transfer.Prog.models_empty hp
   have em:=mpu _ (fun t=>t.2.U) z.Tickets _ k _ _ env hy
   have hm:Rep r.stage ((z.showing v).mask k) (fun i=>(.mask (some (y i)):(x (r i)).script.Mark)):=
     Transfer.Prog.rep_read _ _ _ _ _ _ _ em
   have hn:=mpu _ (fun t=>t.2.script.Mark) (z.showing v).Mark _ ((z.showing v).mask k) _ _ env hm
   have ar:Rep r.stage ((z.showing v).rate ((z.showing v).mask k))
     (fun i=>(x (r i)).frame.rate (.key (.mark (.mask (some (y i)))))):=by
     dsimp only [Performance.rate,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
     exact Transfer.Prog.rep_read (Σ t:(Σ _:Unit,Production),t.2.script.Mark) (fun _=>ℝ)
       (fun t=>t.1.2.frame.rate (.key (.mark t.2))) _ (fixed ℝ) _
       (fun i=>⟨⟨(),x (r i)⟩,.mask (some (y i))⟩) hn
   have ac:Rep r.stage ((z.showing v).cost ((z.showing v).mask k))
     (fun i=>(x (r i)).frame.cost (.key (.mark (.mask (some (y i)))))):=by
     dsimp only [Performance.cost,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
     exact Transfer.Prog.rep_read (Σ t:(Σ _:Unit,Production),t.2.script.Mark) (fun _=>ℝ)
       (fun t=>t.1.2.frame.cost (.key (.mark t.2))) _ (fixed ℝ) _
       (fun i=>⟨⟨(),x (r i)⟩,.mask (some (y i))⟩) hn
   have hd:=pii (mHR hp (fun P=>(P.N:ℝ)))
   constructor
   · apply (ple (mHR hu (fun q=>(q.1.item q.2).e))
       (pa ar hd)).mpr
     exact Filter.Eventually.of_forall fun i=>(x (r i)).cast.quality.mask_rate (y i)
   · apply (ple ac
       (pa (mHR hu (fun q=>(q.1.item q.2).h)) hd)).mpr
     exact Filter.Eventually.of_forall fun i=>(x (r i)).cast.quality.mask_cost (y i)
 obtain⟨a,b⟩:=both
 obtain⟨_,p,l,r⟩:=s
 change AlmostLE Ceiling.v e (z.rate k) at l
 change AlmostLE Ceiling.v (z.fee k) h at r
 have t:Ceiling.Tiny z.fader⁻¹:=by
   rw[z.fader_eq]
   intro g
   have pos:=zero_lt_two.trans_le (Ej_two_le 75)
   apply Ej_gap (by decide:50<75)
   apply Grow.change _ (EjS_cmp 50).1
   simpa only [one_mul,inv_mul_cancel₀ pos.ne'] using Grow.mul g (Grow.refl (Ej 75))
 have dec (x:fixed Real):AlmostLE Ceiling.v (x+z.fader⁻¹) x:=by
   apply AlmostEq.le
   change Ceiling.Tiny (x+z.fader⁻¹-x)
   rw[add_sub_cancel_left]
   exact t
 have down {x y} (h:AlmostLE Ceiling.v x y):AlmostLE v.level.v x y:=Scale.Tiny.mono (G:=Ceiling) h v.range.2
 refine⟨p,?_,?_⟩
 · exact down (AlmostLE.trans l (AlmostLE.trans (AlmostLE.of_le a) (dec _)))
 · exact down (AlmostLE.trans (AlmostLE.of_le b) (AlmostLE.trans (dec _) r))
end Advert
namespace Playhouse
variable (z:Playhouse) [PrismAPI] [z.OffBook]
def cubeKey(x:(fixed Real)):z.Ticket:=(z.cube x).look x 0
def cardKey(s:Slot)(x y:(fixed Real))(A:z.Col):z.Ticket:=let f:=z.card s x y A
 f.look (x+y-s.mu) (f.fare z.tab)
def cartKey(c:Quote)(a:z.high.Cart):z.Ticket:=(z.cart c a).look (z.cart c a).earn (z.high.cashBound c)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
omit [PrismAPI] [z.OffBook]
lemma type9.{u,v}{J:NSA.ShelfModel.Stage}{Γ:Type u}{A:Γ→Type v}{e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ}{T:Sample→Type v}
  (t:Models J e s)(eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
set_option maxHeartbeats 1200000 in
private lemma colEq9:z.Col=mapH z.p (fun P=>P.Col):=by
 obtain⟨j,a,ha⟩:=er9 z.p
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=mHR ha (fun P:Production=>P.toScenery)
 have hk:Rep j z.high.k (fun i=>(a i).toStationField):=by
   change Rep j (snapshot (sceneOf z.p)).k _
   have t:=Lift.rep_map Scenery.toStationField hs
   rw[Lift.map_eq] at t
   exact t
 have hl:Rep j z.high.L (fun i=>(a i).L):=by
   change Rep j (snapshot (sceneOf z.p)).L _
   exact rep_readType _ _ _ _ (mpu PUnit.{1} (fun _=>Scenery) _ _ _ _ _ models_empty hs)
 have hc:Rep j z.high.branch (fun i=>(a i).Col):=by
   apply type9
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,hk,hl,rep_readType]
   · rfl
 exact pi9 (hc.trans (mHR ha (fun P=>P.Col)).symm)
set_option maxHeartbeats 1000000 in
private lemma b73{J:Probe}{s:J→Slot}{x y:J→fixed Real}
  {a:J→z.Col}(hs:Plot s)(hx:Plot x)(hy:Plot y)(ha:Plot a):
  Plot (fun i=>z.card (s i) (x i) (y i) (a i)):=by
 let t:=fun i=>zh9 (zh9 (zh9 z.p (s i)) (x i)) (y i)
 have ht:Plot t:=pz9 (pz9 (pz9 (legal_auto z.p J) hs) hx) hy
 have ei: ∀i,z.Col=mapH (t i) (fun q=>q.1.1.1.Col):=fun i=>
  z.colEq9.trans (((mf9 (zh9 (zh9 z.p (s i)) (x i)) (y i) (fun q=>q.1.1.Col)).trans
   ((mf9 (zh9 z.p (s i)) (x i) (fun q=>q.1.Col)).trans (mf9 z.p (s i) (fun P=>P.Col)))).symm)
 let v:=fun i=>pairH (t i) (fun q=>q.1.1.1.Col) (a i) (ei i)
 have hv:Plot v:=pp9 (F:=fun q=>q.1.1.1.Col) (s:=t) (e:=ei) ht ha
 have ew: ∀i,z.Adverts=mapH (v i) (fun q=>Flyer q.1.1.1.1.toScenery):=by
  intro i
  symm
  refine (mp9 (t i) (fun q=>q.1.1.1.Col) (a i) (ei i) (fun q=>Flyer q.1.1.1.toScenery)).trans ?_
  exact (mf9 (zh9 (zh9 z.p (s i)) (x i)) (y i) (fun q=>Flyer q.1.1.toScenery)).trans
   ((mf9 (zh9 z.p (s i)) (x i) (fun q=>Flyer q.1.toScenery)).trans (mf9 z.p (s i) (fun P=>Flyer P.toScenery)))
 exact pr9 (s:=v) (F:=fun q=>Flyer q.1.1.1.1.toScenery)
  (f:=fun q=>Flyer.single q.1.1.1.1.toScenery q.1.1.1.2 q.1.1.2 q.1.2 q.2) (e:=ew) hv
end
private lemma b75{J:Probe}{f:J→Advert z}{x y:J→fixed Real}
  (hf:Plot f)(hx:Plot x)(hy:Plot y):
  Plot (fun i=>(f i).look (x i) (y i)):=by
 have ho:mapH z.p (fun P=>Nonempty P.U)=std True:=(std_truth _).symm.trans (congrArg std (eq_true z.opened))
 let t:=cutH z.p (fun P=>Nonempty P.U) ho
 have ef:z.Adverts=mapH t (fun q=>Flyer q.1.toScenery):=(mc9 _ _ ho (fun P=>Flyer P.toScenery)).symm
 let u:=fun i=>pairH t (fun q=>Flyer q.1.toScenery) (f i) ef
 have hu:Plot u:=pp9 (s:=fun _=>t) (F:=fun q=>Flyer q.1.toScenery)
  (e:=fun _=>ef) (legal_auto t J) hf
 let v:=fun i=>zh9 (zh9 (u i) (x i)) (y i)
 have hv:Plot v:=pz9 (pz9 hu hx) hy
 have ew: ∀i,z.Tickets=mapH (v i) (fun q=>q.1.1.1.1.U):=by
  intro i
  symm
  refine (mf9 (zh9 (u i) (x i)) (y i) (fun q=>q.1.1.1.U)).trans ?_
  refine (mf9 (u i) (x i) (fun q=>q.1.1.U)).trans ?_
  exact (mp9 t (fun q=>Flyer q.1.toScenery) (f i) ef (fun q=>q.1.U)).trans (mc9 _ _ ho (fun P=>P.U))
 exact pr9 (s:=v) (F:=fun q=>q.1.1.1.1.U)
  (f:=fun q=>letI:=q.1.1.1.2; q.1.1.1.1.index q.1.1.2 q.1.2 q.2) (e:=ew) hv
theorem legal_cubeKey:Legal z.cubeKey:=legal_fun fun J _ hx=>z.b75
  (z.b73 (legal_auto (default:Slot) J) hx (legal_auto (0:fixed Real) J)
   (legal_auto (0:z.Col) J)) hx (legal_auto (0:fixed Real) J)
section
omit [PrismAPI] [z.OffBook]
private lemma cost9{J:Probe}{s:J→Slot}(h:Plot s):Plot (fun i=>(s i).nu)∧Plot (fun i=>(s i).self)∧Plot (fun i=>(s i).mu):=by
 have ht:=Lift.plot_map Stamp.t h
 have hb:=Lift.plot_map Stamp.toBand h
 have he:=Lift.plot_map Band.ell hb
 have hn:Plot (fun i=>(s i).nu):=lp2 (fun x y:ℝ=>x*y) ht
   (lp2 (fun x y:ℝ=>x-y)
    (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.a hb))
    (Lift.plot_map (fun x:ℝ=>x⁻¹) (Lift.plot_map Band.b hb)))
 refine⟨hn,?_,lp2 (fun x y:ℝ=>x*y) ht he⟩
 exact lp2 (fun x y:ℝ=>x*y) (lp2 (fun x y:ℝ=>x*y) ht hn)
  (Lift.plot_map Real.log (lp2 (fun x y:ℝ=>x/y) (legal_auto (2:fixed Real) J) he))
private lemma rates9{J:Probe}(t c d:fixed Real){s:J→Slot}{x y a:J→fixed Real}
  (hs:Plot s)(hx:Plot x)(hy:Plot y)(hf:Plot a):
  Plot (fun i=>t*(s i).nu+c*(s i).self+(s i).t*(s i).nu*(a i*d))∧
   Plot (fun i=>x i+y i-(s i).mu)∧Plot (fun i=>y i*(s i).nu+c*(s i).self):=by
 obtain⟨hn,hc,hm⟩:=cost9 hs
 have hcc:=lp2 (fun x y:ℝ=>x*y) (legal_auto c J) hc
 refine⟨?_,lp2 (fun x y:ℝ=>x-y) (lp2 (fun x y:ℝ=>x+y) hx hy) hm,
  lp2 (fun x y:ℝ=>x+y) (lp2 (fun x y:ℝ=>x*y) hy hn) hcc⟩
 exact lp2 (fun x y:ℝ=>x+y)
  (lp2 (fun x y:ℝ=>x+y)
   (lp2 (fun x y:ℝ=>x*y) (legal_auto t J) hn) hcc)
  (lp2 (fun x y:ℝ=>x*y)
   (lp2 (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t hs) hn)
   (lp2 (fun x y:ℝ=>x*y) hf (legal_auto d J)))
private lemma view9{J:Probe}{f:J→Advert z}(h:Plot f){B:Type}
  (g:(Σ P:Production,Flyer P.toScenery)→B):
  Plot (fun i=>mapH (pairH z.p (fun P=>Flyer P.toScenery) (f i) rfl) g):=by
 let v:=fun i=>pairH z.p (fun P=>Flyer P.toScenery) (f i) rfl
 have hv:Plot v:=pp9 (s:=fun _=>z.p) (F:=fun P=>Flyer P.toScenery)
  (e:=fun _=>rfl) (legal_auto z.p J) h
 exact Lift.plot_map (x:=v) g hv
private lemma stamp9{J:Probe}{f:J→Advert z}(h:Plot f):Plot (fun i=>(f i).s):=z.view9 h (fun q=>q.2.s)
private lemma take9{J:Probe}{f:J→Advert z}(h:Plot f):Plot (fun i=>(f i).y):=z.view9 h (fun q=>q.2.y)
private lemma sum9{J:Probe}{f:J→Advert z}(h:Plot f):Plot (fun i=>(f i).total):=z.view9 h (fun q=> ∑ j,q.2.x j)
private lemma b67{J:Probe}{f:J→Advert z}(h:Plot f):Plot (fun i=>(f i).factor):=z.view9 h (fun q=>Sharp.discFactor (q.2.s.m q.1.n))
set_option maxHeartbeats 265000 in
private lemma fees9{J:Probe}{f:J→Advert z}(h:Plot f):Plot (fun i=>(f i).fare z.tab)∧Plot (fun i=>(f i).earn)∧
   Plot (fun i=>(f i).cash):=by
 exact rates9 z.tab z.coeff (z.k.rd/2) (z.stamp9 h) (z.sum9 h) (z.take9 h) (z.b67 h)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
end
theorem legal_cardKey:Legal z.cardKey:=by
 refine legal_fun fun I s hs=>plot_fun fun J r x hx=>plot_fun fun K u y hy=>
  plot_fun fun L v a ha=> ?_
 have hs' :=((hs.reindex r).reindex u).reindex v
 have hx' :=(hx.reindex u).reindex v
 have hy' :=hy.reindex v
 have h:=z.b73 hs' hx' hy' ha
 exact z.b75 h
  (lp2 (fun x y:ℝ=>x-y) (lp2 (fun x y:ℝ=>x+y) hx' hy')
   (cost9 hs').2.2) (z.fees9 h).1
omit [PrismAPI] [z.OffBook] in
private lemma b41:NSA.Arr z.Pod Quota=mapH (zh9 z.p (EjN 14)) (fun q=>q.1.Pad→Fin q.2)∧
   z.high.Cart=mapH (zh9 z.p (EjN 14)) (fun q=>Fin q.2→q.1.Col):=by
 obtain⟨j,a,b,h,k⟩:=pair_rep_hy z.p (EjN 14)
 have m:=Lift.rep_map₂ Prod.mk h k
 have hn:Rep j Quota (fun i=>Fin (b i)):=by
   apply type9
   · solve_by_elim only [models_push,models_empty,k]
   · rfl
 have hc:Rep j z.high.branch (fun i=>(a i).Col):=show Rep j z.Col _ from z.colEq9.symm ▸ mHR h (fun P=>P.Col)
 exact⟨pi9 ((rep_arr (mHR h (fun P=>P.Pad)) hn).trans
   (mHR m (fun q=>q.1.Pad→Fin q.2)).symm),
   pi9 ((rep_arr hn hc).trans (mHR m (fun q=>Fin q.2→q.1.Col)).symm)⟩
omit [PrismAPI] [z.OffBook] in
set_option maxHeartbeats 1200000 in
private lemma b74{J:Probe}{c:J→Quote}{a:J→z.high.Cart}
  (hc:Plot c)(ha:Plot a):Plot (fun i=>z.cart (c i) (a i)):=by
 let X:=fun i=>iconst z.Pod (c i).x
 let A:=fun i=>icomp (a i) z.ticketNo
 have hx:Plot X:=by
  unfold X iconst
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) (Lift.plot_map QuoteData.x hc))
 have ha':Plot A:=by
  unfold A icomp
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J) ha) (legal_auto z.ticketNo J))
 have ex: NSA.Arr z.Pod (fixed ℝ)=mapH z.p (fun P=>P.Pad→ℝ):=by
  obtain ⟨j,b,p⟩:=er9 z.p
  exact pi9 ((rep_arr (mHR p (fun P=>P.Pad)) (rep_std j ℝ)).trans (mHR p (fun P=>P.Pad→ℝ)).symm)
 have ea: NSA.Arr z.Pod z.Col=mapH z.p (fun P=>P.toScenery.Cols):=by
  obtain ⟨j,b,p⟩:=er9 z.p
  have g:Rep j z.Col (fun i=>(b i).Col):=z.colEq9.symm ▸ mHR p (fun P=>P.Col)
  exact pi9 ((rep_arr (mHR p (fun P=>P.Pad)) g).trans (mHR p (fun P=>P.toScenery.Cols)).symm)
 let t:=fun i=>pairH z.p (fun P=>P.Pad→ℝ) (X i) ex
 have ht:Plot t:=pp9 (s:=fun _=>z.p) (F:=fun P=>P.Pad→ℝ) (x:=X) (e:=fun _=>ex) (legal_auto _ J) hx
 let v:=fun i=>zh9 (zh9 (t i) (c i).y) (c i).s
 have hv:Plot v:=pz9 (pz9 ht (Lift.plot_map QuoteData.y hc)) (Lift.plot_map QuoteData.s hc)
 have m (i:J) {B:Type 1} (g:Production→B):mapH (v i) (fun q=>g q.1.1.1)=mapH z.p g:=
  (mf9 (zh9 (t i) (c i).y) (c i).s (fun q=>g q.1.1)).trans
   ((mf9 (t i) (c i).y (fun q=>g q.1)).trans (mp9 z.p (fun P=>P.Pad→ℝ) (X i) ex g))
 have ev:∀i,NSA.Arr z.Pod z.Col=mapH (v i) (fun q=>q.1.1.1.toScenery.Cols):=
  fun i=>ea.trans (m i (fun P=>P.toScenery.Cols)).symm
 let w:=fun i=>pairH (v i) (fun q=>q.1.1.1.toScenery.Cols) (A i) (ev i)
 have hw:Plot w:=pp9 (s:=v) (F:=fun q=>q.1.1.1.toScenery.Cols) (x:=A) (e:=ev) hv ha'
 have ew:∀i,z.Adverts=mapH (w i) (fun q=>Flyer q.1.1.1.1.toScenery):=fun i=>
  ((mp9 (v i) (fun q=>q.1.1.1.toScenery.Cols) (A i) (ev i) (fun q=>Flyer q.1.1.1.toScenery)).trans
   (m i (fun P=>Flyer P.toScenery))).symm
 exact pr9 (s:=w) (F:=fun q=>Flyer q.1.1.1.1.toScenery)
  (f:=fun q=>⟨q.1.1.1.2,q.1.1.2,q.1.2,q.2⟩) (e:=ew) hw
theorem legal_cartKey:Legal z.cartKey:=by
 refine legal_fun fun _ c hc=>plot_fun fun J r a ha=> ?_
 have h:=z.b74 (hc.reindex r) ha
 have cost:=(z.fees9 h).2.2
 simp only[cart_cash] at cost
 exact z.b75 h (z.fees9 h).2.1 cost
theorem cube_keeps(v:View) {x}(hx:z.Size x):(z.cube x).Keeps v (z.cubeKey x) x 0:=
 (z.cube_stock hx).keeps v
theorem card_keeps(v:View) {s x y A}(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)
  (hA:z.Handy A):
  (z.card s x y A).Keeps v (z.cardKey s x y A)
   (x+y-s.mu) ((z.card s x y A).fare z.tab):=
 (z.card_stock hs hx hy hA).keeps v
theorem cart_keeps(sale:z.NilSale)(v:View)
  {c a}(hc:(z.raw v).Client c)(ha:(z.raw v).Filled c a):
  (z.cart c a).Keeps v (z.cartKey c a) (z.cart c a).earn (z.high.cashBound c):=
 (cart_stock sale hc ha).keeps v
end Playhouse
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits
section
namespace Playhouse
variable (z:Playhouse) [z.OffBook]
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private lemma pow9{j:ShelfModel.Stage}{x:fixed ℝ}{a:Sample→ℝ}(h:Rep j x a)(k:ℕ):Rep j (x^k) (fun i=>a i^k):=by
 induction k with
 | zero=>simpa only [pow_zero] using! rep_std j (1:ℝ)
 | succ k ih=>simpa only [pow_succ] using pm ih h
lemma read9.{u,v}{J:ShelfModel.Stage}{Γ:Type u}{A:Γ→Type v}{f: ∀t,A t}
  {e:Prog.Env Γ}{I:NSA.Obj.{v}}{s:Sample→Γ}{T:Sample→Type v}{y: ∀i,T i}
  (t:Models J e s)(ti:Rep J I (fun i=>A (s i)))
  (eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (Prog.read Γ A f e I (Prog.fits _ _ _ _ _ _ t ti)) y:=
 (rep_read _ _ _ _ _ _ _ t).trans eq
omit [z.OffBook] in
set_option maxHeartbeats 380000 in
private lemma kit9{j:ShelfModel.Stage}{x:Sample→Production}
   (h:Rep j z.p x):Rep j z.high.overhead (fun i=>(x i).kit.surcharge):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(x i).toScenery):=mHR h (fun t=>t.toScenery)
 have k:=Lift.rep_map Scenery.toStationField hs
 rw[Lift.map_eq] at k
 have d:Rep j (snapshot (sceneOf z.p)).kit (fun i=>(x i).kit):=by
   apply read9
   · exact mpu _ _ _ _ _ _ _ models_empty hs
   · exact NF.rep_kits k
   · rfl
 apply read9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ models_empty k) d
 · exact rep_std _ ℝ
 · rfl
set_option maxHeartbeats 430000 in
lemma curtain:(Truth (mapH (z.p) (fun P=>P.Curtained))):=by
 have a:z.high.overhead≤z.fader:=by
  rw[z.fader_eq]
  by_contra! q
  apply Ej_gap (by decide:50<75)
  apply Grow.change _ (EjS_cmp 50).1
  refine Grow.trans (ga9 ?_) z.upper.2.2.2
  rw[abs_of_pos (zero_lt_two.trans_le (Ej_two_le 75))]
  exact q.le.trans (le_abs_self _)
 have b:=z.fold_covers
 have c:=z.trim_covers.le
 obtain⟨j,x,h⟩:=er9 z.p
 have hs:Rep j (sceneOf z.p) (fun i=>(x i).toScenery):=mHR h (fun t=>t.toScenery)
 have n:=Lift.rep_map (fun t:Scenery=>t.dial.n) hs
 rw[Lift.map_eq] at n
 have m:=z.kit9 h
 have t:=mHR h (fun P=>P.tix)
 have r:=mHR h (fun P=>(P.N:ℝ))
 have e:=(ple m r).mp a
 have f:=(ple (pa t (pow9 r 10))
  (pm (Lift.rep_map (fun i:ℕ=>(i:ℝ)) n) (mHR h (fun P=>P.fold)))).mp b
 have g:=(ple (pa t (pow9 (mHR h (fun P=>P.dial.s)) 5)) (mHR h (fun P=>P.trim))).mp c
 apply (rep_truth (mHR h (fun P=>P.Curtained))).mpr
 filter_upwards [e,f,g] with i u v w
 exact⟨u,v,w⟩
lemma master_mem:z.master≤z.fader:=by
 rw[z.fader_eq]
 apply le_trans _ (Ej_trigger 75).1
 rw[Ej_zero]
 by_contra! q
 apply Q_gap (by decide:300000000<510000000)
 apply Grow.change _ (QS_cmp _).1
 refine Grow.trans (ga9 ?_) (z.upper.2.1.pow 2)
 rw[abs_of_pos (Q_pos _)]
 exact q.le.trans (le_abs_self _)
end Playhouse
variable [PrismAPI] [Spectrum.WAPI]
namespace Advert
variable {z:Playhouse} [z.OffBook] {v:View}
 {f:Advert z}{k:z.Ticket}{e h:(fixed Real)}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
set_option maxHeartbeats 4000000 in
theorem Keeps.sharp(s:f.Keeps v k e h)(fit:f.Fit)
   (y:f.y≤f.s.mu)(l:f.total≤e):
   (z.showing v).Sharp k:=by
 refine⟨f.total+hcard z.Pod*(2/(z.n:(fixed Real)))+1/z.n,?_,?_⟩
 · have t:=fit.span.2.2.1.trans z.master_mem
   have nn j:=(fit.range j).1
   obtain⟨j,a,ha⟩:=er9 z.p
   obtain⟨r,F,hf⟩:=(mHR ha (fun P=>Flyer P.toScenery)).exists_rep f
   obtain⟨m,K,hk⟩:=((mHR ha (fun P=>P.U)).reidx r).exists_rep k
   have h:=(ha.reidx r).reidx m
   have d:=pHR (fun P:Production=>Flyer P.toScenery) (I:=z.Adverts) (x:=f) rfl h (hf.reidx m)
   have u:=pHR (fun P:Production=>P.U) (I:=z.Tickets) (x:=k) rfl h hk
   have w:=pHR (s:=pairH z.p (fun P=>Flyer P.toScenery) f rfl) (fun q=>q.1.U) (I:=z.Tickets) (x:=k)
     (mp9 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.U)).symm d hk
   have c:=(rep_truth (mHR h (fun P=>P.Curtained))).mp z.curtain
   have b:=(rep_truth (mHR h (fun P=>Score P.theater.P P.K0))).mp z.score
   have p:=(rep_truth (mHR w (fun q=>q.1.2.Print (q.1.1.item q.2).sku q.1.1.tix))).mp s.stamp
   have hs:=mHR d (fun q=>q.2.s)
   have ht:=Lift.rep_map Stamp.t hs
   have lt:=(ple ht (mHR h (fun P=>(P.N:ℝ)))).mp t
   have ly:=(ple (mHR d (fun q=>q.2.y))
     (pm ht (Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand hs)))).mp y
   have q:=mHR h (fun P=>P.Pad)
   have hx:=rHR (s:=pairH z.p (fun P=>Flyer P.toScenery) f rfl)
     (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x) (I:=NSA.Arr z.Pod (fixed ℝ))
     (pi9 ((rep_arr q (rep_std m.stage ℝ)).trans (mHR d (fun q=>q.1.Pad→ℝ)).symm)) d
   have ln:=(tr_all z.Pod _ (fun i=>0≤f.x i) (fun i j=>0≤ (F (m i)).x j) q (by
     intro i l y hi
     exact ple (rep_std l.stage (0:ℝ)) (rep_ieval (q.reidx l) (rep_std l.stage ℝ) (hx.reidx l) hi))).mp nn
   have n:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHR h (fun P=>P.toScenery))
   rw[Lift.map_eq] at n
   have nc:=Lift.rep_map (fun i:ℕ=>(i:ℝ)) n
   have pc:=Lift.rep_map (fun i:ℕ=>(i:ℝ)) (rep_hcard q)
   have br:=pa (pa (mHR d (fun q=> ∑ j,q.2.x j)) (pm pc (pd (rep_std m.stage (2:ℝ)) nc))) (pd (rep_std m.stage (1:ℝ)) nc)
   have ep:=mpu Unit (fun _=>Production) (fixed Production) _ z.p _ _ models_empty h
   have ek:=mpu _ (fun t=>t.2.U) z.Tickets _ k _ _ ep hk
   apply (tr_readProp _ _ _ _ (mpu _ (fun _=>ℝ) (fixed ℝ) _ _ _ _ ek br)).mpr
   filter_upwards [c,b,p,lt,ly,ln] with i hc hb hp ht hy hn
   letI:=hb.laws
   have ep (x:Production):Nat.card x.Pad=x.pad:=Nat.card_fin _
   rw[ep]
   exact fun _ key=>(Flyer.release hc hp key).peak hc ht hy hn
 · refine AlmostLE.trans (AlmostEq.le ?_) ((AlmostLE.of_le l).trans s.rate)
   have ti:(EjS 50).Tiny ((z.n:fixed ℝ)⁻¹):=by
     rw[z.facts.2.1]
     intro g
     apply (Ej_trigger 50).2.2
     apply Grow.change _ (EjS_cmp 50).1
     refine Grow.trans (ga9 ?_) (show Grow (EjS 50).v (Q 1000000000) 1 from ?_)
     · rw[abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
       exact Q_strictMono.monotone (by decide)
     · simpa only [one_mul,inv_mul_cancel₀ (Q_pos _).ne'] using Grow.mul g (Grow.refl (Q 1000000000))
   have i:=ti.mono v.range.2
   have m:v.level.Mod 2:=by simpa only [one_add_one_eq_two] using (v.level.mod_one.add v.level.mod_one)
   change v.level.Tiny (_-f.total)
   rw[add_assoc,add_sub_cancel_left,one_div,div_eq_mul_inv,mul_comm (2:fixed ℝ),mul_comm (hcard z.Pod:fixed ℝ)]
   exact ((i.mul_mod m).mul_mod (z.pod_small v).2).add i
end Advert
namespace Playhouse
variable (z:Playhouse) [z.OffBook] (v:View)
omit [PrismAPI] [Spectrum.WAPI] [z.OffBook] in
lemma size_mu{s}(h:z.Spot s):z.Size s.mu:= ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.1⟩
theorem cube_sharp{x}(hx:z.Size x):(z.showing v).Sharp (z.cubeKey x):=by
 refine (z.cube_keeps v hx).sharp (z.cube_fit hx) ?_ ?_
 · rw[cube,card_y]; exact Slot.mu_pos _ |>.le
 · rw[cube,card_total]
theorem card_sharp{s x A}(hs:z.Spot s)(hx:z.Size x)(hA:z.Handy A):(z.showing v).Sharp (z.cardKey s x s.mu A):=by
 refine (z.card_keeps v hs hx (z.size_mu hs) hA).sharp
   (z.card_fit hs hx (z.size_mu hs) hA) ?_ ?_
 · rw[card_y,card_s]
 · rw[card_total,add_sub_cancel_right]
end Playhouse
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Span
section
open Gate Gems FQ HX
namespace Run
variable (z:Run) [PrismAPI] [z.toPlayhouse.OffBook]
def axis(x:(fixed Real)):z.C.Zone z.String:=(z.cable (z.cubeKey x)).image z.pull
theorem legal_axis:Legal z.axis:=legal_fun fun J _ hx=>
  Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J)
   (legal_auto z.Sock J)) (legal_auto z.String J))
   (z.legal_cable.map (z.legal_cubeKey.map hx))) (legal_auto z.pull J)
abbrev liner:Liner true z.base where
 v x:=z.axis (min z.bar (max 0 x))
 legal_v:=
  legal_fun fun J _ hx=>z.legal_axis.map
   (lp2 (fun x y:ℝ=>min x y) (legal_auto z.bar J)
    (lp2 (fun x y:ℝ=>max x y) (legal_auto (0:fixed Real) J) hx))
 den:= ⊥
 le _:=bot_le
abbrev sheets:Sheets true:=⟨z.base,z.liner⟩
lemma axis_strip{x}(h:z.cfg.Strip x):z.sheets.v x=z.axis x:=by
 change z.axis (min z.bar (max 0 x))=_
 rw[max_eq_right h.1,min_eq_right (show x≤z.bar from h.2)]
lemma axis_width{x}(h:z.cfg.Width x):z.sheets.v x=z.axis x:=z.axis_strip h.strip
class Starry:Prop where
 dims {x}:z.Size x→(z.axis x).dim=z.base.unit*z.G.res x
 widen {x y}:z.Size x→z.Size y→(Gl z.G.v x y)→z.axis x≤z.axis y
 sheath {k} {f:Advert z.toPlayhouse}:
  f.Fit→f.Print k→ ∀a,(z.cable k).image (z.spool a)≤z.axis (f.width a)
export Starry (dims widen sheath)
abbrev plates(p:Printing z.sheets):Plates true:=⟨z.sheets,p⟩
def Span:=z.Starry∧
 (∃a:ScopeLaw (t:=z.sheets) z.motor,Canopy a.action StageSize.rolls)∧
 ∃p:Printing z.sheets,SectionPage (z.plates p)
end Run
end
end EllipticRank.Casting
namespace EllipticRank.Casting
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Backrow
section
open Gate Gems FQ
open HX
namespace Run
variable (z:Run)
structure Bench where
 R:z.feed.sig.Wire
 x:z.Pool R
 play:z.Feed x
 a:z.C.Pin ⊤ R
 mem:((z.rc x).contains (a))
namespace Bench
variable {z}(b:z.Bench){S T:z.feed.sig.Wire}
open Filter
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma bk9.{u,v}{A:Type u}{s:Hy A}{F:A→Type v}{I:NSA.Obj.{v}}{x:I}
  {e:I=mapH s F}{j:ShelfModel.Stage}{a:Sample→Sigma F}(h:Rep j (pairH s F x e) a):
  Rep j s (fun i=>(a i).1)∧Rep j x (fun i=>(a i).2):=by
 obtain⟨u,k,c,hc,hx⟩:=(px9 s F x e).choose_spec
 refine⟨u ▸ mHR h Sigma.fst,hx.trans ?_⟩
 change GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g k c)= GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2) (GermKit.g j a)
 rw[←rep_hy.mp hc,←rep_hy.mp h]
 rfl
lemma shap9(z:Run):z.feed.shapes=mapH z.p (fun P=>P.Shape):=by
 obtain⟨j,a,h⟩:=er9 z.p
 have g:Rep j z.feed.f (fun i=>(a i).frame):=mHR h (fun P=>P.frame)
 have t:Rep j z.feed.shapes (fun i=>(a i).Shape):=by
   apply Playhouse.type9
   · solve_by_elim only [models_push,models_empty,g]
   · rfl
 exact pi9 (t.trans (mHR h (fun P=>P.Shape)).symm)
abbrev sr9b:=pairH z.p (fun P=>P.Shape) b.R.val (shap9 z)
lemma or9:z.Pool b.R=mapH b.sr9b (fun q=>q.1.Ore q.2):=by
 obtain⟨j,a,h⟩:=er9 b.sr9b
 obtain⟨hp,hr⟩:=bk9 h
 have g:Rep j z.feed.f (fun i=>(a i).1.frame):=mHR hp (fun P=>P.frame)
 have t:Rep j (z.Pool b.R) (fun i=>(a i).1.Ore (a i).2):=by
   apply Playhouse.type9
   · solve_by_elim (maxDepth:=15) only [models_push,models_empty,g,hr]
   · rfl
 exact pi9 (t.trans (mHR h (fun q=>q.1.Ore q.2)).symm)
abbrev tab9:=pairH b.sr9b (fun q=>q.1.Ore q.2) b.x b.or9
def ZeroCue(f:z.Via b.R S):=z.C.act f b.a=0
def Desks:NSA.Obj:=tyH b.tab9 (fun q=>q.1.1.Row q.2)
abbrev rd9(d:b.Desks):=pairH b.tab9 (fun q=>q.1.1.Row q.2) d rfl
lemma ds9(d:b.Desks):z.feed.shapes=mapH (b.rd9 d) (fun q=>q.1.1.1.Shape):=by
 obtain⟨j,a,h⟩:=er9 (b.rd9 d)
 exact (shap9 z).trans (pi9 ((mHR (bk9 (bk9 (bk9 h).1).1).1 (fun P=>P.Shape)).trans
  (mHR h (fun q=>q.1.1.1.Shape)).symm))
abbrev bs9(d:b.Desks)(S:z.feed.sig.Wire):=pairH (b.rd9 d) (fun q=>q.1.1.1.Shape) S.val (b.ds9 d)
lemma via9{j:ShelfModel.Stage}{a:Sample→Production}{u v:∀i,(a i).Shape}
   (p:Rep j z.p a)(r:Rep j S.val u)(s:Rep j T.val v):
   Rep j (z.feed.Map S T) (fun i=>(u i).Hom (v i)):=by
 have g:Rep j z.feed.f (fun i=>(a i).frame):=mHR p (fun P=>P.frame)
 apply Playhouse.type9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ models_empty g) r) s
 · rfl
lemma va9(d:b.Desks)(S:z.feed.sig.Wire):z.feed.Map b.R S=mapH (b.bs9 d S) (fun q=>q.1.1.1.2.Hom q.2):=by
 obtain⟨j,a,h⟩:=er9 (b.bs9 d S)
 obtain⟨m,k⟩:=bk9 h
 obtain⟨p,r⟩:=bk9 (bk9 (bk9 m).1).1
 exact pi9 ((via9 p r k).trans (mHR h (fun q=>q.1.1.1.2.Hom q.2)).symm)
abbrev fs9(d:b.Desks)(f:z.Via b.R S):=pairH (b.bs9 d S) (fun q=>q.1.1.1.2.Hom q.2) f (b.va9 d S)
def Pass(d:b.Desks)(f:z.Via b.R S):Prop:=Truth (mapH (b.fs9 d f) (fun q=>q.1.1.1.1.1.StepsTo q.1.1.1.2 q.2 q.1.1.2))
def Off(d:b.Desks)(f:z.Via b.R S):Prop:=Truth (mapH (b.fs9 d f) (fun q=>q.1.1.2.Vanish (q.1.1.1.1.1.hear q.1.1.1.2 q.2)))
def Late(d:b.Desks):Prop:=
 ∃(S:z.feed.sig.Wire) (f:z.Via b.R S),b.ZeroCue f∧b.Pass d f
def samples(f:z.Via b.R S):Set b.Desks:= {d | b.Late d∧b.Off d f}
set_option maxHeartbeats 1900000 in
lemma off_comp(d)(f:z.Via b.R S)(g:z.Via S T)
   (h:b.Off d f):b.Off d (g.comp f):=by
 obtain⟨j,a,v⟩:=er9 (b.fs9 d f)
 obtain⟨u,hf⟩:=bk9 v
 obtain⟨w,hs⟩:=bk9 u
 obtain⟨p,r⟩:=bk9 (bk9 (bk9 w).1).1
 obtain⟨l,t,ht⟩:=((shap9 z).symm ▸ mHR p (fun P=>P.Shape):
   Rep j z.feed.shapes (fun i=>(a i).1.1.1.1.1.Shape)).exists_rep T.val
 obtain⟨m,o,hg⟩:=(via9 (p.reidx l) (hs.reidx l) ht).exists_rep g
 have i:=(p.reidx l).reidx m
 have k:=(r.reidx l).reidx m
 have y:=ht.reidx m
 have c:Rep m.stage (g.comp f) (fun i=>(o i).comp (a (l (m i))).2):=by
   have he:Rep m.stage z.feed.f (fun i=>(a (l (m i))).1.1.1.1.1.frame):=mHR i (fun P=>P.frame)
   apply Playhouse.read9
   · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _
       (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _
         models_empty he) k) ((hs.reidx l).reidx m)) y) hg) ((hf.reidx l).reidx m)
   · exact via9 i k y
   · rfl
 have t' :=pHR (s:=b.rd9 d) (fun q=>q.1.1.1.Shape) (b.ds9 d) ((w.reidx l).reidx m) y
 have z' :=pHR (s:=b.bs9 d T) (fun q=>q.1.1.1.2.Hom q.2) (b.va9 d T) t' c
 apply (rep_truth (mHR z' (fun q=>q.1.1.2.Vanish (q.1.1.1.1.1.hear q.1.1.1.2 q.2)))).mpr
 exact ((rep_truth (mHR ((v.reidx l).reidx m) (fun q=>q.1.1.2.Vanish (q.1.1.1.1.1.hear q.1.1.1.2 q.2)))).mp h).mono fun i t=>t.comp (fun a j=>o i (a j))
def rows:Filter b.Desks where
 sets:= {E | ∃(S:z.feed.sig.Wire) (f:z.Via b.R S),b.ZeroCue f∧b.samples f⊆ E}
 univ_sets:=⟨b.R,0,HX.act_zero_map _,Set.subset_univ _⟩
 sets_of_superset:=by
   rintro _ _ ⟨S,f,n,h⟩ t
   exact⟨S,f,n,h.trans t⟩
 inter_sets:=by
   rintro _ _ ⟨S,f,n,h⟩ ⟨T,g,m,k⟩
   let:=z.feed.sig.coherent
   refine⟨_,f.pair g,?_,?_⟩
   · unfold ZeroCue at *
     rw[HX.act_pair,n,m,Pin.pair_zero]
   · rintro d ⟨l,w⟩
     refine⟨h ⟨l,?_⟩,k ⟨l,?_⟩⟩
     · rw[←Knobs.Coherent.fst_pair f g]
       exact b.off_comp _ _ _ w
     · rw[←Knobs.Coherent.snd_pair f g]
       exact b.off_comp _ _ _ w
lemma late: ∀ᶠ d in b.rows,b.Late d:= ⟨b.R,0,HX.act_zero_map _,fun _ h=>h.1⟩
lemma off{f:z.Via b.R S}(n:b.ZeroCue f):
  ∀ᶠ d in b.rows,b.Off d f:=
 ⟨_,f,n,fun _ h=>h.2⟩
lemma carries{d}(l:b.Late d):Truth (mapH (b.rd9 d) (fun q=>q.1.1.1.Attends q.1.2 q.2)):=by
 obtain⟨S,f,_,p⟩:=l
 obtain⟨j,a,h⟩:=er9 (b.fs9 d f)
 apply (rep_truth (mHR (bk9 (bk9 h).1).1 (fun q=>q.1.1.1.Attends q.1.2 q.2))).mpr
 exact ((rep_truth (mHR h (fun q=>q.1.1.1.1.1.StepsTo q.1.1.1.2 q.2 q.1.1.2))).mp p).mono fun _ u=>u.attends
variable [z.toPlayhouse.OffBook]
set_option maxHeartbeats 1800000 in
instance:b.rows.NeBot:=by
 apply Filter.neBot_iff.mpr
 intro h
 have e: ∅ ∈b.rows:=by rw[h]; exact Filter.mem_bot
 obtain⟨S,f,n,s⟩:=e
 have: ∃d,b.Pass d f∧b.Off d f:=by
   obtain⟨j,a,v⟩:=er9 b.tab9
   obtain⟨p,r⟩:=bk9 (bk9 v).1
   obtain⟨l,u,hu⟩:=((shap9 z).symm ▸ mHR p (fun P=>P.Shape):
     Rep j z.feed.shapes (fun i=>(a i).1.1.Shape)).exists_rep S.val
   obtain⟨m,G,hg⟩:=(via9 (p.reidx l) (r.reidx l) hu).exists_rep f
   have q:=(v.reidx l).reidx m
   let A:=fun i=>a (l (m i))
   apply (tr_ex b.Desks _ (fun d=>b.Pass d f∧b.Off d f)
     (fun i d=>(A i).1.1.StepsTo (A i).2 (G i) d∧d.Vanish ((A i).1.1.hear (A i).2 (G i)))
     (mHR q (fun t=>t.1.1.Row t.2)) ?_).mpr
   · filter_upwards [(rep_truth (mHR ((p.reidx l).reidx m) (fun P=>Score P.theater.P P.K0))).mp z.score] with i w
     letI:=w.laws
     obtain⟨d,e⟩:=(A i).1.1.steps (A i).2 (G i)
     exact⟨d,e,e.off⟩
   intro d u y hd
   have k:=pHR (s:=b.tab9) (fun t=>t.1.1.Row t.2) (x:=d) rfl (q.reidx u) hd
   have j:=pHR (s:=b.rd9 d) (fun t=>t.1.1.1.Shape) (b.ds9 d) k ((hu.reidx m).reidx u)
   have e:=pHR (s:=b.bs9 d S) (fun t=>t.1.1.1.2.Hom t.2) (b.va9 d S) j (hg.reidx u)
   exact tr_and _ _ _ _ (rep_truth (mHR e (fun t=>t.1.1.1.1.1.StepsTo t.1.1.1.2 t.2 t.1.1.2)))
     (rep_truth (mHR e (fun t=>t.1.1.2.Vanish (t.1.1.1.1.1.hear t.1.1.1.2 t.2))))
 obtain⟨d,p,u⟩:=this
 exact s (a:=d) ⟨⟨S,f,n,p⟩,u⟩
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.BoxOffice
section
open Gate Gems FQ HX
namespace Run
variable (z:Run)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
theorem attach119.{u,v}{A:Type u}{s:Hy A}(F:A→Type v)
  {I:NSA.Obj.{v}}{x:I}{j:ShelfModel.Stage}{a:Sample→A}{b: ∀i,F (a i)}
  (h:Rep j s a)(k:Rep j x b):
  Rep j (pairH s F x (pi9 (k.type.trans (mHR h F).symm)))
   (fun i=>(⟨a i,b i⟩:Sigma F)):=
 pHR _ _ h k
theorem readBy119.{u,v}{A:Type u}{s:Hy A}{j:ShelfModel.Stage}
  {a:Sample→A}(h:Rep j s a)(F:A→Type v)(f: ∀a,F a)
  {I:NSA.Obj.{v}}(k:Rep j I (fun i=>F (a i))):
  Rep j (rh9 s F f (pi9 (k.trans (mHR h F).symm))) (fun i=>f (a i)):=
 rHR F f _ h
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter Bench
abbrev pa9:=pairH (pairH z.p (fun P=>P.Shape) z.String.val (shap9 z)) (fun q=>q.1.Panel q.2)
  (I:=mapH (pairH z.p (fun P=>P.Shape) z.String.val (shap9 z)) (fun q=>q.1.Panel q.2)) z.panel rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
lemma lineSums(k):z.feed.normOre (z.lot k)=z.strings*z.view.rate (z.view.mask k)∧
     z.feed.feeOre (z.lot k)=z.strings*z.view.cost (z.view.mask k):=by
 obtain⟨j,x,h⟩:=er9 z.pa9
 obtain⟨l,a,g⟩:=(mHR (bk9 (bk9 h).1).1 (fun P=>P.U)).exists_rep k
 have H:=h.reidx l
 have p:=(bk9 (bk9 H).1).1
 have env:=mpu Unit (fun _=>Production) (fixed Production) _ z.p _ _ Transfer.Prog.models_empty p
 have em:=mpu _ (fun t=>t.2.U) z.Tickets _ k _ _ env g
 have hm:Rep l.stage (z.view.mask k) (fun i=>(.mask (some (a i)):((x (l i)).1.1).script.Mark)):=
   Transfer.Prog.rep_read _ _ _ _ _ _ _ em
 have hn:=mpu _ (fun t=>t.2.script.Mark) z.view.Mark _ (z.view.mask k) _ _ env hm
 have ar:Rep l.stage (z.view.rate (z.view.mask k))
   (fun i=>((x (l i)).1.1).frame.rate (.key (.mark (.mask (some (a i)))))):=by
   dsimp only [Performance.rate,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
   exact Transfer.Prog.rep_read (Σ t:(Σ _:Unit,Production),t.2.script.Mark) (fun _=>ℝ)
     (fun t=>t.1.2.frame.rate (.key (.mark t.2))) _ (fixed ℝ) _
     (fun i=>⟨⟨(),(x (l i)).1.1⟩,.mask (some (a i))⟩) hn
 have ac:Rep l.stage (z.view.cost (z.view.mask k))
   (fun i=>((x (l i)).1.1).frame.cost (.key (.mark (.mask (some (a i)))))):=by
   dsimp only [Performance.cost,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
   exact Transfer.Prog.rep_read (Σ t:(Σ _:Unit,Production),t.2.script.Mark) (fun _=>ℝ)
     (fun t=>t.1.2.frame.cost (.key (.mark t.2))) _ (fixed ℝ) _
     (fun i=>⟨⟨(),(x (l i)).1.1⟩,.mask (some (a i))⟩) hn
 have m:=phnat (α:=ℝ) (rep_hcard (mHR H (fun t=>t.2.T)))
 have r:=pm m ar
 have c:=pm m ac
 have v:Rep l.stage z.feed.shapes (fun i=>(x (l i)).1.1.Shape):=(shap9 z) ▸ mHR p (fun P=>P.Shape)
 have s:=readBy119 H (fun t=>t.1.1.Shape) (fun t=>t.2.Sock) v
 have f:Rep l.stage z.feed.f (fun i=>(x (l i)).1.1.frame):=mHR p (fun t=>t.frame)
 have o:Rep l.stage (z.Pool z.Sock) (fun i=>(x (l i)).1.1.Ore (x (l i)).2.Sock):=by
   apply Playhouse.type9
   · solve_by_elim (maxDepth:=10) only [models_push,models_empty,f,s]
   · rfl
 have w:=readBy119 (attach119 (fun t=>t.1.1.U) H g) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) o
 have u:Rep l.stage (z.feed.normOre (z.lot k)) (fun i=>(x (l i)).1.1.frame.normOre ((x (l i)).2.lot (a i))):=by
   apply Playhouse.read9
   · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ models_empty f) s) w
   · exact rep_std _ ℝ
   · rfl
 have b:Rep l.stage (z.feed.feeOre (z.lot k)) (fun i=>(x (l i)).1.1.frame.feeOre ((x (l i)).2.lot (a i))):=by
   apply Playhouse.read9
   · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ models_empty f) s) w
   · exact rep_std _ ℝ
   · rfl
 refine⟨(u.eq_iff r).mpr ?_,(b.eq_iff c).mpr ?_⟩ <;> apply Eventually.of_forall <;> intro i <;>
   letI:=Fintype.ofFinite (x (l i)).2.T
 all_goals simp[Frame.normOre,Frame.feeOre,Production.Panel.lot,SlotList.total,SlotList.ofFamily,
   SlotList.wrap,Nat.card_eq_fintype_card]
 all_goals first | exact .inl rfl | rfl
variable {f:Advert z.toPlayhouse}{k:z.Ticket}{e fee:(fixed Real)}
lemma mul_strings{a b:(fixed Real)}(h:(Gl z.G.v a b)):(Gl z.G.v (z.strings*a) (z.strings*b)):=by
 exact AlmostLE.mul_left_nonneg h (zero_le_one.trans z.strings_spec.1) z.strings_spec.2.2
lemma le_dim_cable(keeps:f.Keeps z.v k e fee)(m:z.G.Mod e):z.base.unit*z.G.res e≤ (z.cable k).dim:=by
 have l:(Growth.AlmostEq z.G.v (z.strings*z.view.rate (z.view.mask k)) ((z.cable k).dim.val)):=by
  rw[←(z.lineSums k).1]; exact z.press.dim_ingot (z.lot_fine _)
 rw[z.unit,←Scale.res_mul z.strings_spec.2.2 m]
 exact Scale.R.le_iff.mpr (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (Scale.res_approx (z.strings_spec.2.2.mul m))))
  (AlmostLE.trans (z.mul_strings keeps.rate) (AlmostEq.le l)))
lemma fee_cable(keeps:f.Keeps z.v k e fee)(m:z.G.Mod fee):z.base.height (z.cable k)≤z.base.unit*z.G.res fee:=by
 have l:(Growth.AlmostLE z.G.v ((z.base.height (z.cable k)).val) (z.strings*z.view.cost (z.view.mask k))):=by
  rw[←(z.lineSums k).2]; exact z.press.ht_ingot (z.lot_fine _)
 rw[z.unit,←Scale.res_mul z.strings_spec.2.2 m]
 exact Scale.R.le_iff.mpr (AlmostLE.trans l (AlmostLE.trans (z.mul_strings keeps.cost)
  (AlmostEq.le (Scale.res_approx (z.strings_spec.2.2.mul m)))))
lemma size_mod{x}(h:z.Size x):z.G.Mod x:=by
 exact ((z.cfg.gaps.2.2.2.1.mono (z.cfg.gaps.2.2.2.2.1.trans z.cfg.gaps.2.2.2.2.2).le).pow 2).of_between h.1 h.2
variable [PrismAPI] [z.toPlayhouse.OffBook]
lemma le_dim_cube{x}(h:z.Size x):z.base.unit*z.G.res x≤ (z.cable (z.cubeKey x)).dim:=
 z.le_dim_cable (z.cube_keeps z.v h) (z.size_mod h)
lemma free_axis{x}(h:z.Size x):z.base.height (z.axis x)=0:=by
 have:z.base.G.Light z.base.primes:=z.cfg.g_small
 refine le_antisymm ((z.base.Q.ht_isWeight.image_le ..).trans ?_) (z.base.Q.ht_isWeight.nonneg _)
 simpa only [Scale.res_zero,mul_zero] using z.fee_cable (z.cube_keeps z.v h) z.G.mod_zero
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.ColorGuard
section
open Gate Gems FQ HX
namespace Run
variable (z:Run)
abbrev wheel:z.Via z.Sock (Knobs.prod (Knobs.pi fun _:Quota=>z.String) z.String):=(Knobs.tuple (fun i=>z.spool (z.stepIn (z.seat i)))).pair z.push
variable [PrismAPI] [z.toPlayhouse.OffBook]
abbrev pairzone(s x y A):=(z.cable (z.cardKey s x y A)).image z.both
abbrev cartzone(c f):=(z.cable (z.cartKey c f)).image z.wheel
structure Colored (p:Printing z.sheets):Prop
  extends SectionPage (z.plates p),ColdPage (z.plates p),PlusPage (z.plates p) where
 sale:(z.plates p).Sale
 ev_card {s x}:z.cfg.Live s ∨ z.cfg.Extra s→z.cfg.Width x→
  ((z.plates p).ev s x).graph.zone=z.pairzone s x s.mu 1
 br_card {s A}:z.cfg.Live s→z.cfg.CheapB A→
  ((z.plates p).br s A).graph.zone=z.pairzone s s.mu s.mu A
 cart {c f}:z.cfg.Client c→z.cfg.Filled c f→
  ((z.plates p).maskCols c.s c.x c.y f ⊥).zone=z.cartzone c f
 guard_MM {s x y A}:z.cfg.Live s→z.cfg.Width x→z.cfg.Width y→z.cfg.CheapB A→
  (z.plates p).MM s x y A≤z.pairzone s x (max y s.mu) A
def Guard:=z.Span→z.NilSale→ ∃p,z.Colored p
end Run
end
end EllipticRank.Casting
end OAI.NumberTheory
end
section
open WdB119
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA Growth ScaleSeq Square
open Growth.Grow renaming of_abs_le→ ga9,trans_much→ gt9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open Lift renaming plot_map₂→lp2
open NSA.Transfer.Prog renaming models_push→mpu
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→ Gm,AlmostLE→ Gl,AlmostEq→ Geq9
namespace EllipticRank.Casting
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Chair
section
open Gate Gems FQ
open HX
namespace Run
variable (z:Run)
namespace Bench
open Filter
variable {z}(b c:z.Bench)
instance:Preorder z.Bench where
 le b c:= ∃f:z.Via c.R b.R,z.Projects c.x b.x f∧z.C.act f c.a=b.a
 le_refl b:=⟨_,z.projects_id _,HX.act_id _ _⟩
 le_trans:=by
  rintro b c d ⟨g,p,a⟩ ⟨f,q,h⟩
  exact⟨_,q.trans p,by rw[HX.act_comp,h,a]⟩
def tandem:z.Bench where
 R:=Knobs.prod b.R c.R
 x:=z.combine b.x c.x
 play:=b.play.combine c.play
 a:=b.a.pair c.a
 mem:=by
  rw[z.rc_combine b.play c.play]
  simp[b.mem,c.mem]
instance:IsDirectedOrder z.Bench:=by
 exact⟨fun b c=>⟨b.tandem c,⟨_,z.projects_fst ..,Pin.fst_pair ..⟩,
  ⟨_,z.projects_snd ..,Pin.snd_pair ..⟩⟩⟩
lemma lot{k}{a:z.C.Pin ⊤ z.Sock}(h:((z.cable k).contains (a))):
  ∀ᶠ b:z.Bench in atTop,∃g,z.Projects b.x (z.lot k) g∧z.C.act g b.a=a:=
 eventually_ge_atTop (⟨_,_,z.feed_lot k,a,h⟩:z.Bench)
instance [PrismAPI] [z.toPlayhouse.OffBook]:Nonempty z.Bench:=
 ⟨⟨_,_,z.feed_lot (z.cubeKey 0),0,Zone.zero_mem _⟩⟩
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Feedback
section
open Gate Gems FQ
open HX
namespace Run
variable (z:Run)
namespace Bench
variable {z}(b:z.Bench){S T:z.feed.sig.Wire}
def listen(d:b.Desks)(g:z.Via b.R S):(fixed Real):=mapH (b.fs9 d g) (fun q=>q.1.1.1.1.1.tOh q.1.1.1.2 q.1.1.2 q.2)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
section
variable {j:ShelfModel.Stage} {a:Sample→Production}
 {R:z.feed.sig.Wire} {r s:∀i,(a i).Shape} (p:Rep j z.p a) (u:Rep j R.val r)
include p u
private lemma pl9:Rep j (z.Pool R) (fun i=>(a i).Ore (r i)):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHR p (fun P=>P.frame)
 apply Playhouse.type9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) u
 · rfl
private lemma prod9 (v:Rep j S.val s):Rep j (Knobs.prod (K:=z.feed.knobs) R S).val
    (fun i=>(r i).prod (s i)):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHR p (fun P=>P.frame)
 apply Playhouse.read9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) u) v
 · exact (u.type)
 · rfl
private lemma heard9 {x:z.Pool R} {X:∀i,(a i).Ore (r i)} (h:Rep j x X)
    (v:Rep j S.val s) {k:z.Via R S} {K:∀i,(r i).Hom (s i)} (w:Rep j k K):
    Rep j (z.heard x k) (fun i=>(a i).heardEnt (X i) (K i)):=by
 have A:=attach119 (fun q=>q.1.Ore q.2) (attach119 (fun q=>q.Shape) p u) h
 exact mHR (attach119 (fun q=>q.1.1.2.Hom q.2) (attach119 (fun q=>q.1.1.Shape) A v) w)
    (fun q=>q.1.1.1.1.heardEnt q.1.1.2 q.2)
private lemma add9:Rep j (Knobs.add (K:=z.feed.knobs) R) (fun i=>
    (LinearMap.fst _ _ _+LinearMap.snd _ _ _ : (Gems.Shape.prod (r i) (r i)).Hom (r i))):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHR p (fun P=>P.frame)
 have w:=prod9 p u u
 have l:Rep j (Knobs.fst (K:=z.feed.knobs) R R)
    (fun i=>(LinearMap.fst _ _ _ : (Gems.Shape.prod (r i) (r i)).Hom (r i))):=by
   apply Playhouse.read9
   · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) u) u
   · exact via9 p w u
   · rfl
 have n:Rep j (Knobs.snd (K:=z.feed.knobs) R R)
    (fun i=>(LinearMap.snd _ _ _ : (Gems.Shape.prod (r i) (r i)).Hom (r i))):=by
   apply Playhouse.read9
   · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) u) u
   · exact via9 p w u
   · rfl
 apply Playhouse.read9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) w) u) l) n
 · exact via9 p w u
 · rfl
private lemma cmb9 {x:z.Pool R} {X:∀i,(a i).Ore (r i)} (h:Rep j x X)
    {y:z.Pool S} {Y:∀i,(a i).Ore (s i)} (v:Rep j S.val s) (k:Rep j y Y):
    Rep j (z.combine x y) (fun i=>(X i).prod (Y i)):=by
 have f:Rep j z.feed.f (fun i=>(a i).frame):=mHR p (fun P=>P.frame)
 apply Playhouse.read9
 · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) f) u) v) h) k
 · exact pl9 p (prod9 p u v)
 · rfl
end
set_option maxHeartbeats 700000 in
lemma noDoubling:(Geq9 z.G.v (z.heard b.x (Knobs.id _)) ((mapH (b.tab9) (fun ρ=>ρ.1.1.crowd ρ.2)))):=by
 have e:z.heard (z.combine b.x b.x) (Knobs.add b.R)= mapH b.tab9 (fun t=>t.1.1.crowd t.2):=by
   obtain ⟨j,a,h⟩:=er9 b.tab9
   obtain ⟨v,x⟩:=bk9 h
   obtain ⟨p,u⟩:=bk9 v
   have r:=heard9 p (prod9 p u u) (cmb9 p u x u x) u (add9 p u)
   apply (r.eq_iff (mHR h (fun t=>t.1.1.crowd t.2))).mpr
   refine Eventually.of_forall fun i=>?_
   exact congrArg (· / (a i).1.1.entryUnit) ((a i).1.1.prod_ent (a i).2 (a i).2 (fun x y=>x+y))
 have i:=z.size_image b.play (Knobs.id _)
 have j:=z.size_image (b.play.combine b.play) (Knobs.add b.R)
 rw[Zone.image_id] at i
 rw[z.rc_combine b.play b.play] at j
 change (Growth.AlmostEq _ ((z.rc b.x⊔z.rc b.x).dim.val) _) at j
 rw[sup_idem,e] at j
 exact AlmostEq.trans (AlmostEq.symm i) j
variable [z.toPlayhouse.OffBook]
set_option maxHeartbeats 1550000 in
lemma reflect{d}(l:b.Late d)(g:z.Via b.R S)
   (low:(Gl z.G.v (b.listen d g) 0)):
   b.ZeroCue g:=by
 obtain⟨T,f,n,p⟩:=l
 let k:=f.pair g
 have le:z.heard b.x (Knobs.id _)+z.heard b.x k≤
      z.heard b.x f+mapH b.tab9 (fun t=>t.1.1.crowd t.2)+b.listen d g:=by
   obtain ⟨j,a,v⟩:=er9 (b.fs9 d f)
   obtain ⟨u,hf⟩:=bk9 v
   obtain ⟨w,ht⟩:=bk9 u
   obtain ⟨p',r⟩:=bk9 (bk9 (bk9 w).1).1
   obtain ⟨i,V,hs⟩:=((shap9 z).symm ▸ mHR p' (fun P=>P.Shape):
     Rep j z.feed.shapes (fun i=>(a i).1.1.1.1.1.Shape)).exists_rep S.val
   obtain ⟨q,M,hg⟩:=(via9 (p'.reidx i) (r.reidx i) hs).exists_rep g
   have y:=(v.reidx i).reidx q
   obtain ⟨A,B⟩:=bk9 y
   obtain ⟨D,T'⟩:=bk9 A
   have X:=bk9 (bk9 D).1
   obtain ⟨P,R⟩:=bk9 X.1
   have U:=hs.reidx q
   let H:=fun l=>a (i (q l))
   have W:Rep q.stage z.feed.f (fun l=>(H l).1.1.1.1.1.frame):=mHR P (fun t=>t.frame)
   have I:Rep q.stage (Knobs.id (K:=z.feed.knobs) b.R)
       (fun l=>(LinearMap.id:(H l).1.1.1.1.2.Hom (H l).1.1.1.1.2)):=by
     apply Playhouse.read9
     · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) W) R
     · exact via9 P R R
     · rfl
   have Z:=prod9 P T' U
   have K:Rep q.stage k (fun l=>(H l).2.prod (M l)):=by
     apply Playhouse.read9
     · exact mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (mpu _ _ _ _ _ _ _ (models_empty) W) R) T') U) B) hg
     · exact via9 P R Z
     · rfl
   have C:=pHR (s:=b.rd9 d) (fun q=>q.1.1.1.Shape) (b.ds9 d) D U
   have E:=pHR (s:=b.bs9 d S) (fun q=>q.1.1.1.2.Hom q.2) (b.va9 d S) C hg
   have G:=mHR E (fun q=>q.1.1.1.1.1.tOh q.1.1.1.2 q.1.1.2 q.2)
   apply (ple (pa (heard9 P R X.2 R I) (heard9 P R X.2 Z K))
     (pa (pa (heard9 P R X.2 T' B) (mHR (bk9 D).1 (fun t=>t.1.1.crowd t.2))) G)).mpr
   filter_upwards [(rep_truth (mHR y (fun q=>q.1.1.1.1.1.StepsTo q.1.1.1.2 q.2 q.1.1.2))).mp p,
     (rep_truth (mHR P (fun t=>Score t.theater.P t.K0))).mp z.score] with i a c
   letI:=c.laws
   exact Production.StepsTo.bounds a _
 have dim:((z.rc b.x).image k).dim≤ ((z.rc b.x).image f).dim:=by
   have w:=AlmostLE.trans (AlmostLE.of_le le)
     (AlmostLE.add (AlmostLE.add (AlmostLE.refl _) (AlmostEq.le (AlmostEq.symm b.noDoubling))) low)
   rw [add_zero,add_comm (z.heard b.x f)] at w
   apply Scale.R.le_iff.mpr
   refine AlmostLE.trans (AlmostEq.le (z.size_image b.play k))
     (AlmostLE.trans ?_ (AlmostEq.le (AlmostEq.symm (z.size_image b.play f))))
   unfold AlmostLE at w
   rw [add_sub_add_left_eq_sub] at w
   exact w
 have e:(z.rc b.x).ker k=(z.rc b.x).ker f:=by
   apply Zone.eq_of_le_of_dim_ge
   · rw[Zone.le_iff]
     intro x hx
     obtain⟨hx,hzero⟩:=Zone.mem_ker.mp hx
     rw[show z.C.act k x=(z.C.act f x).pair (z.C.act g x) from HX.act_pair ..] at hzero
     have hz:=congrArg Pin.fst hzero
     exact Zone.mem_ker.mpr ⟨hx,by simpa only [Pin.fst_pair,Pin.fst_zero] using hz⟩
   · linarith only [dim,(z.rc b.x).dim_ker_add_image f,(z.rc b.x).dim_ker_add_image k]
 have m:(((z.rc b.x).ker k).contains (b.a)):=e.symm ▸ Zone.mem_ker.mpr ⟨b.mem,n⟩
 have mz:=(Zone.mem_ker.mp m).2
 rw[show z.C.act k b.a=(z.C.act f b.a).pair (z.C.act g b.a) from HX.act_pair ..] at mz
 have hz:=congrArg Pin.snd mz
 change z.C.act g b.a=0
 simpa only [Pin.snd_pair,Pin.snd_zero] using hz
end Bench
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel
section
open Gate Gems FQ HX
namespace Run
variable (z:Run) [PrismAPI] [z.toPlayhouse.OffBook] [z.Starry]
lemma spool_void{k}{f:Advert z.toPlayhouse}(h:f.Fit)(s:f.Print k)
  {a}(e:f.width a=0):
  (z.cable k).image (z.spool a)= ⊥:=by
 have v:z.axis 0= ⊥:=by
  rw[←Zone.dim_eq_zero,z.dims z.size_zero,Scale.res_zero,mul_zero]
 have t:=z.sheath h s a
 rw[e,v] at t
 exact eq_bot_iff.mpr t
lemma tapped_axis{x}(hx:z.Size x):z.Tapped (z.cable (z.cubeKey x)) z.pull:=by
 refine z.tapped_pull fun a ne=>
   z.spool_void (z.cube_fit hx) (z.cube_keeps z.v hx).stamp ?_
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · have h:j≠0:=fun e=>ne (congrArg _ e)
   rw[Advert.width_in,Playhouse.cube,Playhouse.card_x' _ _ _ _ _ h]
 by_cases g:j=0
 · simpa only [Playhouse.there,g,Playhouse.cube,Playhouse.card_y] using
     (z.cube x).width_there
 · exact (z.cube x).width_empty g
variable {s x y A}
local instance:z.feed.knobs.Coherent:=FQ.Input.instCoherentKnobs z.feed
lemma tapped_pair(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.Handy A):z.Tapped (z.cable (z.cardKey s x y A)) z.both:=by
 have u:=fun a=>z.spool_void (z.card_fit hs hx hy hA) (z.card_keeps z.v hs hx hy hA).stamp (a:=a)
 intro a
 rcases z.paths a with ⟨j,rfl⟩ | ⟨j,rfl⟩
 · by_cases h:j=0
   · subst j; right; exact⟨Knobs.fst z.String z.String,(Knobs.Coherent.fst_pair (K:=z.feed.knobs) z.pull z.push).symm⟩
   · left; exact u _ ((Advert.width_in ..).trans (z.card_x' _ _ _ _ h))
 · by_cases h:j=0
   · subst j; right; exact⟨Knobs.snd z.String z.String,(Knobs.Coherent.snd_pair (K:=z.feed.knobs) z.pull z.push).symm⟩
   · left; exact u _ (Advert.width_empty _ h)
lemma pairzone_le(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.Handy A):z.pairzone s x y A≤ (z.axis x).prod (z.axis y):=by
 have u:=z.sheath (z.card_fit hs hx hy hA) (z.card_keeps z.v hs hx hy hA).stamp
 have l:=u z.here; have r:=u z.there
 rw[Advert.width_here,Playhouse.card_x] at l
 rw[Advert.width_there,Playhouse.card_y] at r
 refine Zone.image_le_iff.mpr fun _ h=> ?_
 rw[both,HX.act_pair,Zone.mem_prod,Pin.fst_pair,Pin.snd_pair]
 exact⟨l (Zone.act_mem_image _ h),r (Zone.act_mem_image _ h)⟩
lemma pairzone_dim(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.Handy A):z.base.unit*(z.G.res x+z.G.res y-z.G.res s.mu)≤ (z.pairzone s x y A).dim:=by
 have m:=z.size_mod (z.size_mu hs)
 have a:=z.size_mod hx
 have b:=z.size_mod hy
 rw[pairzone,(z.tapped_pair hs hx hy hA).dim,←Scale.res_add a b,←Scale.res_sub (a.add b) m]
 exact z.le_dim_cable (z.card_keeps z.v hs hx hy hA) ((a.add b).sub m)
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.TicketHall
section
open Gate Gems FQ HX
variable [PrismAPI]
namespace Run
variable (z:Run) [z.toPlayhouse.OffBook]
abbrev boat(p:Printing z.sheets)(k:Buoyant z.base):Boat:= ⟨z.plates p,k⟩
def Launch [Spectrum.WAPI]:=Provisions z.p→z.Starry→
  ∀p:Printing z.sheets,z.Colored p→ ∃k,Fair (z.boat p k)
end Run
structure Hall [Spectrum.WAPI]:Prop where
 regatta:Regatta
 span (z:Run) [z.toPlayhouse.OffBook]:z.Span
 guard (z:Run) [z.toPlayhouse.OffBook]:z.Guard
 launch (z:Run) [z.toPlayhouse.OffBook]:z.Launch
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.LinePress
section
open HX
open Gate Gems FQ
namespace Run
variable (z:Run)
abbrev Double:=Knobs.prod (K:=z.feed.knobs) z.Sock z.Sock
abbrev duet(k l:z.Ticket):z.Pool z.Double:=z.combine (z.lot k) (z.lot l)
lemma feed_duet(k l:z.Ticket):z.Feed (z.duet k l):=(z.feed_lot k).combine (z.feed_lot l)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter Bench
open ShelfModel renaming Stage→J9
open scoped Classical
private lemma pu9.{u,v} {j:J9}{Γ:Type u}{α:Γ→Type v}{I:NSA.Obj.{v}}{e:Env Γ}{x:I}
 {s:Sample→Γ}{y:∀i,α (s i)}(t:Models j e s)(h:Rep j x y):Models j (NSA.Transfer.Prog.push Γ α I e x) (fun i=>⟨s i,y i⟩):=models_push _ _ _ _ _ _ _ t h
private lemma rdT.{u,v}{J:J9}{Γ:Type u}{A:Γ→Type v}{f:∀t,A t}
  {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ}{T:Sample→Type v}{y:∀i,T i}
  (t:Models J e s)(eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private lemma flT(z:Playhouse){j:J9}{a:Sample→Production}
  (ha:Rep j z.p a):
  Rep j z.high.k (fun i=>(a i).toStationField)∧Rep j z.high.L (fun i=>(a i).L):=by
 have hs:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):= mHR ha (fun P:Production=>P.toScenery)
 have hk:Rep j z.high.k (fun i=>(a i).toStationField):=by
  change Rep j (snapshot (sceneOf z.p)).k _
  have t:=Lift.rep_map Scenery.toStationField hs
  rw[Lift.map_eq] at t
  exact t
 have hl:Rep j z.high.L (fun i=>(a i).L):=by
  change Rep j (snapshot (sceneOf z.p)).L _
  exact rep_readType _ _ _ _ (models_push PUnit.{1} (fun _=>Scenery) _ _ _ _ _ models_empty hs)
 exact⟨hk,hl⟩
private lemma cmP{z:Run}{j:J9}{a:Sample→Production}
   {R S T:z.feed.sig.Wire}{u v w:∀i,(a i).Shape}{f:z.Via R S}{g:z.Via S T}
   {x:∀i,(u i).Hom (v i)}{y:∀i,(v i).Hom (w i)}
   (hp:Rep j z.p a)(hr:Rep j R.val u)(hs:Rep j S.val v)(ht:Rep j T.val w)
   (hf:Rep j f x)(hg:Rep j g y):
   Rep j (g.comp f) (fun i=>(y i).comp (x i)):=by
 have he:Rep j z.feed.f (fun i=>(a i).frame):=mHR hp (fun P=>P.frame)
 apply rdT
 · exact pu9 (pu9 (pu9
     (pu9 (pu9 (pu9
       models_empty he) hr) hs) ht) hg) hf
 · rfl
private lemma w16{j:J9}{a:Sample→Production}(h:Rep j z.p a):Rep j z.here (fun i=>(.inl 0:(a i).Path)):=by
 have t:=mHR h (fun P=>P.Pad)
 have r:Rep j (0:z.Pod) (fun i=>(0:(a i).Pad)):=readBy119 h (fun P=>P.Pad) (fun _=>0) t
 exact readBy119 (attach119 (fun P=>P.Pad) h r) (fun t=>t.1.Path) (fun t=>.inl t.2)
  (mHR h (fun P=>P.Path))
section
variable {j:J9}{a:Sample→Production}(h:Rep j z.p a)
 {f:Advert z.toPlayhouse}{F:∀i,Flyer (a i).toScenery}(hf:Rep j f F)
include h hf
set_option maxHeartbeats 170000 in
private lemma w17{b:z.Path}{B:∀i,(a i).Path}(hb:Rep j b B):Rep j (f.width b) (fun i=>(F i).span (B i)):=by
 have u:=attach119 (fun t=>Flyer t.toScenery) h hf
 have v:=attach119 (fun t=>t.1.Path) u hb
 exact mHR v (fun t=>t.1.2.span t.2)
end
private abbrev W9:=Σ w:(Σ P:Production,P.Shape),w.1.Panel w.2
private lemma board9 {j:J9}{w:Sample→W9}(h:Rep j z.pa9 w):
    Rep j z.p (fun i=>(w i).1.1)∧Rep j z.String.val (fun i=>(w i).1.2)∧
    Rep j z.Sock.val (fun i=>(w i).2.Sock):=by
 obtain ⟨p,s⟩:=bk9 (bk9 h).1
 have t:Rep j z.feed.shapes (fun i=>(w i).1.1.Shape):=(shap9 z) ▸ mHR p (fun t=>t.Shape)
 exact ⟨p,s,readBy119 h (fun t=>t.1.1.Shape) (fun t=>t.2.Sock) t⟩
private lemma beam9 {j:J9}{a:Sample→Production}(h:Rep j z.p a):
    Rep j z.cfg.intGrid (fun i=>(a i).Beam):=by
 obtain ⟨b,t⟩:=flT z.toPlayhouse h
 exact Params.rep_gridAt (rep_prod t (NF.rep_arch b))
private lemma b9eq:z.cfg.intGrid=mapH z.pa9 (fun t=>t.1.1.Beam):=by
 obtain ⟨j,a,h⟩:=er9 z.pa9
 exact pi9 ((z.beam9 (z.board9 h).1).trans (mHR h (fun t=>t.1.1.Beam)).symm)
private abbrev ma9(M:z.cfg.intGrid):=pairH z.pa9 (fun t=>t.1.1.Beam) M z.b9eq
private lemma path9 (M):z.Path=mapH (z.ma9 M) (fun t=>t.1.1.1.Path):=by
 obtain ⟨j,a,h⟩:=er9 (z.ma9 M)
 have p:=(z.board9 (bk9 h).1).1
 exact pi9 ((mHR p (fun t=>t.Path)).trans (mHR h (fun t=>t.1.1.1.Path)).symm)
private abbrev xa9(a:z.Path)(M):=pairH (z.ma9 M) (fun t=>t.1.1.1.Path) a (z.path9 M)
private lemma xe9 (a M):z.feed.Map z.Double z.String=
    mapH (z.xa9 a M) (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2):=by
 obtain ⟨j,w,h⟩:=er9 (z.xa9 a M)
 obtain ⟨p,s,r⟩:=z.board9 (bk9 (bk9 h).1).1
 exact pi9 ((via9 p (prod9 p r r) s).trans (mHR h (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2)).symm)
def smash(a:z.Path)(M:z.cfg.intGrid):z.Via z.Double z.String:=
 rh9 (z.xa9 a M) (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2) (fun t=>t.1.1.2.zip (.inl 0) t.2 t.1.2) (z.xe9 a M)
private lemma sp9 {j:J9}{w:Sample→W9}(h:Rep j z.pa9 w){a:z.Path}
    {A:∀i,(w i).1.1.Path}(b:Rep j a A):Rep j (z.spool a) (fun i=>(w i).2.spool (A i)):=by
 obtain ⟨p,s,r⟩:=z.board9 h
 exact readBy119 (attach119 (fun t=>t.1.1.Path) h b) (fun t=>t.1.2.Sock.Hom t.1.1.2) (fun t=>t.1.2.spool t.2) (via9 p r s)
local instance {P:Production}{S:P.Shape}(p:P.Panel S):Module P.frame.g.𝕜 p.Sock.Sig:=p.Sock.mod
local instance {P:Production}{S:P.Shape}(p:P.Panel S):Module P.frame.g.𝕜 p.Twin.Sig:=p.Twin.mod
private lemma q8{I:NSA.Obj.{0}}{f g:I}{j:J9}{a:Sample→Type}{F:∀i,a i}
 (k:Rep j f F)(e:g=f):Rep j g F:=e.symm ▸ k
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 18000 in
lemma smash_eq(a M):z.smash a M=(Knobs.add (K:=z.feed.knobs) z.String).comp
   (z.pull.prod ((z.motor.strut M).comp (z.spool a))):=by
 obtain ⟨j,w,h⟩:=er9 (z.xa9 a M)
 obtain ⟨v,A⟩:=bk9 h
 obtain ⟨u,B⟩:=bk9 v
 obtain ⟨p,s,r⟩:=z.board9 u
 have d:=prod9 p r r
 have f:Rep j z.feed.f (fun i=>(w i).1.1.1.1.frame):=mHR p (fun t=>t.frame)
 have l:Rep j (Knobs.fst (K:=z.feed.knobs) z.Sock z.Sock)
   (fun i=>(LinearMap.fst _ _ _ : (w i).1.1.2.Twin.Hom (w i).1.1.2.Sock)):=by
   apply rdT
   · exact pu9 (pu9 (pu9 models_empty f) r) r
   · rfl
 have n:Rep j (Knobs.snd (K:=z.feed.knobs) z.Sock z.Sock)
   (fun i=>(LinearMap.snd _ _ _ : (w i).1.1.2.Twin.Hom (w i).1.1.2.Sock)):=by
   apply rdT
   · exact pu9 (pu9 (pu9 models_empty f) r) r
   · rfl
 have t:=readBy119 v (fun t=>t.1.1.2.Hom t.1.1.2) (fun t=>t.1.2.strut t.2) (via9 p s s)
 have x:=cmP p d r s l (z.sp9 u (z.w16 p))
 have y:=cmP p d r s n (cmP p r s s (z.sp9 u A) (q8 t (z.panel_strut M)))
 have g:Rep j (z.pull.prod (z.motor.strut M |>.comp (z.spool a)))
    (fun i=>((w i).1.1.2.linkLeft (.inl 0)).prod (((w i).1.1.2.strut (w i).1.2).comp ((w i).1.1.2.linkRight (w i).2))):=by
   apply rdT
   · exact pu9 (pu9 (pu9 (pu9 (pu9 (pu9 models_empty f) d) s) s) x) y
   · rfl
 have m:=readBy119 h (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2)
    (fun t=>t.1.1.2.zip (.inl 0) t.2 t.1.2) (via9 p d s)
 exact m.unique (cmP p d (prod9 p s s) s g (add9 p s))


def Scored(M:z.cfg.intGrid)(u:fixed Real):Prop:=Truth (mapH (zh9 (z.ma9 M) u) (fun t=>t.1.1.2.Budgeted t.1.2 t.2))
variable [PrismAPI] [z.toPlayhouse.OffBook]
lemma smash_rc(x k a M):(z.rc (z.duet (z.cubeKey x) k)).image (z.smash a M)=
   z.axis x⊔((z.cable k).image (z.spool a)).image (z.motor.strut M):=by
 rw[smash_eq,duet,z.rc_combine (z.feed_lot _) (z.feed_lot _),Zone.image_comp,Zone.image_prod,Zone.image_comp]
 rfl
lemma cube_print{x}(hx:z.Size x):(z.cube x).Print (z.cubeKey x):=(z.cube_keeps z.v hx).stamp
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma cube_width(x):(z.cube x).width z.here=x:=by
 rw[Advert.width_here,Playhouse.cube,Playhouse.card_x]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 1970000 in
private lemma cap9 {f g:Advert z.toPlayhouse}{k l}(c:f.Print k)(t:g.Print l){a M u}
    (b:z.Scored M u)(h:0≤f.width z.here):
    z.heard (z.duet k l) (z.smash a M)≤
      z.strings*(max (f.width z.here) (g.width a+u/z.n)+3/(z.n:fixed ℝ)):=by
 obtain ⟨j,w,U,v,e⟩:=pair_rep_hy (z.xa9 a M) u
 have p:=(z.board9 (bk9 (bk9 v).1).1).1
 have x:=mHR p (fun t=>t.U)
 have y:=mHR p (fun t=>Flyer t.toScenery)
 obtain ⟨i,_,k'⟩:=x.exists_rep k
 obtain ⟨d,_,l'⟩:=(x.reidx i).exists_rep l
 obtain ⟨q,_,f'⟩:=((y.reidx i).reidx d).exists_rep f
 obtain ⟨r,_,G⟩:=(((y.reidx i).reidx d).reidx q).exists_rep g
 have H:=(((v.reidx i).reidx d).reidx q).reidx r
 have E:=(((e.reidx i).reidx d).reidx q).reidx r
 have K:=((k'.reidx d).reidx q).reidx r
 have L:=(l'.reidx q).reidx r
 have F:=f'.reidx r
 obtain ⟨V,A⟩:=bk9 H
 have I:=(bk9 V).1
 obtain ⟨P,S,R⟩:=z.board9 I
 have D:=prod9 P R R
 have O:=pl9 P R
 have T:=(rep_truth (mHR (Lift.rep_map₂ Prod.mk V E) (fun t=>t.1.1.2.Budgeted t.1.2 t.2))).mp b
 have J:=readBy119 (attach119 (fun t=>t.1.1.U) I K) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) O
 have Y:=readBy119 (attach119 (fun t=>t.1.1.U) I L) (fun t=>t.1.1.1.Ore t.1.2.Sock) (fun t=>t.1.2.lot t.2) O
 have W:=readBy119 H (fun t=>t.1.1.2.Twin.Hom t.1.1.1.2)
    (fun t=>t.1.1.2.zip (.inl 0) t.2 t.1.2) (via9 P D S)
 have X:=z.w17 P F (z.w16 P)
 have B:=z.w17 P G A
 have N:=Lift.rep_map (fun t:Scenery=>t.dial.n) (mHR P (fun t=>t.toScenery))
 rw [Lift.map_eq] at N
 have n:=phnat (α:=ℝ) N
 have m:=phnat (α:=ℝ) (rep_hcard (mHR I (fun t=>t.2.T)))
 have Z:=attach119 (fun t=>t.1.U) (attach119 (fun t=>Flyer t.toScenery) P F) K
 have Z':=attach119 (fun t=>t.1.U) (attach119 (fun t=>Flyer t.toScenery) P G) L
 apply (ple (heard9 P D (cmb9 P R J R Y) S W)
    (pm m (pa (pmax X (pa B (pd E n))) (pd (rep_std _ (3:ℝ)) n)))).mpr
 filter_upwards [T,(ple (pz _) X).mp h,(rep_truth (mHR P (fun t=>t.Curtained))).mp z.curtain,
   (rep_truth (mHR P (fun t=>Score t.theater.P t.K0))).mp z.score,
   (rep_truth (mHR Z (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))).mp c,
   (rep_truth (mHR Z' (fun t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix))).mp t] with a u n b s x y
 have:=s.laws
 exact (w (i (d (q (r a))))).1.1.2.hear_cap x y b _ _ u n
lemma crash_limit{x}(hx:z.Size x)
  {g:Advert z.toPlayhouse} {k}(t:g.Print k) {a M u}(b:z.Scored M u)
  (cover:(Gl z.G.v (g.width a+u/z.n) x)):
  (z.axis x⊔((z.cable k).image (z.spool a)).image (z.motor.strut M)).dim≤
   z.base.unit*z.G.res x:=by
 have h:=z.cap9 (z.cube_print hx) t (a:=a) b (by rw [z.cube_width];exact hx.1)
 rw [z.cube_width] at h
 have q:=z.mul_strings (show (Growth.AlmostLE z.G.v (max x (g.width a+u/z.n)+3/(z.n:(fixed Real))) x) by
  have t:(EjS 50).Tiny ((z.n:fixed ℝ)⁻¹):=by
    rw[z.facts.2.1]
    intro g
    apply (Ej_trigger 50).2.2
    apply Grow.change _ (EjS_cmp 50).1
    refine Grow.trans (ga9 ?_) (show Grow (EjS 50).v (Q 1000000000) 1 from ?_)
    · rw[abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
      exact Q_strictMono.monotone (by decide)
    · simpa only [one_mul,inv_mul_cancel₀ (Q_pos _).ne'] using Grow.mul g (Grow.refl (Q 1000000000))
  have w:AlmostLE z.G.v (3/(z.n:fixed ℝ)) 0:=by
   apply AlmostEq.le
   rw [AlmostEq,sub_zero,div_eq_inv_mul]
   exact (t.mono z.v.range.2).mul_mod (z.G.mod_std 3)
  simpa only [add_zero] using AlmostLE.add (AlmostLE.max_lub (AlmostLE.refl _) cover) w)
 have d:=z.size_image (z.feed_duet (z.cubeKey x) k) (z.smash a M)
 rw[←z.smash_rc,z.unit,←Scale.res_mul z.strings_spec.2.2 (z.size_mod hx)]
 exact Scale.R.le_iff.mpr (AlmostLE.trans (AlmostEq.le d) (AlmostLE.trans (AlmostLE.of_le h)
   (AlmostLE.trans q (AlmostEq.le (Scale.res_approx (z.strings_spec.2.2.mul (z.size_mod hx)))))))




















open Glaze
omit [PrismAPI] [z.toPlayhouse.OffBook] in
private lemma gd9 {j:J9}{a:Sample→Production}(h:Rep j z.p a)
    {M:z.cfg.intGrid}{B:∀i,(a i).Beam}(m:Rep j M B){u:fixed ℝ}{U:Sample→ℝ}(k:Rep j u U):
    Tr j (z.cfg.Scoped u (z.cfg.gloss M)) (fun i=>Glaze.Guard (U i) (pushZ (B i))):=by
 obtain ⟨b,t⟩:=flT z.toPlayhouse h
 have c:=rep_prod t (NF.rep_arch b)
 have v:Rep j (z.cfg.gloss M) (fun i=>pushZ (B i)):=by
   apply rdT
   · exact pu9 (pu9 models_empty c) m
   · rfl
 exact tr_readProp _ _ _ _ (pu9 (pu9 (pu9 models_empty c) k) v)
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma score_guard{M u}(b:z.cfg.Scoped u (z.cfg.gloss M)):z.Scored M u:=by

 obtain ⟨j,w,h⟩:=er9 (z.ma9 M)
 obtain ⟨l,y,r⟩:=(rep_std j ℝ).exists_rep u
 have v:=h.reidx l
 have p:=(z.board9 (bk9 v).1).1
 apply (rep_truth (mHR (Lift.rep_map₂ Prod.mk v r) (fun t=>t.1.1.2.Budgeted t.1.2 t.2))).mpr
 exact ((z.gd9 p (bk9 v).2 r).mp b).mono fun i g=>(w (l i)).1.2.budgeted_guard g
omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma scored_one:z.Scored 1 0:=by
 apply z.score_guard
 obtain ⟨j,a,p⟩:=er9 z.p
 obtain ⟨b,t⟩:=flT z.toPlayhouse p
 have c:=rep_prod t (NF.rep_arch b)
 have o:Rep j (1:z.cfg.intGrid) (fun i=>(1:(a i).Beam)):=by
   apply rdT
   · exact pu9 models_empty c
   · congr 1
     funext i
     dsimp only
     congr 3 <;> exact Subsingleton.elim _ _
 apply (z.gd9 p o (pz _)).mpr
 refine Eventually.of_forall fun i=>?_
 simpa [Glaze.pushZ] using
   (Glaze.Guard.one (I:=(a i).Rows) (K:=ℝ))
lemma dim_ceiling{x}(hx:z.Size x):(z.axis x).dim≤z.base.unit*z.G.res x:=
 (Zone.dim_mono le_sup_left).trans
   (z.crash_limit hx (z.cube_print hx) (a:=z.here) z.scored_one
     (by rw[cube_width,zero_div,add_zero];exact AlmostLE.refl _))
lemma dim_zero:z.axis 0= ⊥:=by
 have h:=z.dim_ceiling z.size_zero
 rw[Scale.res_zero,mul_zero] at h
 exact Zone.dim_eq_zero.mp (le_antisymm h (Zone.dim_nonneg _))
end Run
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→Gm,AlmostLE→Gl,AlmostEq→Geq9
namespace EllipticRank.Casting
open Gate Gems FQ
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight
section
namespace Run
variable (z:Run)
def Lamp(s:Slot):= z.Spot s∧s.t≤z.bar
variable {s t:Slot}
private lemma lampBounds(q:Square.Params):q.slotCap≤q.bar∧q.loft≤q.bar:=by
 have step {a b:fixed Real} (ha:0<a) (hb:0<b)
     (h:Gm a 1 b):a≤b:=by
   apply le_of_not_gt
   intro l
   exact h (Grow.base_of_le (by rw[abs_of_pos ha,abs_of_pos hb]; exact l.le))
 have fs:=one_pos.trans q.gaps_floorWide.1
 have ds:=zero_lt_two.trans_le q.d.two_le
 constructor
 · exact (step (one_pos.trans q.gaps_slotCap.1) fs q.gaps_slotCap.2.2).trans
     ((step fs ds q.gaps_floorWide.2.2).trans (step ds q.gaps.2.2.1 q.gaps_d.2))
 · have pos:=zero_lt_two.trans_le q.bigger.two_le
   exact (step (zero_lt_two.trans_le (q.basic.mid q.bigger).two_le) pos (Scale.mid_gap q.gaps_bigger.1).2).trans
     (step pos q.gaps.2.2.1 q.gaps_bigger.2)
lemma lamp_live(h:z.cfg.Live s):z.Lamp s:= ⟨z.live_spot z.v h,h.2.2.trans (lampBounds z.cfg).1⟩
lemma lamp_extra(h:z.cfg.Extra s):z.Lamp s:= ⟨z.extra_spot z.v h,h.1.trans (lampBounds z.cfg).2⟩
lemma lamp(h:z.cfg.Live s ∨ z.cfg.Extra s):z.Lamp s:= h.elim (z.lamp_live ·) (z.lamp_extra ·)
variable {z}
lemma Lamp.mono(h:z.Lamp s)(e:t≤ s):z.Lamp t:=by
 obtain⟨u,v⟩:=(Slot.le_def ..).mp e
 obtain⟨a,b⟩:=HB.subset.mp u
 exact⟨⟨v.trans h.1.1,b.trans h.1.2.1,(inv_anti₀ s.a_pos a).trans h.1.2.2⟩,v.trans h.2⟩
lemma Lamp.mu(h:z.Lamp s):z.cfg.Strip s.mu:= ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.2⟩
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.Engagement
section
namespace Run
variable [PrismAPI] (z:Run) [z.toPlayhouse.OffBook]
lemma stitch_colored{p:Printing z.sheets}(s:z.Colored p)(h:Printing z.sheets):z.Colored ((z.plates p).stitch h) where
 toSectionPage:=letI:=s.toSectionPage; (z.plates p).hoist_sections h
 toColdPage:=letI:=s.toColdPage; (z.plates p).hoist_cold h
 toPlusPage:=letI:=s.toPlusPage; (z.plates p).hoist_plus h
 sale:=s.sale
 ev_card:=s.ev_card
 br_card:=s.br_card
 cart:=s.cart
 guard_MM:=s.guard_MM
structure Engagement where
 starry:z.Starry
 scope:ScopeLaw (t:=z.sheets) z.motor
 canopy:Canopy scope.action StageSize.rolls
 printing:Printing z.sheets
 colored:z.Colored printing
 pages:Pages (z.plates printing)
 gauge:Gauges (z.plates printing)
 air: ∃a:Air (z.plates printing),AirPage a
lemma engage [Spectrum.WAPI] (hall:Hall)(supplies:Provisions z.p)
  (refund:z.NilSale):Nonempty z.Engagement:=by
 have spans:=hall.span z
 obtain⟨a,can⟩:=spans.2.1
 obtain⟨p,color⟩:=hall.guard z spans refund
 obtain⟨k,fair⟩:=hall.launch z supplies spans.1 p color
 obtain⟨h,pages,cost,air⟩:=hall.regatta (z.boat p k) fair
 exact⟨⟨spans.1,a,can,(z.plates p).stitch h,z.stitch_colored color h,pages,cost,air⟩⟩
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.CurtainCall
section
variable [PrismAPI]
structure CurtainCall (z:Playhouse) [z.OffBook] where
 date (v r):(z.gala v r).Engagement
namespace CurtainCall
variable {z:Playhouse} [z.OffBook] (d:CurtainCall z)
abbrev piece:Showpiece z where
 liner v r:=(z.gala v r).liner
 printing v r:=(d.date v r).printing
 scope v r:=(d.date v r).scope
 pages' v r:=(d.date v r).pages
 plus' v r:=(d.date v r).colored.toPlusPage
theorem ready:d.piece.Ready where
 canopy v r:=(d.date v r).canopy
 sale v r:=(d.date v r).colored.sale
 watered:=d.piece.watered_mid (d.date .mid .big).air (d.date .mid .big).colored.sale
theorem gauges:Gauges (d.piece.plates .mid .big):= (d.date .mid .big).gauge
variable (v:View)
lemma axis(r) {x}(hx:(z.raw v).Width x):(d.piece.plates v r).v x=(z.gala v r).axis x:=
 (z.gala v r).axis_width hx
lemma solo{x}(hx:(z.raw v).Width x):(d.piece.plates v .solo).v x=z.pin v (z.cubeKey x):=by
 rw[d.axis v .solo hx]
 exact z.solo_pin v (z.cubeKey x)
lemma soloEar{x}(hx:(z.raw v).Width x) (j):((d.piece.plates v .big).v x).image (z.ear v j)=(d.piece.plates v .solo).v x:=by
 rw[d.axis v .big hx,d.solo v hx]
 exact z.big_pin v (z.cubeKey x) j
lemma v_dim(r) {x}(hx:(z.raw v).Width x):((d.piece.plates v r).v x).dim=(z.chassis v r).unit*v.level.res x:=by
 let:=(d.date v r).starry
 rw[d.axis v r hx]
 exact Run.Starry.dims (z:=z.gala v r) (z.width_size v hx)
lemma chorus{x}(hx:(z.raw v).Width x):(d.piece.plates v .big).v x=
     Zone.pi (fun _:Chorus=>(d.piece.plates v .solo).v x):=by
 apply Zone.eq_of_le_of_dim_ge
 · apply Zone.le_iff.mpr
   intro a ha
   have:(⊤ :Obs v.level).q.Small Chorus:=inferInstanceAs (v.level.Small Chorus)
   have hw:Legal (fun _:Chorus=>(d.piece.plates v .solo).w):= legal_fun fun J _ _=>legal_auto (d.piece.plates v .solo).w J
   have hu:Legal (fun _:Chorus=>(d.piece.plates v .solo).v x):= legal_fun fun J _ _=>legal_auto ((d.piece.plates v .solo).v x) J
   rw[Zone.mem_pi hw hu]
   intro j
   exact (d.soloEar v hx j).le (Zone.act_mem_image _ ha)
 · rw[Zone.dim_pi (fun _:Chorus=>(d.piece.plates v .solo).v x)
     (legal_fun fun J _ _=>legal_auto (d.piece.plates v .solo).w J)
     (legal_fun fun J _ _=>legal_auto ((d.piece.plates v .solo).v x) J),Scale.sum_const,
     d.v_dim v .solo hx,d.v_dim v .big hx]
   change v.level.res (hcard Chorus)*(1*v.level.res x)≤
     v.level.res (Ej 12)*v.level.res x
   simp[Chorus,EjN_cast]
end CurtainCall
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
