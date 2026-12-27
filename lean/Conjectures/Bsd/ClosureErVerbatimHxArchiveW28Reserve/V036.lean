import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V035
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → leq36, AlmostEq → aeq36, Much → much36
namespace OAI.NumberTheory.RankCircuits
open Growth renaming Grow → gR6
namespace NSA
private lemma q36 {I:Probe} {α:I→Sort*} {S:Space} [∀i,Law (α i) S]
  (x: ∀i,α i) (h:Plot x:=by
   with_reducible repeat' first
    | assumption | exact (legal_all _).plot
    | apply PV.mul | apply PV.div | apply PV.add | apply PV.sub | apply PV.hi | apply PV.lo
    | apply PV.inv | apply PV.castN | apply PV.log | apply PV.succ | apply Transfer.Prog.plot_read
    | apply Transfer.Prog.plot_readType | apply Transfer.Prog.plot_readProp | apply Transfer.Prog.plot_push
    | apply Transfer.Prog.plot_assumeProof | apply plot_ite
    | apply Lift.plot_map₂ | apply Lift.plot_map):
  Plot x:=h
private lemma constPlot36 {α:Sort*} {β:Type*} {S T:Space}
    [Law α S] [Law β T] {x:β} (h:Legal x):Legal (fun _:α=>x):=
  legal_fun fun _ _ _=>h.plot
end NSA
namespace NSA
open OAI.NumberTheory.RankCircuits.Growth
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
private lemma ld6 (hx:0≤x) (h:x≤y) (p:Grow g y z):Grow g x z:=
  Grow.trans (Grow.of_abs_le ((abs_of_nonneg hx).le.trans (h.trans (le_abs_self _)))) p
private lemma negLoad36 (p:Grow g x y):Grow g (-x) y:=
  Grow.trans (Grow.of_abs_le (abs_neg x).le) p
private lemma mulLoad36 (p:Grow g x 1) (q:Grow g y z):Grow g (x*y) z:=by
  simpa only [one_mul] using Grow.mul p q
end
end NSA
namespace NSA
open Transfer
private lemma truth32 {j:ShelfModel.Stage} {x:Hy Prop}
    {s:ShelfModel.Sample→Prop} (h:Rep j x s):Tr j (Truth x) s:=by
  have e:Truth x↔x=std True:=
    ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
      fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
  exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
private lemma exp36 {x:Hy Real} (h:0<x):hexp (hlog x)=x:=by
  obtain ⟨j,s,u⟩:=exists_rep_hy x
  have a:=(truth32 (Lift.rep_map₂ (· < ·) (rep_std j (0:Real)) u)).mp h
  exact ((Lift.rep_map Real.exp (Lift.rep_map Real.log u)).eq_iff u).mpr
    (a.mono fun _ p=>Real.exp_log p)
private lemma tr6 {j:ShelfModel.Stage} {a:Hy Nat} {s:ShelfModel.Sample→Nat}
    (h:Rep j a s):Rep j ((2:Hy Nat)^a) (fun i=>2^(s i)):=
  Lift.rep_map₂ (· ^ ·) (rep_std j (2:Nat)) h
end NSA
-- Unit OAI.NumberTheory.RankCircuits.VF.Config
section
noncomputable section
namespace VF
open NSA.Pin35
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
abbrev amplitude:=Q 1100
abbrev mist:=QS 3300
abbrev pin:=QS 30000000
abbrev dawnStep:=amplitude/Q 3500
private lemma sumCast36 (n:Hy Nat):((n+n:Hy Nat):Hy Real)=(n:Hy Real)+(n:Hy Real):=by
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩
  exact Nat.cast_add n n
def dial:Grain Camp.main.G:=
  Grain.line _ (-amplitude) dawnStep (QN 3500+QN 3500)
    ((Scale.Mod.mono (N36.mq (by decide:1100≤200000000)) N36.camp).neg)
    (N36.inv (N36.one _) ((N36.mq (by decide:1100≤200000000)).mono N36.camp))
    (by rw [sumCast36,QN_cast]; exact Scale.Mod.mono (Scale.Mod.add (N36.mq (by decide:3500≤200000000))
      (N36.mq (by decide))) N36.camp)
theorem dial_mesh:dial.HasMesh (-amplitude) amplitude dawnStep dawnStep:=by
  have e:amplitude = -amplitude+((QN 3500+QN 3500:fixed ℕ):fixed ℝ)*dawnStep:=by
    rw [sumCast36,QN_cast]
    unfold dawnStep
    field_simp [(Q_pos 3500).ne']
    ring
  nth_rw 2 [e]
  exact Grain.line_mesh ((div_pos (Q_pos _) (Q_pos _)).le)
theorem dial_zero:0 ∈ dial:=by
  rw [dial,Grain.line_mem]
  refine ⟨QN 3500,?_, ?_⟩
  · refine (ask (ad start (QN 3500)) _).use ?_
    rintro ⟨_,n⟩; omega
  rw [QN_cast]
  unfold dawnStep
  rw [mul_div_cancel₀ _ (Q_pos 3500).ne',neg_add_cancel]
theorem dial_card:(dial.card:fixed ℝ)≤Q 3500+Q 3500+1:=by
  unfold dial
  apply Grain.line_card.trans
  rw [sumCast36,QN_cast]
theorem dial_box {κC:HX.Sig Camp.main.G} {C:HX Camp.main.G κC} {V:C.Obj} {X:V.Flag} (hx:X.On dial):
    X.box amplitude:=by
  have h:=hx.within
  rw [dial_mesh.lo,dial_mesh.hi] at h
  exact h
def Sized (x:fixed ℝ):=
  0<x∧pin.Mod x∧pin.Mod x⁻¹
def Wide (x:fixed ℝ):=
  wickRatio*Q 1000001≤x∧pin.Mod x
theorem Wide.sized {x} (h:Wide x):Sized x:=
  by
    have p:=mul_pos (inv_pos.mpr (Q_pos 10000000)) (Q_pos 1000001)
    refine ⟨p.trans_le h.1,h.2,B35.down (N36.mq (by decide:10000000≤30000000))
      (inv_pos.mpr (p.trans_le h.1)).le ?_⟩
    rw [inv_le_comm₀ (p.trans_le h.1) (Q_pos _)]
    exact (le_mul_of_one_le_right (inv_pos.mpr (Q_pos _)).le (N36.one _)).trans h.1
def allowance (s:Slot):=
  Q 4200*((1+s.nu)*(s.mu+wickRatio)+s.self)
end VF
end
end
-- Unit OAI.NumberTheory.RankCircuits.VF.Setups
section
noncomputable section
namespace Archive
open NSA.Pin35
open NSA Growth ScaleSeq Square Igneous
private lemma diffJob [PlaceAPI] {E:EC.Env} (j:EC.Job E)
    (p:Nat.Primes) (ne:p ≠ E.ell):
    diffLog j.K p≤Real.log p.val-Real.log ‖(E.C:Cp p)‖:=by
  apply (PlaceAPI.diffLog_le j.K p).trans
  have eu: ‖(E.ℓ:Cp p)‖ = 1:=
    cp_norm_nat_unit.mpr fun h=>
      ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop E.ell.prop).mp h))
  have pos:(E.C:Cp p) ≠ 0:=by exact_mod_cast E.C_pos.ne'
  apply sub_le_sub_left
  apply Real.log_le_log (norm_pos_iff.mpr pos)
  obtain ⟨k,h⟩:=j.degree
  have eq:=congrArg (fun d:ℕ=> ‖(d:Cp p)‖) h
  push_cast at eq
  rw [norm_mul,norm_pow,eu,one_pow,mul_one,norm_mul] at eq
  rw [eq]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [cp_norm_nat]
  simpa using Padic.norm_int_le_one (p:=p.val) k
theorem diffStaff [PlaceAPI] (z:Archive) (p:HPrime) (ne:p ≠ z.main.q):
    gR6 (2) (z.k.diff p) (1):=by
  by_cases h:z.k.Ram p
  · let d:=fun q:Nat.Primes=>Real.log q.val-Real.log ‖(z.E.C:Cp q)‖
    have hp:=z.staff.ram p h
    change p ≠ std z.E.ell at ne
    have b:z.k.diff p≤std (z.E.bad.sup' ⟨_,z.E.ell_bad⟩ d):=by
      revert hp ne
      refine (ask (ad (ad start z.job) p) _).use ?_
      rintro ⟨⟨_,K⟩,p⟩ hp ne
      exact le_trans (diffJob K _ ne) (Finset.le_sup' d hp)
    exact ld6 (z.k.diff_nonneg _) b (grow_std _)
  · rw [z.k.diff_zero h]
    exact Growth.Grow.zero _
theorem numStd (p:Nat.Primes):gR6 (2) (HPrime.num (std p)) (1):=by
  have:HPrime.num (std p)=std (p.val:ℝ):=by
    refine (ask start _).use ?_
    rintro _; rfl
  rw [this]; exact grow_std _
theorem neMainQ (z:Archive) (p:Nat.Primes) (h:p.val<11):
    std p ≠ z.main.q:=by
  change std p ≠ std z.E.ell
  apply mt std_inj.mp
  exact ne_of_apply_ne Subtype.val (h.trans_le z.E.ell_large).ne
theorem sepStd (p q:Nat.Primes) (h:p.val ≠ q.val):std p ≠ std q:=by
  apply mt std_inj.mp; exact ne_of_apply_ne Subtype.val h
variable [PlaceAPI] (z:Archive)
def fixture:SQ.Fixture z.main where
  p₀:=std (⟨2,by decide⟩:Nat.Primes)
  p₁:=std (⟨3,by decide⟩:Nat.Primes)
  p₂:=std (⟨5,by decide⟩:Nat.Primes)
  has₀:=Camp.main.standard_mem _
  ne₀:=neMainQ z _ (by decide)
  num₀:=numStd _
  has₁:=Camp.main.standard_mem _
  ne₁:=neMainQ z _ (by decide)
  num₁:=numStd _
  has₂:=Camp.main.standard_mem _
  ne₂:=neMainQ z _ (by decide)
  num₂:=numStd _
  ne₀₁:=sepStd _ _ (by decide)
  ne₀₂:=sepStd _ _ (by decide)
  ne₁₂:=sepStd _ _ (by decide)
  small:=numStd _
  ram p h:=by
    have hp:=z.staff.ram p h
    have b:p.num≤std (z.E.C:ℝ):=by
      revert hp
      refine (ask (ad start p) _).use ?_
      rintro ⟨_,p⟩ hp
      exact_mod_cast z.E.bad_le p hp
    exact ld6 (zero_le_two.trans p.num_two_le) b (grow_std _)
  diff:=diffStaff z
  effective:=z.effective
omit [PlaceAPI] in theorem logBound {x:Scale} (h:x.v≤Q 100000000):
    0≤hlog x.v∧hlog x.v≤hlog (Q 100000000):=by
  have h1:1≤x.v:=one_le_two.trans x.two_le
  revert h h1
  refine (ask (ad (ad start x.v) (Q 100000000)) _).use ?_
  rintro ⟨⟨_,v⟩,B⟩ h h1
  exact ⟨Real.log_nonneg h1,Real.log_le_log (one_pos.trans_le h1) h⟩
abbrev squareAt (n:ℕ) (h:n<90000000) (h':200≤n):SQ.Setup z.main where
  toFixture:=z.fixture
  g:=QS n
  f:=QS (n+1)
  W:=QS (n+2)
  T:=QS (n+3)
  J:=QS (n+4)
  R:=QS (n+5)
  Ω:=QS (n+6)
  gaps:=by
    refine ⟨lt_of_le_of_lt bot_le (QS_strictMono (show 0<n by omega)),?_,?_,?_,?_,?_,?_,?_⟩
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (Nat.lt_succ_self _)
    · exact QS_strictMono (show n+6<200000000 by omega)
  logR:=by
    have h0:=QS_strictMono.monotone (Nat.zero_le n)
    have hr:=QS_strictMono (show n+5<100000000 by omega)
    have t:=logBound (x:=QS (n+5)) (K36.cap (QS_cmp (n+5)).1 (Q_gap (show n+5<100000000 by omega)) (Q_pos _)).le
    exact (B35.down (VF.N36.logM _) t.1 t.2).mono h0
  logn:=by
    have:=QS_strictMono.monotone h'
    change (QS n).Mod (hlog (Q 1000000000))
    exact (VF.N36.logM _).mono (QS_strictMono.monotone (Nat.zero_le n))
  logdg:=by
    have m:=(VF.N36.mq (le_refl 200)).pow 8
    exact Scale.Mod.mono (Growth.Grow.trans
      (Growth.Grow.weaken (field_deg z.E).2) m) (QS_strictMono.monotone h')
  cover p _ c:=
    (z.main_primes p).mpr (c.trans (K36.cap
      (K36.pow (QS_cmp (n+5)).1 2)
      (Q_gap (show n+5<100000000 by omega)) (Q_pos _)).le)
abbrev torque:=z.squareAt 500000 (by decide) (by decide)
abbrev vb:=z.squareAt 900000 (by decide) (by decide)
abbrev vf:=z.squareAt 40000000 (by decide) (by decide)
example:z.torque.Ω<z.vb.g:=QS_strictMono (by decide:500000+6<900000)
end Archive
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Basic
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
def dg (F:X.Flag) (k:t.Speed:=t.fast):G.R:=
  F.lift fun U=>a.d U k
theorem legal_dg [C.Compact]:Legal (@dg G _ C _ H t W):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ a=>
  plot_fun fun _ r3 _ f=>plot_fun fun _ r4 _ k=>
    by
      have h:=((legal_d.map ((((x.reindex r1).reindex r2).reindex r3).reindex r4)).app (((y.reindex r2).reindex r3).reindex r4)).app ((a.reindex r3).reindex r4)
      refine ((Flag.legal_lift.map ((((x.reindex r1).reindex r2).reindex r3).reindex r4)).app (f.reindex r4)).app (plot_fun fun _ r _ u=> ?_)
      exact ((h.reindex r).app u).app (k.reindex r)
variable [W.Sound]
def dye (hp:p ∈ t.primes):CutMap X (X' p):=
  ⟨a.red p,a.red_mono hp,a.red_bot hp,a.red_top hp,(((legal_red.app (legal_all X)).app a.legal_hot).app (legal_all a)).app (legal_all p)⟩
open Classical in
def dy (p:HPrime) (F:X.Flag):(X' p).Flag:=
  if hp:p ∈ t.primes then (a.dye hp).map F else 0
omit [W.Sound] in
theorem legal_dye:Legal (@dye G _ C _ H t W):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p=>
  plot_fun fun _ r3 _ a=>plot_fun fun _ r4 _ _=>plot_fun fun _ r5 _ _=>
    (((legal_red.map (((((x.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)).app ((((y.reindex r2).reindex r3).reindex r4).reindex r5)).app (((a.reindex r4).reindex r5))).app (((p.reindex r3).reindex r4).reindex r5)
set_option maxHeartbeats 500000 in
omit [W.Sound] in
theorem legal_dy:Legal (@dy G _ C _ H t W):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ a=>
  plot_fun fun _ u _ sound=>plot_fun fun _ r3 _ p=>plot_fun fun _ r4 _ f=>
    by
      classical
      have v:=((((y.reindex r2).reindex u).reindex r3).reindex r4).app (p.reindex r4)
      refine plot_dite ?_ ?_ (plot_fun fun _ r _ _=>Flag.legal_zero.map (v.reindex r))
      · have hp:=(p.reindex r4)
        dsimp only [Membership.mem]
        apply Transfer.Prog.plot_readProp
        with_reducible repeat' first | assumption | exact (legal_all _).plot | apply Transfer.Prog.plot_push
      · refine plot_fun fun _ r _ h=> ?_
        have dr:=(((((legal_dye.map (((((x.reindex r1).reindex r2).reindex u).reindex r3).reindex r4)).app ((((y.reindex r2).reindex u).reindex r3).reindex r4)).app (p.reindex r4)).app (((a.reindex u).reindex r3).reindex r4)).app ((sound.reindex r3).reindex r4)).reindex r
        exact (((CutMap.legal_map.map ((((((x.reindex r1).reindex r2).reindex u).reindex r3).reindex r4).reindex r)).app (v.reindex r)).app (dr.app h)).app (f.reindex r)
lemma cut_dy (hp:p ∈ t.primes) (F:X.Flag) (x):
    (a.dy p F).cut x=a.red p (F.cut x):=by rw [dy,dite_eq_left hp]; rfl
lemma dy_eq (hp:p ∈ t.primes) (F:X.Flag):
    a.dy p F=(a.dye hp).map F:=dite_eq_left hp
end Square.Curve.Bundle
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.VF.Dawn
section
noncomputable section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
instance campLight (c:Camp):c.G.Light c.primes:=by
  constructor; exact (c.u.light_mod c.primes).mono N36.camp
variable {z:Archive}
structure Junction (o:Output z) (b:Slot→HPrime→z.main.G.R):Prop where
  legal:Legal b
  nonneg {s:Slot}:s.Good pin→ ∀p,z.main.Has p→0≤b s p
  sum {s:Slot}:s.Good pin →
    Scale.sumOn z.main.primes (b s)≤z.main.G.res (allowance s)
  lowHigh {L H s t:Slot} {p:HPrime} {k:fixed ℕ}:
    L.Good pin→H.Good pin→s≤L→t≤H →
    much36 (2) (1) (p.num)→pin.Mod p.num→z.main.Pairing s t p k→ ∀u,
    let lo:=(z.main.loOn s t L p).image (z.main.paint L p .canon ((o.Y L).cut u))
    let hi:=(z.main.hiOn s t H p).image (z.main.paint H p .canon ((o.Y H).cut u))
    lo.leak hi≤b L p∧hi.leak lo≤b H p
variable [PlaceAPI]
structure Dawn (o:Output z):Prop where
  onY (s):(o.Y s).On dial
  onK (x):(o.K x).On dial
  stable31 {s:Slot}:s.Good pin→ ∀u,
    z.main.Stable s (QS 31000000) ((o.Y s).cut u)
  spectator {s:Slot}:s.Good pin →
    ∀(P:z.k.mat z.Spect z.Spect),pin.Mod (NF.price P/z.main.n)→ ∀u,
      HX.LeAt (NSA.Scale.eye pin _) ((z.main.ver s (z.k.strand _ P)).image ((o.Y s).cut u)) ((o.Y s).cut u)
  res {s t:Slot}:s.Good pin→t.Good pin→t≤s→ ∀u,
    (z.main.res s t).image ((o.Y s).cut u)=(o.Y t).cut u
  length {s t:Slot}:s.Good pin→t.Good pin→ ∀u,
    aeq36 (z.main.G.res pin.v) (((o.Y s).cut u).dim/z.main.G.res s.mu) (((o.Y t).cut u).dim/z.main.G.res t.mu)
  budget {s:Slot}:s.Good pin→ ∀u,
    - (z.vf.body s 0).d ((o.Y s).cut u)≤z.main.G.res (allowance s)
  junction: ∃ b,Junction o b
  vx {x y}:Sized x→Sized y→ ∀c,z.main.Pass x y (z.main.scalar c)→ ∀u,
    HX.LeAt (NSA.Scale.eye pin _) ((z.main.vx x y (z.main.scalar c)).image ((o.K x).cut u)) ((o.K y).cut u)
  ev {s:Slot} {x}:s.Good pin→Sized x→ ∀u,
    HX.LeAt (NSA.Scale.eye pin _) ((z.main.ev s x).image ((o.K x).cut u)) ((o.Y s).cut u)
  lengthK {s:Slot} {x}:s.Good pin→Wide x→ ∀u,
    aeq36 (z.main.G.res gS.v) (((o.K x).cut u).dim/z.main.G.res x) (((o.Y s).cut u).dim/z.main.G.res s.mu)
  budgetK {x}:Wide x→ ∀u,
    - (z.main.sec x).d ((o.K x).cut u)/z.main.G.res x≤z.main.G.res (Q 4200)
namespace Dawn
variable {o:Output z}
theorem stable (d:Dawn o) {s:Slot} (hs:s.Good pin) (u):
    z.main.Stable s pin ((o.Y s).cut u):=
  (d.stable31 hs u).weaken (QS_strictMono.monotone (by decide:30000000≤31000000))
theorem boxY (d:Dawn o) (s):(o.Y s).box amplitude:=dial_box (d.onY s)
theorem boxK (d:Dawn o) (x):(o.K x).box amplitude:=dial_box (d.onK x)
end Dawn
end VF
end
end
-- Unit OAI.NumberTheory.RankCircuits.VF.Cost
section
noncomputable section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable (z:Archive)
def sectionCost (x:fixed ℝ) (X:(z.main.V x).Flag):=
  - (z.main.sec x).dg X/z.main.G.res x
private lemma lgCost36 {G:Scale} {κC:HX.Sig G} {κH:HX.Sig G} {C:HX G κC} {H:HX G κH} {t:Roof G}
    {W:Curve C H t} [C.Compact] {X:C.Obj} {Y:HPrime→H.Obj}
    (a:W.Bundle X Y) (b:G.R):Legal (fun F=> -a.dg F/b):=by
  simp only [div_eq_mul_inv]
  have d:=((Curve.Bundle.legal_dg.app (legal_all X)).app a.legal_hot).app (legal_all a)
  exact legal_fun fun _ _ f=>(Scale.legal_mul.map (Scale.legal_neg.map
    ((d.map f).app (legal_all t.fast).plot))).app (legal_all b⁻¹).plot
theorem legal_sectionCost (x):Legal (sectionCost z x):=
  lgCost36 _ _
variable [PlaceAPI]
def highCost (X:(z.main.X hiSlot).Flag):=
  - (z.vf.body hiSlot 0).dg X/z.main.G.res hiSlot.mu
def lowCost (s:Slot) (X:(z.main.X s).Flag):=
  - (z.vf.body s 0).dg X/z.main.G.res (wickRatio*s.nu)
theorem legal_highCost:Legal (highCost z):=
  lgCost36 _ _
theorem legal_lowCost (s):Legal (lowCost z s):=
  lgCost36 _ _
structure Ready (X:(z.main.X hiSlot).Flag):Prop where
  box:X.box amplitude
  height:highCost z X≤z.main.G.res (Q 3000)
  spectator (P:z.k.mat z.Spect z.Spect):
    NF.OK P→NF.ht P/z.main.n≤(Q 38000000)⁻¹ →
    z.main.Full (z.k.strand _ P) →
    (QS 35000000).Tiny (X.leak (z.main.ver hiSlot (z.k.strand _ P)) X).val
end VF
end
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Flare
open NSA renaming legal_fun → l6, plot_fun → p6, legal_all → a6, Arr → A6, ProdObj → O6
section
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX VF
variable {g:Scale} {z:Archive} {s:Slot}
abbrev display (s:Slot) (o:Output z):(wharf z s).Pt:=
  (wharf z s).project (o.Y s) (o.Y s).fits_same
theorem legal_display:Legal (display (z:=z)):=by
  unfold display
  refine l6 fun _ _ hs=>p6 fun _ r _ ho=> ?_
  have s:=hs.reindex r
  exact ((Arena.Obj.legal_project.map ((legal_wharf (z:=z)).map s)).app
    ((Output.legal_Y.map ho).app s)).app (plot_proof _)
variable [PlaceAPI]
structure Flare (z:Archive) where
  torch:Torch z
  Y:Dome z.E→Output z
  legal_Y:Legal Y
  dawn {p}:NS p→Dawn (Y p)
  charge {p:Dome z.E}:NS p→p.Diagonal→ ∀{x},Wide x →
    leq36 (2) (sectionCost z x ((Y p).K x)) (Camp.main.G.res p.charge)
  rough {p:Dome z.E}:NS p→ ∀{x},Wide x →
    leq36 (2) (sectionCost z x ((Y p).K x)) (Camp.main.G.res (2^z.E.r*p.charge))
  shines {s:Slot}:s.Good gS→Beacon torch (fun p=>display s (Y p))
  glimmers {s:Slot}:Low s→Remote torch (fun p=>display s (Y p))
namespace Flare
variable (f:Flare z)
abbrev pt (s:Slot) (p:Dome z.E):=display s (f.Y p)
theorem legal_pt:Legal f.pt:=
  l6 fun _ _ s=>p6 fun _ r1 _ u=>
    (legal_display.map (s.reindex r1)).app (f.legal_Y.map u)
theorem beacon (hs:s.Good gS):Beacon f.torch (f.pt s):=f.shines hs
theorem remote (hs:Low s):Remote f.torch (f.pt s):=f.glimmers hs
end Flare
end Igneous.Freeze
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Board.Core
section
noncomputable section
namespace Pas
open NSA Growth
open NSA.Pin21
section
variable {S:Obj.{0}}
private def n36 (x:Arr S (fixed Int)):Arr S (fixed Int):=by
 refine (im (ad (ad start S) x) _).pick ?_
 rintro ⟨⟨_,S⟩,x⟩;exact -x
private def ac36 (c:Hy Int) (x:Arr S (fixed Int)):Arr S (fixed Int):=by
 refine (im (ad (ad (ad start S) c) x) _).pick ?_
 exact fun t=>t.1.2 • t.2
private lemma neg36 (x:Arr S (fixed Int)):-x=n36 x:=by
 apply arr_ext;intro i
 rw [Arr.neg_apply]
 refine (ask (ad (ad (ad start S) x) i) _).use ?_
 rintro ⟨⟨⟨_,S⟩,x⟩,i⟩;rfl
private lemma mul36 (c:Hy Int) (x:Arr S (fixed Int)):c • x=ac36 c x:=by
 apply arr_ext;intro i
 rw [grid_smul]
 refine (ask (ad (ad (ad (ad start S) c) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,c⟩,x⟩,i⟩;rfl
open NSA.Transfer.Prog renaming plot_read → rP6, plot_push → pP6
variable {J:Probe} {u:J→Obj.{0}} {m:J→fixed ℕ}
 {x:∀i,HP (u i) (HFin (m i))} {f:∀i,Arr (u i) (fixed ℤ)}
set_option maxHeartbeats 550000 in
private lemma nP6 (a:Plot u) (b:Plot f):Plot (fun i=>-f i):=by
 simp only [neg36,n36,Image.pick,ad,extend,start]
 exact rP6 _ _ _ (pP6 _ _ (pP6 _ _ (a6 _).plot a) b)
set_option maxHeartbeats 550000 in
private lemma sP6 {c:J→fixed ℤ} (a:Plot u) (d:Plot c) (b:Plot f):Plot (fun i=>c i • f i):=by
 simp only [mul36]
 let C (i:J):=ad (ad (ad start (u i)) (c i)) (f i)
 let F (t:(t:(_ : (_ : Unit) × Type) × ℤ) × (t.1.2→ℤ)):=t.1.1.2→ℤ
 let g:∀t,F t:=fun t=>t.1.2 • t.2
 have w (i:J):Transfer.Prog.Fits _ F g (C i).e (Arr (u i) (fixed ℤ)):=by
  obtain ⟨j,s,e⟩:=(C i).ok
  exact Transfer.Prog.fits _ _ _ _ _ _ ((C i).sound e) ((im (C i) (Arr (u i) (fixed ℤ))).val.get e)
 have y:Plot (fun i=>(C i).e):=by
  dsimp only [C,ad,extend,start]
  exact pP6 _ _ (pP6 _ _ (pP6 _ _ (a6 _).plot a) d) b
 exact rP6 _ _ _ (h:=w) y
set_option maxHeartbeats 550000 in
private lemma hP6 (a:Plot u) (b:Plot m) (d:Plot x) (g:Plot f):Plot (fun i=>hpShift (x i) (f i)):=by
 simp only [hpShift,Image.pick,ad,extend,start]
 exact rP6 _ _ _ (pP6 _ _ (pP6 _ _ (pP6 _ _ (pP6 _ _ (a6 _).plot a) b) d) g)
set_option maxHeartbeats 550000 in
private lemma oP6 (a:Plot u) (b:Plot m) (d:Plot x):Plot (fun i=>hpNode (x i)):=by
 simp only [hpNode,Image.pick,ad,extend,start]
 exact rP6 _ _ _ (pP6 _ _ (pP6 _ _ (pP6 _ _ (a6 _).plot a) b) d)
end
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
structure Board (S:Obj.{0}) (X:C.Obj) where
  seat:zMat S→X.End
  mount:zMat S→zMat S→X.Aut
  seat_legal:Legal seat
  mount_legal:Legal mount
structure Dial (S:Obj.{0}) (X:C.Obj) where
  fire:(A6 S (fixed ℤ))→X.Aut
  fire_legal:Legal fire
variable {S:Obj.{0}} {X:C.Obj}
instance:Law (Board S X) (((internalSpace Dyn.{0}).hom C.zoneSpace).prod
    ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{0}).hom C.zoneSpace))):=
  Law.pull (fun b=>(b.seat,b.mount))
instance:Law (Dial S X) ((internalSpace Dyn.{0}).hom C.zoneSpace):=
  Law.pull Dial.fire
instance:AllLegal (Board S X):=
  ⟨fun b I=>⟨b.seat_legal I,b.mount_legal I⟩⟩
instance:AllLegal (Dial S X):=
  ⟨fun d=>d.fire_legal⟩
instance:CoeFun (Dial S X) (fun _=>(A6 S (fixed ℤ))→X.Aut):=
  ⟨Dial.fire⟩
theorem Dial.legal_fire:Legal (@Dial.fire G _ C):=
  l6 fun _ _ hS=>
  p6 fun _ r1 _ hX=>
  p6 fun _ r2 _ hd=>
    hd
theorem Dial.legal_mk:Legal (@Dial.mk G _ C):=
  l6 fun _ _ hS=>
  p6 fun _ r1 _ hX=>
  p6 fun _ r2 _ hd=>
  p6 fun _ r3 _ ha=>
    (hd.reindex r3)
namespace Board
theorem legal_seat:Legal (@seat G _ C):=
  l6 fun _ _ hS=>
  p6 fun _ r1 _ hX=>
  p6 fun _ r2 _ hb=>
    hb.1
theorem legal_mount:Legal (@mount G _ C):=
  l6 fun _ _ hS=>
  p6 fun _ r1 _ hX=>
  p6 fun _ r2 _ hb=>
    hb.2
theorem legal_mk:Legal (@mk G _ C):=
  l6 fun _ _ hS=>
  p6 fun _ r1 _ hX=>
  p6 fun _ r2 _ ha=>
  p6 fun _ r3 _ hb=>
  p6 fun _ r4 _ hc=>
  p6 fun _ r5 _ hd=>
    ⟨(((ha.reindex r3).reindex r4).reindex r5),((hb.reindex r4).reindex r5)⟩
variable (b:Board S X)(d:Dial S X)(a:fixed ℤ)
  {m:fixed ℕ} (x:HP S (HFin m)) (z:A6 S (fixed ℤ))
def shift:X.Aut:=
  b.mount (hpShift x z) (hpShift x (-z))
def turn:X.Aut:=
  (d (a • hpNode x))⁻¹*b.shift x (-z)*d (a • hpNode x)
def synth:X.Aut:=
  d (a • z)*b.turn d a x z
set_option maxHeartbeats 550000 in
theorem legal_shift:Legal (@shift G _ C):=
  l6 fun _ _ s=>p6 fun _ r1 _ v=>p6 fun _ r2 _ b=>
  p6 fun _ r3 _ m=>p6 fun _ r4 _ x=>p6 fun _ r5 _ z=>
    by
      have X:=(x.reindex r5)
      have S:=(((((s.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5)
      have M:=((m.reindex r4).reindex r5)
      refine ((((legal_mount.map S).app ((((v.reindex r2).reindex r3).reindex r4).reindex r5)).app (((b.reindex r3).reindex r4).reindex r5)).app (hP6 S M X z)).app (hP6 S M X (nP6 S z))
set_option maxHeartbeats 550000 in
theorem legal_turn:Legal (@turn G _ C):=
  l6 fun _ _ s=>p6 fun _ r1 _ v=>p6 fun _ r2 _ b=>
  p6 fun _ r3 _ d=>p6 fun _ r4 _ a=>p6 fun _ r5 _ m=>
  p6 fun _ r6 _ x=>p6 fun _ r7 _ z=>
    by
      have S:=(((((((s.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
      have V:=((((((v.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
      have M:=((m.reindex r6).reindex r7)
      have A:=(((a.reindex r5).reindex r6).reindex r7)
      have X:=(x.reindex r7)
      have D:=((Dial.legal_fire.map S).app V).app ((((d.reindex r4).reindex r5).reindex r6).reindex r7)
      have U:=HX.Obj.Iso.legal_mul.map V
      have B:=((((legal_shift.map S).app V).app (((((b.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)).app M).app X
      have H:=D.app (sP6 S A (oP6 S M X))
      exact (U.app ((U.app ((HX.Obj.Iso.legal_inv.map V).app H)).app (B.app (nP6 S z)))).app H
set_option maxHeartbeats 550000 in
theorem legal_synth:Legal (@synth G _ C):=
  l6 fun _ _ s=>p6 fun _ r1 _ v=>p6 fun _ r2 _ b=>
  p6 fun _ r3 _ d=>p6 fun _ r4 _ a=>p6 fun _ r5 _ m=>
  p6 fun _ r6 _ x=>p6 fun _ r7 _ z=>
    by
      have S:=(((((((s.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
      have V:=((((((v.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)
      have A:=(((a.reindex r5).reindex r6).reindex r7)
      have D:=((Dial.legal_fire.map S).app V).app ((((d.reindex r4).reindex r5).reindex r6).reindex r7)
      refine ((HX.Obj.Iso.legal_mul.map V).app (D.app ?_)).app
        ((((((((legal_turn.map S).app V).app (((((b.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)).app ((((d.reindex r4).reindex r5).reindex r6).reindex r7)).app A).app ((m.reindex r6).reindex r7)).app (x.reindex r7)).app z)
      exact sP6 S A z
structure Covers [HIdx S] (ok:zMat S→Prop):Prop where
  cheap {P}:gR6 (2) (zHt P) (1)→ ok P
  add {P Q}:ok P→ ok Q→b.seat (P+Q)=b.seat P+b.seat Q
  mul {P Q}:ok P→ ok Q→b.seat (P*Q)=b.seat P*b.seat Q
  one:b.seat 1=1
  mount {P Q}:ok P→ ok Q→P*Q=1→Q*P=1→(b.mount P Q).hom=b.seat P
namespace Covers
variable [HIdx S] {b} {ok:zMat S→Prop} (h:b.Covers ok)
include h
lemma weaken {ok':zMat S→Prop} (hc: ∀{P},gR6 (2) (zHt P) (1)→ ok' P)
    (hw: ∀{P},ok' P→ ok P):b.Covers ok':=
  ⟨hc,fun hp hq=>h.add (hw hp) (hw hq),
    fun hp hq=>h.mul (hw hp) (hw hq),h.one,fun hp hq=>h.mount (hw hp) (hw hq)⟩
lemma slim:b.Covers (fun P=>gR6 (2) (zHt P) (1)):=h.weaken id h.cheap
lemma ok_zero:ok 0:=h.cheap (by rw [zHt_zero]; exact Growth.Grow.zero _)
lemma ok_one:ok 1:=h.cheap (by rw [zHt_one]; exact Growth.Grow.zero _)
lemma zero:b.seat 0=0:=by simpa using (h.add h.ok_zero h.ok_zero).symm
lemma shift {x:HP S (HFin m)} {z:A6 S (fixed ℤ)}
    (hP:ok (hpShift x z)) (hQ:ok (hpShift x (-z))) (hz:hpFree x z):
    (b.shift x z).hom=b.seat (hpShift x z):=by
  have hz':hpFree x (-z):=by
    rw [neg36]
    revert hz
    refine (ask (ad (ad (ad (ad start S) m) x) z) _).use ?_
    rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,z⟩ hz
    exact hz.map (-·)
  exact h.mount hP hQ (by rw [← hpShift_add _ _ _ hz',add_neg_cancel,hpShift_zero])
    (by rw [← hpShift_add _ _ _ hz,neg_add_cancel,hpShift_zero])
end Covers
end Board
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Numbers
section
noncomputable section
namespace Pas
open NSA Growth ScaleSeq
open NSA.Pin35
open Igneous (pencilWidth pencilWidthN shearBase)
def volLong:fixed ℕ:=pencilWidthN*QN 10000000^(20:ℕ)
def volExtra:fixed ℕ:=pencilWidthN*QN 10000000^(21:ℕ)
theorem volLong_real:(volLong:fixed ℝ)=pencilWidth*Q 10000000^(20:ℕ):=by
  unfold volLong
  rw [hnatCast_mul,hnatCast_pow,Igneous.pencilWidthN_cast,QN_cast]

theorem volExtra_real:(volExtra:fixed ℝ)=pencilWidth*Q 10000000^(21:ℕ):=by
  unfold volExtra
  rw [hnatCast_mul,hnatCast_pow,Igneous.pencilWidthN_cast,QN_cast]

def drive:fixed ℤ:=hfloor (shearBase/(pencilWidth*Q 10000000^(22:ℕ)))
def tick:fixed ℝ:=drive/shearBase
def ticks (z:fixed ℝ):fixed ℤ:=hfloor (z/tick)
open NSA.Transfer
def tickMany {S:Obj.{0}} (z:A6 S (fixed ℝ)):A6 S (fixed ℤ):=
  by
    refine (im (ad (ad (ad start S) z) tick) _).pick ?_
    rintro ⟨⟨⟨_,S⟩,z⟩,t⟩
    exact fun s=> ⌊z s/t⌋
lemma tickMany_apply {S:Obj.{0}} (z:A6 S (fixed ℝ)) (s:S):
    tickMany z s=ticks (z s):=by
  refine (ask (ad (ad (ad (ad start S) z) tick) s) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,z⟩,t⟩,s⟩
  rfl
private lemma hfloor_cmp (x:fixed ℝ):
    x-1≤hfloor x∧(hfloor x:fixed ℝ)≤x:=by
  have e:=Cash.NSARules.hyper_floor x
  exact ⟨(sub_lt_iff_lt_add.mpr e.2).le,e.1⟩
theorem drive_round :
    let x:=shearBase/(pencilWidth*Q 10000000^(22:ℕ))
    x-1≤(drive:fixed ℝ)∧(drive:fixed ℝ)≤x:=hfloor_cmp _
theorem tick_def:tick=drive/shearBase:=rfl
private lemma d36:0<(drive:Hy ℝ)∧drive*K.P*K.B^22≤K.S ∧
    K.S≤drive*(2*(K.P*K.B^22)):=
  K36.floor K.p (zero_lt_one.trans_le (K.bp _)) K.limit drive_round
private def t36:=K36.tick K.p (K.bp _) K.s d36
lemma drive_pos:0<drive:=by
  apply (hintCast_strictMono (α:=ℝ)).lt_iff_lt.mp
  rw [hintCast_zero]; exact d36.1
lemma tick_pos:0<tick:=div_pos d36.1 K.s
private lemma floor36:hfloor 0=0:=by
  refine (ask start _).use ?_
  rintro _; exact Int.floor_zero
lemma ticks_zero:ticks 0=0:=by unfold ticks; rw [zero_div,floor36]
theorem ticks_round (z:fixed ℝ):
    z/tick-1≤ticks z∧(ticks z:fixed ℝ)≤z/tick:=hfloor_cmp _
theorem ticks_phase (z:fixed ℝ):
    |ticks z*tick-z| ≤tick:=by
  have h:=ticks_round z
  rw [le_div_iff₀ tick_pos,sub_le_iff_le_add,div_le_iff₀ tick_pos,add_mul,one_mul] at h
  rw [abs_le]; exact ⟨neg_le_sub_iff_le_add.mpr h.1,(sub_nonpos.mpr h.2).trans tick_pos.le⟩
def TwoSize (m:fixed ℕ):Prop:= ∃ b:fixed ℕ,m=2^b
namespace TwoSize
variable {m m':fixed ℕ}
lemma pos:TwoSize m→0<m:=by
  rintro ⟨i,rfl⟩
  obtain ⟨j,s,h⟩:=exists_rep_hy i
  exact (truth32 (Lift.rep_map₂ (· < ·) (rep_std j (0:Nat)) (tr6 h))).mpr
    (Filter.Eventually.of_forall fun _=>pow_pos (by decide) _)
lemma mul:TwoSize m→TwoSize m'→TwoSize (m*m'):=by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩
  obtain ⟨r,s,t,h,k⟩:=pair_rep_hy i j
  have u:=Lift.rep_map₂ (· * ·) (tr6 h) (tr6 k)
  exact ⟨i+j,(u.eq_iff (tr6 (Lift.rep_map₂ (· + ·) h k))).mpr
    (Filter.Eventually.of_forall fun _=>(pow_add ..).symm)⟩
lemma pow (k:ℕ):TwoSize m→TwoSize (m^k):=by
  rintro ⟨i,rfl⟩
  obtain ⟨r,s,h⟩:=exists_rep_hy i
  have u:=Lift.rep_map (fun x:Nat=>x^k) (tr6 h)
  exact ⟨i*std k,(u.eq_iff (tr6 (Lift.rep_map₂ (· * ·) h (rep_std r k)))).mpr
    (Filter.Eventually.of_forall fun _=>(pow_mul ..).symm)⟩
lemma dvd:TwoSize m→TwoSize m'→(m:fixed ℝ)≤m'→m ∣ m':=by
  rintro ⟨i,rfl⟩ ⟨j,rfl⟩ le
  obtain ⟨r,s,t,h,k⟩:=pair_rep_hy i j
  have u:=tr6 h
  have v:=tr6 k
  have g:=(truth32 (Lift.rep_map₂ (· ≤ ·) u v)).mp (hnatCast_le.mp le)
  have d:=tr6 (Lift.rep_map₂ (· - ·) k h)
  refine ⟨(2:Hy Nat)^(j-i),(v.eq_iff (Lift.rep_map₂ (· * ·) u d)).mpr (g.mono ?_)⟩
  intro q e
  rw [← pow_add,Nat.add_sub_of_le ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp e)]
lemma qn (i:ℕ):TwoSize (QN i):=⟨Qbits i,rfl⟩
end TwoSize
abbrev pasFuel:fixed ℝ:=Q 25000000
def Vol (m:fixed ℕ):Prop:=gR6 (pasFuel) ((m:fixed ℝ)) (pencilWidth)
lemma TwoSize.dvd_cabin {m:fixed ℕ} (h:TwoSize m) (hm:Vol m):
    m ∣ pencilWidthN*pencilWidthN:=
  h.dvd ((qn 1000000000).mul (qn 1000000000)) (by
    rw [hnatCast_mul,Igneous.pencilWidthN_cast]
    have t:=Growth.Grow.mul hm
      (Growth.Grow.refl K.P⁻¹)
    change gR6 K.F ((m:Hy ℝ)*K.P⁻¹) (K.P*K.P⁻¹) at t
    rw [mul_inv_cancel₀ K.p.ne'] at t
    exact (mul_inv_le_iff₀ K.p).mp (K36.cap t (Q_gap (by decide:25000000<1000000000)) K.p).le)
lemma vol_volLong:Vol volLong:=
  by unfold Vol; rw [volLong_real,mul_comm]; exact mulLoad36 (K36.pow K.r _) (Growth.Grow.refl _)
lemma vol_volExtra:Vol volExtra:=
  by unfold Vol; rw [volExtra_real,mul_comm]; exact mulLoad36 (K36.pow K.r _) (Growth.Grow.refl _)
lemma twoSize_volLong:TwoSize volLong:=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)
lemma twoSize_volExtra:TwoSize volExtra:=
  (TwoSize.qn _).mul ((TwoSize.qn _).pow _)
lemma volLong_dvd:volLong ∣ pencilWidthN*pencilWidthN:=
  twoSize_volLong.dvd_cabin vol_volLong
lemma volExtra_dvd:volExtra ∣ pencilWidthN*pencilWidthN:=
  twoSize_volExtra.dvd_cabin vol_volExtra
example:much36 (Q 1000000) ((volLong:fixed ℝ)) (volExtra):=
  by rw [volLong_real,volExtra_real]; exact K36.smaller K.p (Q_pos _) (Q_gap (by decide:1000000<10000000)) 20
theorem ticks36 (z:fixed ℝ) (hz:gR6 (pasFuel) (z) (1)):
    much36 (Q 10000000) (|ticks z*tick-z|) (1)∧gR6 (pasFuel) ((ticks z:fixed ℝ)) (pencilWidth):=by
  constructor
  · exact Growth.Grow.trans_much
      (K36.rise (abs_nonneg _) ((ticks_phase z).trans t36.2.1))
      (K36.inv (Q_gap (by decide:10000000<1000000000)))
  · apply K36.floors _ (VF.N36.one _) (ticks_round _)
    rw [div_eq_mul_inv]
    apply mulLoad36 hz
    apply ld6 (inv_pos.mpr tick_pos).le t36.2.2
    rw [mul_comm K.P]
    exact mulLoad36 (Growth.Grow.weaken B35.twice)
      (mulLoad36 (K36.pow K.r _) (Growth.Grow.refl _))
example (z:fixed ℝ) (hz:gR6 (pasFuel) (z) (1)):
    much36 (Q 10000000) (|ticks z*tick-z|) (1)∧gR6 (pasFuel) ((ticks z:fixed ℝ)) (pencilWidth):=ticks36 z hz
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Board.Load
section
noncomputable section
namespace Pas
open NSA Growth
open NSA.Pin35
open Igneous (pencilWidth shearBase)
variable {S A:Obj.{0}} {m:fixed ℕ}
def LoadsMat (P:zMat S):Prop:=
  gR6 (pasFuel) (zHt P) (pencilWidth)
def LoadsOn (r:fixed ℝ) (z:A6 S (fixed ℤ)):Prop:=
  ∀s,gR6 (pasFuel) ((z s:fixed ℝ)) (r)
abbrev LoadsRaw (k:A6 S (fixed ℤ)):=LoadsOn shearBase k
abbrev Loads (z:A6 S (fixed ℤ)):=LoadsOn pencilWidth z
namespace LoadsOn
variable {r:fixed ℝ} {z w:A6 S (fixed ℤ)} {a:fixed ℤ}
lemma zero:LoadsOn r (0:A6 S (fixed ℤ)):=by intro s; simp; exact Growth.Grow.zero _
lemma add (hz:LoadsOn r z) (hw:LoadsOn r w):LoadsOn r (z+w):=by
  intro s; rw [Arr.add_apply,hintCast_add]; exact Grow.add (hz s) (hw s)
lemma neg (hz:LoadsOn r z):LoadsOn r (-z):=by
  intro s; rw [Arr.neg_apply,hintCast_neg]; exact negLoad36 (hz s)
lemma sub (hz:LoadsOn r z) (hw:LoadsOn r w):LoadsOn r (z-w):=
  sub_eq_add_neg z w ▸ hz.add hw.neg
private lemma sc36 (a b:fixed ℤ):Lift.map₂ (fun x y:ℤ=>x • y) a b=a*b:=by
 rw [show (fun x y:ℤ=>x • y)=(·*·) from funext fun x=>funext fun y=>smul_eq_mul x y]
 rfl
lemma smul (hz:LoadsOn r z) (ha:gR6 (pasFuel) ((a:fixed ℝ)) (1)):LoadsOn r (a • z):=by
  intro s; rw [grid_smul,sc36,hintCast_mul]; exact mulLoad36 ha (hz s)
lemma const (ha:gR6 (pasFuel) ((a:fixed ℝ)) (r)):LoadsOn r (iconst S a):=by
  intro s; rw [iconst_apply]; exact ha
lemma comp (hz:LoadsOn r z) (f:A6 A S):LoadsOn r (icomp z f):=by
  intro s; rw [icomp_apply]; exact hz _
lemma raw (hz:Loads z):LoadsRaw z:=by intro s; exact Grow.trans (hz s) K.sh
lemma driven (hz:Loads z):LoadsRaw (drive • z):=by
  intro s; rw [grid_smul,sc36,hintCast_mul]; exact Grow.trans (Grow.mul (Grow.refl _) (hz s))
    (K36.rise (mul_pos d36.1 K.p).le t36.1)
end LoadsOn
lemma hpNode_bdd (x:HP S (HFin m)) (s:S):
    0≤(hpNode x s:fixed ℝ)∧(hpNode x s:fixed ℝ)<m:=by
  refine (ask (ad (ad (ad (ad start S) m) x) s) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,s⟩; norm_num; exact_mod_cast (x.get s).isLt
lemma Vol.node (hm:Vol m) (x:HP S (HFin m)):Loads (hpNode x):=by
  intro s; exact ld6 (hpNode_bdd x s).1 (hpNode_bdd x s).2.le hm
lemma loads_tickMany {z:A6 S (fixed ℝ)} (hz: ∀s,gR6 (pasFuel) (z s) (1)):
    Loads (tickMany z):=by
  intro s; rw [tickMany_apply]; exact (ticks36 _ (hz s)).2
example {z:A6 S (fixed ℤ)} (hz:Loads z):LoadsRaw (-(drive • z)):=hz.driven.neg
lemma zHt_inf [hs:HFinite S] [ha:HFinite A] (x:HP S A) (P:zMat A):
    zHt (hpInf x P)≤zHt P:=by
  have u:HFinite S:=hs
  have v:HFinite A:=ha
  revert u v
  refine (ask (ad (ad (ad (ad start S) A) x) P) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,P⟩ hs ha
  letI:=hs
  letI:=ha
  let:=Fintype.ofFinite S
  let:=Fintype.ofFinite A
  exact zHeight_infM x P
lemma LoadsMat.inf [HFinite S] [HFinite A] (x:HP S A) {P:zMat A}
    (hP:LoadsMat P):LoadsMat (hpInf x P):=by
  exact ld6 (zHt_nonneg _) (zHt_inf x P) hP
lemma LoadsMat.of_limited {P:zMat S} (h:gR6 (2) (zHt P) (1)):LoadsMat P:=by
  exact Grow.trans (Grow.weaken h) K.width
variable [HIdx S]
lemma LoadsMat.zero:LoadsMat (0:zMat S):=by
  apply of_limited; rw [zHt_zero]; exact Growth.Grow.zero _
lemma LoadsMat.one:LoadsMat (1:zMat S):=by
  apply of_limited; rw [zHt_one]; exact Growth.Grow.zero _
lemma LoadsMat.neg {P:zMat S} (hP:LoadsMat P):LoadsMat (-P):=by
  unfold LoadsMat; rw [zHt_neg]; exact hP
lemma LoadsMat.add {P Q:zMat S} (hP:LoadsMat P) (hQ:LoadsMat Q):
    LoadsMat (P+Q):=
  ld6 (zHt_nonneg _) (zHt_add P Q) (Grow.add (by
    rcases max_choice (zHt P) (zHt Q) with e|e <;> rw [e] <;> assumption) K.width)
lemma LoadsMat.mul {P Q:zMat S} (hP:LoadsMat P) (hQ:LoadsMat Q):
    LoadsMat (P*Q):=ld6 (zHt_nonneg _) (zHt_mul P Q) (Grow.add hP hQ)
lemma Vol.shift (hm:Vol m) (x:HP S (HFin m))
    {z:A6 S (fixed ℤ)} (hz:LoadsRaw z):LoadsMat (hpShift x z):=by
  have he:hexp (hlog (Igneous.expU 6000))=Igneous.expU 6000:=by
    have h:0<Igneous.expU 6000:=(Igneous.expU_large 6000).1
    exact exp36 h
  rw [Igneous.log_expU] at he
  have hb:=zHt_hpShift x z (u:=Igneous.U^(6001:ℕ)) (pow_nonneg (ScaleSeq.Q_pos 0).le _) (fun s=>by
    rw [he]
    have h1:(1:(NSA.fixed Real))≤m:=by
      have t:Nonempty (HFin m):=⟨x s⟩
      revert t
      refine (ask (ad start m) _).use ?_
      rintro ⟨_,m⟩ t
      exact_mod_cast (Classical.choice t).pos
    exact le_trans (K.big (hz s))
      (le_mul_of_one_le_left (Igneous.expU_large 6000).1.le h1))
  exact ld6 (zHt_nonneg _) hb (by
    rw [mul_comm]
    apply mulLoad36 _ hm
    apply Grow.add (Grow.weaken (grow_std 6))
    exact K36.pow (Grow.trans (K36.rise (ScaleSeq.Q_pos _).le
      (ScaleSeq.Q_strictMono.monotone (by decide:0≤25000000))) (K36.same _)) _)
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Board.Fits
section
noncomputable section
namespace Pas
open NSA
open NSA.Pin21
variable {S A B:Obj.{0}} {m:fixed ℕ}
def Fits (P:zMat S) (f g:A6 S B):Prop:=
  ∀i j,P i j ≠ 0→f j=g i
lemma Fits.const (P:zMat S) (b:B):Fits P (iconst S b) (iconst S b):=
  fun _ _ _=>by simp only [iconst_apply]
lemma Fits.map {P:zMat S} {f g:A6 S B} (h:Fits P f g) (u:A6 B A):
    Fits P (icomp u f) (icomp u g):=fun i j hp=>by rw [icomp_apply,icomp_apply,h i j hp]
lemma Fits.inf {P:zMat A} {f g:A6 A B} (h:Fits P f g) (x:HP S A):
    Fits (hpInf x P) (icomp f (hpGet x)) (icomp g (hpGet x)):=by
  intro i j hp
  rw [icomp_apply,icomp_apply]
  apply h
  generalize ha:hpGet x i=a,hb:hpGet x j=b
  revert hp ha hb
  refine (askM (ad (ad (ad (ad (ad (ad (ad (ad start S) A) x) P) i) j) a) b) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,P⟩,i⟩,j⟩,a⟩,b⟩ hp ha hb
  change x.get i=a at ha
  change x.get j=b at hb
  change P a b≠0
  rw [←ha,←hb]
  change x.infM P i j≠0 at hp
  unfold Port.infM at hp
  rwa [x.vary_of_fiber _ (x.fiber_of_vary_ne _ hp)] at hp
private lemma eq36 {Γ:Type 1} {C:Context Γ} {B:Obj.{0}} {b:Γ→Type}
    {x y:B} {u v:∀t,b t}
    (_:Val C B b) (h:Val C x (a:=b) u) (k:Val C y (a:=b) v):
    Pin21.Rel C (x=y) (fun t=>u t=v t):=eqV h k
private lemma fr36 {x:HP S A} {f:A6 S B}:
    hpFree x f ↔ ∀i a,f (hpPut x i a)=f i:=by
  refine (askM (ad (ad (ad (ad (ad start S) A) B) x) f) _ (by
    constructor
    repeat' first
      | apply here | apply hereD | apply here1 | apply here1D | apply here2
      | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
      | apply constV | apply emptyV | apply pushV | apply typeV | apply dataD | apply propV
      | apply eq36 | apply iffV | apply everyV | (intro;apply laterV) | rfl
    all_goals try (funext t;exact Eq.refl (t.1.1.2 (t.1.1.1.2.put t.1.2 t.2)=t.1.1.2 t.1.2))
    all_goals try rfl)).use ?_
  intro t;rfl
lemma hpFree.const (x:HP S A) (b:B):hpFree x (iconst S b):=
  fr36.mpr fun i a=>by rw [iconst_apply,iconst_apply]
lemma hpFree.map {C:Obj.{0}} {x:HP S A} {f:A6 S B} (h:hpFree x f) (k:A6 B C):
    hpFree x (icomp k f):=
  fr36.mpr fun i a=>by rw [icomp_apply,icomp_apply,fr36.mp h i a]
lemma hpOrth.get {x:HP S A} {y:HP S B} (h:hpOrth x y):
    hpFree x (hpGet y):=by
      revert h
      refine (ask (ad (ad (ad (ad (ad start S) A) B) x) y) _).use ?_
      rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩ h; exact h.free
lemma hpOrth.node {x:HP S A} {y:HP S (HFin m)} (h:hpOrth x y):
    hpFree x (hpNode y):=by
      revert h
      refine (ask (ad (ad (ad (ad (ad start S) A) m) x) y) _).use ?_
      rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,m⟩,x⟩,y⟩ h; exact h.free.map (fun i=>(i:ℤ))
section
variable {x:HP S A} {P:zMat S} {f g:A6 S (fixed ℤ)}
lemma Fits.neg (h:Fits P f g):Fits P (-f) (-g):=
  fun i j hp=>by rw [Arr.neg_apply,Arr.neg_apply,h i j hp]
lemma Fits.smul (a:fixed ℤ) (h:Fits P f g):Fits P (a • f) (a • g):=
  fun i j hp=>by rw [grid_smul,grid_smul,h i j hp]
lemma Fits.tick {f g:A6 S (fixed ℝ)} (h:Fits P f g):
    Fits P (tickMany f) (tickMany g):=
  fun i j hp=>by rw [tickMany_apply,tickMany_apply,h i j hp]
lemma hpFree.neg (h:hpFree x f):hpFree x (-f):=
  fr36.mpr fun i a=>by rw [Arr.neg_apply,Arr.neg_apply,fr36.mp h]
lemma hpFree.zero (x:HP S A):hpFree x (0:A6 S (fixed ℤ)):=
  fr36.mpr fun i a=>by rw [Arr.zero_apply,Arr.zero_apply]
lemma hpFree.smul (a:fixed ℤ) (h:hpFree x f):hpFree x (a • f):=
  fr36.mpr fun i a=>by rw [grid_smul,grid_smul,fr36.mp h]
lemma hpFree.add (hf:hpFree x f) (hg:hpFree x g):hpFree x (f+g):=
  fr36.mpr fun i a=>by rw [Arr.add_apply,Arr.add_apply,fr36.mp hf,fr36.mp hg]
lemma hpFree.tick {f:A6 S (fixed ℝ)} (hf:hpFree x f):
    hpFree x (tickMany f):=
  fr36.mpr fun i a=>by rw [tickMany_apply,tickMany_apply,fr36.mp hf]
end
lemma hpFree.fits {x:HP S A} {f:A6 S B} (hf:hpFree x f) (M:A6 S (zMat A)):
    Fits (hpVary x M) f f:=by
  intro i j h
  suffices e:hpPut x i (hpGet x j)=j from (congrArg f e).symm.trans (fr36.mp hf i (hpGet x j))
  revert h
  refine (askM (ad (ad (ad (ad (ad (ad start S) A) x) M) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩,i⟩,j⟩ h
  exact x.fiber_of_vary_ne _ h
lemma hpFree.fits_inf {x:HP S A} {f:A6 S B} (hf:hpFree x f) (P:zMat A):
    Fits (hpInf x P) f f:=by
  intro i j h
  suffices e:hpPut x i (hpGet x j)=j from (congrArg f e).symm.trans (fr36.mp hf i (hpGet x j))
  revert h
  refine (askM (ad (ad (ad (ad (ad (ad start S) A) x) P) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,P⟩,i⟩,j⟩ h
  exact x.fiber_of_vary_ne _ h
lemma hpFree.fits_shift {x:HP S (HFin m)} {f:A6 S B} (hf:hpFree x f)
    (z:A6 S (fixed ℤ)):Fits (hpShift x z) f f:=by
  intro i j h
  suffices e:hpPut x i (hpGet x j)=j from (congrArg f e).symm.trans (fr36.mp hf i (hpGet x j))
  revert h
  refine (askM (ad (ad (ad (ad (ad (ad start S) m) x) z) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,z⟩,i⟩,j⟩ h
  exact x.fiber_of_vary_ne _ h
private def qf36 (P:zMat S) (z w:A6 S (fixed ℤ)):=pred
 (ad (ad (ad (ad start S) P) z) w)
 (by rintro ⟨⟨⟨⟨_,S⟩,P⟩,z⟩,w⟩;exact ∀i j,P i j≠0→z j=w i)
private lemma qh36 {P:zMat S} {z w:A6 S (fixed ℤ)} (h:Fits P z w):qf36 P z w:=by
 revert h
 refine (askM (ad (ad (ad (ad start S) P) z) w) _).use ?_
 intro t;exact id
private lemma tilt36 (S A:Type) [Fintype S] [Finite A] (m:ℕ)
 (x:Port S (Fin m)) (y:Port S A) (P:Matrix A A ℤ) (z w:S→ℤ) (h:x.Orth y)
 (f:∀s t,y.infM P s t≠0→z t=w s):
 y.infM P*x.vary (fun i=>shiftM m (z i))=x.vary (fun i=>shiftM m (w i))*y.infM P:=by
 let:=Fintype.ofFinite A
 apply h.symm.intertwine
 intro s a e
 exact congrArg (shiftM m) (f s (y.put s a) fun q=>e ((y.vary_put (fun _=>P) s a).symm.trans q))
set_option maxHeartbeats 1100000 in
lemma hpOrth.shift_inf [HIdx S] [ha:HFinite A]
    {x:HP S (HFin m)} {y:HP S A} (h:hpOrth x y)
    (P:zMat A) {z w:A6 S (fixed ℤ)} (hzw:Fits (hpInf y P) z w):
    hpInf y P*hpShift x z=hpShift x w*hpInf y P:=by
  have a:HFinite A:=ha
  have b:=qh36 hzw
  revert h a b
  refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) A) m) x) y) P) z) w) _).use ?_
  intro t h a f
  exact @tilt36 _ _ t.1.1.1.1.1.1.1.1.2 a t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2 h f
set_option maxHeartbeats 1100000 in
lemma hpOrth.shift_shift [HIdx S] {m':fixed ℕ}
    {x:HP S (HFin m)} {y:HP S (HFin m')} (h:hpOrth x y)
    {z w:A6 S (fixed ℤ)} (hz:hpFree y z) (hw:hpFree x w):
    hpShift x z*hpShift y w=hpShift y w*hpShift x z:=by
  revert h hz hw
  refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) m) m') x) y) z) w) _).use ?_
  intro t h hz hw
  letI:=t.1.1.1.1.1.1.1.2
  exact h.vary_comm (hz.map (shiftM t.1.1.1.1.1.2)) (hw.map (shiftM t.1.1.1.1.2))
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Board.Tune
section
noncomputable section
namespace Pas
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {S A:Obj.{0}} {m m':fixed ℕ}
structure Ready (x:HP S (HFin m)) (z:A6 S (fixed ℤ)):Prop where
  vol:Vol m
  loads:Loads z
  free:hpFree x z
namespace Ready
variable {x:HP S (HFin m)} {z w:A6 S (fixed ℤ)}
lemma neg (h:Ready x z):Ready x (-z):=⟨h.vol,h.loads.neg,h.free.neg⟩
lemma add (h:Ready x z) (k:Ready x w):Ready x (z+w):=
  ⟨h.vol,h.loads.add k.loads,h.free.add k.free⟩
lemma zero (hm:Vol m) (x:HP S (HFin m)):Ready x 0:=⟨hm,.zero,.zero x⟩
lemma const (hm:Vol m) (x:HP S (HFin m)) {t:fixed ℤ}
    (ht:gR6 (pasFuel) ((t:fixed ℝ)) (Igneous.pencilWidth)):Ready x (iconst S t):=
  ⟨hm,.const ht,.const x t⟩
lemma tick (hm:Vol m) {f:A6 S (fixed ℝ)} (hf:hpFree x f)
    (hs: ∀s,gR6 (pasFuel) (f s) (1)):Ready x (tickMany f):=
  ⟨hm,loads_tickMany hs,hf.tick⟩
lemma node_raw (h:Ready x z):LoadsRaw (drive • hpNode x):=(h.vol.node x).driven
lemma matrix [HIdx S] (h:Ready x z):LoadsMat (hpShift x z):=
  h.vol.shift x h.loads.raw
end Ready
variable (b:Board S X)(d e:Dial S X)
variable (x:HP S (HFin m))(z:A6 S (fixed ℤ))
def Dial.Amity:Prop:= ∀⦃k l⦄,LoadsRaw k→LoadsRaw l→Commute (d k) (e l)
lemma Dial.Amity.symm {d e:Dial S X} (h:d.Amity e):e.Amity d:=
  fun _ _ hk hl=>(h hl hk).symm
namespace Board
def wheel:X.Aut:=b.turn d drive x z
def move:X.Aut:=b.synth d drive x z
def glide (f:A6 S (fixed ℝ)):X.Aut:=b.move d x (tickMany f)
theorem legal_wheel:Legal (@wheel G _ C):=
  l6 fun _ _ v=>p6 fun _ r1 _ s=>p6 fun _ r2 _ m=>
  p6 fun _ r3 _ b=>p6 fun _ r4 _ d=>p6 fun _ r5 _ x=>
  p6 fun _ r6 _ z=>
    (((((((legal_turn.map (((((s.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((((v.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((b.reindex r4).reindex r5).reindex r6)).app ((d.reindex r5).reindex r6)).app (a6 drive).plot).app ((((m.reindex r3).reindex r4).reindex r5).reindex r6)).app (x.reindex r6)).app z
theorem legal_move:Legal (@move G _ C):=
  l6 fun _ _ v=>p6 fun _ r1 _ s=>p6 fun _ r2 _ m=>
  p6 fun _ r3 _ b=>p6 fun _ r4 _ d=>p6 fun _ r5 _ x=>
  p6 fun _ r6 _ z=>
    (((((((legal_synth.map (((((s.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app ((((((v.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app (((b.reindex r4).reindex r5).reindex r6)).app ((d.reindex r5).reindex r6)).app (a6 drive).plot).app ((((m.reindex r3).reindex r4).reindex r5).reindex r6)).app (x.reindex r6)).app z
open NSA.Transfer.Prog renaming plot_read → rP5, plot_push → pP5 in
set_option maxHeartbeats 750000 in
theorem legal_glide:Legal (@glide G _ C):=
  l6 fun _ _ v=>p6 fun _ r1 _ s=>p6 fun _ r2 _ m=>
  p6 fun _ r3 _ b=>p6 fun _ r4 _ d=>p6 fun _ r5 _ x=>
  p6 fun _ r6 _ z=>
    by
      have S:=(((((s.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)
      refine ((((((legal_move.map ((((((v.reindex r1).reindex r2).reindex r3).reindex r4).reindex r5).reindex r6)).app S).app ((((m.reindex r3).reindex r4).reindex r5).reindex r6)).app (((b.reindex r4).reindex r5).reindex r6)).app ((d.reindex r5).reindex r6)).app (x.reindex r6)).app ?_
      unfold tickMany NSA.Pin35.Image.pick
      dsimp only [NSA.Pin35.ad,NSA.Pin35.extend,NSA.Pin35.start]
      exact rP5 _ _ _ (pP5 _ _ (pP5 _ _ (pP5 _ _ (a6 _).plot S) z) (a6 tick).plot)
lemma wheel_eq :
    b.wheel d x z =
      (d (drive • hpNode x))⁻¹*b.shift x (-z)*d (drive • hpNode x):=rfl
lemma move_eq:b.move d x z=d (drive • z)*b.wheel d x z:=rfl
lemma move_shift :
    d (drive • hpNode x)*(d (drive • z))⁻¹*b.move d x z =
      b.shift x (-z)*d (drive • hpNode x):=by
  rw [move_eq,wheel_eq]
  simp [mul_assoc]
open HX.Obj.Iso
lemma semi_hom_inv {a:X.End} {u v:X.Aut} (h:SemiconjBy a u.hom v.hom):
    SemiconjBy a (u⁻¹).hom (v⁻¹).hom:=
  SemiconjBy.units_inv_right (x:=unitsEquiv X u) (y:=unitsEquiv X v) h
variable [HIdx S]
structure Fueled:Prop extends b.Covers LoadsMat
structure Tuned:Prop extends b.Fueled where
  self:d.Amity d
  fits {k l} {P}:LoadsMat P→LoadsRaw k→LoadsRaw l→Fits P k l →
    SemiconjBy (b.seat P) (d k).hom (d l).hom
variable {b d e x z} {w:A6 S (fixed ℤ)} {y:HP S (HFin m')}
namespace Fueled
variable (hb:b.Fueled)
include hb
lemma shift_seat_of_free (hm:Vol m) (hz:LoadsRaw z) (h:hpFree x z):
    (b.shift x z).hom=b.seat (hpShift x z):=
  hb.toCovers.shift (hm.shift _ hz) (hm.shift _ hz.neg) h
lemma shift_seat (hz:Ready x z):
    (b.shift x z).hom=b.seat (hpShift x z):=
  hb.shift_seat_of_free hz.vol hz.loads.raw hz.free
lemma slide {P Q R:zMat S} (hp:LoadsMat P) (hq:LoadsMat Q)
    (hr:LoadsMat R) (h:P*Q=R*P):
    SemiconjBy (b.seat P) (b.seat Q) (b.seat R):=by
  unfold SemiconjBy; rw [← hb.mul hp hq, ← hb.mul hr hp,h]
lemma shift_zero (x:HP S (HFin m)):b.shift x 0=1:=by
  apply hom_injective
  have v:LoadsMat (hpShift x 0):=hpShift_zero x ▸ .one
  rw [hb.toCovers.shift v (by rw [neg_zero]; exact v) (.zero x),hpShift_zero,hb.one,hom_one]
lemma shift_add (hz:Ready x z) (hw:Ready x w):
    b.shift x (z+w)=b.shift x z*b.shift x w:=by
  apply hom_injective
  rw [hb.shift_seat (hz.add hw),hom_mul,hb.shift_seat hz,
    hb.shift_seat hw, ← hb.mul hz.matrix hw.matrix,hpShift_add _ _ _ hw.free]
lemma shift_comm (hz:Ready x z) (hw:Ready y w) (h:hpOrth x y)
    (hx:hpFree x w) (hy:hpFree y z):
    Commute (b.shift x z) (b.shift y w):=by
  apply hom_injective
  rw [hom_mul,hom_mul,hb.shift_seat hz,hb.shift_seat hw]
  exact hb.slide hz.matrix hw.matrix hw.matrix (h.shift_shift hy hx)
lemma wheel_zero (d:Dial S X) (x:HP S (HFin m)):b.wheel d x 0=1:=by
  rw [wheel_eq,neg_zero,hb.shift_zero,mul_one,inv_mul_cancel]
lemma wheel_add (d:Dial S X) (hz:Ready x z) (hw:Ready x w):
    b.wheel d x (z+w)=b.wheel d x z*b.wheel d x w:=by
  rw [wheel_eq,wheel_eq,wheel_eq,neg_add,hb.shift_add hz.neg hw.neg]
  simp [mul_assoc]
lemma wheel_neg (d:Dial S X) (hz:Ready x z):
    b.wheel d x (-z)=(b.wheel d x z)⁻¹:=by
  rw [eq_inv_iff_mul_eq_one, ← hb.wheel_add d hz.neg hz,neg_add_cancel,hb.wheel_zero]
lemma wheel_comm_self (d:Dial S X) (hz:Ready x z) (hw:Ready x w):
    Commute (b.wheel d x z) (b.wheel d x w):=
  (hb.wheel_add d hz hw).symm.trans ((congrArg _ (add_comm z w)).trans (hb.wheel_add d hw hz))
end Fueled
namespace Tuned
variable {k:A6 S (fixed ℤ)}
lemma shift_fire_raw (hd:b.Tuned d) (hm:Vol m) (hz:LoadsRaw z)
    (hf:hpFree x z) (hk:LoadsRaw k) (h:hpFree x k):
    Commute (b.shift x z) (d k):=by
  apply hom_injective
  rw [hom_mul,hom_mul,hd.toFueled.shift_seat_of_free hm hz hf]
  exact hd.fits (hm.shift x hz) hk hk (h.fits_shift z)
lemma shift_fire (hd:b.Tuned d) (hz:Ready x z) (hk:LoadsRaw k) (h:hpFree x k):
    Commute (b.shift x z) (d k):=
  hd.shift_fire_raw hz.vol hz.loads.raw hz.free hk h
lemma wheel_fire (he:b.Tuned e) (ha:d.Amity e)
    (hz:Ready x z) (hk:LoadsRaw k) (h:hpFree x k):
    Commute (b.wheel d x z) (e k):=by
  have c:=ha hz.node_raw hk
  exact (c.inv_left.mul_left (he.shift_fire hz.neg hk h)).mul_left c
lemma move_fire (he:b.Tuned e) (ha:d.Amity e)
    (hz:Ready x z) (hk:LoadsRaw k) (h:hpFree x k):
    Commute (b.move d x z) (e k):=
  (ha hz.loads.driven hk).mul_left (he.wheel_fire ha hz hk h)
lemma wheel_comm (hd:b.Tuned d) (he:b.Tuned e) (ha:d.Amity e)
    (hz:Ready x z) (hw:Ready y w) (h:hpOrth x y)
    (hx:hpFree x w) (hy:hpFree y z):
    Commute (b.wheel d x z) (b.wheel e y w):=by
  have c:=(hd.wheel_fire ha.symm hw hz.node_raw (h.symm.node.smul _)).symm
  refine (c.inv_left.mul_left ?_).mul_left c
  have p:=he.shift_fire hz.neg hw.node_raw (h.node.smul _)
  exact (p.inv_right.mul_right
    (hd.toFueled.shift_comm hz.neg hw.neg h hx.neg hy.neg)).mul_right p
lemma move_comm (hd:b.Tuned d) (he:b.Tuned e) (ha:d.Amity e)
    (hz:Ready x z) (hw:Ready y w) (h:hpOrth x y)
    (hx:hpFree x w) (hy:hpFree y z):
    Commute (b.move d x z) (b.move e y w):=
  (hd.move_fire ha.symm hw hz.loads.driven (hy.smul _)).symm.mul_left
    ((he.wheel_fire ha hz hw.loads.driven (hx.smul _)).mul_right
      (hd.wheel_comm he ha hz hw h hx hy))
lemma move_comm_self (hd:b.Tuned d) (hz:Ready x z) (hw:Ready x w):
    Commute (b.move d x z) (b.move d x w):=
  (hd.move_fire hd.self hw hz.loads.driven (hz.free.smul _)).symm.mul_left
    ((hd.wheel_fire hd.self hz hw.loads.driven (hw.free.smul _)).mul_right
      (hd.toFueled.wheel_comm_self d hz hw))
lemma move_rev (hd:b.Tuned d) (hz:Ready x z):
    b.move d x z=b.wheel d x z*d (drive • z):=
  (hd.wheel_fire hd.self hz hz.loads.driven (hz.free.smul _)).symm
lemma move_pair (hd:b.Tuned d) (hz:Ready x z) (hw:Ready x w):
    b.move d x z*b.move d x w =
      b.wheel d x (z+w)*(d (drive • z)*d (drive • w)):=by
  rw [hd.move_rev hz,hd.move_rev hw,mul_assoc,
    (hd.wheel_fire hd.self hw hz.loads.driven (hz.free.smul _)).symm.left_comm,
    hd.toFueled.wheel_add d hz hw,mul_assoc]
lemma fits_wheel [HFinite A] (hd:b.Tuned d) (hz:Ready x z) (hw:Ready x w)
    {p:HP S A} {P:zMat A} (h:hpOrth x p) (hP:LoadsMat P)
    (hf:Fits (hpInf p P) z w):
    SemiconjBy (b.seat (hpInf p P)) (b.wheel d x z).hom (b.wheel d x w).hom:=by
  have hI:=hP.inf p
  have c:=hd.fits hI hz.node_raw hz.node_raw ((h.symm.node.smul _).fits_inf P)
  rw [wheel_eq,wheel_eq]
  simp only [hom_mul]
  refine ((semi_hom_inv c).mul_right ?_).mul_right c
  rw [hd.toFueled.shift_seat hz.neg,hd.toFueled.shift_seat hw.neg]
  exact hd.toFueled.slide hI hz.neg.matrix hw.neg.matrix (h.shift_inf P hf.neg)
lemma fits_move [HFinite A] (hd:b.Tuned d) (hz:Ready x z) (hw:Ready x w)
    {p:HP S A} {P:zMat A} (h:hpOrth x p) (hP:LoadsMat P)
    (hf:Fits (hpInf p P) z w):
    SemiconjBy (b.seat (hpInf p P)) (b.move d x z).hom (b.move d x w).hom:=
  (hd.fits (hP.inf p) hz.loads.driven hw.loads.driven (hf.smul _)).mul_right
    (hd.fits_wheel hz hw h hP hf)
end Tuned
end Board
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hawser
section
noncomputable section
namespace Pas
open NSA Growth Square
open NSA.Pin21
open NSA.Transfer.Prog renaming plot_read → rP5, plot_push → pP5, plot_readType → tP5
private lemma ic36 {I:Probe} {A:I→NSA.Obj.{0}} {B:NSA.Obj.{0}} {y:I→B}
    (a:Plot A) (b:Plot y):Plot (fun j=>iconst (A j) (y j)):=by
  unfold iconst
  apply rP5
  repeat' first | assumption | exact (a6 _).plot | apply pP5
private lemma fin36 (k:NF) {I:Probe} {p:I→HPrime} (a:Plot p):Plot (fun j=>k.fin (p j)):=by
  unfold NF.fin
  apply tP5
  repeat' first | assumption | exact (a6 _).plot | apply pP5
structure Strand (k:Square.NF) (S L:Obj.{0}) [HIdx S] [HFinite L] where
  map:zMat S→k.mat L L
  legal_map:Legal map
  map_add (P Q):map (P+Q)=map P+map Q
  map_mul (P Q):map (P*Q)=map P*map Q
  map_one:map 1=1
  ok (P):NF.OK (map P)
  height (P):NF.ht (map P)≤zHt P
set_option maxHeartbeats 950000 in
def strandProduct (k:NF) (S I:Obj.{0}) [HIdx S] [HFinite I]:
    Strand k S (O6 S I):=
  ⟨k.hawser I,by
    refine l6 fun _ _ h=> ?_
    simp only [NF.hawser,NF.strand,Image.pick,ad,extend,start]
    exact rP5 _ _ _ (pP5 _ _ (a6 _).plot (rP5 _ _ _ (pP5 _ _ (a6 _).plot h))),k.hawser_add I,k.hawser_mul I,k.hawser_one I,
    k.hawser_ok I,k.hawser_ht I⟩
structure Hawser (z:Station) (S:Obj.{0}) [HIdx S]
    extends Strand z.k S z.L
namespace Hawser
variable {z:Station} {S:Obj.{0}} [HIdx S]
variable (w:Hawser z S)
lemma ht (P:zMat S):z.ht (w.map P)≤zHt P/z.n:=
  div_le_div_of_nonneg_right (w.height P) (z.on_n.1.le)
lemma price (P:zMat S):z.price (w.map P)≤zHt P/z.n:=
  (z.price_le (w.ok _)).trans (w.ht P)
def FitsSeat (z:Station) (P:zMat S):Prop:=
  zHt P/z.n≤z.d.v
lemma cheap {P:zMat S} (h:FitsSeat z P):z.Cheap (w.map P):=
  B35.down (B35.selfMod z.d) (z.price_nonneg _) ((w.price P).trans h)
omit [HIdx S] in
lemma fits_of_loads {P:zMat S}
    (hu:z.u.Mod pasFuel) (hn:gR6 (z.u.v) (Igneous.pencilWidth) (z.n)) (h:LoadsMat P):
    FitsSeat z P:=
  by
    have y:=Growth.Grow.mono_scale h
      ((B35.twoMod z.u).max hu.abs)
    have v:=Growth.Grow.mul
      (Growth.Grow.trans y hn)
      (Growth.Grow.refl ((z.n:Hy ℝ)⁻¹))
    rw [mul_inv_cancel₀ z.on_n.1.ne',← div_eq_mul_inv] at v
    exact (B35.far v (Scale.lt_def.mp z.gaps_d.1) (zero_lt_two.trans_le z.d.two_le)).le
lemma full {P Q:zMat S} (h:Q*P=1):z.Full (w.map P):=by
  have e:w.map Q*w.map P=1:=by rw [← w.map_mul,h,w.map_one]
  generalize w.map Q=M at e
  revert e
  refine (liftC ((ask (ad (ad (ad (ad start z.k) z.L) M) (w.map P)) (HFinite z.L)).keep z.finite) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,K⟩,L⟩,M⟩,N⟩,f⟩ e;letI:=f
  classical
  let:=Fintype.ofFinite L
  intro x y he
  have hx:=congrArg M.mulVec he
  simpa only [Matrix.mulVec_mulVec,e,Matrix.one_mulVec] using hx
private lemma vert_mul (p) (A B:z.mat):
    z.vertical p (A*B)=z.vertical p A*z.vertical p B:=z.vertical_mul p A B
private lemma vert_one (z:Station) (p):z.vertical p 1=1:=z.vertical_one p
section
def cold (s:Slot):Board S (z.X s) where
  seat P:=z.ver s (w.map P)
  mount P _:=z.pilot s (z.vert (w.map P))
  seat_legal:=l6 fun _ _ h=>(z.legal_ver.app (a6 s)).map (w.legal_map.map h)
  mount_legal:=l6 fun _ _ h=>p6 fun _ r _ _=>by
    have a:=w.legal_map.map (h.reindex r)
    apply (z.legal_pilot.app (a6 s)).map
    unfold Params.vert
    exact ic36 (a6 z.k.Gal).plot a
theorem legal_cold:Legal w.cold:=
  l6 fun _ _ s=>
    by
      refine ⟨p6 fun _ r _ h=>(z.legal_ver.map (s.reindex r)).app (w.legal_map.map h),?_⟩
      refine p6 fun _ r _ h=>p6 fun _ u _ _=> ?_
      have a:=w.legal_map.map (h.reindex u)
      refine (z.legal_pilot.map ((s.reindex r).reindex u)).app ?_
      unfold Params.vert
      exact ic36 (a6 z.k.Gal).plot a
lemma cold_covers {s:Slot} (hs:z.Live s):(w.cold s).Covers (FitsSeat z) where
  cheap:=fun {_} h=>(div_le_iff₀ z.on_n.1).mpr
    ((B35.far (B35.unif h z.u) (Scale.lt_def.mp z.gaps_d.1) (zero_lt_two.trans_le z.d.two_le)).le.trans
      (le_mul_of_one_le_right (zero_le_two.trans z.d.two_le) ((Cash.L.HRules.hnatGap z.n).resolve_left z.on_n.1.ne')))
  add {P Q} hp hq:=by
    dsimp only [cold]
    rw [w.map_add,z.ver_add hs (w.cheap hp) (w.cheap hq)]
  mul {P Q} hp hq:=by
    dsimp only [cold]
    rw [w.map_mul,z.ver_mul hs (w.cheap hp) (w.cheap hq)]
    rfl
  one:=by dsimp only [cold]; rw [w.map_one,z.ver_one hs]; rfl
  mount {P Q} hp _ _ h:=by
    refine z.pilot_hom hs ⟨?_,fun σ=> ?_⟩
    · rw [z.priceB_vert]
      exact (w.price P).trans hp
    · rw [z.vert_apply]
      exact w.full h
lemma cold_fueled {s:Slot}
    (hu:z.u.Mod pasFuel) (hn:gR6 (z.u.v) (Igneous.pencilWidth) (z.n))
    (hs:z.Live s):(w.cold s).Fueled:=
  ⟨(w.cold_covers hs).weaken LoadsMat.of_limited (fits_of_loads hu hn)⟩
end
lemma flies (s p m) (P:zMat S):z.FliesV s p m m (w.map P):=by
  apply z.flies_coherent _ _ le_rfl le_rfl
  · have h:=w.ok P
    revert h
    refine (ask (ad (ad (ad (ad start z.k) z.L) p) (w.map P)) _).use ?_
    rintro ⟨⟨⟨⟨_,K⟩,L⟩,p⟩,A⟩ h
    intro v σ i j
    exact finEmb_norm_le_one v ⟨_,(h i j).map σ⟩
  · exact z.coherent_vertical ..
def hot (s:Slot) (p:HPrime) (m:Mode):Board S (z.Y s p m) where
  seat P:=z.verY s p m m (w.map P)
  mount P _:=z.pilotY s p m (z.vertical p (w.map P))
  seat_legal:=l6 fun _ _ h=>
    ((((z.legal_verY.app (a6 s)).app (a6 p)).app (a6 m)).app (a6 m)).map (w.legal_map.map h)
  mount_legal:=l6 fun _ _ h=>p6 fun _ r _ _=>by
    have a:=w.legal_map.map (h.reindex r)
    apply (((z.legal_pilotY.app (a6 s)).app (a6 p)).app (a6 m)).map
    unfold Params.vertical Params.atPrime Params.vert
    exact ic36 (a6 (z.k.fin p)).plot (ic36 (a6 z.k.Gal).plot a)
theorem legal_hot:Legal w.hot:=
  l6 fun _ _ s=>p6 fun _ r1 _ u=>p6 fun _ r2 _ m=>
    by
      have x:=((s.reindex r1).reindex r2)
      have y:=(u.reindex r2)
      have v:=(((z.legal_verY.map x).app y).app m).app m
      have t:=((z.legal_pilotY.map x).app y).app m
      refine ⟨p6 fun _ r _ h=>(v.reindex r).app (w.legal_map.map h),?_⟩
      refine p6 fun _ r _ h=>p6 fun _ q _ _=> ?_
      have a:=w.legal_map.map (h.reindex q)
      have b:=(y.reindex r).reindex q
      refine ((t.reindex r).reindex q).app ?_
      unfold Params.vertical Params.atPrime Params.vert
      exact ic36 (fin36 z.k b) (ic36 (a6 z.k.Gal).plot a)
variable {s:Slot} {p:HPrime} {m:Mode}
lemma hot_covers (hs:z.Live s) (hp:z.Has p) (hm:z.PilotMode m):
    (w.hot s p m).Covers (fun _=>True) where
  cheap:=by intros; trivial
  add {P Q} _ _:=by
    dsimp only [hot,Plates.verY]
    rw [← z.fly_add hs hp hm.valid hm.valid (w.flies ..) (w.flies ..),w.map_add]
    congr 1; exact z.vertical_add ..
  mul {P Q} _ _:=by
    dsimp only [hot,Plates.verY]
    rw [w.map_mul,vert_mul]
    exact z.fly_mul hs hp hm.valid hm.valid hm.valid (w.flies ..) (w.flies ..)
  one:=by dsimp only [hot,Plates.verY]; rw [w.map_one,vert_one]; exact z.fly_one hs hp hm.valid
  mount {P Q} _ _ h _:=by
    refine z.pilotY_hom hs hp hm ⟨w.flies ..,_,w.flies _ _ _ Q,?_⟩
    rw [← vert_mul, ← w.map_mul,h,w.map_one,vert_one]
lemma hot_fueled (hs:z.Live s) (hp:z.Has p) (hm:z.PilotMode m):
    (w.hot s p m).Fueled:=
  ⟨(w.hot_covers hs hp hm).weaken LoadsMat.of_limited (fun _=>trivial)⟩
end Hawser
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Cabin
section
noncomputable section
namespace Pas
open NSA
open NSA.Pin21
open NSA.Transfer
private def cabinCoord (B:Obj.{0}) (i:fixed (Fin 12)):
    HP (Arr (fixed (Fin 12)) B) B:=
  by
    refine (im (ad (ad start B) i) _).pick ?_
    rintro ⟨⟨_,B⟩,i⟩
    exact Port.coord _ i
private lemma cabinDvd {x y:Hy Nat} (h:x ∣ y):Nonempty (HP (HFin y) (HFin x)):=by
  rw [internal_dvd] at h
  revert h
  refine (ask (ad (ad start x) y) _).use ?_
  rintro ⟨⟨_,x⟩,y⟩ h
  exact Port.exists_port (by simpa using h)
def Cabin (n:fixed ℕ) (T:Obj.{0}):Obj:=
  O6 (O6 (HFin n) (fixed Bool)) (O6 (fixed Bool) (O6 T ((A6 (fixed (Fin 12)) (HFin (n*n))))))
abbrev Air (S:Obj.{0}) (n:fixed ℕ) (T:Obj.{0}):Type:=
  HP S (Cabin n T)
instance {n:fixed ℕ} {T:Obj.{0}} [HIdx T]:HIdx (Cabin n T):=
  by unfold Cabin; exact HIdx.classical _
variable {S T:Obj.{0}} {n:fixed ℕ}
namespace Air
def mix (a:Air S n T):HP S (O6 (HFin n) (fixed Bool)):=
  hpSub a hpFst
def probe (a:Air S n T):HP S (fixed Bool):=
  hpSub a (hpSub hpSnd hpFst)
def tank (a:Air S n T):HP S T:=
  hpSub a (hpSub hpSnd (hpSub hpSnd hpFst))
def spare (a:Air S n T) (i:fixed (Fin 12)):HP S (HFin (n*n)):=
  hpSub a (hpSub hpSnd (hpSub hpSnd (hpSub hpSnd (cabinCoord (HFin (n*n)) i))))
def wing (a:Air S n T) (i:fixed (Fin 12)) {m:fixed ℕ} (h:m ∣ n*n):HP S (HFin m):=
  hpSub (a.spare i) (Classical.choice (cabinDvd h))
example (a:Air S n T):HP S (HFin (n*n)):=a.spare 1
variable (a:Air S n T)(i:fixed (Fin 12))
lemma orth_mix_probe:hpOrth a.mix a.probe:=by
  refine (ask (ad (ad (ad (ad start S) n) T) a) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩
  exact (Port.fst_orth_snd.sub_right _).inside _
lemma orth_mix_tank:hpOrth a.mix a.tank:=by
  refine (ask (ad (ad (ad (ad start S) n) T) a) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩
  exact (Port.fst_orth_snd.sub_right _).inside _
lemma orth_probe_tank:hpOrth a.probe a.tank:=by
  refine (ask (ad (ad (ad (ad start S) n) T) a) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _
lemma orth_mix_spare:hpOrth a.mix (a.spare i):=by
  refine (ask (ad (ad (ad (ad (ad start S) n) T) a) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩,i⟩
  exact (Port.fst_orth_snd.sub_right _).inside _
lemma orth_probe_spare:hpOrth a.probe (a.spare i):=by
  refine (ask (ad (ad (ad (ad (ad start S) n) T) a) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩,i⟩
  exact ((Port.fst_orth_snd.sub_right _).inside _).inside _
lemma orth_tank_spare:hpOrth a.tank (a.spare i):=by
  refine (ask (ad (ad (ad (ad (ad start S) n) T) a) i) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩,i⟩
  exact (((Port.fst_orth_snd.sub_right _).inside _).inside _).inside _
variable {i}
set_option maxHeartbeats 1100000 in
lemma orth_spare {j:fixed (Fin 12)} (h:i ≠ j):hpOrth (a.spare i) (a.spare j):=by
  revert h
  refine (ask (ad (ad (ad (ad (ad (ad start S) n) T) a) i) j) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,S⟩,n⟩,T⟩,a⟩,i⟩,j⟩ h
  exact ((((Port.coord_orth _ h).inside _).inside _).inside _).inside _
end Air
lemma hpOrth.sub_left {A B C:Obj.{0}} {x:HP S A} {y:HP S B}
    (h:hpOrth x y) (z:HP A C):hpOrth (hpSub x z) y:=by
  revert h
  refine (ask (ad (ad (ad (ad (ad (ad (ad start S) A) B) C) x) y) z) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,C⟩,x⟩,y⟩,z⟩ h
  exact h.sub_left _
lemma hpOrth.sub_right {A B C:Obj.{0}} {x:HP S A} {y:HP S B}
    (h:hpOrth x y) (z:HP B C):hpOrth x (hpSub y z):=
  (h.symm.sub_left z).symm
namespace Air
variable (a:Air S n T)(i:fixed (Fin 12)){m:fixed ℕ} (h:m ∣ n*n)
lemma orth_mix_wing:hpOrth a.mix (a.wing i h):=
  (a.orth_mix_spare i).sub_right _
lemma orth_probe_wing:hpOrth a.probe (a.wing i h):=
  (a.orth_probe_spare i).sub_right _
lemma orth_tank_wing:hpOrth a.tank (a.wing i h):=
  (a.orth_tank_spare i).sub_right _
variable {i h}
lemma orth_wing {j:fixed (Fin 12)} {m':fixed ℕ} {h':m' ∣ n*n} (hne:i ≠ j):
    hpOrth (a.wing i h) (a.wing j h'):=
  ((a.orth_spare hne).sub_left _).sub_right _
end Air
def cabinAir (n:fixed ℕ) (T:Obj.{0}):Air (Cabin n T) n T:=
  hpFull (1:HPerm (Cabin n T))
lemma hcard_Cabin :
    hcard (Cabin n T)=(n*2)*(2*(hcard T*(n*n)^(12:ℕ))):=by
  refine (ask (ad (ad start n) T) _).use ?_
  rintro ⟨⟨_,n⟩,T⟩
  simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  simp
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Cockpit.Manifest
section
noncomputable section
namespace Pas
open NSA Growth ScaleSeq
open NSA.Pin21
open Igneous (pencilWidthN pencilWidth gS)
variable {S T:Obj.{0}} {n:fixed ℕ}
instance [f:HFinite T]:HFinite (Cabin n T):=by
  revert f
  change HFinite T→HFinite (Cabin n T)
  refine (ask (ad (ad start n) T) _).use ?_
  rintro ⟨⟨_,n⟩,T⟩ f
  infer_instance
lemma cabin_nonempty (hn:0<n) [t:Nonempty T]:Nonempty (Cabin n T):=by
  revert hn t
  refine (ask (ad (ad start n) T) _).use ?_
  rintro ⟨⟨_,n⟩,T⟩ hn t
  let:NeZero n:=⟨hn.ne'⟩
  infer_instance
lemma cabin_even (n:fixed ℕ) (T:Obj.{0}):Even (hcard (Cabin n T)):=by
  rw [hcard_Cabin]
  exact ((even_two).mul_left _).mul_right _
lemma log_cabin {n:fixed ℕ} (hn:0<n) (T:Obj.{0}) [t:Nonempty T] [f:HFinite T]:
    hlog (hcard (Cabin n T))=25*hlog n+2*hlog 2+hlog (hcard T):=by
  rw [hcard_Cabin]
  revert hn t f
  refine (ask (ad (ad start n) T) _).use ?_
  rintro ⟨⟨_,n⟩,T⟩ hn t f
  have hp:=(Nat.card_pos (α:=T))
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  ring
lemma cabin_mod {T:Obj.{0}} [Nonempty T] [HFinite T]
    (h:gS.Mod (hlog (hcard T))):
    gS.Mod (hlog (hcard (Cabin pencilWidthN T))):=by
  rw [log_cabin (QN_pos _),QN_cast]
  exact ((gS.mod_std 25).mul ((VF.N36.logM _).mono (QS_strictMono.monotone (Nat.zero_le _)))).add
    ((B35.twoMod gS).mul (B35.unit _ (by linarith [hlog_two.1]) hlog_two.2)) |>.add h
namespace Air
variable (a:Air S pencilWidthN T)
abbrev long (i:fixed (Fin 12)):HP S (HFin volLong):=
  a.wing i volLong_dvd
abbrev home:HP S (HFin volLong):=a.long (std 2)
abbrev extra:HP S (HFin volExtra):=a.wing (std 8) volExtra_dvd
example:hpOrth a.home a.extra:=
  a.orth_wing (fun e=>(by decide:(2:Fin 12) ≠ 8) (std_inj.mp e))
end Air
end Pas
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive
section
noncomputable section
namespace Archive
open NSA Growth Square Igneous Pas
variable (z:Archive)
abbrev Air:=Pas.Air z.Spect pencilWidthN (Freeze.KeysPad z.E)
example (a:z.Air):hpOrth a.tank a.home:=a.orth_tank_wing ..
def hawser:Hawser z.main z.Spect:=⟨strandProduct z.k z.Spect _⟩
lemma cold_fueled {s:Slot}
    (h:z.main.Live s):(z.hawser.cold s).Fueled:=
  z.hawser.cold_fueled (VF.N36.mq (by decide:25000000≤200000000))
    (Growth.Grow.refl _) h
end Archive
namespace Filing
open NSA Growth Square Igneous Pas
open NSA.Pin35
abbrev Air (z:Filing):=Pas.Air z.Spect pencilWidthN (Freeze.KeysPad z.E)
variable (E:EC.Env)
private lemma pad_mod:gS.Mod (hlog (hcard (Freeze.KeysPad E))):=by
  have e:hlog (hcard (Freeze.KeysPad E))=std (E.r:ℝ)*(2*hlog (master E)):=by
    have u:masterN E ≠ 0:=(masterN_pos E).ne'
    revert u
    refine (ask (ad start (masterN E)) _).use ?_
    rintro ⟨_,m⟩ hm
    letI:NeZero m:=⟨hm⟩
    simp [Nat.card_eq_fintype_card,Freeze.Dot,EC.Grid.card,Real.log_pow]
  rw [e]
  rw [log_master]
  exact (gS.mod_std _).mul ((B35.twoMod gS).mul
    (((VF.N36.mq (by decide:200≤1000000)).pow 8).mul (B35.unif (primeLog_size E).2 _)))
lemma exists_air [PlaceAPI] (hc:Calibrates) (he:PNT.Effective)
    (k:fixed ℝ) (hk:1≤k∧gR6 (2) (k) (1)):
    ∃ z:Filing,z.E=E∧z.K0=k∧Nonempty z.Air:=by
  let spec:=Cabin pencilWidthN (Freeze.KeysPad E)
  have:Nonempty spec:=cabin_nonempty (ScaleSeq.QN_pos _)
  let:=HIdx.classical spec
  obtain ⟨st⟩:=staffed E hc
  let z:Filing:={
    E:=E
    effective:=he
    Spect:=spec
    even:=cabin_even ..
    spect_mod:=cabin_mod (pad_mod E)
    staff:=st
    K0:=k
    bound_K0:=hk }
  exact ⟨z,rfl,rfl,⟨cabinAir ..⟩⟩
end Filing
end
end
end OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.EllipticRank.Down.Activate
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits Square Igneous.Freeze
def Activate [PlaceAPI]:Prop:=
  ∃ p:Filing→XTR.Concert,
    ∀z:Archive,Album z.main (p z.toFiling)→z.Air→Nonempty (Flare z)
end OAI.NumberTheory.EllipticRank.Down
end
end
namespace OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.Assembly.Nudge
noncomputable section
section
namespace HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
structure Nudged (X Y:V.Flag) (k:fixed ℝ):Prop where
  cut (t):X.cut t≤Y.cut (t-k)
  back (t):Y.cut t≤X.cut (t-k)
namespace Nudged
variable {X Y Z T:V.Flag} {k l:fixed ℝ}
theorem symm (h:X.Nudged Y k):Y.Nudged X k:=⟨h.back,h.cut⟩
theorem refl (X:V.Flag):X.Nudged X 0:=⟨by simp,by simp⟩
theorem mono (h:X.Nudged Y k) (e:k≤l):X.Nudged Y l:=
  ⟨fun t=>(h.cut t).trans (Y.antitone (by linarith)),
    fun t=>(h.back t).trans (X.antitone (by linarith))⟩
theorem trans (h:X.Nudged Y k) (i:Y.Nudged Z l):X.Nudged Z (k+l):=by
  constructor
  · intro t; rw [← sub_sub]; exact (h.cut _).trans (i.cut _)
  · intro t; rw [add_comm,← sub_sub]; exact (i.back _).trans (h.back _)
theorem box (h:X.Nudged Y k) (y:Y.box l):X.box (l+k) where
  low {t} ht:=by
    have:=h.back (t+k)
    rwa [y.low (by linarith),add_sub_cancel_right,top_le_iff] at this
  high ht:=le_bot_iff.mp ((h.cut _).trans_eq (y.high (by linarith)))
theorem le_shift (h:X.Nudged Y k) (mk:G.Mod k:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.add,Scale.Mod.neg,Scale.Mod.mul]):X≤Y.shift k mk:=
  fun t=>by rw [cut_shift]; exact h.cut t
theorem shift_le (h:X.Nudged Y k) (mk:G.Mod k:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.add,Scale.Mod.neg,Scale.Mod.mul]):
    X.shift (-k) mk.neg≤Y:=
  fun t=>by rw [cut_shift]; simpa using h.cut (t+k)
theorem of_shift {mk:G.Mod k}
    (h:X≤Y.shift k mk) (i:Y≤X.shift k mk):X.Nudged Y k:=
  ⟨fun t=>by simpa using h t,fun t=>by simpa using i t⟩
theorem of_bracket {mk:G.Mod k}
    (h:Y.shift (-k) mk.neg≤X) (i:X≤Y.shift k mk):X.Nudged Y k:=
  ⟨fun t=>by simpa using i t,fun t=>by simpa using h (t-k)⟩
theorem map {κD:HX.Sig G} {D:HX G κD} {U:D.Obj} (h:X.Nudged Y k) (f:CutMap V U):
    (f.map X).Nudged (f.map Y) k:=
  ⟨fun t=>f.mono (h.cut t),fun t=>f.mono (h.back t)⟩
theorem move (h:X.Nudged Y k) (u:HX.Obj.Iso V W):
    (u.move X).Nudged (u.move Y) k:=h.map u.cutMap
theorem d₁ (h:X.Nudged Y k) (mk:G.Mod k:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.add,Scale.Mod.neg,Scale.Mod.mul]):
    X.d₁ Y≤max (G.res k) 0*V.dim:=
  d₁_le_of_bracket (h.shift_le mk) (h.symm.le_shift mk)
theorem inf (h:X.Nudged Y k) (i:Z.Nudged T k):(X ⊓ Z).Nudged (Y ⊓ T) k:=
  ⟨fun t=>inf_le_inf (h.cut t) (i.cut t),fun t=>inf_le_inf (h.back t) (i.back t)⟩
theorem sup (h:X.Nudged Y k) (i:Z.Nudged T k):(X ⊔ Z).Nudged (Y ⊔ T) k:=
  ⟨fun t=>sup_le_sup (h.cut t) (i.cut t),fun t=>sup_le_sup (h.back t) (i.back t)⟩
theorem add (h:X.Nudged Y k) (i:Z.Nudged T l):(X+Z).Nudged (Y+T) (k+l):=
  ⟨fun _=>cut_add_le.mpr fun x y e=>
    (inf_le_inf (h.cut x) (i.cut y)).trans (le_cut_add (by linarith)),
   fun _=>cut_add_le.mpr fun x y e=>
    (inf_le_inf (h.back x) (i.back y)).trans (le_cut_add (by linarith))⟩
theorem scale (h:X.Nudged Y k) (s) (m:G.Mod s:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.add,Scale.Mod.neg,Scale.Mod.mul]):
    (X.scale s m).Nudged (Y.scale s m) (max s 0*k):=by
  rcases le_or_gt s 0 with e | e
  · rw [max_eq_right e,zero_mul,scale_of_nonpos e,scale_of_nonpos e]
    exact refl _
  · constructor <;> intro t <;>
      rw [cut_scale e,cut_scale e,sub_div,max_eq_left e.le,mul_div_cancel_left₀ k e.ne']
    · exact h.cut _
    · exact h.back _
theorem shift (h:X.Nudged Y k) (s) (m:G.Mod s:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.add,Scale.Mod.neg,Scale.Mod.mul]):
    (X.shift s m).Nudged (Y.shift s m) k:=by
  constructor <;> intro <;> rw [cut_shift,cut_shift,sub_right_comm _ k]
  · exact h.cut _
  · exact h.back _
theorem seg (h:X.Nudged Y k) (i:Z.Nudged T l) {t:fixed ℝ} (lo:0≤t) (hi:t≤1):
    (X.seg Z t).Nudged (Y.seg T t) ((1-t)*k+t*l):=
  ((h.scale _ _).add (i.scale _ _)).mono (by
    rw [max_eq_left lo,min_eq_left hi,max_eq_left (sub_nonneg.mpr hi),max_eq_left lo])
end Nudged
end HX.Obj.Flag
end
end
-- Unit OAI.NumberTheory.RankCircuits.HX.BarProduct
section
noncomputable section
namespace HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
namespace Obj
namespace Sub
theorem roll_prod (U:X.Sub) (V:Y.Sub) (t:G.R):
    (U.prod V).roll t=(U.roll t).prod (V.roll t):=by
  apply ext; rw [El.forall_pair]
  simp [mem_roll,El.exists_pair,El.pair_roll]
  intro x y
  exact ⟨by rintro ⟨_,_,⟨a,b⟩,c,d⟩; exact ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩,
    by rintro ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩; exact ⟨_,_,⟨a,b⟩,c,d⟩⟩
theorem Free.prod (u:U.Free B m) {V:Y.Sub} (v:V.Free B n):
    (U.prod V).Free B (m+n) where
  nonneg:=u.nonneg
  dim_roll t:=by
    rw [roll_prod,dim_prod,u.dim_roll,v.dim_roll,mul_add]
end Sub
theorem rollIm_prod (X Y:C.Obj) (t:G.R):
    (HX.Obj.prod X Y).rollIm t=(X.rollIm t).prod (Y.rollIm t):=
  Sub.roll_prod ⊤ ⊤ t
theorem Free.prod (x:X.Free B m) (y:Y.Free B n):
    (HX.Obj.prod X Y).Free B (m+n):=Sub.Free.prod x y
variable {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
  {W: ∀i,(A i).Sub} {r:I→G.R}
theorem Sub.free_pi (b:0≤B) (h: ∀i,(W i).Free B (r i))
    (ha:Legal A:=by solve_by_elim [legal_all,constPlot36]) (hw:Legal W:=by solve_by_elim [legal_all,constPlot36]) (hr:Legal r:=by solve_by_elim [legal_all,constPlot36]):
    (Sub.pi W).Free B (Scale.sum r) where
  nonneg:=b
  dim_roll t:=by
    rw [Sub.roll_pi,Sub.dim_pi (fun i=>(W i).roll t) ha
      (legal_fun fun _ _ a=>((Sub.legal_roll.map (ha.map a)).app (hw.map a)).app (legal_all t).plot), ← Scale.sum_mul _ hr]
    congr 1
    exact funext fun i=>(h i).dim_roll t
theorem free_pi (b:0≤B) (h: ∀i,(A i).Free B (r i))
    (ha:Legal A:=by solve_by_elim [legal_all,constPlot36]) (hr:Legal r:=by solve_by_elim [legal_all,constPlot36]):
    (HX.Obj.pi (fun i=>A i)).Free B (Scale.sum r):=by
  rw [Free, ← Sub.pi_top ha]
  exact Sub.free_pi b h ha (legal_fun fun _ _ a=>Sub.legal_top.map (ha.map a)) hr
end Obj
end HX
end
end
-- Unit OAI.NumberTheory.RankCircuits.HX.BarAPI  (dependencies supplied by the chain)
-- Unit OAI.NumberTheory.RankCircuits.Lens.BarModel
section
noncomputable section
namespace Square
open NSA HX Growth
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls]
variable {X:C.Obj} {Y:H.Obj} {B:G.R} {R:X.Sub→Y.Sub}
structure BarModel (B:G.R) (R:X.Sub→Y.Sub):Prop where
  mono:Monotone R
  top:R ⊤ = ⊤
  free (U:X.Sub):(R U).Free B U.dim
namespace BarModel
open HX.Obj
variable {t:G.R} {Q:Y.Sub}
theorem bot (h:BarModel B R):R ⊥ = ⊥:=by
  rw [← Sub.dim_eq_zero,(h.free ⊥).dim]; simp
theorem ambient (h:BarModel B R):Y.Free B X.dim:=by
  simpa [h.top] using h.free ⊤
theorem nonneg (h:BarModel B R):0≤B:=h.ambient.nonneg
theorem leak (h:BarModel B R) (U:X.Sub) (t:G.R):
    (R U).leak (Y.rollIm t)=min (max t 0) B*U.dim:=
  (h.free U).leak_rollIm h.ambient t
theorem roll (h:BarModel B R) (U:X.Sub) (t:G.R):
    R U ⊓ Y.rollIm t=(R U).roll t:=
  (h.free U).inf_rollIm h.ambient t
theorem leak_le (h:BarModel B R) (q:Y.rollIm t≤Q) (t0:0≤t) (U:X.Sub):
    (R U).leak Q≤t*U.dim:=by
  apply le_trans (Sub.leak_anti_right _ q)
  rw [h.leak,max_eq_left t0]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) U.dim_nonneg
theorem le_leak (h:BarModel B R) (q:Q≤Y.rollIm t) (tb:t≤B) (U:X.Sub):
    t*U.dim≤(R U).leak Q:=by
  apply le_trans _ (Sub.leak_anti_right _ q)
  rw [h.leak]
  exact mul_le_mul_of_nonneg_right (le_min (le_max_left ..) tb) U.dim_nonneg
theorem leak_sup (h:BarModel B R) (q:Y.rollIm t≤Q) (t0:0≤t) (U V:X.Sub):
    (R U).leak (R V ⊔ Q)≤t*U.leak V:=by
  apply le_trans (Sub.leak_anti_right _ (sup_le_sup (h.mono (inf_le_right (a:=U))) q))
  have e:=Sub.sup_leak (R U) (R (U ⊓ V)) (Y.rollIm t)
  rw [sup_eq_left.mpr (h.mono inf_le_left),h.leak,h.leak,max_eq_left t0] at e
  have v:=mul_le_mul_of_nonneg_right (min_le_left t B) (U.leak_nonneg V)
  unfold Sub.leak at v
  refine le_trans ?_ v
  linarith only [e]
theorem leak_sub (h:BarModel B R) (q:Y.rollIm t≤Q) (t0:0≤t) (U V:X.Sub):
    (R U).leak Q-(R V).leak Q≤t*U.leak V:=by
  rw [sub_le_iff_le_add]
  apply le_trans (Sub.leak_mono_left (le_sup_left (b:=R V)) _)
  rw [Sub.sup_leak]; exact add_le_add_left (h.leak_sup q t0 U V) _
variable {Z:H.Obj} {f:HX.Hom Y Z}
theorem leak_image (h:BarModel B R) (q:Y.rollIm t≤f.ker) (t0:0≤t) (U V:X.Sub):
    (f.image (R U)).leak (f.image (R V))≤t*U.leak V:=by
  rw [Hom.leak_image,Hom.preimage_image,sup_comm]
  exact h.leak_sup q t0 U V
theorem image_mono (h:BarModel B R) (q:Y.rollIm t≤f.ker)
    (tm:g.Mod t.val) {U V:X.Sub} (e:HX.LeAt (NSA.Scale.eye g _) U V):
    HX.LeAt (NSA.Scale.eye g _) (f.image (R U)) (f.image (R V)):=by
  rw [Sub.leAt_eye]
  have q':Y.rollIm (max t 0)≤f.ker:=(Y.rollIm_anti (le_max_left ..)).trans q
  have l:=h.leak_image q' (le_max_right ..) U V
  have n:=(f.image (R U)).leak_nonneg (f.image (R V))
  have tiny:=e.tiny.mul_mod (tm.max g.mod_zero)
  rw [mul_comm] at tiny
  intro big
  apply tiny
  refine Growth.Grow.trans big (Growth.Grow.of_abs_le ?_)
  rw [abs_of_nonneg (Scale.R.val_le.mpr n)]
  exact (Scale.R.val_le.mpr l).trans (le_abs_self _)
theorem image_congr (h:BarModel B R) (q:Y.rollIm t≤f.ker)
    (tm:g.Mod t.val) {U V:X.Sub} (e:HX.EqAt (NSA.Scale.eye g _) U V):
    HX.EqAt (NSA.Scale.eye g _) (f.image (R U)) (f.image (R V)):=
  ⟨h.image_mono q tm e.1,h.image_mono q tm e.2⟩
end BarModel
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Grid
section
noncomputable section
namespace Square
open NSA.Pin35
open NSA HX Growth
namespace RateGrid
variable (G:Scale)
def count:fixed ℕ:=hnceil G.v
def size:fixed ℝ:=count G
theorem size_bounds:G.v≤size G∧size G<G.v+1:=by
  have p:0≤G.v:=zero_le_two.trans G.two_le
  unfold size count
  revert p
  refine (ask (ad start G.v) _).use ?_
  rintro ⟨_,v⟩ p
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
abbrev N:G.R:=G.res (size G)
private lemma sz36:1≤size G:=one_le_two.trans (G.two_le.trans (size_bounds G).1)
private lemma ms36:G.Mod (size G):=
  B35.down ((B35.selfMod G).add G.mod_one) (zero_le_one.trans (sz36 G)) (size_bounds G).2.le
theorem N_pos:0<N G:=
  zero_lt_one.trans_le (by simpa only [Scale.res_one] using B35.res G.mod_one (ms36 G) (sz36 G))
theorem tiny_inverse {g:Scale} (e:g<G):g.Tiny ((N G)⁻¹).val:=
  by
    rw [Scale.R.val_inv]
    apply B35.bigInv
    intro h
    have m:=B35.approx (g:=g) (Scale.Tiny.mono (Scale.res_approx (ms36 G)) e.le) h
    exact (not_le.mpr e) (Scale.le_def.mpr (B35.down m (zero_le_two.trans G.two_le) (size_bounds G).1))
def Index:=HFin (count G)
theorem card:(hcard (Index G):fixed ℝ)=size G:=by simp [Index,size]
instance:HFinite (Index G):=by unfold Index; infer_instance
instance:G.Small (Index G):=⟨inferInstance,by rw [card]; exact ms36 G⟩
instance indexTestable36 : Testable (Index G):= Scale.Small.testable G _
instance:Nonempty (Index G):=by
  have p:0<size G:=zero_lt_one.trans_le (sz36 G)
  revert p
  refine (ask (ad start (count G)) _).use ?_
  rintro ⟨_,n⟩ p
  exact ⟨⟨0,by exact_mod_cast p⟩⟩
variable {G}
def l (i:Index G):fixed ℝ:=hval i/size G
def r (i:Index G):fixed ℝ:=((hval i+1:fixed ℕ):fixed ℝ)/size G
theorem bounds (i:Index G):
    0≤l i∧l i<r i∧r i≤1∧(r i-l i)*size G=1:=by
  have p:0<size G:=zero_lt_one.trans_le (sz36 G)
  revert p
  refine (ask (ad (ad start (count G)) i) _).use ?_
  rintro ⟨⟨_,n⟩,i⟩ p
  push_cast
  refine ⟨div_nonneg (Nat.cast_nonneg _) p.le,div_lt_div_of_pos_right (by linarith) p,?_,?_⟩
  · apply (div_le_iff₀ p).mpr
    rw [one_mul]
    exact_mod_cast i.isLt
  · rw [← sub_div,div_mul_cancel₀ _ p.ne']
    ring
private lemma ml36 (i:Index G):G.Mod (l i):=
  B35.unit G (bounds i).1 ((bounds i).2.1.le.trans (bounds i).2.2.1)
private lemma mr36 (i:Index G):G.Mod (r i):=
  B35.unit G ((bounds i).1.trans (bounds i).2.1.le) (bounds i).2.2.1
theorem step (i:Index G):
    (G.res (r i)-G.res (l i))*N G=1:=by
  obtain ⟨_,_,_,e⟩:=bounds i
  unfold N
  rw [← Scale.res_sub (mr36 i) (ml36 i),← Scale.res_mul ((mr36 i).sub (ml36 i)) (ms36 G),e]
  simp
private lemma hv36 {n:Hy Nat}:Legal (@hval n):=by
  exact P743Read.indexLeg
private lemma ll36:Legal (@l G):=
  legal_fun fun _ _ x=>PV.div (PV.castN (hv36.map x)) (legal_all (size G)).plot
private lemma rr36:Legal (@r G):=
  legal_fun fun _ _ x=>PV.div (PV.castN (PV.succ (hv36.map x))) (legal_all (size G)).plot
abbrev avg (G:Scale):(Index G→G.R)→G.R:=rexpect (HDist.unif (Index G))
theorem avg_eq_sum {f:Index G→G.R} (h:Legal f):
    avg G f=Scale.sum f/N G:=by
  have:Testable (Index G):=Scale.Small.testable G _
  rw [avg,rexpect_unif h,card]
theorem sum_diff {f:fixed ℝ→G.R} (h:Legal f):
    (Scale.sum fun i:Index G=>f (r i)-f (l i))=f 1-f 0:=by
  have sm:G.Small (HFin (count G)):=inferInstanceAs (G.Small (Index G))
  have p:0<size G:=zero_lt_one.trans_le (sz36 G)
  refine (Legal.sum_step (f:=fun i=>f ((i:fixed ℝ)/size G)) (legal_fun fun _ _ x=>h.map (by
      exact q36 _)) (count G)).trans ?_
  rw [show ((count G:fixed ℝ)/size G)=1 from div_self p.ne',
    show ((0:fixed ℕ):(NSA.fixed Real))/size G=0 by rw [hnatCast_zero,zero_div]]
theorem telescope (f:fixed ℝ→G.R) (h:Legal f:=by solve_by_elim [legal_all,constPlot36]):
    f 1-f 0=N G*avg G (fun i=>f (r i)-f (l i)):=by
  rw [avg_eq_sum (legal_fun fun _ _ i=>(Scale.legal_sub.map (h.map (rr36.map i))).app (h.map (ll36.map i))),
    sum_diff h,mul_div_cancel₀ _ (N_pos G).ne']
open scoped Tally
theorem lag (f:fixed ℝ→G.R) (h:Legal f:=by solve_by_elim [legal_all,constPlot36]):
    avg G (fun i=>f (l i)) =
    avg G (fun i=>f (r i))+(N G)⁻¹*(f 0-f 1):=by
  rw [← neg_sub (f 1),telescope _ h]
  have:Testable (Index G):=Scale.Small.testable G _
  have u:Legal (fun i:Index G=>f (l i)):=legal_fun fun _ _ i=>h.map (ll36.map i)
  have v:Legal (fun i:Index G=>f (r i)):=legal_fun fun _ _ i=>h.map (rr36.map i)
  unfold avg
  rw [rexpect,rexpect,rexpect,reval_sub _ v u]
  field_simp [(N_pos G).ne'] <;> ring
def fraction (q:fixed ℝ) (i:Index G):G.R:=
  N G*(G.res (min (r i) (max 0 q))-G.res (min (l i) (max 0 q)))
theorem legal_fraction:Legal (@fraction G):=by
  change Legal (fun q (i:Index G)=>N G *
    (G.res' (min (r i) (max 0 q)) (B35.capped (mr36 i) ((bounds i).1.trans (bounds i).2.1.le) q) -
    G.res' (min (l i) (max 0 q)) (B35.capped (ml36 i) (bounds i).1 q)))
  refine legal_fun fun _ q hq=>plot_fun fun _ u i hi=> ?_
  have c:=PV.hi (legal_all (0:Hy Real)).plot (hq.reindex u)
  exact (Scale.legal_mul.app (legal_all (N G))).map ((Scale.legal_sub.map
    ((G.legal_res'.map (PV.lo (rr36.map hi) c)).app (plot_proof
      (fun j=>B35.capped (mr36 (i j)) ((bounds _).1.trans (bounds _).2.1.le) (q (u j)))))).app
    ((G.legal_res'.map (PV.lo (ll36.map hi) c)).app (plot_proof
      (fun j=>B35.capped (ml36 (i j)) (bounds _).1 (q (u j))))))
variable {q:fixed ℝ} {i:Index G}
theorem fraction_one (h:r i≤q):fraction q i=1:=by
  have u:=h.trans (le_max_right 0 q)
  rw [fraction,min_eq_left u,min_eq_left ((bounds i).2.1.le.trans u),mul_comm,step]
theorem fraction_zero (h:q≤l i):fraction q i=0:=by
  have u:=max_le (bounds i).1 h
  rw [fraction,min_eq_right (u.trans (bounds i).2.1.le),min_eq_right u,sub_self,mul_zero]
theorem fraction_bounds (q:fixed ℝ) (i:Index G):
    0≤fraction q i∧fraction q i≤1:=by
  have a:=(bounds i).2.1.le
  have b:=(bounds i).1
  have m:=B35.capped (ml36 i) b q
  have n:=B35.capped (mr36 i) (b.trans a) q
  unfold fraction
  constructor
  · exact mul_nonneg (N_pos G).le (sub_nonneg.mpr (B35.res m n (min_le_min_right _ a)))
  · rw [← step i,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (N_pos G).le
    rcases le_total (l i) (max 0 q) with h|h
    · rw [min_eq_left h]
      exact sub_le_sub (B35.res n (mr36 i) (min_le_left ..)) le_rfl
    rw [min_eq_right h,min_eq_right (h.trans a),sub_self]
    exact sub_nonneg.mpr (B35.res (ml36 i) (mr36 i) a)
theorem avg_fraction (G:Scale) (p:0≤q) (h:q≤1):
    avg G (fraction q)=G.res q:=by
  let f (x:fixed ℝ):=G.res' (min (max 0 x) q) (B35.unit G (le_min (le_max_left ..) p) ((min_le_right ..).trans h))
  have e:G.res q=f 1-f 0:=by
    simp [f,Scale.res',min_eq_right h,min_eq_left p]
  have hf:Legal f:=legal_fun fun _ v x=>
    (G.legal_res'.map (PV.lo (PV.hi (legal_all (0:Hy Real)).plot x) (legal_all q).plot)).app
      (plot_proof (fun i=>B35.unit G (le_min (le_max_left 0 (v i)) p) ((min_le_right ..).trans h)))
  have:Testable (Index G):=Scale.Small.testable G _
  rw [e,telescope f hf]
  have d:Legal (fun i:Index G=>f (r i)-f (l i)):=
    legal_fun fun _ _ i=>(Scale.legal_sub.map (hf.map (rr36.map i))).app (hf.map (ll36.map i))
  refine (congrArg (avg G) (funext ?_)).trans (reval_mul _ (N G) d)
  intro i
  simp [f,fraction,Scale.res',max_eq_right p,max_eq_right (bounds i).1,
    max_eq_right ((bounds i).1.trans (bounds i).2.1.le)]
end RateGrid
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Rate
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Slot
def Warm (g G:Scale) (s:Slot):Prop:=
  s.Mod g∧g<G
def InRange (G:Scale) (s:Slot):Prop:=
  s.Mod G∧s.a⁻¹≤G.v
variable {g G:Scale} {s:Slot}
theorem Warm.inRange (hs:s.Warm g G):s.InRange G:=
  ⟨⟨hs.1.1.mono hs.2.le,hs.1.2.1.mono hs.2.le,hs.1.2.2.mono hs.2.le⟩,
    (B35.far hs.1.2.1 (Scale.lt_def.mp hs.2) (zero_lt_two.trans_le G.two_le)).le⟩
def hrate (G:Scale) (s:Slot):G.R:=G.res (min s.a⁻¹ G.v)
private lemma cap36 (s:Slot) (G:Scale):
    0≤min s.a⁻¹ G.v:=le_min (inv_pos.mpr s.a_pos).le (zero_le_two.trans G.two_le)
private lemma mCap36 (s:Slot) (G:Scale):
    G.Mod (min s.a⁻¹ G.v):=B35.down (B35.selfMod G) (cap36 s G) (min_le_right ..)
theorem legal_hrate (G:Scale):Legal (hrate G):=by
  change Legal (fun s:Slot=>G.res' (min s.a⁻¹ G.v) (mCap36 s G))
  refine legal_fun fun _ s hs=>(G.legal_res'.map ?_).app (plot_proof (fun i=>mCap36 (s i) G))
  unfold Slot.a HB.a Slot.I
  exact q36 _
theorem hrate_nonneg (G:Scale) (s:Slot):0≤s.hrate G:=
  B35.nonneg (mCap36 s G) (cap36 s G)
theorem InRange.hrate (hs:s.InRange G):s.hrate G=G.res s.a⁻¹:=by
  rw [Slot.hrate,min_eq_left hs.2]
def fcut (s:Slot) (y:fixed ℝ):fixed ℝ:=s.a/max y (s.a/s.b)
private lemma fcut36:Legal Slot.fcut:=by
  refine legal_fun fun _ _ hs=>plot_fun fun _ r _ ht=> ?_
  have a:=hs.reindex r
  unfold Slot.fcut Slot.a Slot.b HB.a HB.b Slot.I
  exact q36 _
theorem fcut_of_le {y x:fixed ℝ} (xl:s.a≤x) (xr:x≤s.b) (yx:y≤s.a/x):
    x≤s.fcut y:=by
  have xp:=s.a_pos.trans_le xl
  apply (le_div_iff₀ (lt_max_of_lt_right (div_pos s.a_pos s.b_pos))).mpr
  rw [mul_comm]
  exact (le_div_iff₀ xp).mp (max_le yx (div_le_div_of_nonneg_left s.a_pos.le xp xr))
theorem fcut_of_ge {y x:fixed ℝ} (xl:s.a≤x) (yx:s.a/x≤y):
    s.fcut y≤x:=by
  have xp:=s.a_pos.trans_le xl
  have yp:=(div_pos s.a_pos xp).trans_le yx
  apply (div_le_iff₀ (lt_max_of_lt_left yp)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ xp).mp (yx.trans (le_max_left _ _))
theorem fcut_left {y:fixed ℝ} (h:y≤1):s.a≤s.fcut y:=by
  apply fcut_of_le le_rfl s.lt.le
  rwa [div_self s.a_pos.ne']
theorem fcut_right (s:Slot) (y:fixed ℝ):s.fcut y≤s.b:=by
  unfold fcut
  exact (div_le_iff₀ (lt_max_of_lt_right (div_pos s.a_pos s.b_pos))).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ s.b_pos).mp (le_max_right _ _))
theorem fcut_zero (s:Slot):s.fcut 0=s.b:=by rw [fcut,max_eq_right (div_pos s.a_pos s.b_pos).le,div_div_cancel₀ s.a_pos.ne']
theorem fcut_one (s:Slot):s.fcut 1=s.a:=by rw [fcut,max_eq_left ((div_le_one s.b_pos).mpr s.lt.le),div_one]
open RateGrid
theorem InRange.avg_fraction (hs:s.InRange G) {x:fixed ℝ} (xl:s.a≤x):
    s.hrate G*avg G (fraction (s.a/x))=G.res x⁻¹:=by
  have h:s.a/x≤1:=(div_le_one (s.a_pos.trans_le xl)).mpr xl
  have p:=div_nonneg s.a_pos.le (s.a_pos.trans_le xl).le
  rw [RateGrid.avg_fraction _ p h,hs.hrate,
    ← Scale.res_mul hs.1.2.1 (B35.unit G p h),show s.a⁻¹*(s.a/x)=x⁻¹ by
      rw [div_eq_mul_inv, ← mul_assoc,inv_mul_cancel₀ s.a_pos.ne',one_mul]]
end Slot
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Horizontal
section
noncomputable section
namespace Square
open NSA HX Growth
open RateGrid
open scoped Tally
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {s:Slot}
namespace RadialView
variable {X Y:C.Obj}
def hl (P:RadialView X) (s:Slot) (U:X.Sub):G.R:=
  s.hrate G*avg G (fun i=>((P (s.fcut (l i))).image U).dim)
def hl' (P:RadialView X) (s:Slot) (U:X.Sub):G.R:=
  s.hrate G*avg G (fun i=>(U ⊓ (P (s.fcut (l i))).range).dim)
theorem legal_hl:Legal (@hl G _ C):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ w=>plot_fun fun _ r2 _ s=>
  plot_fun fun _ r3 _ y=>
    by
      refine (Scale.legal_mul.map ((Slot.legal_hrate G).map (s.reindex r3))).app ?_
      refine plot_reval (legal_all (Index G)).plot (legal_all (HDist.measure (HDist.unif (Index G)))).plot ?_
      refine plot_fun fun _ r _ i=> ?_
      have b:=(((x.reindex r1).reindex r2).reindex r3).reindex r
      have v:=((w.reindex r2).reindex r3).reindex r
      have u:=(s.reindex r3).reindex r
      have t:=y.reindex r
      have q:=(v.app ((Slot.fcut36.map u).app (RateGrid.ll36.map i)))
      exact (Obj.Sub.legal_dim.map b).app ((((Hom.legal_image.map b).app b).app q).app t)
theorem legal_hl':Legal (@hl' G _ C):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ w=>plot_fun fun _ r2 _ s=>
  plot_fun fun _ r3 _ y=>
    by
      refine (Scale.legal_mul.map ((Slot.legal_hrate G).map (s.reindex r3))).app ?_
      refine plot_reval (legal_all (Index G)).plot (legal_all (HDist.measure (HDist.unif (Index G)))).plot ?_
      refine plot_fun fun _ r _ i=> ?_
      have b:=(((x.reindex r1).reindex r2).reindex r3).reindex r
      have v:=((w.reindex r2).reindex r3).reindex r
      have u:=(s.reindex r3).reindex r
      have t:=y.reindex r
      have q:=(v.app ((Slot.fcut36.map u).app (RateGrid.ll36.map i)))
      exact (Obj.Sub.legal_dim.map b).app (((Obj.Sub.legal_inf.map b).app t).app (((Hom.legal_range.map b).app b).app q))
namespace On
variable {P:RadialView X} {Q:RadialView Y} {U V:X.Sub}
private lemma mean36 (lp:Legal P) (s:Slot) (U:X.Sub):
    M36.Mean (HDist.unif (Index G)) (P.hl s U)
      (fun i=>s.hrate G*((P (s.fcut (l i))).image U).dim):=
  M36.left _ (M36.av _ (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      (((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map ((Slot.fcut36.app (legal_all s)).map (RateGrid.ll36.map h))))).app (legal_all U).plot)))
private lemma meet36 (lp:Legal P) (s:Slot) (U:X.Sub):
    M36.Mean (HDist.unif (Index G)) (P.hl' s U)
      (fun i=>s.hrate G*(U ⊓ (P (s.fcut (l i))).range).dim):=
  M36.left _ (M36.av _ (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      (((Obj.Sub.legal_inf.app (legal_all X)).app (legal_all U)).map
        (((Hom.legal_range.app (legal_all X)).app (legal_all X)).map
          (lp.map ((Slot.fcut36.app (legal_all s)).map (RateGrid.ll36.map h)))))))
private def frac36 (G:Scale) (s:Slot) (q:Hy ℝ) (d:G.R):=
  M36.right (M36.left (s.hrate G) (M36.av (HDist.unif (Index G)) (legal_fraction.app (legal_all q)))) d
theorem hl_sum (p:P.On s.a s.b) (U:X.Sub):
    P.hl s U=(s.hrate G/N G) *
      Scale.sum (fun i:Index G=>((P (s.fcut (l i))).image U).dim):=by
  have lp:Legal P:=p.legal
  rw [hl,avg_eq_sum (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      ((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map ((Slot.fcut36.app (legal_all s)).map (RateGrid.ll36.map h)))).app (legal_all U).plot))]
  ring
theorem hl_bot (p:P.On s.a s.b):P.hl s ⊥ = 0:=by
  have lp:Legal P:=p.legal
  refine M36.eq (mean36 lp s ⊥) (M36.num _ 0) ?_
  intro; simp
theorem hl'_bot (p:P.On s.a s.b):P.hl' s ⊥ = 0:=by
  have lp:Legal P:=p.legal
  refine M36.eq (meet36 lp s ⊥) (M36.num _ 0) ?_
  intro; simp
theorem hl'_le (p:P.On s.a s.b) (U:X.Sub):P.hl' s U≤P.hl s U:=by
  have lp:Legal P:=p.legal
  refine M36.le (meet36 lp s U) (mean36 lp s U) ?_
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono ((p.proj _).inf_range U)) (s.hrate_nonneg G)
theorem hl_mono (p:P.On s.a s.b) (h:U≤V):P.hl s U≤P.hl s V:=by
  have lp:Legal P:=p.legal
  refine M36.le (mean36 lp s U) (mean36 lp s V) ?_
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono (Hom.image_mono _ h)) (s.hrate_nonneg G)
theorem hl'_mono (p:P.On s.a s.b) (h:U≤V):P.hl' s U≤P.hl' s V:=by
  have lp:Legal P:=p.legal
  refine M36.le (meet36 lp s U) (meet36 lp s V) ?_
  intro
  exact mul_le_mul_of_nonneg_left (Obj.Sub.dim_mono (inf_le_inf_right _ h)) (s.hrate_nonneg G)
theorem hl_nonneg (p:P.On s.a s.b) (U:X.Sub):0≤P.hl s U:=by
  rw [← p.hl_bot]; exact p.hl_mono bot_le
theorem hl'_nonneg (p:P.On s.a s.b) (U:X.Sub):0≤P.hl' s U:=by
  rw [← p.hl'_bot]; exact p.hl'_mono bot_le
theorem hl_submod (p:P.On s.a s.b) (U V:X.Sub):
    P.hl s (U ⊓ V)+P.hl s (U ⊔ V)≤P.hl s U+P.hl s V:=by
  have lp:Legal P:=p.legal
  refine M36.le (M36.add (mean36 lp s (U ⊓ V)) (mean36 lp s (U ⊔ V))) (M36.add (mean36 lp s U) (mean36 lp s V)) ?_
  intro
  rw [← mul_add,← mul_add,← Obj.Sub.dim_inf_add_sup (Hom.image _ U),Hom.image_sup]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  exact add_le_add (Obj.Sub.dim_mono (le_inf (Hom.image_mono _ inf_le_left)
    (Hom.image_mono _ inf_le_right))) le_rfl
theorem hl'_supermod (p:P.On s.a s.b) (U V:X.Sub):
    P.hl' s U+P.hl' s V≤P.hl' s (U ⊓ V)+P.hl' s (U ⊔ V):=by
  have lp:Legal P:=p.legal
  refine M36.le (M36.add (meet36 lp s U) (meet36 lp s V)) (M36.add (meet36 lp s (U ⊓ V)) (meet36 lp s (U ⊔ V))) ?_
  intro
  rw [← mul_add,← mul_add,← Obj.Sub.dim_inf_add_sup]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  apply add_le_add (Obj.Sub.dim_mono _) (Obj.Sub.dim_mono _)
  · exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
theorem hl_leak (p:P.On s.a s.b) (hs:s.InRange G) (U V:X.Sub):
    P.hl s U-P.hl s V≤G.res s.a⁻¹*U.leak V:=by
  have lp:Legal P:=p.legal
  rw [← hs.hrate]
  refine M36.le (M36.sub (mean36 lp s U) (mean36 lp s V)) (M36.num _ _) ?_
  intro i
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  exact le_trans (sub_le_iff_le_add'.mpr (Obj.Sub.dim_le_add_leak ..))
    (Hom.leak_image_le ..)
theorem hl_slope_upper (p:P.On s.a s.b) (hs:s.InRange G) (h:U≤V):
    P.hl s V-P.hl s U≤G.res s.a⁻¹*(V.dim-U.dim):=by
  simpa [Obj.Sub.leak,inf_eq_right.mpr h] using p.hl_leak hs V U
theorem hl_slope_lower (p:P.On s.a s.b) (hs:s.InRange G) (h:U≤V):
    G.res s.b⁻¹*(V.dim-U.dim)≤P.hl s V-P.hl s U:=by
  have lp:Legal P:=p.legal
  rw [← hs.avg_fraction s.lt.le]
  refine M36.le (frac36 G s (s.a/s.b) _) (M36.sub (mean36 lp s V) (mean36 lp s U)) ?_
  intro i
  rw [mul_assoc,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (l i) (s.a/s.b) with hi | hi
  · rw [p.of_ge (Slot.fcut_of_le s.lt.le le_rfl hi)]
    have e (U:X.Sub):(Hom.id X).image U=U:=by apply Obj.Sub.ext; intro z; simp [Hom.mem_image, Hom.mem_range]
    rw [e,e]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (Obj.Sub.dim_mono h)) (fraction_bounds _ i).2
  · rw [fraction_zero hi,zero_mul]
    exact sub_nonneg.mpr (Obj.Sub.dim_mono (Hom.image_mono _ h))
theorem hl_le (p:P.On s.a s.b) (hs:s.InRange G) (U:X.Sub):
    P.hl s U≤G.res s.a⁻¹*U.dim:=by
  simpa [p.hl_bot] using p.hl_slope_upper hs (bot_le (a:=U))
theorem hl_ge (p:P.On s.a s.b) (hs:s.InRange G) (U:X.Sub):
    G.res s.b⁻¹*U.dim≤P.hl s U:=by
  simpa [p.hl_bot] using p.hl_slope_lower hs (bot_le (a:=U))
theorem hl_prod (p:P.On s.a s.b) (q:Q.On s.a s.b) (U:X.Sub) (V:Y.Sub):
    (P.prod Q).hl s (U.prod V)=P.hl s U+Q.hl s V:=by
  have lp:Legal P:=p.legal
  have lq:Legal Q:=q.legal
  refine M36.eq (mean36 (p.prod q).legal s _) (M36.add (mean36 lp s U) (mean36 lq s V)) ?_
  intro i
  rw [← mul_add, ← Obj.Sub.dim_prod]
  congr 2
  apply Obj.Sub.ext
  rw [Obj.El.forall_pair]
  simp [Hom.mem_image, Obj.Sub.mem_prod, RadialView.prod,Obj.El.exists_pair]
  intro x y
  exact ⟨by rintro ⟨_,_,⟨u,v⟩,a,b⟩; exact ⟨⟨_,u,a⟩,⟨_,v,b⟩⟩,
    by rintro ⟨⟨_,u,a⟩,⟨_,v,b⟩⟩; exact ⟨_,_,⟨u,v⟩,a,b⟩⟩
end On
end RadialView
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.HSlice
section
noncomputable section
namespace Square
open NSA HX Growth
open RateGrid
open scoped Tally
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {s:Slot}
namespace RadialView
variable {X Y:C.Obj}
namespace On
variable {P:RadialView X} {Q:RadialView Y} {U V:X.Sub}
variable {a b x y:fixed ℝ}
theorem range_mono (p:P.On a b) (e:x≤y):(P x).range≤(P y).range:=by
  rintro s z hz
  obtain ⟨u,rfl⟩:=Hom.mem_range.mp hz
  rw [(p.proj _).mem_range,p.comp_apply,min_eq_right e]
theorem ker_anti (p:P.On a b) (e:x≤y):(P y).ker≤(P x).ker:=by
  rintro s z hz
  rw [Hom.mem_ker] at *
  simpa [hz,min_eq_left e] using (p.comp_apply x y z).symm
theorem hl'_lower (p:P.On s.a s.b) (hs:s.InRange G)
    (ax:s.a≤x) (xb:x≤s.b) (hu:U≤(P x).range):
    G.res x⁻¹*U.dim≤P.hl' s U:=by
  have lp:Legal P:=p.legal
  rw [← hs.avg_fraction ax]
  refine M36.le (frac36 G s (s.a/x) _) (meet36 lp s U) ?_
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (l i) (s.a/x) with hi | hi
  · rw [inf_eq_left.mpr (hu.trans (p.range_mono (Slot.fcut_of_le ax xb hi)))]
    exact mul_le_of_le_one_left U.dim_nonneg (fraction_bounds _ i).2
  · rw [fraction_zero hi,zero_mul]
    exact Obj.Sub.dim_nonneg _
theorem hl_lag (p:P.On s.a s.b) (U:X.Sub):
    P.hl s U=s.hrate G*avg G (fun i=>((P (s.fcut (r i))).image U).dim)
      + s.hrate G*(N G)⁻¹*U.dim:=by
  have lp:Legal P:=p.legal
  have one:(Hom.id X).image U=U:=by apply Obj.Sub.ext; intro z; simp [Hom.mem_image, Hom.mem_range]
  have zero:(0:HX.Hom X X).image U = ⊥:=by
    apply bot_unique; rw [Hom.image_le]
    intro s x _
    simp
  rw [hl,lag (fun t=>((P (s.fcut t)).image U).dim)
    (legal_fun fun _ _ h=> (Obj.Sub.legal_dim.app (legal_all X)).map
      ((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map ((Slot.fcut36.app (legal_all s)).map h))).app (legal_all U).plot)),s.fcut_zero,s.fcut_one,
    p.left,p.right,one,zero,Obj.Sub.dim_bot]
  ring
theorem hl'_lag (p:P.On s.a s.b) (U:X.Sub):
    P.hl' s U=s.hrate G*avg G (fun i=>(U ⊓ (P (s.fcut (r i))).range).dim)
      + s.hrate G*(N G)⁻¹*U.dim:=by
  have lp:Legal P:=p.legal
  have one:(Hom.id X).range = ⊤:=by apply Obj.Sub.ext; intro z; simp [Hom.mem_image, Hom.mem_range]
  have zero:(0:HX.Hom X X).range = ⊥:=by apply Obj.Sub.ext; intro z; simp [Hom.mem_range,eq_comm]
  rw [hl',lag (fun t=>(U ⊓ (P (s.fcut t)).range).dim)
    (legal_fun fun _ _ h=> (Obj.Sub.legal_dim.app (legal_all X)).map
      (((Obj.Sub.legal_inf.app (legal_all X)).app (legal_all U)).map
        (((Hom.legal_range.app (legal_all X)).app (legal_all X)).map
          (lp.map ((Slot.fcut36.app (legal_all s)).map h))))),s.fcut_zero,s.fcut_one,
    p.left,p.right,one,zero,inf_top_eq,inf_bot_eq,Obj.Sub.dim_bot]
  ring
theorem hl_upper (p:P.On s.a s.b) (hs:s.InRange G)
    (ax:s.a≤x) (hu:U≤(P x).ker):
    P.hl s U≤G.res x⁻¹*U.dim+s.hrate G*(N G)⁻¹*U.dim:=by
  have lp:Legal P:=p.legal
  rw [p.hl_lag, ← hs.avg_fraction ax,add_le_add_iff_right]
  refine M36.le (M36.left _ (M36.av (HDist.unif (Index G)) (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      ((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map ((Slot.fcut36.app (legal_all s)).map (RateGrid.rr36.map h)))).app (legal_all U).plot))))
    (frac36 G s (s.a/x) _) ?_
  intro i
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
  rcases le_total (r i) (s.a/x) with hi | hi
  · rw [fraction_one hi,one_mul]; exact Hom.dim_image_le ..
  · have e:(P (s.fcut (r i))).image U≤ ⊥:=by
      rw [Hom.image_le,Hom.preimage_bot]
      exact hu.trans (p.ker_anti (Slot.fcut_of_ge ax hi))
    rw [bot_unique e,Obj.Sub.dim_bot]
    exact mul_nonneg (fraction_bounds _ _).1 U.dim_nonneg
theorem hl_slice (p:P.On s.a s.b) (hs:s.InRange G) (c:s.Cell x y)
    (hu:U≤(P.slice x y).range):
    G.res y⁻¹*U.dim≤P.hl' s U ∧
    P.hl s U≤G.res x⁻¹*U.dim+s.hrate G*(N G)⁻¹*U.dim:=by
  rw [p.range_slice c.2.1] at hu
  exact ⟨p.hl'_lower hs (c.1.trans c.2.1) c.2.2 (hu.trans inf_le_right),
    p.hl_upper hs c.1 (hu.trans inf_le_left)⟩
theorem hl_phases (p:P.On s.a s.b) {f:HX.Hom X X} (h:f.Projector)
    (comm: ∀t,(P t).comp f=f.comp (P t)) (U V:X.Sub):
    P.hl s (f.image U ⊔ (Hom.id X-f).image V) =
      P.hl s (f.image U)+P.hl s ((Hom.id X-f).image V):=by
  have comm' (t):(P t).comp (Hom.id X-f)=(Hom.id X-f).comp (P t):=by
    apply Hom.ext
    intro z
    have e:=Hom.congr (comm t) z
    rw [Hom.comp_apply,Hom.comp_apply] at e
    simp [e]
  have lp:Legal P:=p.legal
  refine M36.eq (mean36 lp s _) (M36.add (mean36 lp s _) (mean36 lp s _)) ?_
  intro
  rw [Hom.image_sup,← Hom.image_comp,comm,Hom.image_comp,
    ← Hom.image_comp _ _ V,comm',Hom.image_comp,
    ← mul_add,← Obj.Sub.dim_inf_add_sup,h.inf_compl,
    Obj.Sub.dim_bot,zero_add]
theorem hl_gain (p:P.On s.a s.b) (hs:s.InRange G)
    {f:HX.Hom X X} (h:f.Projector)
    (comm: ∀t,(P t).comp f=f.comp (P t)) (U:X.Sub):
    G.res s.b⁻¹*(f.image U).leak U ≤
      P.hl s (f.image U)+P.hl s ((Hom.id X-f).image U)-P.hl s U ∧
    P.hl s (f.image U)+P.hl s ((Hom.id X-f).image U)-P.hl s U ≤
      G.res s.a⁻¹*(f.image U).leak U:=by
  rw [← p.hl_phases h comm,h.leak,← Obj.Sub.dim_inf_add_sup,h.inf_compl,
    Obj.Sub.dim_bot,zero_add]
  exact ⟨p.hl_slope_lower hs (h.le_sup_compl U),p.hl_slope_upper hs (h.le_sup_compl U)⟩
theorem hl_slice_le_add (p:P.On s.a s.b) (U:X.Sub)
    {m:fixed ℝ} (xm:x≤m) (my:m≤y):
    P.hl s ((P.slice x y).image U) ≤
      P.hl s ((P.slice x m).image U)+P.hl s ((P.slice m y).image U):=by
  rw [← p.split_left xm my,← p.split_right xm my,Hom.image_comp,Hom.image_comp,
    ← p.hl_phases (p.proj _) (fun _=>p.comm _ _)]
  exact p.hl_mono ((p.proj _).le_sup_compl _)
end On
end RadialView
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.HWarm
section
noncomputable section
namespace Square
open NSA HX Growth
open RateGrid
open scoped Tally
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {s:Slot}
namespace RadialView
variable {X Y:C.Obj}
namespace On
variable {P:RadialView X} {Q:RadialView Y} {U V:X.Sub}
theorem hl_mono_at (p:P.On s.a s.b) (hs:s.Warm g G) (h:HX.LeAt (NSA.Scale.eye g _) U V):
    leq36 (g.v) ((P.hl s U).val) ((P.hl s V).val):=by
  have e:=Scale.R.val_le.mpr (p.hl_leak hs.inRange U V)
  rw [Scale.R.val_sub,Scale.R.val_mul,mul_comm] at e
  exact B35.bound (Scale.Tiny.mul_mod h.tiny (B35.resMod hs.2.le hs.1.2.1)) e
theorem hl_congr_at (p:P.On s.a s.b) (hs:s.Warm g G) (h:HX.EqAt (NSA.Scale.eye g _) U V):
    aeq36 (g.v) ((P.hl s U).val) ((P.hl s V).val):=by
  exact B36.anti (p.hl_mono_at hs h.1) (p.hl_mono_at hs h.2)
theorem eq_of_hl_at (p:P.On s.a s.b) (hs:s.Warm g G) (h:HX.LeAt (NSA.Scale.eye g _) U V)
    (e:leq36 (g.v) ((P.hl s V).val) ((P.hl s U).val)):HX.EqAt (NSA.Scale.eye g _) U V:=by
  apply h.eq_of_approx_dim
  have e₁:=p.hl_slope_lower hs.inRange (show U ⊓ V≤V from inf_le_right)
  have e₂:=p.hl_slope_upper hs.inRange (show U ⊓ V≤U from inf_le_left)
  have:=h.tiny
  unfold Obj.Sub.leak at this
  rw [Scale.R.val_sub] at this
  have r:=Scale.R.val_le.mpr e₁
  have t:=Scale.R.val_le.mpr e₂
  simp only [Scale.R.val_mul,Scale.R.val_sub] at r t
  have k:=this.mul_mod (B35.resMod hs.2.le hs.1.2.1)
  have d:=Scale.R.val_le.mpr (Obj.Sub.dim_mono (show U ⊓ V≤U from inf_le_left))
  apply B35.move (B36.pull (x:=V.dim.val-(U ⊓ V).dim.val) s.b_pos (Slot.mb36 hs.1)
    (Slot.mi36 hs.1 s.lt.le) hs.2.le ?_) (by linarith only [d])
  exact B35.combine e (B35.bound k (a:=(P.hl s U).val) (b:=(P.hl s (U ⊓ V)).val)
    (by rwa [mul_comm])) (by linarith only [r])
theorem hl_slice_at (p:P.On s.a s.b) (hs:s.Warm g G)
    {x y:fixed ℝ} (c:s.Cell x y) (hu:U≤(P.slice x y).range) (m:g.Mod U.dim.val):
    leq36 (g.v) (y⁻¹*U.dim.val) ((P.hl' s U).val) ∧
    leq36 (g.v) ((P.hl s U).val) (x⁻¹*U.dim.val):=by
  obtain ⟨h,j⟩:=p.hl_slice hs.inRange c hu
  have a:=Scale.R.val_le.mpr h
  rw [hs.inRange.hrate] at j
  have b:=Scale.R.val_le.mpr j
  simp only [Scale.R.val_mul,Scale.R.val_add] at a b
  have r:=Scale.Tiny.mono (Scale.res_approx ((Slot.mi36 hs.1 (c.1.trans c.2.1)).mono hs.2.le)) hs.2.le
  have t:=Scale.Tiny.mono (Scale.res_approx ((Slot.mi36 hs.1 c.1).mono hs.2.le)) hs.2.le
  have w:=(tiny_inverse G hs.2).mul_mod (B35.resMod hs.2.le hs.1.2.1)
  exact ⟨B35.bound (r.mul_mod m) (by linarith only [a]),
    B35.bound ((t.neg.add w).mul_mod m) (by linarith only [b])⟩
theorem hl_mod (p:P.On s.a s.b) (hs:s.Warm g G) (m:g.Mod U.dim.val):
    g.Mod (P.hl s U).val:=by
  have r:=Scale.R.val_le.mpr (p.hl_le hs.inRange U)
  rw [Scale.R.val_mul] at r
  exact B35.down ((B35.resMod hs.2.le hs.1.2.1).mul m)
    (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (p.hl_nonneg U)) r
theorem hl'_mod (p:P.On s.a s.b) (hs:s.Warm g G) (m:g.Mod U.dim.val):
    g.Mod (P.hl' s U).val:=by
  exact B35.down (p.hl_mod hs m)
    (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (p.hl'_nonneg U))
    (Scale.R.val_le.mpr (p.hl'_le U))
theorem hl_cut_iff (p:P.On s.a s.b) (hs:s.Warm g G) {f:HX.Hom X X} (h:f.Projector)
    (comm: ∀t,(P t).comp f=f.comp (P t)) (U:X.Sub):
    HX.LeAt (NSA.Scale.eye g _) (f.image U) U↔aeq36 (g.v) ((P.hl s (f.image U)).val +
      (P.hl s ((Hom.id X-f).image U)).val) ((P.hl s U).val):=by
  rw [Obj.Sub.leAt_eye]
  obtain ⟨a,b⟩:=p.hl_gain hs.inRange h comm U
  have r:=Scale.R.val_le.mpr a
  have t:=Scale.R.val_le.mpr b
  simp only [Scale.R.val_mul,Scale.R.val_add,Scale.R.val_sub] at r t
  have n:=Scale.R.val_le.mpr ((f.image U).leak_nonneg U)
  rw [Scale.R.val_zero] at n
  have i:=Slot.mi36 hs.1 s.lt.le
  constructor
  · intro e
    apply B36.anti
    · exact B35.bound (e.mul_mod (B35.resMod hs.2.le hs.1.2.1)) (by rwa [mul_comm])
    exact B35.le (sub_nonneg.mp ((mul_nonneg (B36.pos (i.mono hs.2.le)
      (inv_pos.mpr s.b_pos).le) n).trans r))
  intro e
  have d:=B36.pull (x:=((f.image U).leak U).val) s.b_pos (Slot.mb36 hs.1) i hs.2.le
    (B35.move (B35.left le_rfl e) (by rwa [sub_zero]))
  have k:=B36.anti d (B35.le n)
  change g.Tiny (_-0) at k
  rwa [sub_zero] at k
end On
namespace Split
variable {P:RadialView X} {Q:RadialView Y} {U V:X.Sub}
theorem hl'_eq (u:P.Split g U) (p:P.On s.a s.b) (hs:s.Warm g G):
    aeq36 (g.v) ((P.hl' s U).val) ((P.hl s U).val):=by
  have lp:Legal P:=p.legal
  obtain ⟨i₀,hx⟩:=(show Legal (fun i:RateGrid.Index G=>
    ((P (s.fcut (l i))).image U).leak U) by
      refine legal_fun fun _ _ h=> ?_
      have q:=lp.map ((Slot.fcut36.app (legal_all s)).map (RateGrid.ll36.map h))
      have y:=(((Hom.legal_image.app (legal_all X)).app (legal_all X)).map q).app (legal_all U).plot
      exact ((Obj.Sub.legal_leak.app (legal_all X)).map y).app (legal_all U).plot).exists_max
  let x:=s.fcut (l i₀)
  have e:P.hl s U-P.hl' s U≤s.hrate G*(((P x).image U).leak U):=by
    unfold hl hl'
    refine M36.le (M36.sub (On.mean36 lp s U) (On.meet36 lp s U)) (M36.num _ _) ?_
    intro i
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (s.hrate_nonneg G)
    refine le_trans ?_ (hx i)
    rw [Obj.Sub.leak,inf_comm _ U,(p.proj _).inf_image]
  have t:=Scale.R.val_le.mpr e
  rw [hs.inRange.hrate,Scale.R.val_sub,Scale.R.val_mul,mul_comm] at t
  exact B36.anti (B35.le (Scale.R.val_le.mpr (p.hl'_le U)))
    (B35.bound (Scale.Tiny.mul_mod (u x).tiny (B35.resMod hs.2.le hs.1.2.1)) t)
theorem hl_modular (u:P.Split g U) (v:P.Split g V) (p:P.On s.a s.b) (hs:s.Warm g G):
    aeq36 (g.v) ((P.hl s (U ⊓ V)).val+(P.hl s (U ⊔ V)).val) ((P.hl s U).val+(P.hl s V).val):=by
  have a:=Scale.R.val_le.mpr (p.hl_submod U V)
  have b:=Scale.R.val_le.mpr ((p.hl'_supermod U V).trans (add_le_add (p.hl'_le _) (p.hl'_le _)))
  simp only [Scale.R.val_add] at a b
  exact B36.anti (B35.le a) (B35.combine (B35.right le_rfl (u.hl'_eq p hs))
    (B35.right le_rfl (v.hl'_eq p hs)) (by linarith))
theorem hl_slice_add (u:P.Split g U) (p:P.On s.a s.b) (hs:s.Warm g G)
    {x m y:fixed ℝ} (xm:x≤m) (my:m≤y):
    aeq36 (g.v) ((P.hl s ((P.slice x m).image U)).val+(P.hl s ((P.slice m y).image U)).val) ((P.hl s ((P.slice x y).image U)).val):=by
  rw [← p.split_left xm my,← p.split_right xm my,Hom.image_comp,Hom.image_comp]
  exact (p.hl_cut_iff hs (p.proj _) (fun _=>p.comm _ _) _).mp ((u.slice p _ _) m)
end Split
end RadialView
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Local
section
noncomputable section
namespace NSA
open Growth
open Pin35
variable {g G:Scale} {a b:fixed ℝ}
theorem telescope_interval {f:fixed ℝ→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    (add: ∀x y:fixed ℝ,a≤x→x≤y→y≤b →
      leq36 (g.v) ((f a y).val) ((f a x).val+(f x y).val))
    (small: ∀ε:fixed ℝ,0<ε→ε≤1→g.Mod ε⁻¹ →
      ∃ δ:fixed ℝ,0<δ∧δ≤1∧g.Mod δ⁻¹ ∧
        ∀x y:fixed ℝ,a≤x→x≤y→y≤b→y-x≤δ →
          leq36 (g.v) ((f x y).val) (ε*δ))
    (lf:Legal (f a):=by solve_by_elim [legal_all,constPlot36]):
    leq36 (g.v) ((f a b).val) (0):=by
  by_contra bad
  have pos:0<(f a b).val:=lt_of_not_ge (fun u=>bad (B35.le u))
  let ε:=min 1 ((f a b).val/(4+2*(b-a)))
  have den:0<4+2*(b-a):=by linarith
  have p:0<ε:=lt_min zero_lt_one (div_pos pos den)
  have q:ε≤1:=min_le_left _ _
  have eq:4*ε+2*ε*(b-a)≤(f a b).val:=by
    have u:ε≤(f a b).val/(4+2*(b-a)):=min_le_right _ _
    linarith only [(le_div_iff₀ den).mp u]
  have em:g.Mod ε⁻¹:=by
    have v:=B36.inv (g:=g) (x:=(f a b).val) (fun t=>bad (B35.bound t (sub_zero _).le)) pos
    have t:=B35.twoMod g
    unfold ε
    rw [min_comm]
    apply B36.invmin (div_pos pos den)
    rw [inv_div,div_eq_mul_inv]
    exact ((show g.Mod 4 by convert t.add t using 1; norm_num).add (t.mul hb)).mul v
  obtain ⟨δ,d0,d1,dm,hsmall⟩:=small ε p q em
  obtain ⟨n,t,bounds,endpt,step,lim⟩: ∃ n:fixed ℕ, ∃ t:NSA.Arr (HFin n) (fixed ℝ),
      (∀i,a≤t i∧t i≤b)∧(∃ i,t i=b) ∧
      (∀i, ¬ t i-a≤δ→ ∃ j,t j=t i-δ) ∧
      (n:(NSA.fixed Real))≤(b-a)/δ+1:=by
    revert hab d0
    refine (ask (ad (ad (ad start a) b) δ) _).use ?_
    rintro ⟨⟨⟨_,a⟩,b⟩,δ⟩ hab d0
    have p:0≤(b-a)/δ:=div_nonneg (sub_nonneg.mpr hab) d0.le
    refine ⟨⌊(b-a)/δ⌋₊+1,fun i=>b-i.val*δ, ?_,⟨0,by simp⟩, ?_, ?_⟩
    · intro i
      have:=(Nat.le_floor_iff p).mp (Nat.lt_succ_iff.mp i.isLt)
      rw [le_div_iff₀ d0] at this
      exact ⟨by linarith,sub_le_self _ (by positivity)⟩
    · intro i h
      have s:i.val+1≤ ⌊(b-a)/δ⌋₊:=by
        rw [Nat.le_floor_iff p,le_div_iff₀ d0]
        push_cast; linarith
      refine ⟨⟨i.val+1,Nat.lt_succ_of_le s⟩, ?_⟩
      dsimp; push_cast; ring
    · push_cast; linarith [Nat.floor_le p]
  have np:0≤(n:(NSA.fixed Real)):=trop_hnatCast _
  have:Nonempty (HFin n):=⟨endpt.choose⟩
  have:G.Small (HFin n):=Scale.small_hFin (B35.down
    (by rw [div_eq_mul_inv]; exact ((hb.mul dm).add g.mod_one).mono hG)
    np lim)
  have l:Legal (fun x=>f a (t x)-G.res (2*ε*(t x-a))):=by
    have m (x):G.Mod (2*ε*(t x-a)):=
      ((B35.twoMod G).mul (B35.unit G p.le q)).mul
        (B35.down (hb.mono hG) (sub_nonneg.mpr (bounds x).1) (sub_le_sub (bounds x).2 le_rfl))
    change Legal (fun x=>f a (t x)-G.res' _ (m x))
    refine legal_fun fun _ x i=> ?_
    have u:=(legal_ieval_const t).map i
    refine (Scale.legal_sub.map (lf.map u)).app ((G.legal_res'.map ?_).app (plot_proof (fun j=>m (x j))))
    exact q36 _
  have : Testable (HFin n):=Scale.Small.testable G _
  obtain ⟨z,hz⟩:=l.exists_max
  let y:=t z
  obtain ⟨ya,yb⟩:=bounds z
  have maxe (x:fixed ℝ) (xt: ∃ i,t i=x):
      leq36 (g.v) ((f a x).val-2*ε*(x-a)) ((f a y).val-2*ε*(y-a)):=by
    obtain ⟨i,e⟩:=xt
    obtain ⟨ax,xb⟩:a≤x∧x≤b:=e ▸ bounds i
    specialize hz i
    rw [e] at hz
    dsimp [y]
    have m (w:Hy Real) (u:a≤w) (v:w≤b):g.Mod (2*ε*(w-a)):=
      ((B35.twoMod g).mul (B35.unit g p.le q)).mul
        (B35.down hb (sub_nonneg.mpr u) (sub_le_sub v le_rfl))
    exact B36.mp hG (m _ ax xb) (m _ ya yb) hz
  change a≤y at ya; change y≤b at yb
  by_cases near:y-a≤δ
  · have ed:ε*δ≤ε:=mul_le_of_le_one_right p.le d1
    refine B36.err (B35.combine (maxe b endpt) (hsmall a y le_rfl ya yb near)
      (x:=ε) (y:=0) ?_) em p (sub_zero _).ge
    linarith only [eq,ed,p,mul_nonneg p.le (sub_nonneg.mpr ya)]
  · have en:y-(y-δ)≤δ:=by linarith
    have ax:a≤y-δ:=by linarith
    have xy:y-δ≤y:=by linarith
    have u:=B35.combine (add _ _ ax xy yb) (hsmall _ _ ax xy yb en)
      (x:=(f a y).val) (y:=(f a (y-δ)).val+ε*δ) (by apply le_of_eq; ring)
    refine B36.err (B35.combine (maxe _ (step z near)) u (x:=ε*δ) (y:=0)
      (by apply le_of_eq; ring)) ?_ (mul_pos p d0) (sub_zero _).ge
    rw [mul_inv]; exact em.mul dm
theorem telescope_quadratic {f:fixed ℝ→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    (C:fixed ℝ) (c:g.Mod C)
    (add: ∀x y:fixed ℝ,a≤x→x≤y→y≤b →
      leq36 (g.v) ((f a y).val) ((f a x).val+(f x y).val))
    (small: ∀x y:fixed ℝ,a≤x→x≤y→y≤b →
      leq36 (g.v) ((f x y).val) (C*(y-x)^2))
    (lf:Legal (f a):=by solve_by_elim [legal_all,constPlot36]):
    leq36 (g.v) ((f a b).val) (0):=by
  apply telescope_interval hG hab hb add
  intro ε p q em
  let δ:=ε/(|C|+1)
  have d0:0<δ:=div_pos p (by positivity)
  have d1:δ≤1:=(div_le_self p.le (le_add_of_nonneg_left (abs_nonneg C))).trans q
  refine ⟨δ,d0,d1,?_,?_⟩
  · unfold δ; rw [inv_div,div_eq_mul_inv]; exact (c.abs.add g.mod_one).mul em
  intro x y h1 h2 h3 h4
  have cost:C*(y-x)≤ε:=by
    refine (mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) h4
      (sub_nonneg.mpr h2) (by positivity)).trans ?_
    change (|C|+1)*(ε/(|C|+1))≤ε
    rw [mul_div_cancel₀ _ (by positivity)]
  have:C*(y-x)^2≤ε*δ:=by
    rw [sq, ← mul_assoc]
    exact mul_le_mul cost h4 (sub_nonneg.mpr h2) p.le
  exact B35.seq (small x y h1 h2 h3) (B35.le this)
theorem telescope_chunk {f:fixed ℝ→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    {d:fixed ℝ} (d0:0<d) (dm:g.Mod d⁻¹)
    (add: ∀x y:fixed ℝ,a≤x→x≤y→y≤b →
      leq36 (g.v) ((f a y).val) ((f a x).val+(f x y).val))
    (small: ∀x y:fixed ℝ,a≤x→x≤y→y≤b→y-x≤d →
      leq36 (g.v) ((f x y).val) (0))
    (lf:Legal (f a):=by solve_by_elim [legal_all,constPlot36]):
    leq36 (g.v) ((f a b).val) (0):=by
  apply telescope_interval hG hab hb add
  intro ε p _ _
  refine ⟨min d 1,lt_min d0 zero_lt_one,min_le_right ..,B36.invmin d0 dm,?_⟩
  intro x y h1 h2 h3 h4
  exact B35.seq (small x y h1 h2 h3 (h4.trans (min_le_left ..))) (B35.le (mul_nonneg p.le (le_min d0.le zero_le_one)))
end NSA
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Mass
section
noncomputable section
namespace Square
open NSA HX Growth
variable {g G:Scale} {s:Slot}
abbrev CellMass (G:Scale):=(fixed ℝ)→(fixed ℝ)→G.R
namespace CellMass
structure Upper (p:CellMass G) (s:Slot) (g:Scale):Prop where
  legal:Legal p
  mod: ∀{x y},s.Cell x y→g.Mod (p x y).val
  nonneg: ∀{x y},s.Cell x y→0≤(p x y).val
  subadd: ∀{x y z},s.Cell x y→s.Cell y z →
    leq36 (g.v) ((p x z).val) ((p x y).val+(p y z).val)
def Super (p:CellMass G) (s:Slot) (g:Scale):Prop:=
  ∀{x y z},s.Cell x y→s.Cell y z →
    leq36 (g.v) ((p x y).val+(p y z).val) ((p x z).val)
structure Mass (p:CellMass G) (s:Slot) (g:Scale):Prop where
  legal:Legal p
  mod: ∀{x y},s.Cell x y→g.Mod (p x y).val
  nonneg: ∀{x y},s.Cell x y→0≤(p x y).val
  add: ∀{x y z},s.Cell x y→s.Cell y z →
    aeq36 (g.v) ((p x y).val+(p y z).val) ((p x z).val)
def Le (s:Slot) (g:Scale) (p q:CellMass G):Prop:=
  ∀{x y},s.Cell x y→leq36 (g.v) ((p x y).val) ((q x y).val)
variable {p q:CellMass G}
theorem Mass.super (h:p.Mass s g):p.Super s g:=
  fun c d=>B35.left le_rfl (h.add c d)
theorem Mass.upper (h:p.Mass s g):p.Upper s g:=
  ⟨h.legal,h.mod,h.nonneg,fun c d=>B35.right le_rfl (h.add c d)⟩
set_option maxHeartbeats 1600000 in
theorem Upper.compare (h:p.Upper s g) (hs:s.Warm g G) (hq:q.Super s g)
    (cmp: ∀{x y},s.Cell x y→leq36 (g.v) (x*(p x y).val) (y*(q x y).val))
    (lq:Legal q:=by solve_by_elim [legal_all,constPlot36]):Le s g p q:=by
  intro a b c
  by_contra bad
  have m:=h.mod c; have n:=h.nonneg c
  let δ:G.R:=min 1 ((p a b-q a b)/(1+2*p a b))
  have t:0<(p a b).val-(q a b).val:=sub_pos.mpr (lt_of_not_ge (fun k=>bad (B35.le k)))
  have v:0<1+2*(p a b).val:=by linarith
  have d1:δ.val≤1:=by simp only [δ,Scale.R.val_min,Scale.R.val_one]; exact min_le_left ..
  have d0:0<δ.val:=by
    simp only [δ,Scale.R.val_min,Scale.R.val_one,Scale.R.val_mul,Scale.R.val_div,
      Scale.R.val_sub,Scale.R.val_add,Scale.R.val_ofNat]
    exact lt_min zero_lt_one (div_pos t v)
  have dm:g.Mod δ.val⁻¹:=by
    have u:=B36.inv (g:=g) (fun k=>bad (B35.bound k le_rfl)) t
    simp only [δ,Scale.R.val_min,Scale.R.val_one,Scale.R.val_mul,Scale.R.val_div,
      Scale.R.val_sub,Scale.R.val_add,Scale.R.val_ofNat]
    rw [min_comm]
    apply B36.invmin (div_pos t v)
    rw [inv_div,div_eq_mul_inv]
    exact (g.mod_one.add ((B35.twoMod g).mul m)).mul u
  have de:δ*(1+2*p a b)≤p a b-q a b:=by
    have:0≤p a b:=Scale.R.val_le.mp (by simpa only [Scale.R.val_zero] using n)
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have lp:Legal p:=h.legal
  have:=s.b_le
  have e:leq36 (g.v) (((1-δ)*p a b-q a b).val) (0):=by
    refine telescope_chunk (f:=fun x y=>(1-δ)*p x y-q x y)
      hs.2.le c.2.1 (B35.down ((B35.twoMod g).mul hs.1.1) (sub_nonneg.mpr c.2.1)
        (by linarith [s.a_pos,c.1,c.2.2])) (d:=δ.val*s.a) (mul_pos d0 s.a_pos)
        (by rw [mul_inv]; exact dm.mul hs.1.2.1) ?_ ?_ ?_
    · intro x y ax xy yb
      have c₁:s.Cell a x:=⟨c.1,ax,xy.trans (yb.trans c.2.2)⟩
      have c₂:s.Cell x y:=⟨c.1.trans ax,xy,yb.trans c.2.2⟩
      simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_one]
      exact B35.combine (B36.scale (h.subadd c₁ c₂) (sub_nonneg.mpr d1)
        (g.mod_one.sub (B35.unit g d0.le d1))) (hq c₁ c₂) (by apply le_of_eq; ring)
    · intro x y ax xy yb w
      have c₁:s.Cell x y:=⟨c.1.trans ax,xy,yb.trans c.2.2⟩
      have e:y*(1-δ.val)*(p x y).val≤x*(p x y).val:=by
        have:s.a≤y:=c₁.1.trans xy
        apply mul_le_mul_of_nonneg_right _ (h.nonneg c₁)
        linarith only [w,mul_le_mul_of_nonneg_left this d0.le]
      have u:=s.a_pos.trans_le (c₁.1.trans xy)
      have w:=B36.scale (B35.seq (B35.le e) (cmp c₁)) (inv_pos.mpr u).le
        (B35.down hs.1.2.1 (inv_pos.mpr u).le (inv_anti₀ s.a_pos (c₁.1.trans xy)))
      simp only [Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_one]
      rw [mul_assoc,inv_mul_cancel_left₀ u.ne',inv_mul_cancel_left₀ u.ne'] at w
      exact B35.move w (by apply le_of_eq; ring)
    · exact legal_fun fun _ _ x=>(Scale.legal_sub.map
        ((Scale.legal_mul.app (legal_all (1-δ))).map ((lp.app (legal_all a)).map x))).app
        ((lq.app (legal_all a)).map x)
  have r:=Scale.R.val_le.mpr de
  simp only [Scale.R.val_mul,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_one,Scale.R.val_ofNat] at r e
  exact B36.err e dm d0 (by nlinarith only [r,mul_nonneg d0.le n])
def Same (s:Slot) (g:Scale) (p q:CellMass G):Prop:=
  ∀{x y},s.Cell x y→aeq36 (g.v) ((p x y).val) ((q x y).val)
theorem same_iff:Same s g p q↔Le s g p q∧Le s g q p:=by
  constructor
  · exact fun h=>⟨fun c=>B35.left le_rfl (h c),fun c=>B35.right le_rfl (h c)⟩
  · rintro ⟨h,h'⟩ x y c; exact B36.anti (h c) (h' c)
structure Dual (s:Slot) (g:Scale) (μ ν:CellMass G):Prop where
  mu:μ.Mass s g
  nu:ν.Mass s g
  lo: ∀{x y},s.Cell x y→leq36 (g.v) (x*(ν x y).val) ((μ x y).val)
  hi: ∀{x y},s.Cell x y→leq36 (g.v) ((μ x y).val) (y*(ν x y).val)
variable {μ ν μ' ν':CellMass G}
theorem Dual.compare (h:Dual s g μ ν) (j:Dual s g μ' ν') (hs:s.Warm g G):
    Le s g μ μ'↔Le s g ν ν':=by
  constructor
  · intro e
    exact h.nu.upper.compare hs j.nu.super
      (fun c=>B35.seq (h.lo c) (B35.seq (e c) (j.hi c))) j.nu.legal
  intro e
  refine h.mu.upper.compare hs j.mu.super ?_ j.mu.legal
  intro x y c
  obtain ⟨a,b,m,n⟩:=Slot.px36 hs.1 c
  exact B36.cmp a b m n (h.hi c) (j.lo c) (e c)
theorem Dual.same (h:Dual s g μ ν) (j:Dual s g μ' ν') (hs:s.Warm g G):
    Same s g μ μ'↔Same s g ν ν':=by
  rw [same_iff,same_iff,h.compare j hs,j.compare h hs]
theorem Mass.scale (h:p.Mass s g) {k:G.R} (k0:0≤k) (m:g.Mod k.val):
    Mass (fun x y=>k*p x y) s g where
  legal:=legal_fun fun _ _ x=>plot_fun fun _ r _ y=>
    (Scale.legal_mul.app (legal_all k)).map ((h.legal.map (x.reindex r)).app y)
  mod:=fun c=>by rw [Scale.R.val_mul]; exact m.mul (h.mod c)
  nonneg:=fun c=>by rw [Scale.R.val_mul]; exact mul_nonneg (by simpa using Scale.R.val_le.mpr k0) (h.nonneg c)
  add:=by
    intro x y z c d
    simp only [Scale.R.val_mul,← mul_add]
    change g.Tiny _
    rw [← mul_sub,mul_comm]
    exact Scale.Tiny.mul_mod (h.add c d) m
theorem Dual.scale (h:Dual s g μ ν) {k:G.R} (k0:0≤k) (m:g.Mod k.val):
    Dual s g (fun x y=>k*μ x y) (fun x y=>k*ν x y) where
  mu:=h.mu.scale k0 m
  nu:=h.nu.scale k0 m
  lo:=by
    intro x y c
    simp only [Scale.R.val_mul]
    exact B35.move (B36.scale (h.lo c) (by simpa using Scale.R.val_le.mpr k0) m) (by apply le_of_eq; ring)
  hi:=by
    intro x y c
    simp only [Scale.R.val_mul]
    exact B35.move (B36.scale (h.hi c) (by simpa using Scale.R.val_le.mpr k0) m) (by apply le_of_eq; ring)
end CellMass
theorem Slot.Warm.dual (hs:s.Warm g G):CellMass.Dual s g
    (fun x y=>G.res (s.muOn x y)) (fun x y=>G.res (s.nuOn x y)) where
  mu:={
    legal:=by
      change Legal (fun x y=>G.res' (s.muOn x y) ((Slot.mm36 hs.1 x y).mono hs.2.le))
      refine legal_fun fun _ x hx=>plot_fun fun _ r y hy=>
        (G.legal_res'.map ?_).app (plot_proof fun j=>(Slot.mm36 hs.1 (x (r j)) (y j)).mono hs.2.le)
      have u:=hx.reindex r
      unfold Slot.muOn Slot.clip
      exact q36 _
    mod:=fun _=>B35.resMod hs.2.le (Slot.mm36 hs.1 _ _)
    nonneg:=fun c=>B36.pos ((Slot.mm36 hs.1 _ _).mono hs.2.le) (s.muOn_nonneg c.2.1)
    add:=fun _ _=>B36.add hs.2.le (Slot.mm36 hs.1 _ _) (Slot.mm36 hs.1 _ _) (s.muOn_add _ _ _)
  }
  nu:={
    legal:=by
      change Legal (fun x y=>G.res' (s.nuOn x y) ((Slot.mn36 hs.1 x y).mono hs.2.le))
      refine legal_fun fun _ x hx=>plot_fun fun _ r y hy=>
        (G.legal_res'.map ?_).app (plot_proof fun j=>(Slot.mn36 hs.1 (x (r j)) (y j)).mono hs.2.le)
      have u:=hx.reindex r
      unfold Slot.nuOn Slot.clip
      exact q36 _
    mod:=fun _=>B35.resMod hs.2.le (Slot.mn36 hs.1 _ _)
    nonneg:=fun c=>B36.pos ((Slot.mn36 hs.1 _ _).mono hs.2.le) (s.nuOn_nonneg c.2.1)
    add:=fun _ _=>B36.add hs.2.le (Slot.mn36 hs.1 _ _) (Slot.mn36 hs.1 _ _) (s.nuOn_add _ _ _)
  }
  lo:=fun c=>(Slot.ratio36 hs.1 hs.2.le c).1
  hi:=fun c=>(Slot.ratio36 hs.1 hs.2.le c).2
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Product
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Product
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z W:C.Obj}
theorem mono {U U':X.Sub} {V V':Y.Sub} (u:U≤U') (v:V≤V'):
    U.prod V≤U'.prod V':=by
  intro s x hx; simp at *
  exact ⟨u hx.1,v hx.2⟩
theorem ker_prod (f:HX.Hom X Y) (g:HX.Hom Z W):(f.prod g).ker=f.ker.prod g.ker:=by
  apply Obj.Sub.ext; intro z; simp [Hom.mem_ker,Obj.El.ext_iff]
theorem range_prod (f:HX.Hom X Y) (g:HX.Hom Z W):
    (f.prod g).range=f.range.prod g.range:=by
  apply Obj.Sub.ext; intro z; simp [Hom.mem_range,Hom.mem_image,Obj.El.ext_iff,Obj.El.exists_pair]
theorem image_prod (f:HX.Hom X Y) (g:HX.Hom Z W) (U:X.Sub) (V:Z.Sub):
    (f.prod g).image (U.prod V)=(f.image U).prod (g.image V):=by
  apply Obj.Sub.ext; intro z; simp [Hom.mem_range,Hom.mem_image,Obj.El.ext_iff,Obj.El.exists_pair]
  constructor
  · rintro ⟨x,y,⟨u,v⟩,a,b⟩
    exact ⟨⟨x,u,a⟩,⟨y,v,b⟩⟩
  · rintro ⟨⟨x,u,a⟩,⟨y,v,b⟩⟩
    exact ⟨x,y,⟨u,v⟩,a,b⟩
theorem id_sub_prod (f:HX.Hom X X) (g:HX.Hom Y Y):
    Hom.id _-f.prod g=(Hom.id _-f).prod (Hom.id _-g):=by
  apply Hom.ext; intro z; apply Obj.El.ext <;> simp
theorem comp_prod {A B:C.Obj}
    (f:HX.Hom X A) (g:HX.Hom Y B) (f':HX.Hom Z X) (g':HX.Hom W Y):
    (f.prod g).comp (f'.prod g')=(f.comp f').prod (g.comp g'):=by
  apply Hom.ext; intro z; apply Obj.El.ext <;> simp
theorem slice_prod (P:RadialView X) (Q:RadialView Y) (x y:fixed ℝ):
    (P.prod Q).slice x y=(P.slice x y).prod (Q.slice x y):=by
  apply Hom.ext; intro z; apply Obj.El.ext <;> simp [RadialView.slice,RadialView.prod]
end Product
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.PortLeak
section
noncomputable section
namespace SQ.Correction.Port
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} {q:Correction t}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
variable [C.Compact] [W.Graded] (P:q.Port H)
variable (a:W.Bundle X X')(n:P.Sensor X')(U V:X.Sub)
theorem identity :
    Hom.block (fun i=>Hom.id (P.atPrime i))=Hom.id P.total:=by
  apply Hom.ext
  intro x
  rw [Hom.id_apply]
  refine El.pi_ext fun i=> ?_
  rw [Hom.eval_block (g:=fun i=>Hom.id (P.atPrime i)),Hom.id_apply]
  all_goals first | exact P.legal₀ | exact legal_fun fun _ _ h=>Hom.legal_id.map (P.legal₀.map h)
omit [C.Compact] in
theorem leak_upper (hn:Legal n:=by solve_by_elim [legal_all,constPlot36]):
    (P.read a n U).leak (P.read a n V)
      ≤(P.read a n (U ⊔ V)).dim-(P.read a n V).dim:=by
  rw [Sub.leak_eq,sub_le_sub_iff_right]
  exact Sub.dim_mono (sup_le (P.read_mono _ _ hn le_sup_left) (P.read_mono _ _ hn le_sup_right))
theorem leak_lower (hu:t.r.Mod (a.d U)) (hv:t.r.Mod (a.d V))
    (hn:Legal n:=by solve_by_elim [legal_all,constPlot36]):
    leq36 (t.r.v) ((P.read a n (U ⊔ V)).dim-(P.read a n V).dim) ((P.read a n U).leak (P.read a n V)+a.d (U ⊓ V)+a.d (U ⊔ V)-a.d U-a.d V):=by
  have h₁:=a.arrow_id.grade_rebate U V hu hv
  have h₂:=((Carries.id a n hn).pass U V).trans (q.credit_le ..)
  rw [P.identity] at h₂
  simp at h₁ h₂
  rw [Sub.leak_eq]
  have e:=Scale.R.val_le.mpr ((P.read a n (U ⊔ V)).dim_le_add_leak (P.read a n U ⊔ P.read a n V))
  have u:=Scale.R.val_le.mpr h₂
  apply B35.move h₁
  simp only [Scale.R.val_add,Scale.R.val_sub] at e u ⊢
  linarith
end SQ.Correction.Port
end
end
section
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
theorem NSA.Plot.r7 {I:Probe} {α:I→Sort*} {S:Space} [∀i,Law (α i) S]
    {x:∀i,α i} (h:Plot x) {J:Probe} (r:Arr J I):Plot (fun j=>x (r j)):=h.reindex r
namespace D37
variable {g:Scale} {x y a b:Hy ℝ}
theorem flip (h:AlmostEq g.v x y):AlmostEq g.v y x:=by
  have t:=Scale.Tiny.neg (G:=g) (x:=x-y) h
  rwa [neg_sub] at t
theorem minus (h:AlmostEq g.v x y) (k:AlmostEq g.v a b):AlmostEq g.v (x-a) (y-b):=by
  change g.Tiny (_-_)
  convert Scale.Tiny.sub (G:=g) (x:=x-y) (y:=a-b) h k using 1
  abel
theorem div (h:AlmostEq g.v x (y*a)) (m:g.Mod a⁻¹) (p:0<a):AlmostEq g.v (x/a) y:=by
  have t:=Scale.Tiny.mul_mod (G:=g) (x:=x-y*a) h m
  rw [sub_mul,mul_inv_cancel_right₀ p.ne',← div_eq_mul_inv] at t
  exact t
theorem frac (h:AlmostLE g.v x y) (m:g.Mod a⁻¹) (p:0<a):AlmostLE g.v (x/a) (y/a):=by
  simpa only [div_eq_mul_inv,mul_comm] using B36.scale h (inv_pos.mpr p).le m
theorem lift (h:AlmostLE g.v (x/a) y) (m:g.Mod a) (p:0<a):AlmostLE g.v x (a*y):=by
  simpa only [mul_div_cancel₀ _ p.ne'] using B36.scale h p.le m
theorem tiny (h:AlmostLE g.v (x/a) 0) (m:g.Mod a) (p:0<a) (l:0≤x):g.Tiny x:=by
  have t:=lift h m p
  rw [mul_zero] at t
  change g.Tiny (max (x-0) 0) at t
  rwa [sub_zero,max_eq_left l] at t
end D37
end
end OAI.NumberTheory.RankCircuits
