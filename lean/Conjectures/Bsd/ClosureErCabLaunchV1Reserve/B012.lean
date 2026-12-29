import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B012Assembly
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdGet.{u} {I: Obj.{u}} (x: I) (j: Stage) (a: Sample → Type u)
    (h: Rep j I a:= by solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
    ∃ r: Reidx j,∃ y: ∀ i,a (r i),Rep r.stage x y:= h.exists_rep x
-- OAI.NumberTheory.EllipticRank.FQ.IndexLaw
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits.NSA
scoped instance indexLaw: Law Obj.{0} (internalSpace Dyn.{1}) :=
  ⟨fun a => ibox (A:= fixed (Type 0)) a⟩
scoped instance indexAllLegal: AllLegal Obj.{0} :=
  ⟨fun a P => (plot_internal (A:= fixed (Type 0)) (fun _: P => a)).mpr (isInternal_const P a)⟩
theorem plot_push_index {P: Probe} {Γ: Type*} {e: P → Transfer.Prog.Env Γ}
    {J: P → Obj.{0}} (he: Plot e) (hJ: Plot (fun p => (J p: (fixed (Type 0)).El))) :
    Plot (fun p => Transfer.Prog.push Γ (fun _ => Type) (fixed (Type 0)) (e p) (J p)) :=
  Transfer.Prog.plot_push Γ (fun _ => Type) he hJ
end OAI.NumberTheory.EllipticRank.FQ
end
end
-- OAI.NumberTheory.RankCircuits.NSA.Mix
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth ShelfModel Filter
namespace HMeasure
variable {G: Scale} {I J: Obj.{0}}
instance: G.Light (supp (0: HMeasure I)) := by rw [supp_zero]; infer_instance
instance (i: I) : G.Light (supp (dirac i)) := by rw [supp_dirac]; infer_instance
instance (μ ν: HMeasure I) [G.Light (supp μ)] [G.Light (supp ν)] : G.Light (supp (μ+ν)) := by
  rw [supp_add]
  infer_instance
instance (a: (fixed ℝ)) (μ: HMeasure I) [G.Light (supp μ)] : G.Light (supp (scale a μ)) :=
  Scale.light_of_subset (supp_scale a μ)
set_option maxHeartbeats 1500000 in
theorem light_sum [G.Small J] [d:HFinite J] {μ: J → HMeasure I} [∀ j,G.Light (supp (μ j))]
    (h: Legal μ) : G.Light (supp (sum μ)) := by
  haveI:=Scale.Small.testable G J
  obtain ⟨u,rfl⟩:= h.internal
  let B:= opack (fun j => SupportObj (u j))
  have eB: ∀ j, ieval B j = SupportObj (u j) :=
    opack_apply (legal_fun fun _ _ k => plot_support (legal_auto I _) ((legal_ieval_const u).map k))
  haveI: ∀ j, G.Small (ieval B j):= fun j => by rw [eB];exact G.light_small _
  have b:= G.small_mod (ISigma B)
  have e: ∀ i ∈ supp (sum u), ∃ j, i ∈ supp (u j) :=
    fun _ => (supp_sum (μ:=u) (legal_ieval_const u)).mp
  have x: (HFinset.card (supp (sum u)): (fixed Real)) ≤ hcard (ISigma B):= by
    obtain ⟨j,X,Y,a,y⟩:= pair_rep_hy I J
    obtain ⟨s,F,c⟩:= (rep_arr y (rep_hMeasure a)).exists_rep u
    obtain ⟨v,S,hS⟩:= (rep_hFinset (a.reidx s)).exists_rep (supp (sum u))
    have A:= (a.reidx s).reidx v
    have D:= (y.reidx s).reidx v
    have C:= c.reidx v
    let p:= fun i k => (F (v i) k).supp
    have r: Rep v.stage B (fun i k => {x // x ∈ p i k}) :=
      opack_rep _ _ _ _ _ _ D (rep_std _ (Type 0)) fun _ o _ w =>
        rep_isubtype (A.reidx o) (HFinset.rep_pred (A.reidx o)
          (rep_supp (A.reidx o) (rep_ieval (D.reidx o) (rep_hMeasure (A.reidx o)) (C.reidx o) w)))
    have z:= tr_all _ _ (fun i => i ∈ supp (sum u) → ∃ k, i ∈ supp (u k))
      (fun i x => x ∈ S i → ∃ k, x ∈ p i k) A fun x o X' w =>
        tr_arrow _ _ _ _ (HFinset.rep_mem (A.reidx o) (hS.reidx o) w)
          (tr_ex _ _ (fun k => x ∈ supp (u k)) (fun i k => X' i ∈ p (o i) k) (D.reidx o)
            fun _ q _ t => HFinset.rep_mem ((A.reidx o).reidx q)
              (rep_supp ((A.reidx o).reidx q) (rep_ieval ((D.reidx o).reidx q)
                (rep_hMeasure ((A.reidx o).reidx q)) ((C.reidx o).reidx q) t)) (w.reidx q))
    apply hnatCast_le.mpr
    apply (ple (HFinset.rep_card A hS) (rep_hcard (rep_sigma D r))).mpr
    filter_upwards [z.mp e,(rep_finite D).mp d.out] with i m hn
    letI:= hn
    have size (s: Finset (X (s (v i)))): s.card = Nat.card s:= by simp
    rw [size]
    choose f hf using m
    apply Nat.card_le_card_of_injective
      (fun a => ⟨f a.val a.property,a.val,hf a.val a.property⟩)
    exact fun _ _ q => Subtype.ext (congrArg (fun z => z.2.val) q)
  exact ⟨Scale.Mod.of_between b (trop_hnatCast _) x⟩
end HMeasure
structure Mix (G: Scale) (I: Obj.{0}) where
  raw: HMeasure I
  modest: G.Mod (HMeasure.mass raw)
  short: G.Light (HMeasure.supp raw)
instance {G: Scale} {I: Obj.{0}} (m: Mix G I) : G.Light (HMeasure.supp m.raw) := m.short
namespace Mix
variable {G: Scale} {I J: Obj.{0}}
instance slim (μ: Mix G I) : HMeasure.SlimSupport μ.raw :=
  ⟨by unfold HMeasure.SupportObj;exact Scale.Small.testable G _⟩
instance (μ: Mix G I) : G.ModMass μ.raw:= ⟨μ.modest⟩
instance: Law (Mix G I) (internalSpace Dyn.{0}) := Law.pull raw
instance:AllLegal (Mix G I):=⟨fun m=>show Legal m.raw from legal_auto _⟩
theorem legal_raw: Legal (raw: Mix G I → _) := legal_fun fun _ _ h => h
theorem legal_mk: Legal (@mk G I) := by
  exact legal_fun fun _ _ a=>plot_fun fun _ r _ _=>plot_fun fun _ s _ _=>(a.reindex r).reindex s
abbrev supp (μ: Mix G I) := HMeasure.supp μ.raw
abbrev eval (μ: Mix G I) (f: I → G.R) := reval μ.raw f
theorem legal_eval: Legal (@eval G I) := by
  refine legal_fun fun _ m x=>plot_fun fun P r _ y=>?_
  exact plot_reval (μ:=fun i=>(m (r i)).raw) (legal_auto I P) (x.reindex r) y
theorem legal_supp: Legal (@supp G I) := by
  exact legal_fun fun P m a=>plot_supp (m:=fun i=>(m i).raw) (legal_auto I P) a
instance: Zero (Mix G I) := ⟨⟨0,by rw [HMeasure.mass_zero]; exact G.mod_zero,inferInstance⟩⟩
instance: Add (Mix G I) :=
  ⟨fun μ ν => ⟨μ.raw+ν.raw,by rw [HMeasure.mass_add]; exact μ.modest.add ν.modest,inferInstance⟩⟩
theorem legal_add: Legal (· + · : Mix G I → _ → _) := by
  refine legal_fun fun _ m a=>plot_fun fun P r n b=>?_
  change Plot (fun i=>(m (r i)).raw+(n i).raw)
  have x:Plot (fun i=>(m (r i)).raw):=a.reindex r
  have y:Plot (fun i=>(n i).raw):=b
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto I P)) x) y)
theorem zero_eval {f: I → G.R} (_hf: Legal f) : eval 0 f=0:= by
  obtain ⟨a,h⟩:=_hf.approxRes_on (0:Mix G I).raw
  have e:=Scale.res_eq (reval_approx_on (0:Mix G I).raw (legal_ieval_const a) h)
  unfold eval
  rw [← e]
  change G.res (heval (0:HMeasure I) a)=0
  rw [HMeasure.zero_eval,G.res_zero]
theorem add_eval (μ ν: Mix G I) {f: I → G.R} (hf: Legal f) :
    (μ+ν).eval f=μ.eval f+ν.eval f:= by
  obtain ⟨a,h⟩ := hf.approxRes_on (μ+ν).raw
  have e:=reval_approx_on (μ+ν).raw (legal_ieval_const a) h
  rw [show (μ+ν).raw=μ.raw+ν.raw from rfl,HMeasure.supp_add] at h
  have l:=reval_approx_on μ.raw (legal_ieval_const a) (fun i hi=>h i (HFinset.mem_union.mpr (.inl hi)))
  have r:=reval_approx_on ν.raw (legal_ieval_const a) (fun i hi=>h i (HFinset.mem_union.mpr (.inr hi)))
  have t: heval (μ+ν).raw a=heval μ.raw a+heval ν.raw a:= by
    change heval (μ.raw+ν.raw) a=_
    simp only [heval_arr]
    obtain ⟨j,X,x⟩:=exists_rep_hy I
    obtain ⟨r,M,b⟩:=(rep_hMeasure x).exists_rep μ.raw
    obtain ⟨s,N,c⟩:=(rep_hMeasure (x.reidx r)).exists_rep ν.raw
    obtain ⟨v,F,f⟩:=(rep_arr ((x.reidx r).reidx s) (rep_std _ ℝ)).exists_rep a
    have d:=((x.reidx r).reidx s).reidx v
    have m:=(b.reidx s).reidx v
    have n:=c.reidx v
    exact (HMeasure.rep_eval d (HMeasure.repAdd d m n) f).unique
      (pa (HMeasure.rep_eval d m f) (HMeasure.rep_eval d n f))
  exact Scale.R.eq_iff.mpr (by rw [Scale.R.val_add];exact AlmostEq.trans (AlmostEq.symm e) (t.symm ▸ l.add r))
def scale (c: (fixed ℝ)) (μ: Mix G I) (mc: G.Mod c) : Mix G I :=
  ⟨HMeasure.scale c μ.raw,by rw [HMeasure.mass_scale]; exact (mc.max G.mod_zero).mul μ.modest,inferInstance⟩
theorem legal_scale: Legal (@scale G I) := by
  refine legal_fun fun _ _ a=>plot_fun fun _ r m b=>plot_fun fun P s _ _=>?_
  have y:Plot (fun i=>(m (s i)).raw):=b.reindex s
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto I P))
    ((a.reindex r).reindex s)) y)
theorem scale_eval (c: (fixed ℝ)) (μ: Mix G I) (mc) {f: I → G.R} (hf: Legal f) :
    (scale c μ mc).eval f=max (G.res c) 0*μ.eval f:= by
  obtain ⟨a,h⟩ := hf.approxRes_on μ.raw
  have e:= reval_approx_on μ.raw (legal_ieval_const a) h
  have t:= reval_approx_on (scale c μ mc).raw (legal_ieval_const a)
    (fun i hi => h i (HMeasure.supp_scale c μ.raw hi))
  unfold eval
  rw [← G.res_zero,← Scale.res_max mc G.mod_zero,← Scale.res_eq e,
    ← Scale.res_mul (mc.max G.mod_zero) (AlmostEq.bounded e (μ.eval f).mod),← Scale.res_eq t]
  congr 1
  change heval (HMeasure.scale c μ.raw) a=_
  simp only [heval_arr]
  obtain ⟨j,X,T,x,k⟩:=pair_rep_hy I c
  obtain ⟨r,M,b⟩:=(rep_hMeasure x).exists_rep μ.raw
  obtain ⟨s,F,d⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep a
  have l:=(x.reidx r).reidx s
  have m:=(k.reidx r).reidx s
  exact (HMeasure.rep_eval l (HMeasure.repScale l m (b.reidx s)) d).unique
    (pm (pmax m (pz _)) (HMeasure.rep_eval l (b.reidx s) d))
def atom (i: I) : Mix G I :=
  ⟨HMeasure.dirac i,by rw [HMeasure.mass_dirac]; exact G.mod_one,inferInstance⟩
theorem legal_atom: Legal (@atom G I) := by
  exact legal_fun fun P _ x=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto I P)) x)
theorem atom_eval (i: I) {f: I → G.R} (hf: Legal f) :
    (atom i).eval f=f i:= by
  have e:=reval_congr (atom (G:=G) i).raw hf (legalK (f i))
    (by change ∀ j ∈ HMeasure.supp (HMeasure.dirac i),_;simp)
  rw [reval_const,show HMeasure.mass (atom (G:=G) i).raw=1 from HMeasure.mass_dirac i,G.res_one,one_mul] at e
  exact e
variable [G.Small J]
def sum (μ: J → Mix G I) (h: Legal μ) : Mix G I :=
  letI:=Scale.Small.testable G J
  have l:Legal (fun j=>(μ j).raw):=legal_fun fun _ _ x=>h.map x
  letI:= G.small_hFinite J
  ⟨HMeasure.sum (fun j => (μ j).raw),(modMass_bind (G:= G) (HMeasure.count (HFinset.univ J))
    (ν:=fun j=>(μ j).raw) l).bound,HMeasure.light_sum l⟩
theorem legal_sum: Legal (fun (m: J → Mix G I) h => sum m h) := by
  haveI:=G.small_hFinite J
  haveI:=Scale.Small.testable G J
  refine legal_fun fun _ m a=>plot_fun fun P r _ _=>?_
  have h:Plot (fun i j=>(m (r i) j).raw):=a.reindex r
  have x:=plot_opack (legal_auto J P) (legal_auto (HMeasure I) P) h
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
    (legal_auto J P)) (legal_auto I P)) (legal_auto (HMeasure.count (HFinset.univ J)) P)) x)
open HMeasure in
private theorem bindA (m:HMeasure J) (b:Arr J (HMeasure I)) (k:Arr I (fixed ℝ)):
    heval (HMeasure.bind m b) k=heval m (fun i=>heval (b i) k):=by
  simp only [heval_arr,HMeasure.bind,opack_arr]
  obtain ⟨j, aI, hI⟩ := exists_rep_hy J
  obtain ⟨r1, aK, hK⟩ := (rep_std j (Type 0)).exists_rep I
  obtain ⟨r2, am, hm⟩ := (rep_hMeasure (hI.reidx r1)).exists_rep m
  obtain ⟨r3, ab, hb⟩ := (rep_arr ((hI.reidx r1).reidx r2) (rep_hMeasure (hK.reidx r2))).exists_rep b
  obtain ⟨r4, ak, hk⟩ := (rep_arr ((hK.reidx r2).reidx r3) (rep_std r3.stage ℝ)).exists_rep k
  have hI := ((((hI.reidx r1).reidx r2).reidx r3).reidx r4)
  have hK := (((hK.reidx r2).reidx r3).reidx r4)
  have hm := ((hm.reidx r3).reidx r4)
  have hb := (hb.reidx r4)
  apply (rep_eval hK (rep_bindArr hI hK hm hb) hk).unique
  exact rep_heval hI hm _ (fun i x => (ab (r4 i) x).eval (ak i))
    (fun _ r _ hx => rep_eval (hK.reidx r)
      (rep_ieval (hI.reidx r) (rep_hMeasure (hK.reidx r)) (hb.reidx r) hx) (hk.reidx r))
theorem sum_eval (μ: J → Mix G I) (h) {f: I → G.R} (hf: Legal f) :
    (sum μ h).eval f=Scale.sum (fun j => (μ j).eval f) := by
  haveI:=G.small_hFinite J
  haveI:=Scale.Small.testable G J
  obtain ⟨a,ha⟩:=hf.approxRes_on (sum μ h).raw
  have l:=legal_ieval_const a
  have e:=reval_approx_on (sum μ h).raw l ha
  have z:Legal (fun j=>(μ j).raw):=legal_fun fun _ _ x=>h.map x
  have t:=Scale.sum_approx (G:=G) (f:=fun j=>(μ j).eval f) (z.integral l)
    (fun j=>reval_approx_on (μ j).raw l (fun i hi=>ha i ((HMeasure.supp_sum z).mpr ⟨j,hi⟩)))
  have k:heval (sum μ h).raw a=hsum (fun j=>heval (μ j).raw a):=by
    change heval (HMeasure.sum fun j=>(μ j).raw) a=_
    obtain ⟨b,hb⟩:=z.internal
    simp only [congrFun hb]
    exact bindA _ b a
  rw [k] at e
  exact Scale.R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm e) t)
end Mix
namespace Mix
variable {G H: Scale} {I: Obj.{0}}
def lift (le: G≤H) (μ: Mix G I) : Mix H I :=
  ⟨μ.raw,μ.modest.mono le,⟨μ.short.bound.mono le⟩⟩
theorem legal_lift (le: G≤H) : Legal (lift (I:= I) le) := by
  exact legal_fun fun _ _ a=>a
theorem lift_approx (le: G≤H) (μ: Mix G I) {f: I → G.R} {g: I → H.R}
    (hg: Legal g)
    (h:∀ i∈μ.supp,AlmostEq G.v (f i).val (g i).val):
    AlmostEq G.v (μ.eval f).val ((μ.lift le).eval g).val:=by
  obtain ⟨a,ha⟩ := hg.approxRes_on μ.raw
  have l:=legal_ieval_const a
  have e:=reval_approx_on μ.raw (f:=f) l (fun i hi=>AlmostEq.trans
    (show AlmostEq G.v (a i) (g i).val from Scale.Tiny.mono (ha i hi) le) (AlmostEq.symm (h i hi)))
  exact AlmostEq.trans (AlmostEq.symm e) (Scale.Tiny.mono (reval_approx_on (μ.lift le).raw l ha) le)
@[simp] theorem zero_supp: (0: Mix G I).supp = ∅ := HMeasure.supp_zero
theorem add_supp (μ ν: Mix G I) :
    (μ+ν).supp=μ.supp ∪ ν.supp:= HMeasure.supp_add ..
theorem scale_supp (c) (μ: Mix G I) (mc) :
    (μ.scale c mc).supp ⊆ μ.supp:= HMeasure.supp_scale ..
@[simp] theorem atom_supp (i: I) : (atom (G:= G) i).supp = {i} := HMeasure.supp_dirac i
theorem sum_supp {J: Obj.{0}} [G.Small J] (μ: J → Mix G I) (h) {i: I} :
    i ∈ (sum μ h).supp ↔ ∃ j,i ∈ (μ j).supp:= by
  haveI:=G.small_hFinite J
  haveI:=Scale.Small.testable G J
  exact HMeasure.supp_sum (μ:=fun j=>(μ j).raw) (legal_fun fun _ _ x=>h.map x)
end Mix
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Fee.Sum
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Loss
open NSA Tally
variable {G: Scale} {A: Arena G} {V: A.Obj} {I: NSA.Obj.{0}} [G.Small I]
omit [G.Small I] in
private lemma sumL {f:I→Loss V} (h:Legal f) (X:V.Pt):Legal (fun i=>f i X):=
  legal_fun fun P _ b=>((legal_toFun.map (legal_auto V P)).app (h.map b)).app (legal_auto X P)
private lemma penS {P:Probe} {v:P→A.Obj} {D:P→NSA.Obj.{0}} [∀ i,G.Small (D i)]
    {f:∀ i,D i→Loss (v i)} (a:Plot v) (b:Plot D) (c:Plot f)
    {J:NSA.Obj.{3}} (u:Arr J P) {x:∀ i,(v (u i)).Pt} (h:Richly x):
    Penalty (fun i=>Scale.sum (fun t=>f (u i) t (x i))):=by
  have e:=isInternal_arr u
  have l:=(plot_iff_legal.mp b).internal.comp e
  refine RichRules.sum_penalty (D:=fun i=>D (u i)) (f:=fun i t=>f (u i) t (x i)) l ?_
  intro K r g y d
  have p:=e.comp g
  have z:=(plot_iff_legal.mp b).petit.pull _ p
  have w:=(plot_iff_legal.mp a).petit.pull _ p
  have m:=(plot_iff_legal.mp c).petit.pull _ p
  haveI:∀ i:K,Testable (D (u (r i))):=fun i=>Scale.Small.testable G _
  have yn:=d.petit z.small
  refine penalty_toFun w (l:=fun i=>f (u (r i)) (y i)) ⟨legal_fun (fun _ _ t=>(m.legal.map t).app (yn.legal.map t)),?_⟩ (h.pull _ g)
  have aux {V W:A.Obj} {I J:NSA.Obj.{0}} {f:I→Loss V} {g:J→Loss W} {i:I} {j:J}
      (a:HEq V W) (b:HEq I J) (c:HEq f g) (d:HEq i j):HEq (f i) (g j):=by
    cases eq_of_heq a;cases eq_of_heq b;cases eq_of_heq c;cases eq_of_heq d;rfl
  exact (w.small.and (z.small.and (m.small.and yn.small))).mp fun _ _ e=>aux e.1 e.2.1 e.2.2.1 e.2.2.2
open Classical in
def rsum (f: I → Loss V) : Loss V :=
  if h: Legal f then
    { toFun:= fun X => Scale.sum (fun i => f i X)
      legal_to:=legal_fun fun P _ x=>((Scale.legal_sum.map (legal_auto I P)).app
        (plot_proof (fun _=>inferInstanceAs (G.Small I)))).app
          (plot_fun fun _ r _ i=>((legal_toFun.map (legal_auto V _)).app (h.map i)).app (x.reindex r))
      penalty:=by
        intro J x hx
        refine RichRules.sum_penalty (D:=fun _ : J=>I) (f:=fun j i=>f i (x j)) (isInternal_const _ _) ?_
        intro K r hr y w
        have v:Petit (fun k=>f (y k)):=by
          haveI:Testable I:=Scale.Small.testable G I
          have t:=w.internal
          exact ⟨legal_fun fun _ _ a=>h.map (t.legal.map a),(w.petit (OnKernel.all fun _ _=>HEq.rfl)).small.mp
            fun _ _ e=>by rw [eq_of_heq e]⟩
        exact penalty_toFun (v:=fun _=>V) ⟨legalK _,OnKernel.all fun _ _=>HEq.rfl⟩ v (hx.pull _ hr)
      convex:= by
        intro X Y t p q
        have m:=legal_bin Scale.legal_mul (legalK (1-t)) (sumL h X)
        have n:=legal_bin Scale.legal_mul (legalK t) (sumL h Y)
        rw [← Scale.sum_mul _ (sumL h X),← Scale.sum_mul _ (sumL h Y),← Scale.sum_add m n]
        exact Scale.sum_mono (sumL h _) (legal_bin Scale.legal_add m n) fun i=>(f i).convex X Y p q
      shift:= fun X a => by simp
      sort:=fun X Y=>by
        rw [← Scale.sum_add (sumL h _) (sumL h _),← Scale.sum_add (sumL h _) (sumL h _)]
        exact Scale.sum_mono (legal_bin Scale.legal_add (sumL h _) (sumL h _))
          (legal_bin Scale.legal_add (sumL h _) (sumL h _)) fun i=>(f i).sort X Y
      nonneg:=fun X=>Scale.sum_nonneg (sumL h X) fun i=>(f i).nonneg X
      zero:=by simp [Scale.sum_const] }
  else 0
lemma rsum_apply {f: I → Loss V} (h: Legal f) (X: V.Pt) :
    rsum f X=Scale.sum (fun i => f i X) := by
  rw [rsum,dite_eq_left h]
lemma legal_rsum: Legal (@rsum _ A) := by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ hs=>plot_fun fun P t f hf=>?_
  have hv:=((a.reindex r).reindex s).reindex t
  have hJ:=(b.reindex s).reindex t
  have h:=hs.reindex t
  have e: (fun p => ⇑(rsum (f p)))=fun p X => Scale.sum (fun i => f p i X) :=
    funext fun p => funext (rsum_apply (hf.legal p))
  apply plot
  · rw [e]
    refine plot_fun fun _ r _ x=>((Scale.legal_sum.map (hJ.reindex r)).app (h.reindex r)).app ?_
    exact plot_fun fun _ t _ j=>((legal_toFun.map ((hv.reindex r).reindex t)).app (((hf.reindex r).reindex t).app j)).app (x.reindex t)
  · intro K u x hx
    simp only [show ∀ i y,rsum (f i) y=Scale.sum (fun j=>f i j y) from fun i=>rsum_apply (hf.legal i)]
    exact penS hv hJ hf u hx
lemma rsum_zero: rsum (fun _: I => (0: Loss V))=0:= by
  apply ext;intro X
  rw [rsum_apply (legalK _),zero_apply]
  simp [Scale.sum_const]
lemma rsum_add {f g: I → Loss V} (hf: Legal f) (hg: Legal g) :
    rsum (fun i => f i+g i)=rsum f+rsum g:= by
  apply ext;intro X
  rw [rsum_apply (legal_bin (legal_add.app (legal_auto V)) hf hg),add_apply,rsum_apply hf,rsum_apply hg]
  exact Scale.sum_add (sumL hf X) (sumL hg X)
lemma rsum_smul {f: I → Loss V} (hf: Legal f) (s: G.R) :
    rsum (fun i => s • f i)=s • rsum f:= by
  apply ext;intro X
  rw [rsum_apply (f:=fun i=>s • f i) (legal_fun fun P _ u=>((legal_smul.map (legal_auto V P)).app (legal_auto s P)).app (hf.map u)),smul_apply,rsum_apply hf]
  exact Scale.sum_mul _ (sumL hf X)
open Classical in
lemma rsum_spike (i: I) (L: Loss V) :
    rsum (fun j => if i=j then L else 0)=L:= by
  apply ext;intro X
  rw [rsum_apply (Scale.legal_spike i L)]
  convert Scale.sum_spike i (L X) using 1
  congr 1
  funext j; split <;> rfl
end OAI.NumberTheory.RankCircuits.Arena.Loss
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Octave
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous NSA.Pin25 NSA.Lift NSA.ShelfModel Filter
open NSA.Pin21 hiding im ad ask
open EC
variable (E: Env)
def octave (i: (fixed ℕ)) := radix E ^ i
@[simp] theorem octave_zero: octave E 0=1:= by refine (ask sx _).use ?_; rintro _;exact pow_zero _
theorem octave_cast (i: (fixed ℕ)) : (octave E i: (fixed ℝ))=primeBase E ^ i:= by
  refine (ask (ad sx i) _).use ?_; rintro ⟨_,i⟩;exact Nat.cast_pow ..
theorem octave_depth: octave E (depthN E)=masterN E:= by
  refine (ask (ad sx (job E)) _).use ?_;rintro ⟨_,j⟩;rfl
theorem octave_pos (i: (fixed ℕ)) : 1≤(octave E i: (fixed ℝ)) := by
  rw [octave_cast]
  have e:1≤ primeBase E:=(by norm_num : (1:fixed ℝ)≤11).trans (primeBase_size E).1
  revert e; refine (ask (ad sx i) _).use ?_; rintro ⟨_,i⟩ e;exact one_le_pow₀ e
theorem octave_step (i: (fixed ℕ)) :
    (octave E (i+1) : (fixed ℝ))=octave E i*primeBase E:= by
  rw [octave_cast,octave_cast]
  refine (ask (ad sx i) _).use ?_; rintro ⟨_,i⟩;exact pow_succ ..
def octaveRate (q: (fixed ℝ)) (i: (fixed ℕ)) : (fixed ℝ) :=
  q*(octave E i: (fixed ℝ))^2
abbrev gravel:= (Q 1240000)⁻¹
def EmitAt (q b: (fixed ℝ)) (i: (fixed ℕ)) : Prop :=
  i=0 ∨ octaveRate E q i≤ min (max b gravel) 1
@[simp] theorem emit_zero (q b) : EmitAt E q b 0:= .inl rfl
theorem emit_mono {q b b' : (fixed ℝ)} (h: b≤ b') {i} :
    EmitAt E q b i → EmitAt E q b' i :=
  Or.imp_right (fun h' =>h'.trans (min_le_min_right _ (max_le_max_right _ h)))
section
variable {E} {q b: (fixed ℝ)}
set_option maxHeartbeats 800000 in
theorem rate_up (q) (i j) :
    octaveRate E q (i+j)=octaveRate E q i*(octave E j: (fixed ℝ))^2:= by
  rw [octaveRate,octaveRate,octave_cast,octave_cast,octave_cast]
  rw [show primeBase E ^ (i+j)=primeBase E ^ i*primeBase E ^ j by refine (ask (ad (ad sx i) j) _).use ?_; rintro ⟨⟨_,i⟩,j⟩;exact pow_add ..];ring
theorem octave_unit: (octave E 1: (fixed ℝ))=primeBase E:= by
  rw [octave_cast];refine (ask sx _).use ?_; rintro _;exact pow_one _
set_option maxHeartbeats 800000 in
theorem emit_prefix (hq: 0< q) {i j} (h: i≤ j) :
    EmitAt E q b j → EmitAt E q b i:= by
  obtain ⟨k,rfl⟩ : ∃ k,j=i+k:= by refine ⟨j-i,?_⟩;revert h; refine (ask (ad (ad sx i) j) _).use ?_; rintro ⟨⟨_,i⟩,j⟩ h;exact (Nat.add_sub_of_le h).symm
  rintro (e|e)
  · left;revert e; refine (ask (ad (ad sx i) k) _).use ?_; rintro ⟨⟨_,i⟩,k⟩ e;exact Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans e.le)
  · right
    rw [rate_up] at e
    exact le_trans (le_mul_of_one_le_right (mul_nonneg hq.le (sq_nonneg _))
      (one_le_pow₀ (octave_pos E k))) e
def Literal (E: Env) (q: (fixed ℝ)) := gravel< q*primeBase E ^ 2
private lemma gravel_pos:0<gravel:=inv_pos.mpr (Q_pos _)
private lemma pgt (E:Env):1< primeBase E:=(by norm_num : (1:fixed ℝ)<11).trans_le (primeBase_size E).1
theorem literal (E: Env) (h: gravel≤ q) : Literal E q :=
  h.trans_lt (lt_mul_of_one_lt_right (gravel_pos.trans_le h)
    (one_lt_pow₀ (pgt E) (by decide)))
theorem Literal.pos (h: Literal E q) : 0< q:= by
  by_contra! u
  exact (gravel_pos.trans h).not_ge (mul_nonpos_of_nonpos_of_nonneg u (sq_nonneg _))
theorem Literal.emit (h: Literal E q) (i) : EmitAt E q 0 i ↔ i=0:= by
  refine ⟨fun he =>?_,fun e =>.inl e⟩
  by_contra ne
  have pos:1≤ i:=by revert ne; refine (ask (ad sx i) _).use ?_; rintro ⟨_,i⟩ ne;exact Nat.one_le_iff_ne_zero.mpr ne
  rcases emit_prefix h.pos pos he with e|e
  · exact one_ne_zero e
  rw [octaveRate,octave_unit,max_eq_right gravel_pos.le] at e
  exact not_le.mpr h (le_min_iff.mp e).1
end
abbrev Rung:= HFin (depthN E+1)
theorem card_rung: (hcard (Rung E) : (fixed ℝ))=Q 200 ^ 8+1:= by
  rw [←depthN_cast E,Rung,hcard_hFin,hnatCast_add];norm_num
scoped instance:gS.Small (Rung E):=by
  refine ⟨inferInstance,?_⟩
  rw [card_rung]
  have t:gS.Mod (Q 200):=(bn (Q_pos _).le (Q_strictMono.monotone (by decide : 200≤1000000))).trans (QS_cmp 1000000).2
  exact (t.pow 8).add gS.mod_one
def rungZero:Rung E:=read _ (fun η:Σ _:Unit,ℕ=>Fin (η.2+1)) (fun η=>⟨0,Nat.zero_lt_succ η.2⟩)
  (push _ (fun _:Unit=>ℕ) (fixed ℕ) empty (depthN E)) _ (by
    obtain ⟨j,u,h⟩:=exists_rep_hy (depthN E)
    exact Prog.fits _ _ _ _ _ _ (models_push _ (fun _:Unit=>ℕ) (fixed ℕ) empty _ _ u models_empty h)
      (rep_hfin (pa h (rep_std j (1:ℕ)))))
@[simp] theorem val_rungZero: hval (rungZero E)=0:=by
  obtain ⟨j,u,h⟩:=exists_rep_hy (depthN E)
  have e:Rep j (rungZero E) (fun i=>(⟨0,Nat.zero_lt_succ _⟩:Fin (u i+1))):=
    rep_read _ (fun η:Σ _:Unit,ℕ=>Fin (η.2+1)) (fun η=>⟨0,Nat.zero_lt_succ η.2⟩) _ _ _ _
      (models_push _ (fun _:Unit=>ℕ) (fixed ℕ) empty _ _ u models_empty h)
  exact Rep.unique (rep_hval (pa h (rep_std j (1:ℕ))) e) (rep_std _ (0:ℕ))
open Classical
open HMeasure
private lemma pickSum {I:NSA.Obj.{0}} [HFinite I] (i:I) (x:fixed ℝ):
    hsum (fun j=>if i=j then x else 0)=x:=by
    let s:=HFinset.univ I
    have hi:i∈s:=HFinset.mem_univ i
    obtain ⟨j, aI, hI⟩ := exists_rep_hy I
    obtain ⟨r1, as, hs⟩ := (rep_hFinset hI).exists_rep s
    obtain ⟨r2, ak, hk⟩ := ((hI.reidx r1)).exists_rep i
    obtain ⟨r3, ax, hx⟩ := (rep_std r2.stage ℝ).exists_rep x
    have hI := (((hI.reidx r1).reidx r2).reidx r3)
    have hs := ((hs.reidx r2).reidx r3)
    have hk := (hk.reidx r3)
    have t := rep_heval hI (rep_count hI hs) (fun j => if i = j then x else 0)
      (fun j l => if ak (r3 j) = l then ax j else 0) (by
        intro l u Y hy
        rw [ite_internal]
        exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ ((hk.reidx u).eq_iff hy)) (hx.reidx u) (pz _))
    apply (t.eq_iff hx).mpr
    filter_upwards [(HFinset.rep_mem hI hs hk).mp hi] with j hj
    simp [hj]
private lemma legalEmit (q b:fixed ℝ):Legal (fun i:Rung E=>if EmitAt E q b (hval i) then octaveRate E q (hval i) else 0):=by
  refine legal_fun fun I _ h=>?_
  have l:=P743Read.indexLeg.map h
  have v:=PV.castN (Lift.plot_map₂ (· ^ · : ℕ→ℕ→ℕ) (legal_auto (radix E) I) l)
  have r:=PV.mul (legal_auto q I) (Lift.plot_map (fun w:ℝ=>w^2) v)
  have t:=((legal_internal_eq.map (legal_auto (fixed ℕ) I)).app l).app (legal_auto (0:fixed ℕ) I)
  exact plot_ite ((legal_or.map t).app (legal_truth.map
    (Lift.plot_map₂ (· ≤ · : ℝ→ℝ→Prop) r (legal_auto (min (max b gravel) 1) I)))) r (legal_auto 0 I)
def octaveTotal (q b: (fixed ℝ)) :=
  hsum fun i: Rung E =>if EmitAt E q b (hval i) then octaveRate E q (hval i) else 0
private instance (E:Env):SlimSupport (HMeasure.count (HFinset.univ (Rung E))):=gS.count_slim _
theorem le_octaveTotal {q b} (hq: 0≤ q) {i: Rung E} (h: EmitAt E q b (hval i)) :
    octaveRate E q (hval i)≤ octaveTotal E q b:= by
  rw [←pickSum i (octaveRate E q (hval i))]
  apply heval_mono _ (Scale.legal_spike _ _) (legalEmit E q b)
  intro j
  by_cases w:i=j
  · subst j;rw [if_pos rfl,if_pos h]
  rw [if_neg w]
  split
  · exact mul_nonneg hq (sq_nonneg _)
  · exact le_rfl
@[simp] theorem octaveRate_zero (q) : octaveRate E q 0=q:= by
  rw [octaveRate,octave_zero]; norm_num
theorem octaveTotal_ge {q} (hq: 0≤ q) (b) : q≤ octaveTotal E q b:= by
  simpa only [val_rungZero,octaveRate_zero] using
    le_octaveTotal E (b:= b) (i:= rungZero E) hq (by rw [val_rungZero]; exact emit_zero ..)
theorem octaveTotal_dense {q} (hq: Literal E q) : octaveTotal E q 0=q:= by
  have e (i: Rung E) :
      (if EmitAt E q 0 (hval i) then octaveRate E q (hval i) else 0) =
      if i=rungZero E then q else 0:= by
    have u:hval i=0↔i=rungZero E:=by
      rw [←val_rungZero E]
      obtain ⟨j,n,hn⟩:=exists_rep_hy (depthN E+1)
      obtain ⟨r,s,hs⟩:=(rep_hfin hn).exists_rep i
      obtain ⟨t,b,hb⟩:=((rep_hfin hn).reidx r).exists_rep (rungZero E)
      have d:=(hn.reidx r).reidx t
      exact Iff.trans ((rep_hval d (hs.reidx t)).eq_iff (rep_hval d hb))
        ((Filter.eventually_congr (Eventually.of_forall fun _=>Fin.ext_iff.symm)).trans
          ((hs.reidx t).eq_iff hb).symm)
    rw [hq.emit,u]
    split
    · subst i; rw [val_rungZero,octaveRate_zero]
    · rfl
  unfold octaveTotal; simp_rw [e]
  simp_rw [eq_comm (b:=rungZero E)]
  exact pickSum _ _
theorem octaveTotal_upper (q b) :
    octaveTotal E q b≤(hcard (Rung E) : (fixed ℝ))*max q (max b gravel) := by
  unfold octaveTotal hsum hsumOn
  rw [← HFinset.card_univ,← HMeasure.mass_count,← heval_const]
  refine heval_mono _ (legalEmit E q b) (legalK _) fun i=>?_
  split
  · rename_i h
    rcases h with h | h
    · rw [h,octaveRate_zero]; exact le_max_left ..
    · exact (le_min_iff.mp h).1.trans (le_max_right ..)
  · exact le_max_of_le_right (le_max_of_le_right gravel_pos.le)
private lemma emitRep {j:Stage} {q b:fixed ℝ} {n:fixed ℕ} {u v:Sample→ℝ} {s:Sample→ℕ}
    (hq:Rep j q u) (ht:Rep j (min (max b gravel) 1) v) (hn:Rep j n s):
    Tr j (EmitAt E q b n) (fun i=>s i=0 ∨ u i*((E.ℓ^s i:ℕ):ℝ)^2≤ v i):=
  tr_or _ _ _ _ (hn.eq_iff (pz j))
    (ple (pm hq (pnp 2 (phnat (α:=ℝ) (ppow (rep_std j E.ℓ) hn)))) ht)
set_option maxHeartbeats 1300000 in
theorem octaveTotal_lower {q} (hq: (master E)⁻¹ ^ 2≤ q) (b) :
    min (max b gravel) 1≤ octaveTotal E q b*primeBase E ^ 2:= by
  have qp:0≤q:=(sq_nonneg _).trans hq
  have endpay: 1≤ octaveRate E q (depthN E) := by
    rw [octaveRate,octave_depth,master_cast,← div_le_iff₀ (pow_pos (master_pos E) 2),one_div,← inv_pow]; exact hq
  by_contra! h
  have cheap (i: (fixed ℕ)) (hi: i≤ depthN E) (he: EmitAt E q b i) :
      octaveRate E q i≤ octaveTotal E q b:= by
    obtain ⟨j,rfl⟩ : ∃ j: Rung E,i=hval j:= by
      obtain ⟨j,u,v,hd,hn⟩:=pair_rep_hy (depthN E) i
      have he:=pa hd (po j)
      refine (tr_ex _ _ (fun x:Rung E=>i=hval x) (fun k (x:Fin (u k+1))=>v k=x.val) (rep_hfin he)
        (fun x r y hy=>(hn.reidx r).eq_iff (rep_hval (he.reidx r) hy))).mpr ?_
      exact ((ple hn hd).mp hi).mono fun _ l=>⟨⟨_,Nat.lt_succ_of_le l⟩,rfl⟩
    exact le_octaveTotal E qp he
  have step (i) (hi: i≤ depthN E) (he: EmitAt E q b i) : EmitAt E q b (i+1) := by
    right
    rw [octaveRate,octave_step,mul_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (cheap i hi he) (sq_nonneg _)).trans h.le
  have hi: EmitAt E q b (depthN E) := by
    obtain ⟨j,u,v,hq,ht⟩:=pair_rep_hy q (min (max b gravel) 1)
    obtain ⟨r,n,hn⟩:=(rep_std j ℕ).exists_rep (depthN E)
    let P:=fun k i=>i=0 ∨ u (r k)*((E.ℓ^i:ℕ):ℝ)^2≤ v (r k)
    have es:Tr r.stage (∀i,i≤ depthN E→EmitAt E q b i→EmitAt E q b (i+1))
        (fun k=>∀ i,i≤ n k→P k i→P k (i+1)):=by
      refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
      intro i a y l
      have d:=(hq.reidx r).reidx a
      have e:=(ht.reidx r).reidx a
      exact tr_arrow _ _ _ _ (ple l (hn.reidx a)) (tr_arrow _ _ _ _ (emitRep E d e l) (emitRep E d e (pa l (po _))))
    apply (emitRep E (hq.reidx r) (ht.reidx r) hn).mpr
    refine (es.mp step).mono ?_
    intro k d
    suffices ∀ i,i≤ n k→P k i from this _ le_rfl
    intro i
    induction i with
    | zero=>exact fun _=>Or.inl rfl
    | succ i ih=>exact fun u=>d i (Nat.le_of_succ_le u) (ih (Nat.le_of_succ_le u))
  exact (h.trans_le (min_le_right _ _)).not_ge
    (one_le_mul_of_one_le_of_one_le (endpay.trans (cheap _ le_rfl hi)) (one_le_pow₀ (pgt E).le))
def emittedRate (q b: (fixed ℝ)) (i: Rung E) : (fixed ℝ) :=
  if EmitAt E q b (hval i) then octaveRate E q (hval i) else 0
theorem emittedBound {q} (h: 0≤ q) (b i) :
    0≤ emittedRate E q b i ∧ emittedRate E q b i≤ max q 1:= by
  unfold emittedRate
  split
  · refine ⟨mul_nonneg h (sq_nonneg _),?_⟩
    rename_i he
    rcases he with e|e
    · rw [e,octaveRate_zero]; exact le_max_left ..
    · exact (le_min_iff.mp e).2.trans (le_max_right ..)
  · exact ⟨le_rfl,zero_le_one.trans (le_max_right ..)⟩
theorem octaveTotal_res {G: Scale} [G.Small (Rung E)] {q} (hq: 0≤ q) (m: G.Mod q) (b) :
    G.res (octaveTotal E q b) =
      Scale.sum (fun i =>G.res (emittedRate E q b i)) :=
  (reval_res (HMeasure.count (HFinset.univ (Rung E)))
    (g:=emittedRate E q b) (legalEmit E q b) (fun i=>by
      have e:=emittedBound E hq b i
      exact (m.max G.mod_one).of_between e.1 e.2)).symm
end OAI.NumberTheory.RankCircuits.Harp
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Block.Paint
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix
variable {K: Type*} [Field K] {p: Nat.Primes}
variable {S I: Type*}
lemma tinMat_bundle {w: FinEmb K p} {A: S → Matrix I I K}
    (h: ∀ s,TinMat w (A s)) : TinMat w (bundle A) := by
  classical
  intro i j
  rw [bundle_apply]
  split
  · exact h ..
  · exact zero_mem _
lemma clipMat_bundle (w: FinEmb K p) (e: ℕ) (A: S → Matrix I I K) :
    clipMat w e (bundle A)=bundle (fun s =>clipMat w e (A s)) :=
  (bundle_map A (clip w e) (clip_zero ..)).symm
def strandZ (I R: Type*) [Ring R] (A: Matrix S S ℤ) : Matrix (S × I) (S × I) R :=
  strand I (icast R A)
lemma tinMat_strandZ (w: FinEmb K p) (I: Type*) (A: Matrix S S ℤ) :
    TinMat w (strandZ I K A) := by
  classical
  intro i j
  rw [strandZ,strand_apply,icast_apply]; split
  · exact intCast_mem ..
  · exact zero_mem _
lemma clipMat_strandZ (w: FinEmb K p) (e: ℕ) (I: Type*) (A: Matrix S S ℤ) :
    clipMat w e (strandZ I K A)=strandZ I (Tint w e) A:= by
  classical
  ext; simp [clipMat_apply,strandZ,strand_apply,icast_apply]
  split <;> simp [clip_zero,clip_intCast]
end OAI.NumberTheory.RankCircuits.Pas
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Cold
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas
abbrev Archive.helm (z: Archive) (s: Slot) := z.hawser.cold s
theorem Archive.legal_helm (z: Archive) : Legal z.helm:= z.hawser.legal_cold
namespace Igneous.Freeze.Torch
variable {z: Archive} (T: Torch z) (s: Slot)
private lemma pv12:Legal T.pivot:=by
  refine legal_fun fun _ _ h=>?_
  unfold pivot
  apply plot_read
  repeat' first | assumption | exact (legal_all _).plot | apply plot_push
private lemma fl12:Legal (fun k=>uniform (T.flag k)):=by
  refine legal_fun fun P k h=>?_
  have e:Plot (fun i=>T.flag (k i)):=by
    unfold flag flagAt
    apply plot_read
    repeat' first | assumption | exact (legal_all _).plot | apply plot_push
  unfold uniform iconst
  apply plot_read
  apply plot_push
  · exact (legal_all _).plot
  · exact e
private lemma tb12 {B:NSA.Obj.{0}} {f:B→B→B} (t:NF.TabOp f) {I:Probe} {x y:I→B} (a:Plot x) (b:Plot y):
    Plot (fun i=>f (x i) (y i)):=by
  obtain ⟨x,rfl⟩:=a.internal
  obtain ⟨y,rfl⟩:=b.internal
  simp_rw [←(NF.tabLaw f t).2 x y]
  exact plot_arr _
private lemma rk12:Legal T.rock:=by
  refine legal_fun fun _ _ h=>?_
  exact tb12 (NF.tabLaw _ (NF.tabLaw _ (NF.tabLaw _ (NF.cellMul z.k)).1).1).1
    (T.pv12.map h) (T.fl12.map h)
def gun: Dial z.Spect (z.main.X s) := ⟨fun k =>T.cold s (T.rock k),legal_fun fun _ _ k=>(T.legal_cold.app (legal_auto s)).map (T.rk12.map k)⟩
def mast: Dial z.Spect (z.main.X s) := ⟨fun k =>T.cold s (uniform (T.flag k)),legal_fun fun _ _ k=>(T.legal_cold.app (legal_auto s)).map (T.fl12.map k)⟩
def yaw: Dial z.Spect (z.main.X s) := ⟨fun k =>T.cold s (T.pivot k),legal_fun fun _ _ k=>(T.legal_cold.app (legal_auto s)).map (T.pv12.map k)⟩
theorem legal_gun: Legal T.gun:= legal_fun fun _ _ v=>plot_fun fun _ r _ k=>(T.legal_cold.map (v.reindex r)).app (T.rk12.map k)
theorem legal_mast: Legal T.mast:= legal_fun fun _ _ v=>plot_fun fun _ r _ k=>(T.legal_cold.map (v.reindex r)).app (T.fl12.map k)
theorem legal_yaw: Legal T.yaw:= legal_fun fun _ _ v=>plot_fun fun _ r _ k=>(T.legal_cold.map (v.reindex r)).app (T.pv12.map k)
variable {m: (fixed ℕ)} (x: HP z.Spect (HFin m))
abbrev roll (k: Steps z) := (z.helm s).move (T.gun s) x k
abbrev swing (w) := (z.helm s).glide (T.gun s) x w
theorem legal_roll: Legal (@roll z T) := 
  legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun _ u _ x=>plot_fun fun P v _ k=>by
    have b:=((s.reindex r).reindex u).reindex v
    exact ((((((Board.legal_move.map (z.main.legal_X.map b)).app (legal_all z.Spect).plot).app
      ((m.reindex u).reindex v)).app (z.legal_helm.map b)).app (T.legal_gun.map b)).app (x.reindex v)).app k
theorem legal_swing: Legal (@swing z T) := 
  legal_fun fun _ _ s=>plot_fun fun _ r _ m=>plot_fun fun _ u _ x=>plot_fun fun P v _ k=>by
    have b:=((s.reindex r).reindex u).reindex v
    exact ((((((Board.legal_glide.map (z.main.legal_X.map b)).app (legal_all z.Spect).plot).app
      ((m.reindex u).reindex v)).app (z.legal_helm.map b)).app (T.legal_gun.map b)).app (x.reindex v)).app k
lemma roll_eq (k) : T.roll s x k=T.gun s (drive • k) *
    ((T.gun s (drive • hpNode x))⁻¹*(z.helm s).shift x (-k)*T.gun s (drive • hpNode x)) := rfl
lemma swing_eq (w) : T.swing s x w=T.roll s x (tickMany w) := rfl
variable {s}
lemma rigged (hs: z.main.Live s) : Rigged (z.helm s) (T.cold s) where
  fuel:= z.cold_fueled hs
  one:= T.cold_one hs
  mul:= T.cold_mul hs
  commute:= T.cold_comm hs
  fits {P u v} hp hu hv h:= by
    rw [T.cold_hom hs hu,T.cold_hom hs hv]
    have hp' := z.hawser.cheap (Hawser.fits_of_loads (VF.N36.mq (by decide:25000000≤200000000)) (Grow.refl _) hp)
    have hb:= (z.main.cheapB_vert _).mpr hp'
    change HX.Hom.comp _ _=HX.Hom.comp _ _
    erw [← z.main.br_mul hs hb (hu.cheap T),← z.main.br_mul hs (hv.cheap T) hb]
    exact congrArg _ (T.branch_hawser P u v h)
lemma trio (hs: z.main.Live s) :
    Trio (z.helm s) (T.gun s) (T.mast s) (T.yaw s) :=
  (T.rigged hs).trio T _ _ _ (fun _ =>rfl) (fun _ =>rfl) (fun _ =>rfl)
variable {k: Steps z}
lemma gun_eq (k) : T.gun s k=T.cold s (T.rock k) := rfl
lemma mast_eq (k) : T.mast s k=T.cold s (uniform (T.flag k)) := rfl
lemma yaw_eq (k) : T.yaw s k=T.cold s (T.pivot k) := rfl
lemma gun_hom (hs: z.main.Live s) (hk: LoadsRaw k) :
    (T.gun s k).hom=z.main.br s (T.branch (T.rock k)) :=
  T.cold_hom hs (hk.safe_rock T)
lemma mast_hom (hs: z.main.Live s) (hk: LoadsRaw k) :
    (T.mast s k).hom=z.main.ver s (T.vertical (T.flag k)) :=
  T.cold_uniform_hom hs (hk.safe_flag T)
lemma yaw_hom (hs: z.main.Live s) (k) :
    (T.yaw s k).hom=z.main.br s (T.branch (T.pivot k)) :=
  T.cold_hom hs (T.pivot_safe k)
end Igneous.Freeze.Torch
lemma Archive.helm_seat (z: Archive) (s: Slot) (P) :
    (z.helm s).seat P=z.main.ver s (z.hawser.map P) := rfl
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Cockpit.Table
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Params
open NSA Growth Classical Pas NSA.Pin27 NSA.ShelfModel NF FlightRep Filter
variable {z: Params} {p: HPrime} {A B: z.localMat p}
namespace OkLocal
lemma zero: z.OkLocal (0: z.localMat p) := z.okLocal_vertical.mpr (z.ok_zero.integralAt _)
lemma one: z.OkLocal (1: z.localMat p) := z.okLocal_vertical.mpr (z.ok_one.integralAt _)
set_option maxHeartbeats 950000 in
lemma neg (ha: z.OkLocal A) : z.OkLocal (-A) := by
  obtain ⟨j,K,N,q,X,Y,Z,h,l,m,u,v,w,d⟩:=getL z p A A A
  exact (ol h l m (negL h l m u)).mpr (((ol h l m u).mp ha).mono fun _ ha=>by
    intro v σ i j
    simpa using ha v σ i j)
set_option maxHeartbeats 950000 in
lemma add (ha: z.OkLocal A) (hb: z.OkLocal B) : z.OkLocal (A+B) := by
  obtain ⟨j,K,N,q,X,Y,Z,h,l,m,u,v,w,d⟩:=getL z p A B B
  apply (ol h l m (addL h l m u v)).mpr
  filter_upwards [(ol h l m u).mp ha,(ol h l m v).mp hb] with t ha hb
  intro v σ i j
  simp only [Pi.add_apply,Matrix.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha ..) (hb ..))
set_option maxHeartbeats 950000 in
lemma sub (ha: z.OkLocal A) (hb: z.OkLocal B) : z.OkLocal (A-B) := by
  obtain ⟨j,K,N,q,X,Y,Z,h,l,m,u,v,w,d⟩:=getL z p A B B
  have e:Rep j (A-B) (fun i=>X i-Y i):=rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (model₂ h (rep_fin h m)) (rep_Gal h)) l) u) v)
  rw [show A-B=A+(-B) from (e.eq_iff (addL h l m u (negL h l m v))).mpr (.of_forall fun _=>sub_eq_add_neg _ _)]
  exact ha.add hb.neg
set_option maxHeartbeats 950000 in
lemma mul (ha: z.OkLocal A) (hb: z.OkLocal B) : z.OkLocal (A*B) := by
  obtain ⟨j,K,N,q,X,Y,Z,h,l,m,u,v,w,d⟩:=getL z p A B B
  apply (ol h l m (loc h l m u v z.finite.out d)).mpr
  filter_upwards [(ol h l m u).mp ha,(ol h l m v).mp hb] with t ha hb
  intro v σ i j
  letI:=d t;letI:=Fintype.ofFinite (N t)
  simp only [FlightRep.prod,Pi.mul_apply,Matrix.mul_apply,map_sum,map_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro _ _
  rw [norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (ha ..) (norm_nonneg _) (hb ..)
lemma depth (e: (fixed ℕ)) : z.OkLocal (z.vertical p (z.powMat p e)) :=
  z.okLocal_vertical.mpr ((z.ok_powMat p e).integralAt p)
end OkLocal
set_option maxHeartbeats 950000 in
lemma table_assoc (A B C: z.localMat p) : A*B*C=A*(B*C) := by
  obtain ⟨j,K,N,q,X,Y,Z,h,l,m,u,v,w,d⟩:=getL z p A B C
  have r:=loc h l m u v z.finite.out d
  have s:=loc h l m v w z.finite.out d
  apply ((loc h l m r w z.finite.out d).eq_iff (loc h l m u s z.finite.out d)).mpr
  apply Eventually.of_forall;intro i
  letI:=d i;letI:=Fintype.ofFinite (N i)
  exact mul_assoc (X i) (Y i) (Z i)
def UnitLocal (z: Params) {p} (A: z.localMat p) : Prop :=
  z.OkLocal A ∧ ∃ B,z.OkLocal B ∧ A*B=1
private abbrev Env12:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev Mat12 (s:Env12):=Box s.1.1.2 s.2 s.1.2
private def args12 (z:Params) {p} (A:z.localMat p):=
  push _ Mat12 (z.localMat p) (push _ (fun _=>Type) (fixed (Type 0)) (env₂ z.k p) z.L) A
private def good12 {k:StationField} {l:Type} {q:Nat.Primes} (B:Box k l q):Prop:=
  ∀ (v:FinEmb k.K q) (σ:k.K ≃ₐ[ℚ] k.K) i j,‖v (σ (B v σ i j))‖≤1
private def test12 (s:Sigma Mat12):Prop:=
  ∃ f:Finite s.1.2,∃ B:Mat12 s.1,good12 B ∧
    FlightRep.prod _ _ _ f s.2 B=1
set_option maxHeartbeats 1100000 in
private lemma check12 (z:Params) {p} (A:z.localMat p):
    z.UnitLocal A=(z.OkLocal A ∧ readProp _ test12 (args12 z A)):=by
  obtain ⟨j,K,N,q,X,_,_,h,l,m,u,_,_,d⟩:=getL z p A A A
  have w:=models_push _ Mat12 _ _ A _ X (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ N (model₂ h m) l) u
  have f:=rep_fin h m
  have g:=rep_Gal h
  have t:=rep_mat h l l
  have b:=rep_arr f (rep_arr g t)
  have o:=rep_iconst f (rep_arr g t) (rep_iconst g t (rep_matrixOne h l))
  have e:=tr_ex _ _ (fun B:z.localMat p=>z.OkLocal B ∧ A*B=1)
    (fun i (B:Box (K i) (N i) (q i))=>good12 B ∧ FlightRep.prod _ _ _ (d i) (X i) B=1) b (by
      intro B r Y v
      have a:=h.reidx r
      have c:=l.reidx r
      have n:=m.reidx r
      exact tr_and _ _ _ _ (ol a c n v)
        ((loc a c n (u.reidx r) v z.finite.out (fun i=>d (r i))).eq_iff (o.reidx r)))
  apply propext
  unfold UnitLocal
  refine and_congr_right fun _=>e.trans (Iff.trans ?_ (tr_readProp _ test12 _ _ w).symm)
  exact eventually_congr (.of_forall fun i=>⟨fun y=>⟨d i,y⟩,fun ⟨_,y⟩=>y⟩)
set_option maxHeartbeats 650000 in
theorem legal_UnitLocal: Legal (@UnitLocal z) := by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ u=>?_
  have i:=h.reindex r
  simp_rw [check12]
  apply Plot.app (legal_and.map _)
  · unfold args12 env₂ Pin27.env
    apply plot_readProp
    repeat' first | assumption | exact (legal_all _).plot | apply plot_push
  · unfold OkLocal localCore
    apply plot_readProp
    repeat' first | assumption | exact (legal_all _).plot | apply plot_push
lemma UnitLocal.one: z.UnitLocal (1: z.localMat p) :=
  ⟨.one,_,.one,z.one_mulL 1⟩
lemma UnitLocal.mul (ha: z.UnitLocal A) (hb: z.UnitLocal B) : z.UnitLocal (A*B) := by
  obtain ⟨ha,_,ha',ea⟩ := ha
  obtain ⟨hb,_,hb',eb⟩ := hb
  exact ⟨ha.mul hb,_,hb'.mul ha',by rw [table_assoc,← table_assoc B,eb,z.one_mulL,ea]⟩
variable (z) (j: (fixed ℤ))
private def tag12 {k:NF} {p:HPrime} (v:k.fin p) (e:Hy ℤ) (g:k.Gal):k.Gal:=
  Prog.read ((ρ : ((_ : ((ρ : ((_ : ((_ : PUnit.{1}) × (StationField))) × (Nat.Primes))) × (FinEmb ρ.1.2.K ρ.2))) × (Int))) × (ρ.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.2.K)) (fun ρ => ρ.1.1.1.1.2.K ≃ₐ[ℚ] ρ.1.1.1.1.2.K) (fun ρ => tag ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ (Gal k) (push _ _ (fixed Int) (push _ _ (fin k p) (push _ _ (fixed Nat.Primes) (push _ _ (fixed StationField) empty k) p) v) e) g) (Gal k) (by
    obtain ⟨s,_,_,_,h,m,u⟩:=reps₃ k p e
    obtain ⟨r,_,x⟩:=(rep_fin h m).exists_rep v
    obtain ⟨q,_,y⟩:=((rep_Gal h).reidx r).exists_rep g
    have a:=(h.reidx r).reidx q
    exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (model₂ a ((m.reidx r).reidx q)) (x.reidx q)) ((u.reidx r).reidx q)) y) (rep_Gal a))
def retag (z: Params) (j: (fixed ℤ)) {p} (A: z.localMat p) : z.localMat p :=
  (ipack (fun v =>ipack (fun σ =>A v (tag12 v j σ))))
set_option maxHeartbeats 1600000 in
private lemma rt12 {s:Stage} {K:Sample→StationField} {N:Sample→Type} {q:Sample→Nat.Primes}
    {a:Sample→ℤ} {X:∀i,Box (K i) (N i) (q i)} {z:Params} {p:HPrime} {j:Hy ℤ} {A:z.localMat p}
    (h:Rep s z.k K) (l:Rep s z.L N) (m:Rep s p q) (u:Rep s A X) (e:Rep s j a):
    Rep s (z.retag j A) (fun i v σ=>X i v (tag v (a i) σ)):=by
  have b:=rep_mat h l l
  have g:=rep_Gal h
  have f:=rep_fin h m
  unfold retag
  refine opack_rep _ _ _ _ _ (fun i v σ=>X i v (tag v (a i) σ)) f (rep_arr g b) ?_
  intro v r x t
  have d:=rep_ieval (f.reidx r) ((rep_arr g b).reidx r) (u.reidx r) t
  refine opack_rep _ _ _ _ _ (fun i σ=>X (r i) (x i) (tag (x i) (a (r i)) σ)) (g.reidx r) (b.reidx r) ?_
  intro σ w y o
  refine rep_ieval ((g.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ?_
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (model₂ ((h.reidx r).reidx w) ((m.reidx r).reidx w)) (t.reidx w)) ((e.reidx r).reidx w)) o)
set_option maxHeartbeats 1600000 in
lemma retag_asHigh (e: (fixed ℕ)) (A: z.localMat p) (v σ) :
    z.retag (-(e:(fixed ℤ))) A v σ=A v (z.k.asHigh v e σ) := by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A A A
  obtain ⟨r,a,t⟩:=(rep_std s ℕ).exists_rep e
  obtain ⟨w,x,c⟩:=((rep_fin h m).reidx r).exists_rep v
  obtain ⟨y,o,b⟩:=(((rep_Gal h).reidx r).reidx w).exists_rep σ
  have H:=((h.reidx r).reidx w).reidx y
  have L:=((l.reidx r).reidx w).reidx y
  have M:=((m.reidx r).reidx w).reidx y
  have U:=((u.reidx r).reidx w).reidx y
  have T:=(t.reidx w).reidx y
  have C:=c.reidx y
  have f:=rep_fin H M
  have k:=rep_Gal H
  have n:=rep_mat H L L
  have p:=rep_ieval k n (rep_ieval f (rep_arr k n) (rt12 H L M U (pn (phnat (α:=ℤ) T))) C) b
  have E:Rep y.stage (z.k.asHigh v e σ) (fun i=>frobeniusAt (x (y i))^a (w (y i))*o i):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (model₂ H M) C) T) b)
  apply (p.eq_iff (rep_ieval k n (rep_ieval f (rep_arr k n) U C) E)).mpr
  apply Eventually.of_forall;intro i;rw [tag_raise]
set_option maxHeartbeats 1600000 in
lemma retag_add_tag (i j: (fixed ℤ)) (A: z.localMat p) :
    z.retag (i+j) A=z.retag i (z.retag j A) := by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A A A
  obtain ⟨r,a,t⟩:=(rep_std s ℤ).exists_rep j
  have H:=h.reidx r
  have M:=m.reidx r
  have L:=l.reidx r
  have U:=u.reidx r
  obtain ⟨w,c,e⟩:=(rep_std r.stage ℤ).exists_rep i
  have h:=H.reidx w
  have l:=L.reidx w
  have m:=M.reidx w
  have u:=U.reidx w
  have v:=t.reidx w
  apply ((rt12 h l m u (pa e v)).eq_iff (rt12 h l m (rt12 h l m u v) e)).mpr
  apply Eventually.of_forall;intro k;funext x y;rw [add_comm,tag_add]
set_option maxHeartbeats 1600000 in
lemma retag_zero_tag (A: z.localMat p) : z.retag 0 A=A:= by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A A A
  apply ((rt12 h l m u (pz s)).eq_iff u).mpr
  apply Eventually.of_forall;intro i;funext x y;rw [tag_zero]
set_option maxHeartbeats 1600000 in
lemma retag_vertical (A: z.mat) : z.retag j (z.vertical p A)=z.vertical p A:= by
  obtain ⟨s,_,_,_,h,l,m⟩:=reps₃ z.k z.L p
  obtain ⟨w,_,u⟩:=(rep_mat h l l).exists_rep A
  obtain ⟨r,_,t⟩:=(rep_std w.stage ℤ).exists_rep j
  have H:=(h.reidx w).reidx r
  have M:=(m.reidx w).reidx r
  have L:=(l.reidx w).reidx r
  have n:=rep_mat H L L
  have k:=rep_Gal H
  have b:=rep_iconst (rep_fin H M) (rep_arr k n) (rep_iconst k n (u.reidx r))
  exact (rt12 H L M (z:=z) (A:=z.vertical p A) b t).unique b
lemma retag_one: z.retag j (1: z.localMat p)=1:= by rw [show (1:z.localMat p)=z.vertical p 1 from rfl,z.retag_vertical]
set_option maxHeartbeats 1600000 in
lemma retag_add (A B: z.localMat p) :
    z.retag j (A+B)=z.retag j A+z.retag j B:= by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A B A
  obtain ⟨r,a,t⟩:=(rep_std s ℤ).exists_rep j
  have H:=h.reidx r
  have M:=m.reidx r
  have L:=l.reidx r
  have U:=u.reidx r
  have V:=b.reidx r
  exact (rt12 H L M (A:=A+B) (addL H L M U V) t).unique
    (addL H L M (rt12 H L M U t) (rt12 H L M V t))
set_option maxHeartbeats 1600000 in
lemma retag_mul (A B: z.localMat p) :
    z.retag j (A*B)=z.retag j A*z.retag j B:= by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A B A
  obtain ⟨r,a,t⟩:=(rep_std s ℤ).exists_rep j
  have H:=h.reidx r
  have M:=m.reidx r
  have L:=l.reidx r
  have U:=u.reidx r
  have V:=b.reidx r
  exact (rt12 H L M (A:=A*B) (loc H L M U V z.finite.out (fun i=>d (r i))) t).unique
    (loc H L M (rt12 H L M U t) (rt12 H L M V t) z.finite.out (fun i=>d (r i)))
variable {z} [PlaceAPI]
set_option maxHeartbeats 1600000 in
lemma OkLocal.retag (ha: z.OkLocal A) : z.OkLocal (z.retag j A) := by
  obtain ⟨s,K,N,q,X,Y,_,h,l,m,u,b,_,d⟩:=getL z p A A A
  obtain ⟨r,a,t⟩:=(rep_std s ℤ).exists_rep j
  have H:=h.reidx r
  have M:=m.reidx r
  have L:=l.reidx r
  have U:=u.reidx r
  apply (ol H L M (rt12 H L M U t)).mpr
  filter_upwards [(ol H L M U).mp ha] with n ha
  intro v σ i k
  exact (same_tag v (a n) σ _).symm.trans_le (ha v (tag v (a n) σ) i k)
lemma UnitLocal.retag (ha: z.UnitLocal A) : z.UnitLocal (z.retag j A) := by
  obtain ⟨ha,B,hb,e⟩ := ha
  exact ⟨ha.retag _,_,hb.retag j,by rw [← z.retag_mul,e,z.retag_one]⟩
end OAI.NumberTheory.RankCircuits.Square.Params
end
end
-- OAI.NumberTheory.RankCircuits.Pas.Rhythm.Ker
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open EC
open Igneous.Freeze.Keys (Pad gauge pad join)
variable {E: Env} (J: Job E) {p: Nat.Primes}
structure Cycle (p: Nat.Primes) : Prop where
  test: J.Test p
  clean: Unram J.K p
  small (w: FinEmb J.K p) {P: Pt} : P ∈ J.main →
    let π:= frobeniusAt w
    E.rho (.fin (J.fin w))
      ((p.val: ℤ) • P+(- E.tr p) • E.auto (J.act π) P+E.auto (J.act (π*π)) P)
      ≤ (p.val: ℝ)⁻¹
abbrev Labels (E: Env) := Fin E.r → Z
def countD (E: Env) (p: Nat.Primes) : ℤ:= (p.val: ℤ) - E.tr p+1
def InKey (y: Labels E) : Prop:= ∀ i,pr (y i) ∈ E.level J.d
def lag (w: FinEmb J.K p) (P: Pt) : Grid J.d :=
  let π:= frobeniusAt w
  (-E.tr p) • J.drift π P+J.drift (π*π) P
def correction (y: Labels E) (w: FinEmb J.K p) : Pad J :=
  fun i =>lag J w (pr (y i))
namespace Cycle
variable {J} (h: Cycle J p)
include h
lemma grid_kill (w: FinEmb J.K p) (x: Grid J.d) :
    let π:= frobeniusAt w
    (p.val: ℤ) • x+(-E.tr p) • J.strain π x+J.strain (π*π) x=0:= by
  dsimp only
  apply Subtype.ext
  rw [AddSubgroup.coe_zero]
  refine (J.reduce_grid_ne h.test.1 h.test.good (J.fin w)
    (grid_mono (J.d_dvd.trans J.main_dvd) (Subtype.prop _))).mp ?_
  by_contra H
  rw [← ne_eq,(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne h.test.good)] at H
  simp only [AddSubgroup.coe_add,AddSubgroup.coe_zsmul,J.coe_strain] at H
  exact ((h.small w (J.grid_main x)).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).ne H
lemma lag_small (w: FinEmb J.K p) {P: Pt} (hP: P ∈ E.level J.d) :
    E.rho (.fin (J.fin w)) (countD E p • P+(lag J w P).val) ≤
      (p.val: ℝ)⁻¹:= by
  simp only [lag,AddSubgroup.coe_add,AddSubgroup.coe_zsmul,J.drift_val _ hP,
    countD,add_smul,one_smul,sub_smul,smul_sub]
  convert h.small w (E.level_mono J.d_dvd hP) using 2
  rw [neg_smul,neg_smul]; abel
lemma drift_relation (w: FinEmb J.K p) {P: Pt} (hP: P ∈ E.level J.d)
    (τ: J.Gal) :
    let π:= frobeniusAt w
    (p.val: ℤ) • J.drift τ P+(-E.tr p) • J.drift (π*τ) P +
      J.drift (π*π*τ) P=lag J w P:= by
  dsimp only
  rw [J.drift_mul _ τ hP,J.drift_mul _ τ hP,smul_add]
  conv_rhs =>rw [← zero_add (lag ..),← h.grid_kill w (J.drift τ P)]
  dsimp only [lag]
  abel
lemma strained_relation (w: FinEmb J.K p) (x: Grid J.d) (τ: J.Gal) :
    let π:= frobeniusAt w
    (p.val: ℤ) • J.strain τ x+(-E.tr p) • J.strain (π*τ) x +
      J.strain (π*π*τ) x=0:= by
  dsimp only
  rw [J.strain_mul _ τ,J.strain_mul _ τ]
  exact h.grid_kill w (J.strain τ x)
lemma gauge_relation [PlaceAPI] {y} (hy: InKey J y) (v: FinEmb J.K p)
    (σ: J.Gal) (j: ℤ) :
    (p.val: ℤ) • gauge J y (tag v j σ) +
      (-E.tr p) • gauge J y (tag v (j+1) σ) +
      gauge J y (tag v (j+2) σ) =
    join J (correction J y (verticalAt v σ)) 0:= by
  unfold Igneous.Freeze.Keys.gauge
  rw [show j+2=j+1+1 by ring,
    inv_tag_step _ (j+1) σ h.clean,inv_tag_step _ j σ h.clean,
    ← mul_assoc]
  funext b
  cases b with
  | inl i =>exact h.drift_relation _ (hy i) _
  | inr i =>exact h.strained_relation ..
lemma correction_prime [PlaceAPI] {w w' : FinEmb J.K p} (he: SamePrime w w') (y: Labels E) :
    correction J y w=correction J y w' := by
  unfold correction lag
  rw [he.frob h.clean]
end Cycle
end OAI.NumberTheory.RankCircuits.Pas
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Fee.Mute
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Loss
open NSA Dynamo Tally
variable {G: Scale} {A: Arena G} {V: A.Obj} {S T: Set V.Aut}
  {L M: Loss V}
def Mute (S: Set V.Aut) (L: Loss V) : Prop :=
  ∀ (w: Weights) (X: Pin → V.Pt) (Y: V.Pt),
    (∀ i ∈ S,∀ a,(i Y).owe Y a≤ w.E (fun p =>(i (X p)).owe (X p) a)) →
    L Y≤ w.E (fun p =>L (X p))
theorem mute_owe {i} (hi: i ∈ S) (a) : Mute S (owe i a) :=
  fun _ _ _ d =>d i hi _
theorem mute_zero: Mute S (0: Loss V) := by
  intro w X Y _
  rw [zero_apply]
  simp only [zero_apply,Weights.E_const,le_refl]
namespace Mute
lemma mono (h: Mute S L) (g: S ⊆ T) : Mute T L :=
  fun _ _ _ d =>h _ _ _ fun _ hi =>d _ (g hi)
lemma add (h: Mute S L) (g: Mute S M) : Mute S (L+M) := by
  intro w X Y d
  simp only [add_apply]
  refine (add_le_add (h w X Y d) (g w X Y d)).trans ?_
  unfold Weights.E;exact le_of_eq (by ring)
lemma smul (h: Mute S L) (s: G.R) : Mute S (s • L) := by
  intro w X Y d
  simp only [smul_apply]
  refine (mul_le_mul_of_nonneg_left (h w X Y d) (le_max_right s 0)).trans ?_
  unfold Weights.E;exact le_of_eq (by ring)
lemma rsum {I: NSA.Obj.{0}} [G.Small I] {f: I → Loss V}
    (hf: ∀ i,Mute S (f i)) : Mute S (rsum f) := by
  by_cases lf: Legal f
  · intro w X Y d
    simp only [rsum_apply lf,Weights.E]
    have p (i:Pin) (r:G.R):Legal (fun j=>r*f j (X i)):=legal_bin Scale.legal_mul (legalK _) (sumL lf _)
    rw [←Scale.sum_mul _ (sumL lf _),←Scale.sum_mul _ (sumL lf _),←Scale.sum_mul _ (sumL lf _),
      ←Scale.sum_add (p _ _) (p _ _),←Scale.sum_add (legal_bin Scale.legal_add (p _ _) (p _ _)) (p _ _)]
    exact Scale.sum_mono (sumL lf Y) (legal_bin Scale.legal_add (legal_bin Scale.legal_add (p _ _) (p _ _)) (p _ _))
      (fun i=>hf i w X Y d)
  · rw [Loss.rsum,dite_eq_right lf]
    exact mute_zero
lemma pin (h: Mute S L) {X Y: V.Pt}
    (d: ∀ i ∈ S,∀ a,(i Y).owe Y a≤(i X).owe X a) :
    L Y≤ L X:= by
  simpa [Weights.E_const] using h .unary (fun _ =>X) Y (by simpa [Weights.E_const])
lemma silent (h: Mute S L) {j: V.Aut}
    (c: ∀ i ∈ S,Commute i j) (X) : L (j X)=L X:= by
  have e (i) (hi: i ∈ S) (a) : (i (j X)).owe (j X) a=(i X).owe X a:= by
    change ((i*j) X).owe _ a=_
    rw [(c i hi).eq]; exact j.owe _ _ _
  exact le_antisymm (h.pin fun i hi a =>(e i hi a).le)
    (h.pin fun i hi a =>(e i hi a).ge)
lemma stable (h: Mute S L) {w} {P: (Pin → V.Pt) → V.Pt} (s: Stable w P)
    (c: ∀ i ∈ S,∀ X,i (P X)=P (fun p =>i (X p)))
    (X) : L (P X)≤ w.E (fun p =>L (X p)) :=
  h w X _ fun i hi _ =>by rw [c i hi]; exact s.owe ..
variable [A.BoxCompact]
lemma prox (h: Mute S L) (c: ∀ i ∈ S,∀ Z,M (i Z)=M Z)
    (w) (X) : L (M.prox w X)≤ w.E (fun p =>L (X p)) :=
  h.stable (M.stable w) (fun i hi _ =>M.commute w _ _ (c i hi)) X
lemma cross (h: Mute S L) (g: Mute T M)
    (c: ∀ i ∈ S,∀ j ∈ T,Commute i j)
    (w) (X) : L (M.prox w X)≤ w.E (fun p =>L (X p)) :=
  h.prox (fun i hi =>g.silent (fun j hj =>(c i hi j hj).symm)) w X
end Mute
end OAI.NumberTheory.RankCircuits.Arena.Loss
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ink.Meter
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace Ink
structure Meter (G: Scale) where
  K: HFinset hPrimes
  [light: G.Light K]
  w: HPrime → G.R
  legal: Legal w
  nn (p) : 0≤ w p
  pos: 0< Scale.sumOn K w
instance {G: Scale} (M: Meter G) : G.Light M.K:= M.light
namespace Meter
open Filter
variable {G: Scale} (M: Meter G)
  {f g: HPrime → G.R}
def mean (f: HPrime → G.R) :=
  Scale.sumOn M.K (fun p =>M.w p*f p) / Scale.sumOn M.K M.w
private lemma any: ∃ p,p ∈ M.K:= by
  by_contra! no
  have lw: Legal M.w:= M.legal
  have le: Scale.sumOn M.K M.w≤0:= by
    simpa [Scale.sumOn_const] using Scale.sumOn_mono M.K lw
      (show Legal (fun _:HPrime=>(0:G.R)) from legal_fun fun P _ _=>legal_auto _ P)
      (fun p hp=>(no p hp).elim)
  exact M.pos.not_ge le
lemma mean_const (c: G.R) : M.mean (fun _ =>c)=c:= by
  have lw: Legal M.w:= M.legal
  unfold mean
  rw [div_eq_iff M.pos.ne']
  rw [←Scale.sumOn_mul _ c lw];simp_rw [mul_comm _ c]
lemma mean_add (lf: Legal f) (lg: Legal g) :
    M.mean (fun p =>f p+g p)=M.mean f+M.mean g:= by
  have lw: Legal M.w:= M.legal
  unfold mean
  rw [←add_div]
  congr 1
  simp_rw [mul_add]
  exact Scale.sumOn_add _ (legal_fun fun _ _ u=>(Scale.legal_mul.map (lw.map u)).app (lf.map u))
    (legal_fun fun _ _ u=>(Scale.legal_mul.map (lw.map u)).app (lg.map u))
lemma witness (lf: Legal f) (lg: Legal g) :
    ∃ p ∈ M.K,M.mean f - M.mean g≤ f p - g p:= by
  classical
  obtain ⟨j,hj⟩ := M.any
  have: Nonempty (ISub (HFinset.pred M.K)) := ⟨isub j (HFinset.mem_pred.mpr hj)⟩
  have:= Scale.Small.testable G (ISub (HFinset.pred M.K))
  obtain ⟨k,m⟩ := Legal.exists_max (f:= fun p: ISub (HFinset.pred M.K) =>f (ival p) - g (ival p)) (legal_fun fun _ _ u=>
    (Scale.legal_sub.map (lf.map (HMeasure.legal_ival.map u))).app (lg.map (HMeasure.legal_ival.map u)))
  refine ⟨ival k,HFinset.mem_pred.mp (ival_mem k),?_⟩
  unfold mean
  rw [←sub_div,div_le_iff₀ M.pos]
  have lw: Legal M.w:= M.legal
  have a:Legal (fun p=>M.w p*f p):=legal_fun fun _ _ u=>(Scale.legal_mul.map (lw.map u)).app (lf.map u)
  have b:Legal (fun p=>M.w p*g p):=legal_fun fun _ _ u=>(Scale.legal_mul.map (lw.map u)).app (lg.map u)
  rw [←Scale.sumOn_sub _ a b,←Scale.sumOn_mul _ _ lw]
  refine Scale.sumOn_mono _ (legal_fun fun _ _ u=>(Scale.legal_sub.map (a.map u)).app (b.map u))
    (legal_fun fun P _ u=>(Scale.legal_mul.map (legal_auto _ P)).app (lw.map u)) ?_
  intro p hp
  have n:= m (isub p (HFinset.mem_pred.mpr hp))
  rw [ival_isub] at n
  nlinarith only [mul_le_mul_of_nonneg_left n (M.nn p)]
lemma mean_mono (lf: Legal f) (lg: Legal g) {c: G.R}
    (h: ∀ p ∈ M.K,AlmostLE 2 (f p) (g p+c)) :
    AlmostLE 2 (M.mean f) (M.mean g+c) := by
  obtain ⟨p,hp,i⟩ := M.witness lf lg
  exact almost_shift (h p hp) (AlmostLE.of_le i) (by ring)
structure Loss (f: HPrime → G.R) : Prop where
  legal: Legal f
  nn: ∀ p ∈ M.K,AlmostLE 2 (0) (f p)
  upper: AlmostLE 2 (M.mean f) (0)
lemma zero: M.Loss (fun _ =>0) :=
  ⟨legal_fun fun P _ _=>legal_auto _ P,fun _ _ =>.refl _,by rw [mean_const];exact .refl _⟩
lemma upper (lf: Legal f)
    (h: ∀ e: G.R,0< e → Grow 2 (1) (e) → Grow 2 (e) (1) →
      ∃ g,Legal g ∧ AlmostLE 2 (M.mean g) (0) ∧ ∀ p ∈ M.K,AlmostLE 2 (f p) (g p+e)) :
    AlmostLE 2 (M.mean f) (0) := by
  by_contra k
  have o:0<M.mean f:=lt_of_not_ge fun q=>k (.of_le q)
  have r:Grow 2 1 (M.mean f):=by simpa [AlmostLE,Much,max_eq_left o.le] using k
  let e:=min 1 (M.mean f/2)
  have s:0<e:=lt_min one_pos (half_pos o)
  have w:Grow 2 1 e:=by
    unfold e
    rcases le_total 1 (M.mean f/2) with v|v
    · rw [min_eq_left v];exact .refl _
    rw [min_eq_right v]
    apply r.trans
    have q:Grow (2:G.R) 2 1:=Grow.base_of_le le_rfl
    simpa only [one_mul,show 2*(M.mean f/2)=M.mean f by ring] using q.mul (Grow.refl (M.mean f/2))
  obtain ⟨g,lg,l,u⟩:=h e s w (Grow.of_abs_le (by rw [abs_of_pos s,abs_one];exact min_le_left ..))
  have t:AlmostLE 2 (M.mean f) e:=(M.mean_mono lf lg u).trans (by simpa using l.add (AlmostLE.refl e))
  apply t
  apply w.trans
  apply Grow.of_abs_le
  rw [abs_of_pos s,abs_of_nonneg (le_max_right ..)]
  exact le_max_of_le_left (by unfold e;linarith only [min_le_right (1:G.R) (M.mean f/2)])
def typical: Filter HPrime where
  sets:= {s | ∃ f,M.Loss f ∧ (∀ p ∈ M.K,Much 2 (f p) (1) → p ∈ s)}
  univ_sets:= ⟨_,M.zero,by simp⟩
  sets_of_superset:= by
    rintro _ _ ⟨f,l,h⟩ k
    exact ⟨f,l,fun p hp n =>k (h p hp n)⟩
  inter_sets:= by
    rintro _ _ ⟨f,i,h⟩ ⟨g,j,k⟩
    have lf: Legal f:= i.legal
    have lg: Legal g:= j.legal
    refine ⟨fun p =>f p+g p,
      ⟨legal_fun fun _ _ u=>(Scale.legal_add.map (lf.map u)).app (lg.map u),
        fun p hp=>by simpa using (i.nn p hp).add (j.nn p hp),?_⟩,?_⟩
    · rw [M.mean_add lf lg];simpa using i.upper.add j.upper
    · intro p hp n
      have a:= i.nn p hp
      have b:= j.nn p hp
      have t:AlmostEq 2 (f p+g p) 0:=by simpa [AlmostEq] using n
      have u:=AlmostEq.le t
      have v:AlmostEq 2 (f p) 0:=AlmostLE.antisymm (almost_shift u b (by ring)) a
      have w:AlmostEq 2 (g p) 0:=AlmostLE.antisymm (almost_shift u a (by ring)) b
      exact ⟨h p hp (by simpa [AlmostEq] using v),k p hp (by simpa [AlmostEq] using w)⟩
lemma support: ∀ᶠ p in M.typical,p ∈ M.K :=
  ⟨_,M.zero,fun _ hp _ =>hp⟩
instance: M.typical.NeBot:= by
  rw [← frequently_true_iff_neBot]
  rintro ⟨f,l,h⟩
  obtain ⟨p,hp,i⟩ := M.witness M.zero.legal l.legal
  rw [mean_const] at i
  have u:AlmostEq 2 (f p) 0:=AlmostLE.antisymm
    (almost_shift l.upper (AlmostLE.of_le i) (by ring)) (l.nn p hp)
  exact h p hp (by simpa [AlmostEq] using u) trivial
lemma Loss.thin {M: Meter G} (l: M.Loss f) : ∀ᶠ p in M.typical,Much 2 (f p) (1) :=
  ⟨_,l,fun _ _ n =>n⟩
end Meter
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Ink.Waiver
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace HX.Obj.Flag
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {V: C.Obj}
def tangent (F: V.Flag) (U: V.Sub) : G.R :=
  (2*U.dim - F.moment U)/4
theorem legal_tangent: Legal (@tangent G _ C) := 
  legal_fun fun _ _ x=>plot_fun fun _ r _ f=>plot_fun fun P s _ u=>by
    have z:=(x.reindex r).reindex s
    exact (Scale.legal_div_const 4).map ((Scale.legal_sub.map
      ((Scale.legal_mul.map (legal_auto 2 P)).app ((Sub.legal_dim.map z).app u))).app
      (((legal_moment.map z).app (f.reindex s)).app u))
@[simp] theorem tangent_bot (F: V.Flag) : F.tangent ⊥ = 0:= by simp [tangent]
theorem box.tangent {F: V.Flag} (b: F.box 2) {U L} (h: U≤ L) :
    F.tangent U≤ F.tangent L ∧ F.tangent L - F.tangent U≤ L.dim - U.dim:= by
  have m:= b.moment_slope h (by simpa [one_add_one_eq_two] using G.mod_one.add G.mod_one)
  rw [show G.res 2=2 by simp] at m
  unfold Flag.tangent; constructor <;> linarith [abs_le.mp m]
theorem box.tangent_leak {F: V.Flag} (b: F.box 2) (U L) :
    F.tangent U - F.tangent L≤ U.leak L:= by
  unfold Sub.leak
  nlinarith [b.tangent (inf_le_left (a:= U) (b:= L)),
    b.tangent (inf_le_right (a:= U) (b:= L))]
theorem tangent_submod (F: V.Flag) (U L) :
    F.tangent (U ⊓ L)+F.tangent (U ⊔ L)≤ F.tangent U+F.tangent L:= by
  unfold tangent
  linarith [F.supermodular_moment U L,U.dim_inf_add_sup L]
end HX.Obj.Flag
namespace Square.Curve.Bundle
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
  {X: C.Obj} {X' : HPrime → H.Obj} (a: W.Bundle X X')
  [W.Sound]
private theorem tangent_refund {p} (hp: p ∈ t.primes) {Y: H.Obj} (q: Hom (X' p) Y)
    {F: Y.Flag} (b: F.box 2) (U V) :
    let m Z:= q.image (a.red p Z)
    F.tangent (m (U ⊓ V))+F.tangent (m (U ⊔ V)) - (F.tangent (m U)+F.tangent (m V))
      ≤ a.refund a (Hom.id X) U V p:= by
  intro m
  have mono: Monotone m:= fun _ _ h =>q.image_mono (a.red_mono hp h)
  have i: m (U ⊓ V)≤ m U ⊓ m V:= le_inf (mono inf_le_left) (mono inf_le_right)
  have r: (m (U ⊔ V)).leak (m U ⊔ m V)≤ a.refund a (Hom.id X) U V p:= by
    have f: (Hom.id X).image U=U:= by apply Sub.ext;intro x; simp [Hom.mem_image]
    have g: (Hom.id _).image (a.red p U)=a.red p U:= by apply Sub.ext;intro x; simp [Hom.mem_image]
    unfold m
    rw [←q.image_sup,(a.arrow_id.spec hp).refund_eq]
    simp only [Hom.pass,f,g]
    exact q.leak_image_le _ _
  nlinarith [(b.tangent i).1,b.tangent_leak (m (U ⊔ V)) (m U ⊔ m V),F.tangent_submod (m U) (m V)]
set_option maxHeartbeats 750000 in
theorem tangent_waiver {Y: HPrime → H.Obj}
    (K: HFinset hPrimes) [G.Light K] (hk: K ⊆ t.pays)
    (q: ∀ p,Hom (X' p) (Y p))
    (view: ∀ p,X.Flag → (Y p).Flag)
    (cuts: ∀ p ∈ K,∀ B r,(view p B).cut r=(q p).image (a.red p (B.cut r)))
    (zero: ∀ p ∈ K,view p 0=0)
    (F: ∀ p,(Y p).Flag) (b: ∀ p ∈ K,(F p).box 2)
    (ly: Legal Y:= by assumption) (lq: Legal q:= by assumption)
    (lv: Legal view:= by assumption) (lf: Legal F:= by assumption) :
    ∃ φ,a.Waives φ ∧ ∀ B,B.lift φ =
      Scale.sumOn K (fun p =>(2*(view p B).tr - (view p B).pair (F p))/4) := by
  have lx: Legal X' := a.legal_hot
  let w (p) (U) := (F p).tangent ((q p).image (a.red p U))
  have lw:Legal w:=by
    refine legal_fun fun _ _ u=>plot_fun fun P r _ v=>?_
    have i:=u.reindex r
    have x:=lx.map i
    have y:=ly.map i
    have z:=((((legal_red.map (legal_auto X P)).app (lx P)).app (legal_auto a P)).app i).app v
    exact ((Flag.legal_tangent.map y).app (lf.map i)).app
      ((((Hom.legal_image.map x).app y).app (lq.map i)).app z)
  have lu (U):Legal (fun p=>w p U):=legal_fun fun P _ u=>(lw.map u).app (legal_auto U P)
  let φ (U) := Scale.sumOn K (fun p =>w p U)
  have hp {p} (h: p ∈ K) : p ∈ t.primes:= t.only (hk h)
  have z: φ ⊥ = 0:= by
    trans Scale.sumOn K (fun _=>(0:G.R))
    · refine Scale.sumOn_congr K (lu _) (legal_fun fun P _ _=>legal_auto _ P) ?_
      intro p h
      simp [w,a.red_bot (hp h)]
    simp [Scale.sumOn_const]
  have: t.r.Light K:= Scale.light_of_subset hk
  have card:= t.r.light_mod K
  have lip (U V) : φ U - φ V≤ G.res (HFinset.card K)*(G.res t.bar*U.leak V) := by
    unfold φ
    rw [←Scale.sumOn_const K]
    rw [←Scale.sumOn_sub K (lu U) (lu V)]
    refine Scale.sumOn_mono K (legal_fun fun _ _ u=>(Scale.legal_sub.map ((lu U).map u)).app ((lu V).map u))
      (legal_fun fun P _ _=>legal_auto _ P) ?_
    intro p h
    exact ((b p h).tangent_leak _ _).trans (((q p).leak_image_le _ _).trans (a.red_leak (hp h) U V))
  have e:=t.gaps.2.1.le.trans t.gaps.2.2.le
  have cm:=B35.resMod e card
  have bm:=B35.resMod e t.bar_bounds.2
  haveI:=Scale.count_slim G K
  have lp:Legal φ:=legal_fun fun P _ u=>plot_reval (legal_auto hPrimes P) (legal_auto (HMeasure.count K) P)
    (plot_fun fun _ r _ i=>(lw.map i).app (u.reindex r))
  refine ⟨φ,⟨lp,?_,?_,?_,?_⟩,?_⟩
  · have:= W.fertile
    have:= W.warm
    intro I x h
    let D:=ISub (HFinset.pred K)
    haveI:G.Small D:=G.light_small K
    haveI:=Scale.Small.testable G D
    have eq (U:X.Sub):Scale.sum (fun p:D=>w (ival p) U)=φ U:=
      Scale.sum_subtype (G:=G) (f:=fun p=>w p U) (p:=HFinset.pred K) (s:=K) (fun _=>HFinset.mem_pred) (lu U)
    refine Penalty.congr (f:=fun i=>Scale.sum (fun p:D=>w (ival p) (x i))) ?_ (fun i=>eq (x i))
    refine RichRules.sum_penalty (D:=fun _:I=>D) (f:=fun i p=>w (ival p) (x i)) (isInternal_const I D) ?_
    intro J r hr k hk
    have d:IsInternal (fun i=>k i):=hk.internal
    have o:=HMeasure.legal_ival (p:=HFinset.pred K)
    have p:=o.petit.pull k d
    have u:=(show Legal (fun p:D=>X' (ival p)) from legal_fun fun _ _ i=>lx.map (o.map i)).petit.pull k d
    have v:=(show Legal (fun p:D=>Y (ival p)) from legal_fun fun _ _ i=>ly.map (o.map i)).petit.pull k d
    have y:=rich_red (a:=fun _:J=>a) ⟨legal_fun fun P _ _=>legal_auto _ P,Knotted.const X⟩
      ⟨legal_fun fun P _ _=>lx P,Knotted.const X'⟩
      ⟨legal_fun fun P _ _=>legal_auto _ P,Knotted.const a⟩ p (h.pull r hr)
    have c:=Hom.rich_image u v (hu:=y) (Sub.rich_petit (Sub.petitProdObj u v)
      ((show Legal (fun p:D=>(q (ival p)).graph) from legal_fun fun _ _ i=>
        ((Hom.legal_graph.map (lx.map (o.map i))).app (ly.map (o.map i))).app (lq.map (o.map i))).petit.pull k d))
    exact (RichRules.div_twoway (g:=fun _=>(4:G.R)) (Global.const _) (((Sub.twoway_dim v c).mul_left (Global.const 2)).sub
      (Flag.twoway_moment (Flag.rich_petit v ((show Legal (fun p:D=>F (ival p)) from legal_fun fun _ _ i=>lf.map (o.map i)).petit.pull k d)) c))).penalty
  · intro U
    apply Scale.Mod.of_between (cm.mul (bm.mul (a.mod_sub_dim U)))
    · change 0≤φ U;simpa [z] using lip ⊥ U
    · change φ U≤G.res (HFinset.card K)*(G.res t.bar*U.dim);simpa [z] using lip U ⊥
  · intro U V d
    have b:0≤G.res t.bar:=by
      rw [←G.res_zero,Scale.res_le_iff G.mod_zero (t.bar_bounds.2.mono e)]
      exact AlmostLE.of_le t.bar_bounds.1.le
    have c:0≤G.res (HFinset.card K):=by
      simpa [Scale.sumOn_const] using Scale.sumOn_nonneg K
        (show Legal (fun _:HPrime=>(1:G.R)) from legal_fun fun P _ _=>legal_auto _ P) (fun _ _=>one_pos.le)
    have m (A B:X.Sub):φ A-φ B≤G.res (HFinset.card K)*(G.res t.bar*A.delta B):=
      (lip A B).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.leak_le_delta B) b) c)
    have o:=m V U
    rw [Sub.delta_comm] at o
    have y:=Scale.R.val_le.mpr (abs_le.mpr ⟨by linarith only [o],m U V⟩)
    rw [Scale.R.val_abs,Scale.R.val_mul,Scale.R.val_mul] at y
    apply Grow.trans_much _ ((d.mul_mod bm).mul_mod cm)
    apply Grow.of_abs_le
    rw [mul_comm _ (G.res (HFinset.card K)).val,mul_comm (U.delta V).val]
    exact y.trans (le_abs_self _)
  · intro U V
    unfold rebate
    refine le_trans ?_ (Scale.sumOn_le_of_subset (f:= a.refund a (Hom.id X) U V)
      (a.legal_refund_p _ _ _ _) hk (fun _ _ _ =>refund_nonneg ..))
    unfold φ
    have j (U V):Legal (fun p=>w p U+w p V):=
      legal_fun fun _ _ u=>(Scale.legal_add.map ((lu U).map u)).app ((lu V).map u)
    rw [←Scale.sumOn_add K (lu _) (lu _),←Scale.sumOn_add K (lu _) (lu _),←Scale.sumOn_sub K (j _ _) (j _ _)]
    refine Scale.sumOn_mono K (legal_fun fun _ _ u=>(Scale.legal_sub.map ((j _ _).map u)).app ((j _ _).map u))
      (a.legal_refund_p _ _ _ _) ?_
    intro p h
    exact a.tangent_refund (hp h) (q p) (b p h) U V
  · intro B
    trans Scale.sumOn K (fun p =>B.lift (w p))
    · exact B.lift_mix (HMeasure.count K) w lw
    refine Scale.sumOn_congr K (legal_fun fun P _ i=>((Flag.legal_lift.map (legal_auto X P)).app
      (legal_auto B P)).app (lw.map i)) (legal_fun fun P _ i=>?_) ?_
    · have y:=ly.map i
      have v:=(lv.map i).app (legal_auto B P)
      exact (Scale.legal_div_const 4).map ((Scale.legal_sub.map ((Scale.legal_mul.map (legal_auto 2 P)).app
        ((Flag.legal_tr.map y).app v))).app (((Flag.legal_pair.map y).app v).app (lf.map i)))
    intro p h
    rw [Flag.pair,Flag.lift_layer B _ (lw.app (legal_all p)),Flag.tr_layer,
      Flag.lift_layer _ _ (Flag.legal_moment_at _),←Piece.integral_smul,←Piece.integral_sub,←Piece.integral_div]
    apply congrArg Piece.integral;apply Piece.ext;intro r
    simp only [Piece.div_val,Piece.sub_val,Piece.smul_val,Flag.density_val,w,Flag.tangent]
    rw [←cuts p h,←cuts p h,zero p h]
    ring
end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Score
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous
open EC
def Sparse (b: (fixed ℝ)) := 0< b ∧ b≤(gS.v)⁻¹ ∧ gS.Mod b⁻¹
def Audible (G: Scale) (b: (fixed ℝ)) : Prop :=
  G=topS ∨ (G=gS ∧ Sparse b)
theorem topAudible (b) : Audible topS b:= .inl rfl
theorem Sparse.audible {b} (h: Sparse b) : Audible gS b:= .inr ⟨rfl,h⟩
theorem Audible.le {G b} (h: Audible G b) : gS≤ G:= by
  rcases h with rfl|⟨rfl,_⟩;exact QS_strictMono.monotone (by decide);exact le_rfl
structure Score (E: Env) where
  raw: (fixed ℝ) → HMeasure (Note E)
  legal_to: Legal raw
  hears: ∀ {G b},Audible G b → G.ModMass (raw b)
  short: ∀ b,gS.Light (HMeasure.supp (raw b))
instance {E: Env} (s: Score E) (b: (fixed ℝ)) : gS.Light (HMeasure.supp (s.raw b)) := s.short b
namespace Score
variable {E: Env}
instance: Law (Score E) ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull raw
instance:AllLegal (Score E):=⟨fun s=>show Legal s.raw from s.legal_to⟩
theorem legal_raw: Legal (@raw E) := legal_fun fun _ _ h =>h
theorem legal_mk: Legal (@mk E) := by
  exact legal_fun fun _ _ f=>plot_fun fun _ r _ _=>plot_fun fun _ s _ _=>plot_fun fun _ t _ _=>
    ((f.reindex r).reindex s).reindex t
variable {G: Scale} {b: (fixed ℝ)}
def atBand (s: Score E) (a: Audible G b) : Mix G (Note E) :=
  ⟨s.raw b,(s.hears a).bound,⟨(s.short b).bound.mono a.le⟩⟩
abbrev dense (s: Score E) := s.atBand (topAudible 0)
abbrev sparse (s: Score E) (h: Sparse b) := s.atBand h.audible
theorem legal_atBand: Legal (fun (b: (fixed ℝ)) (s: Score E) (a: Audible G b) =>s.atBand a) := by
  exact legal_fun fun _ _ b=>plot_fun fun _ r _ s=>plot_fun fun _ t _ _=>
    ((legal_raw.map s).app (b.reindex r)).reindex t
theorem legal_dense: Legal (@dense E) := legal_fun fun P _ s=>(legal_raw.map s).app (legal_auto 0 P)
theorem legal_sparse: Legal (fun (b: (fixed ℝ)) (s: Score E) (h: Sparse b) =>s.sparse h) := by
  exact legal_fun fun _ _ b=>plot_fun fun _ r _ s=>plot_fun fun _ t _ _=>
    ((legal_raw.map s).app (b.reindex r)).reindex t
private lemma plus12:Legal (· + · : HMeasure (Note E)→_→_):=by
  refine legal_fun fun _ _ x=>plot_fun fun P r _ y=>?_
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto (Note E) P)) (x.reindex r)) y)
private lemma sc12:Legal (HMeasure.scale (I:=Note E)):=by
  refine legal_fun fun _ _ x=>plot_fun fun P r _ y=>?_
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto (Note E) P)) (x.reindex r)) y)
instance: Zero (Score E) :=
  ⟨⟨fun _ =>0,legal_fun fun P _ _=>legal_auto _ P,fun {G _} _ =>⟨(0: Mix G (Note E)).modest⟩,fun _ =>inferInstance⟩⟩
instance: Add (Score E) :=
  ⟨fun s t =>⟨fun b =>s.raw b+t.raw b,legal_fun fun _ _ u=>(plus12.map (s.legal_to.map u)).app (t.legal_to.map u),fun a =>
    ⟨(s.atBand a+t.atBand a).modest⟩,fun _ =>inferInstance⟩⟩
theorem legal_add: Legal (· + · : Score E → _ → _) := by
  exact legal_fun fun _ _ s=>plot_fun fun _ r _ t=>plot_fun fun _ w _ b=>
    (plus12.map (((legal_raw.map s).reindex r).reindex w |>.app b)).app (((legal_raw.map t).reindex w).app b)
def pedal (c: (fixed ℝ) → (fixed ℝ)) (s: Score E) (lc: Legal c)
    (mc: ∀ {G b},Audible G b → G.Mod (c b)) : Score E :=
  ⟨fun b =>HMeasure.scale (c b) (s.raw b),legal_fun fun _ _ u=>(sc12.map (lc.map u)).app (s.legal_to.map u),fun a =>
    ⟨((s.atBand a).scale _ (mc a)).modest⟩,fun _ =>inferInstance⟩
def scale (c: (fixed ℝ)) (s: Score E) (mc: gS.Mod c:= by solve_by_elim [Scale.mod_one,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.pow]) : Score E :=
  s.pedal (fun _ =>c) (legal_fun fun P _ _=>legal_auto _ P) (fun a =>mc.mono a.le)
def atom (i: Note E) : Score E :=
  ⟨fun _ =>HMeasure.dirac i,legal_fun fun P _ _=>legal_auto _ P,fun _ =>inferInstance,fun _ =>inferInstance⟩
theorem legal_pedal: Legal (@pedal E) := by
  exact legal_fun fun _ _ c=>plot_fun fun _ r _ x=>plot_fun fun _ s _ _=>plot_fun fun _ t _ _=>
    plot_fun fun _ u _ b=>(sc12.map (((((c.reindex r).reindex s).reindex t).reindex u).app b)).app
      (((((legal_raw.map x).reindex s).reindex t).reindex u).app b)
theorem legal_scale: Legal (@scale E) := by
  exact legal_fun fun _ _ c=>plot_fun fun _ r _ x=>plot_fun fun _ s _ _=>plot_fun fun _ t _ b=>
    (sc12.map (((c.reindex r).reindex s).reindex t)).app ((((legal_raw.map x).reindex s).reindex t).app b)
theorem legal_atom: Legal (@atom E) := by
  exact legal_fun fun _ _ x=>plot_fun fun P r _ _=>
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto (Note E) P)) (x.reindex r))
@[simp] theorem atBand_zero (a: Audible G b) : atBand (0: Score E) a=0:= rfl
theorem atBand_add (a: Audible G b) (s t: Score E) :
    (s+t).atBand a=s.atBand a+t.atBand a:= rfl
theorem atBand_scale (a: Audible G b) (c) (s: Score E) (mc) :
    (s.scale c mc).atBand a=(s.atBand a).scale c (mc.mono a.le) := rfl
theorem atBand_pedal (a: Audible G b) (c) (s: Score E) (lc mc) :
    (s.pedal c lc mc).atBand a=(s.atBand a).scale (c b) (mc a) := rfl
theorem atBand_atom (a: Audible G b) (i: Note E) :
    (atom i).atBand a=Mix.atom i:= rfl
variable {I: Obj.{0}} [gS.Small I]
private lemma sm12 [HFinite I]:Legal (HMeasure.sum (J:=I) (I:=Note E)):=by
  haveI:=Scale.Small.testable gS I
  refine legal_fun fun P _ h=>?_
  have x:=plot_opack (legal_auto I P) (legal_auto (HMeasure (Note E)) P) h
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty P)
    (legal_auto I P)) (legal_auto (Note E) P)) (legal_auto (HMeasure.count (HFinset.univ I)) P)) x)
def sum (s: I → Score E) (h: Legal s:= by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) : Score E :=
  letI:= gS.small_hFinite I
  ⟨fun b =>HMeasure.sum (fun i =>(s i).raw b),legal_fun fun _ _ b=>sm12.map (plot_fun fun _ r _ u=>(legal_raw.map (h.map u)).app (b.reindex r)),fun a =>
    letI:= (inferInstance: gS.Small I).mono a.le
    ⟨(Mix.sum (fun i =>(s i).atBand a) (legal_fun fun P _ u=>(legal_raw.map (h.map u)).app (legal_auto _ P))).modest⟩,fun _ =>HMeasure.light_sum (legal_fun fun P _ u=>(legal_raw.map (h.map u)).app (legal_auto _ P))⟩
theorem legal_sum: Legal (fun (s: I → Score E) h =>sum s h) := by
  haveI:=gS.small_hFinite I
  exact legal_fun fun _ _ x=>plot_fun fun _ r _ _=>plot_fun fun _ t _ b=>
    sm12.map (plot_fun fun _ w _ u=>(legal_raw.map ((((x.reindex r).reindex t).reindex w).app u)).app (b.reindex w))
theorem atBand_sum [G.Small I] (a: Audible G b) (s: I → Score E) (h) :
    (sum s h).atBand a=Mix.sum (fun i =>(s i).atBand a) (legal_fun fun P _ u=>(legal_raw.map (h.map u)).app (legal_auto _ P)) := rfl
end Score
scoped instance:gS.Small Col:=⟨inferInstance,Scale.Mod.of_between
  (Scale.Mod.mono (QS_cmp 501).2 (QS_strictMono.monotone (by decide))) (trop_hnatCast _) col_card_bound.le⟩
scoped instance:topS.Small Col:=(inferInstance:gS.Small Col).mono (topAudible 0).le
scoped instance:gS.Small Check:=Scale.small_hFin
  ((Grow.of_abs_le (Much.abs_lt tiltLen_bound.2).le).trans
    (Scale.Mod.mono (QS_cmp 0).2 (QS_strictMono.monotone (by decide))))
scoped instance:topS.Small Check:=(inferInstance:gS.Small Check).mono (topAudible 0).le
scoped instance (E:Env):topS.Small (Rung E):=(inferInstance:gS.Small (Rung E)).mono (topAudible 0).le
end OAI.NumberTheory.RankCircuits.Harp
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Fee.Mix
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Mix
open Arena Tally HMeasure RichMeta Classical
variable {G: Scale} {A: Arena G} {V: A.Obj} {I: NSA.Obj.{0}}
private lemma sup12 {J:NSA.Obj.{3}} {m:J→Mix G I} {y:J→I} (e:Petit m) (k:IsInternal y)
    (h:∀i,y i∈HFinset.pred (m i).supp):Petit y:=by
  let p i:=HFinset.pred (m i).supp
  have b:Petit p:=⟨legal_fun fun P _ t=>plot_pred (legal_auto I P) (legal_supp.map (e.legal.map t)),
    e.small.mp fun _ _ l=>by unfold p;rw [eq_of_heq l]⟩
  have c:Boxed (fun i=>isub (y i) (h i)):=by
    apply boxed_read
    apply internal_assumeProof
    exact internal_push _ _ (internal_push _ _ (internal_push _ _ (isInternal_const _ _)
      (isInternal_const _ _).boxed) b.internal.boxed) k.boxed
  haveI:∀i,Testable (ISub (p i)):=fun i=>Scale.Small.testable G _
  have d:=c.knotted (b.small.mp fun _ _ l=>heq_of_eq (congrArg ISub (eq_of_heq l)))
  refine ⟨k.legal,(b.small.and d).mp fun i j z=>?_⟩
  have w {p q:IPred I} {x:ISub p} {y:ISub q} (a:HEq p q) (b:HEq x y):ival x=ival y:=by
    cases eq_of_heq a;rw [eq_of_heq b]
  exact heq_of_eq (by simpa only [ival_isub] using w z.1 z.2)
set_option maxHeartbeats 850000 in
private lemma pl12 {J:NSA.Obj.{3}} {m:J→Mix G I} {f:J→I→Loss V} {x:J→V.Pt}
    (b:Petit m) (c:Petit f) (d:Richly x):
    Penalty (fun j=>reval (m j).raw (fun i=>f j i (x j))):=by
  let p j:=HFinset.pred (m j).supp
  let g j i:=if i∈p j then f j i (x j) else (0:G.R)
  have a:Petit (fun j=>(m j).raw):=⟨legal_fun fun _ _ t=>legal_raw.map (b.legal.map t),
    b.small.mp fun _ _ l=>by rw [eq_of_heq l]⟩
  have l:Petit p:=⟨legal_fun fun P _ t=>plot_pred (legal_auto I P) (legal_supp.map (b.legal.map t)),
    b.small.mp fun _ _ v=>by unfold p;rw [eq_of_heq v]⟩
  have t:Penalty (fun j=>reval (m j).raw (g j)):=by
    refine RichRules.reval_penalty (D:=fun _:J=>I) (f:=g) (isInternal_const J I) a.internal.boxed ?_
    intro K r e y v
    have q:IsPredicate (fun i=>y i∈p (r i)):=by
      apply predicate_truth
      apply Boxed.internal
      apply boxed_read
      exact internal_push _ _ (internal_push _ _ (internal_push _ _ (internal_push _ _
        (isInternal_const _ _) (isInternal_const _ _).boxed) (isInternal_const _ _).boxed)
        (l.internal.comp e).boxed) v
    obtain ⟨s,h⟩:=q
    apply Penalty.split s
    · have u:=e.comp (sub_val_internal (q:=s))
      have z:=sup12 (b.pull _ u) (v.internal.comp sub_val_internal) (fun i=>(h _).mpr (ival_mem i))
      have w:=c.pull _ u
      have o:Petit (fun i:ISub s=>f (r (ival i)) (y (ival i))):=
        ⟨legal_fun fun _ _ t=>(w.legal.map t).app (z.legal.map t),
          (w.small.and z.small).mp fun _ _ i=>by rw [eq_of_heq i.1,eq_of_heq i.2]⟩
      exact (Loss.penalty_toFun (v:=fun _=>V) ⟨legalK _,Knotted.const _⟩ o (d.pull _ u)).congr
        fun i=>(if_pos ((h _).mpr (ival_mem i))).symm
    · exact (TwoWay.const (0:G.R)).penalty.congr fun i=>(if_neg (mt (h _).mp (mem_other.mp (ival_mem i)))).symm
  refine t.congr fun j=>reval_congr _ ?_ (Loss.sumL (c.legal.app (legal_all j)) _) ?_
  · exact legal_fun fun P _ u=>plot_ite (legal_truth.map ((legal_ieval_const (p j)).map u))
      ((Loss.sumL (c.legal.app (legal_all j)) (x j)).map u) (legal_auto _ P)
  · exact fun i hi=>if_pos (HFinset.mem_pred.mpr hi)
def loss (μ: Mix G I) (f: I → Loss V) (h: Legal f) : Loss V where
  toFun X:= reval μ.raw (fun i =>f i X)
  legal_to:=legal_fun fun P _ u=>(legal_eval.map (legal_auto μ P)).app
    (plot_fun fun Q r _ i=>((Loss.legal_toFun.map (legal_auto V Q)).app (h.map i)).app (u.reindex r))
  penalty:=fun _ _ d=>pl12 (m:=fun _=>μ) (f:=fun _=>f) ⟨legalK _,Knotted.const _⟩
    ⟨legal_fun fun P _ _=>h P,Knotted.const _⟩ d
  convex:=by
    intro X Y t p q
    have m:=legal_bin Scale.legal_mul (legalK (1-t)) (Loss.sumL h X)
    have n:=legal_bin Scale.legal_mul (legalK t) (Loss.sumL h Y)
    rw [←reval_mul _ _ (Loss.sumL h X),←reval_mul _ _ (Loss.sumL h Y),←reval_add _ m n]
    exact reval_mono _ (Loss.sumL h _) (legal_bin Scale.legal_add m n) fun i=>(f i).convex X Y p q
  shift:= fun X a =>by simp
  sort:=fun X Y=>by
    rw [←reval_add _ (Loss.sumL h _) (Loss.sumL h _),←reval_add _ (Loss.sumL h _) (Loss.sumL h _)]
    exact reval_mono _ (legal_bin Scale.legal_add (Loss.sumL h _) (Loss.sumL h _))
      (legal_bin Scale.legal_add (Loss.sumL h _) (Loss.sumL h _)) fun i=>(f i).sort X Y
  nonneg:=fun X=>reval_nonneg _ (Loss.sumL h X) fun i=>(f i).nonneg X
  zero:=by simp
theorem legal_loss: Legal (@loss _ A V I) := by
  refine legal_fun fun _ _ m=>plot_fun fun _ r _ f=>plot_fun fun _ s _ _=>?_
  have b:=(m.reindex r).reindex s
  have c:=f.reindex s
  apply Loss.plot
  · refine plot_fun fun _ t _ x=>(legal_eval.map (b.reindex t)).app ?_
    exact plot_fun fun P q _ i=>((Loss.legal_toFun.map (legal_auto V P)).app
      (((c.reindex t).reindex q).app i)).app (x.reindex q)
  · exact fun J u _ d=>pl12 ((plot_iff_legal.mp b).petit.pull _ (isInternal_arr u))
      ((plot_iff_legal.mp c).petit.pull _ (isInternal_arr u)) d
theorem loss_apply (μ: Mix G I) (f: I → Loss V) (h) (X) :
    μ.loss f h X=reval μ.raw (fun i =>f i X) := rfl
variable (f: I → Loss V) (h: Legal f)
theorem mute_loss (μ: Mix G I) {S: Set V.Aut} (mute: ∀ i ∈ μ.supp,Loss.Mute S (f i)) :
    Loss.Mute S (μ.loss f h) := by
  intro w X Y d
  simp only [loss_apply,Dynamo.Weights.E]
  have p (i:Dynamo.Pin) (r:G.R):Legal (fun j=>r*f j (X i)):=legal_bin Scale.legal_mul (legalK _) (Loss.sumL h _)
  rw [←reval_mul _ _ (Loss.sumL h _),←reval_mul _ _ (Loss.sumL h _),←reval_mul _ _ (Loss.sumL h _),
    ←reval_add _ (p _ _) (p _ _),←reval_add _ (legal_bin Scale.legal_add (p _ _) (p _ _)) (p _ _)]
  refine reval_mono_on _ (Loss.sumL h Y) (legal_bin Scale.legal_add (legal_bin Scale.legal_add (p _ _) (p _ _)) (p _ _)) ?_
  exact fun i hi =>mute i hi w X Y d
theorem loss_zero: loss 0 f h=0:= by
  apply Loss.ext;intro X; rw [loss_apply]
  exact zero_eval (Loss.sumL h X)
theorem loss_atom (i: I) : (atom i).loss f h=f i:= by
  apply Loss.ext;intro X; rw [loss_apply]
  exact atom_eval i (Loss.sumL h X)
theorem loss_add (μ ν: Mix G I) : (μ+ν).loss f h=μ.loss f h+ν.loss f h:= by
  apply Loss.ext;intro X; rw [loss_apply]
  exact add_eval μ ν (Loss.sumL h X)
theorem loss_scale (c) (μ: Mix G I) (mc) :
    (μ.scale c mc).loss f h=G.res c • μ.loss f h:= by
  apply Loss.ext;intro X; rw [loss_apply]
  exact scale_eval c μ mc (Loss.sumL h X)
theorem loss_sum {J: NSA.Obj.{0}} [G.Small J] (μ: J → Mix G I) (l) :
    (sum μ l).loss f h=Loss.rsum (fun j =>(μ j).loss f h) := by
  apply Loss.ext;intro X; rw [loss_apply,Loss.rsum_apply (legal_fun fun P _ i=>((legal_loss.map (l.map i)).app (h P)).app (plot_proof _))]
  exact sum_eval μ l (Loss.sumL h X)
end OAI.NumberTheory.RankCircuits.NSA.Mix
end
end
-- OAI.NumberTheory.RankCircuits.Harp.Charge
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous
open EC
open MatTrop

open Pin21
open Matrix Grid
private lemma pc12 {E:Env}:Legal (@probeNote E):=by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ k=>?_
  have u:=h.reindex r
  dsimp only [probeNote,Image.pick,Pin25.im,Pin25.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) u) k))
private lemma tc12 {E:Env}:Legal (@tiltNote E):=by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ k=>?_
  have u:=h.reindex r
  dsimp only [tiltNote,Image.pick,Pin25.im,Pin25.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) u) k))
private lemma pg12 (E:Env):Legal (peg E):=by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ k=>?_
  have u:=h.reindex r
  dsimp only [peg,Image.pick,Pin25.im,Pin25.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) u) k))
private lemma sg12 {E:Env}:Legal (fun (i:fixed ℕ) (u:Rod E)=>octave E i • u):=by
  refine legal_fun fun _ _ h=>plot_fun fun P r _ k=>?_
  have v:=Lift.plot_map₂ (· ^ · : ℕ→ℕ→ℕ) (legal_auto (radix E) P) (h.reindex r)
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) v) k))
private lemma rd12 (E:Env):Legal (Stencil.rod E):=by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ k=>?_
  have u:=h.reindex r
  have l:=legal_ifst.map k
  dsimp only [Stencil.rod,oneRow,Harp.recall,insertCord,Image.pick,Pin25.im,Pin25.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (legal_auto _ _) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) u) l))))
private lemma rtg12 (E:Env):Legal (fun r t s=>Stencil.rate s E r t):=by
  refine legal_fun fun _ _ h=>plot_fun fun _ r _ t=>plot_fun fun P q _ s=>?_
  have x:=(h.reindex r).reindex q
  have z:=legal_ifst.map (legal_isnd.map x)
  have c:=((legal_internal_eq.map (legal_auto (fixed Bool) P)).app z).app (legal_auto (std true) P)
  have d:Legal boost:=legal_fun fun I _ v=>plot_ite
    (((legal_internal_eq.map (legal_auto (fixed Bool) I)).app v).app (legal_auto (std true) I)) (legal_auto _ I) (legal_auto _ I)
  have a:Legal (depthRate E):=by
    refine legal_fun fun Q _ l=>?_
    apply plot_read;apply plot_push
    · exact (legal_all _).plot
    · apply PV.castN
      dsimp only [cutN,Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
      exact (plot_read _ _ _ (plot_push _ _ (legal_auto _ _) l))
  exact PV.mul (PV.div (PV.mul (PV.mul (PV.mul (legal_auto (master E) P)
    (a.map (legal_ifst.map x))) (d.map z)) (Lift.plot_map Real.exp (t.reindex q)))
    (legal_auto _ P)) (Lift.plot_map (fun x:ℝ=>x^2) (legal_isnd.map s))
set_option maxHeartbeats 380000 in
private lemma cl12:Legal colScale:=by
 refine legal_fun λ I t h=>?_
 apply plot_read (Σ x:(Σ _:(Σ _:(Σ _:Unit,Rack),ℝ),ℝ),x.1.1.2.Col)
   (λ _=>ℝ) (λ⟨⟨⟨⟨_,r⟩,w⟩,n⟩,c⟩=>Sum.elim (λ _=>1) (λ b=>Real.exp ((5*w+((b.1.val:ℝ)-1)-n)/2)) c) (A:=λ _=>fixed ℝ)
 apply plot_push (Σ _:(Σ _:(Σ _:Unit,Rack),ℝ),ℝ) (λ t=>t.1.1.2.Col) (A:=λ _=>Col) (x:=t)
 · exact legal_auto _ _
 · exact h
private lemma pair12 {I:Probe} {v:I→ Cols} {d:I→Hy ℝ} (h:Plot v) (k:Plot d):
    Plot (fun i=>Stencil.mk (v i) (d i)):=(legal_ipair.map h).app k
section
private lemma u01 {J:Probe} {Γ:Type*} {C:J→ Context Γ} {A:J→Obj}
   {b:Γ→Type*} (d:∀ i,Val (C i) (A i) b) (f:∀ x,b x)
   (he:Plot (fun i=>(C i).e)) :
   Plot (fun i=>(Image.pick (C:=C i) (I:=A i) ⟨b,d i⟩ f)):=
 plot_read Γ b f he
private lemma u02 {P:Probe} {Γ:Type*} {C:P→ Context Γ} {A:P→Obj}
   {b:Γ→Type*} {y:∀ i,A i} (d:∀ i,Val (C i) (A i) b) (f:∀ x,b x)
   (he:Plot (fun i=>(C i).e))
   (e:∀ i,Image.pick (C:=C i) (I:=A i) ⟨b,d i⟩ f=y i):Plot y:=
 (funext e) ▸ u01 d f he
private abbrev u03:=Σ x:(Σ x:(Σ _:Unit,Type),Fintype x.2),DecidableEq x.1.2
private abbrev u04 (I:Obj.{0}):Context (Σ _:Unit,Type):=ad start I ⟨_,constV⟩
private abbrev u05 (I:Obj.{0}) (j:HIdx I):Context (Σ x:(Σ _:Unit,Type),Fintype x.2):=
 ad (u04 I) (@idxFin I j) (HMatrix.finImage here)
private abbrev u06 (I:Obj.{0}) (j:HIdx I):Context u03:=
 ad (u05 I j) (@idxDec I j) (HMatrix.decImage here1)
private abbrev u17:=Σ x:u03,x.1.1.2
private abbrev u18 (I:Obj.{0}) [h:HIdx I] (i:I):Context u17:=ad (u06 I h) i ⟨_,here2⟩
private abbrev u19 {I:Obj.{0}} [HIdx I] {R:Type} (i:I) (b:Hy R):Context (Σ _:u17,R):=
 ad (u18 I i) b ⟨_,constV⟩
private abbrev u20 (R:Type) (x:Σ _:u17,R):=x.1.1.1.1.2→ R
private def u21 (R:Type) [Zero R]:∀ x,u20 R x:=by
 rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,i⟩,c⟩
 letI:Fintype I:=fiI
 letI:DecidableEq I:=deI
 exact Pi.single i c
variable {A:Obj.{0}} [HIdx A] {R:Type}
private lemma u22 (i:A) (b:Hy R):Val (u19 i b) (Arr A (fixed R)) (a:=fun _=>Type) (u20 R):=
 (HMatrix.vecImage R (C:=u19 i b) (prev (prev here2))).val
private lemma u23 [Zero R] (i:A) (b:Hy R):
    Image.pick (C:=u19 i b) (I:=Arr A (fixed R)) ⟨u20 R,u22 i b⟩ (u21 R)=hsingle i b:=rfl
private lemma u24 {J:Probe} {t:J→ A} (x:Plot t) (b:Hy R):Plot (fun j=>(u19 (t j) b).e):=
 plot_push u17 (fun _=>R) (A:=fun _=>fixed R) (x:=fun _=>b)
   (e:=fun j=>(u18 A (t j)).e)
   (plot_push u03 (fun s=>s.1.1.2) (A:=fun _=>A) (x:=t)
     (e:=fun _=>(u06 A inferInstance).e) (legal_auto _ _) x) (legal_auto b J)
set_option maxHeartbeats 220000 in
private lemma hs12 [Zero R] (b:Hy R):Legal (fun i:A=>hsingle i b):=by
 refine legal_fun fun J t x=>?_
 exact u02 (P:=J) (C:=fun j=>u19 (t j) b) (A:=fun _=>Arr A (fixed R))
   (b:=u20 R) (y:=fun j=>hsingle (t j) b) (fun j=>u22 (t j) b)
   (u21 R) (u24 x b) (fun j=>u23 (t j) b)
end
private lemma fl12:Legal hfloor:=
  legal_fun fun I _ x=>plot_read _ _ _ (plot_push _ _ (legal_auto empty I) x)
set_option maxHeartbeats 125000 in
private lemma ax12:Legal Stencil.axis:=by
  refine legal_fun fun P _ h=>?_
  exact pair12 (plot_opack (legal_auto Tile P) (legal_auto IntCol P)
    (plot_fun fun _ r _ _=>(hs12 (1:Hy ℤ)).map (h.reindex r))) (PV.inv (cl12.map h))
set_option maxHeartbeats 125000 in
private lemma mesh12:Legal Stencil.mesh:=by
  refine legal_fun fun P _ h=>?_
  refine pair12 (plot_opack (legal_auto Tile P) (legal_auto IntCol P)
    (plot_fun fun Q r _ x=>plot_opack (legal_auto Col Q) (legal_auto (fixed ℤ) Q)
      (plot_fun fun R t _ i=>?_))) (legal_auto S P)
  have u:=(((legal_ieval.map (legal_auto Tile Q)).app (legal_auto Vec Q)).app (h.reindex r)).app x
  have y:=(((legal_ieval.map (legal_auto Col R)).app (legal_auto (fixed ℝ) R)).app (u.reindex t)).app i
  exact fl12.map (PV.mul y (PV.mul (legal_auto S R) (cl12.map i)))
set_option maxHeartbeats 380000 in
private lemma ex12:Legal Stencil.extra:=by
  unfold Stencil.extra
  refine legal_fun fun P _ h=>mesh12.map (plot_opack (legal_auto Tile P) (legal_auto Vec P)
    (plot_fun fun Q r _ x=>?_))
  have y:=h.reindex r
  have v:=(legal_ieval_const reserve).map x
  dsimp only [hcol,Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) v) y))
private abbrev b5:=Σ x:(Σ _:Unit,Rack),GL x.2.Marker ℝ
private abbrev b6:=Σ x:b5,Matrix x.1.2.Marker x.1.2.Bit ℝ
private abbrev B26:=Σ x:b6,GL x.1.1.2.Bit ℝ
set_option maxHeartbeats 740000 in
private lemma b7{I:Probe}{a:I→HGL Marker ℝ}(ha:Plot a)
    (d:HMatrix Marker Bit ℝ)(c:HGL Bit ℝ):Plot (λ i=>blockGL (a i) d c):=by
 apply plot_read B26 (λ x=>GL x.1.1.1.2.Col ℝ)
   (λ⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩=>panels a d c) (A:=λ _=>HGL Col ℝ)
 apply plot_push b6 (λ x=>GL x.1.1.2.Bit ℝ) (A:=λ _=>HGL Bit ℝ) (x:=λ _=>c)
 · apply plot_push b5 (λ x=>Matrix x.1.2.Marker x.1.2.Bit ℝ) (A:=λ _=>HMatrix Marker Bit ℝ) (x:=λ _=>d)
   · apply plot_push (Σ _:Unit,Rack) (λ x=>GL x.2.Marker ℝ) (A:=λ _=>HGL Marker ℝ) (x:=a)
     · exact legal_auto _ _
     · exact ha
   · exact legal_auto d I
 · exact legal_auto c I
private lemma b8:Legal brace:=
 legal_fun λ I t ht=>b7 ((legal_ieval_const frame).map ht) 0 1
set_option maxHeartbeats 380000 in
private lemma ph12:Legal Stencil.physical:=by
  unfold Stencil.physical
  refine legal_fun fun P _ h=>mesh12.map (plot_opack (legal_auto Tile P) (legal_auto Vec P)
    (plot_fun fun Q r _ x=>?_))
  have y:=h.reindex r
  have v:=b8.map x
  dsimp only [Stencil.aim,hmvec,htrans,hm,Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
  exact (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) (plot_read _ _ _ (plot_push _ _ (legal_auto _ _) (plot_read _ _ _ (plot_push _ _ (legal_auto _ _) v))))) y))
set_option maxHeartbeats 380000 in
private lemma mk12:Legal (fun k=>hsingle (markCol k) (1:Hy ℝ)):=by
  refine legal_fun fun _ _ h=>?_
  apply (hs12 (1:Hy ℝ)).map
  dsimp only [markCol,Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ _) h)

open Classical
theorem volume_mod {E: Env} {q} (hq: (master E)⁻¹ ^ 2≤ q)
    {G b} (a: Audible G b) : G.Mod ((4*octaveTotal E q b)⁻¹) := by
  have d:= octaveTotal_lower E hq b
  have s:0< min (max b gravel) 1:=lt_min ((inv_pos.mpr (Q_pos _)).trans_le (le_max_right ..)) one_pos
  have c:Grow G.v 1 (min (max b gravel) 1):=by
    rcases le_total 1 (max b gravel) with h|h
    · rw [min_eq_right h];exact .refl _
    rw [min_eq_left h]
    rcases a with rfl|⟨rfl,u⟩
    · have x:topS.Mod (Q 1240000):=Scale.Mod.mono (QS_cmp 1240000).2 (QS_strictMono.monotone (by decide))
      have r:Grow topS.v 1 gravel:=by
        simpa [gravel,(Q_pos 1240000).ne'] using Grow.mul x (Grow.refl gravel)
      exact r.trans (Grow.of_abs_le (by rw [abs_of_pos (show 0< gravel from inv_pos.mpr (Q_pos _))];exact (le_max_right ..).trans (le_abs_self _)))
    · have r:Grow gS.v 1 b:=by simpa [u.1.ne'] using Grow.mul u.2.2 (Grow.refl b)
      exact r.trans (Grow.of_abs_le (by rw [abs_of_pos u.1];exact (le_max_left ..).trans (le_abs_self _)))
  have u:G.Mod (primeBase E):=(primeBase_size E).2.weaken
  have r:=c.trans ((Grow.of_abs_le (by rw [abs_of_pos s];exact d.trans (le_abs_self _)) |>.trans
    ((Grow.refl (g:=G.v) (octaveTotal E q b)).mul (u.pow 2))))
  apply Grow.inv_bounded
  rw [mul_one] at r
  apply r.trans
  apply Grow.of_abs_le
  rw [abs_mul,abs_of_pos (by norm_num : (0:Hy ℝ)<4)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
private lemma part12 (E:Env):Legal (fun (q b:Hy ℝ) (i:Rung E)=>EmitAt E q b (hval i)):=by
  refine legal_fun fun _ _ q=>plot_fun fun _ r _ b=>plot_fun fun P s _ i=>?_
  have l:=P743Read.indexLeg.map i
  have v:=PV.castN (Lift.plot_map₂ (· ^ · : ℕ→ℕ→ℕ) (legal_auto (radix E) P) l)
  have a:=PV.mul ((q.reindex r).reindex s) (Lift.plot_map (fun w:ℝ=>w^2) v)
  have t:=((legal_internal_eq.map (legal_auto (fixed ℕ) P)).app l).app (legal_auto (0:fixed ℕ) P)
  exact (legal_or.map t).app (legal_truth.map (Lift.plot_map₂ (· ≤ · : ℝ→ℝ→Prop) a
    (PV.lo (PV.hi (b.reindex s) (legal_auto gravel P)) (legal_auto 1 P))))
private lemma tot12 (E:Env):Legal (fun q b=>(4*octaveTotal E q b)⁻¹):=by
  haveI:=Scale.count_slim gS (HFinset.univ (Rung E))
  refine legal_fun fun _ _ q=>plot_fun fun P r _ b=>PV.inv (PV.mul (legal_auto 4 P) ?_)
  refine plot_heval (legal_auto (Rung E) P) (legal_auto (HMeasure.count (HFinset.univ (Rung E))) P)
    (plot_fun fun Q s _ i=>?_)
  have u:=(q.reindex r).reindex s
  have v:=PV.castN (Lift.plot_map₂ (· ^ · : ℕ→ℕ→ℕ) (legal_auto (radix E) Q) (P743Read.indexLeg.map i))
  exact plot_ite ((((part12 E).map u).app (b.reindex s)).app i)
    (PV.mul u (Lift.plot_map (fun x:ℝ=>x^2) v)) (legal_auto 0 Q)
private lemma qi12 (i):gS.Mod (Q i)⁻¹:=by
  apply Grow.inv_bounded;apply Grow.of_abs_le
  exact (Much.abs_lt (Q_large i).2).le
private lemma q12 {i:ℕ} (h:i≤1000000):gS.Mod (Q i):=Scale.Mod.mono (QS_cmp i).2 (QS_strictMono.monotone h)
private lemma mi12:gS.Mod m⁻¹:=by rw [m,←inv_pow];exact (qi12 _).pow _
variable {E: Env}
open Classical
def dual (u: Rod E) : Score E :=
  Score.atom (probeNote u (std false))+Score.atom (probeNote u (std true))
theorem legal_dual: Legal (@dual E) := 
  legal_fun fun P _ x=>(Score.legal_add.map (Score.legal_atom.map ((pc12.map x).app
    (legal_auto (std false) P)))).app (Score.legal_atom.map ((pc12.map x).app (legal_auto (std true) P)))
private lemma choose12 (E:Env):Legal (fun q (i:Rung E) b=>if EmitAt E q b (hval i) then (1:Hy ℝ) else 0):=
  legal_fun fun _ _ q=>plot_fun fun _ r _ i=>plot_fun fun P s _ b=>
    plot_ite (((((part12 E).map ((q.reindex r).reindex s)).app b).app (i.reindex s)))
      (legal_auto _ P) (legal_auto _ P)
def partChord (u: Rod E) (q: (fixed ℝ)) (i: Rung E) : Score E :=
  Score.pedal (fun b =>if EmitAt E q b (hval i) then 1 else 0)
    (dual ((octave E (hval i)) • u)) (((choose12 E).app (legal_all q)).app (legal_all i))
    (fun {G b} _=>by split;exact G.mod_one;exact G.mod_zero)
theorem legal_partChord: Legal (@partChord E) := by
  refine legal_fun fun _ _ u=>plot_fun fun _ r _ q=>plot_fun fun P s _ i=>?_
  have y:=legal_dual.map ((sg12.map (P743Read.indexLeg.map i)).app ((u.reindex r).reindex s))
  exact (((Score.legal_pedal.map (((choose12 E).map (q.reindex s)).app i)).app y).app (plot_proof _)).app (plot_proof _)
private lemma ps12 {I:NSA.Obj.{0}} [gS.Small I] {P:Probe} {s:P→I→Score E} (x:Plot s):
    Plot (fun i=>Score.sum (s i) (x.legal i)):=(Score.legal_sum.map x).app (plot_proof _)
private lemma pk12 {P:Probe} {s:P→Score E} {c} (m:gS.Mod c) (x:Plot s):
    Plot (fun i=>Score.scale c (s i) m):=((Score.legal_scale.map (legal_auto c P)).app x).app (plot_proof _)
def chord (u: Rod E) (q: (fixed ℝ)) (hq: (master E)⁻¹ ^ 2≤ q) : Score E :=
  Score.pedal (fun b =>(4*octaveTotal E q b)⁻¹)
    (Score.sum (partChord u q) ((legal_partChord.app (legal_all u)).app (legal_all q)))
    ((tot12 E).app (legal_all q)) (volume_mod hq)
theorem legal_chord: Legal (@chord E) := by
  refine legal_fun fun _ _ u=>plot_fun fun _ r _ q=>plot_fun fun _ s _ _=>?_
  have t:=ps12 ((legal_partChord.map ((u.reindex r).reindex s)).app (q.reindex s))
  exact (((Score.legal_pedal.map ((tot12 E).map (q.reindex s))).app t).app (plot_proof _)).app (plot_proof _)
open Stencil
variable (E: Env)
def stem (r: Row) (t: (fixed ℝ)) (s: Stencil) : Score E :=
  chord (rod E r s)
    (max (rate s E r t) ((master E)⁻¹ ^ 2)) (le_max_right ..)
theorem stem_eq (r) {t} (ht: |t| ≤ clockCap) {s} (hs: Sized s) :
    stem E r t s=chord (rod E r s) (rate s E r t) (rate_bounds hs E r ht).1:= by
  unfold stem
  congr 1
  exact max_eq_left (rate_bounds hs E r ht).1
theorem legal_stem: Legal (stem E) := by
  refine legal_fun fun _ _ r=>plot_fun fun _ u _ t=>plot_fun fun P v _ s=>?_
  have x:=(r.reindex u).reindex v
  have y:=((rd12 E).map x).app s
  have z:=(((rtg12 E).map x).app (t.reindex v)).app s
  exact ((legal_chord.map y).app (PV.hi z (legal_auto _ P))).app (plot_proof _)
private lemma vec12 (r t) {k:Col→Stencil} (d:Legal k):Legal (fun i=>stem E r t (k i)):=
  legal_fun fun P _ i=>(((legal_stem E).map (legal_auto r P)).app (legal_auto t P)).app (d.map i)
private lemma legs12 {k:Col→ Stencil} (d:Legal k):
    Legal (fun r t=>Score.sum (fun i=>stem E r t (k i)) (vec12 E r t d)):=by
  refine legal_fun fun _ f r=>plot_fun fun _ u g t=>?_
  exact ps12 (I:=Col) (s:=fun j i=>stem E (f (u j)) (g j) (k i)) (plot_fun fun _ v _ i=>
    (((legal_stem E).map ((r.reindex u).reindex v)).app (t.reindex v)).app (d.map i))
def bank (r: Row) (t: (fixed ℝ)) :=
  Score.sum (fun i =>stem E r t (axis i)) (vec12 E r t ax12)
theorem legal_bank: Legal (bank E) :=legs12 E ax12
def j (r: Row) (t: (fixed ℝ)) :=
  Score.scale m⁻¹ (
    Score.scale hedge (bank E r t) (qi12 _) +
    Score.sum (fun i=>stem E r t (extra i)) (vec12 E r t ex12)) mi12
def axial (r: Row) (t: (fixed ℝ)) (x: Vec) :=
  stem E r t (physical x)
private lemma tip12:Legal (fun r i l=>Score.atom (tiltNote (peg E r i) l)):=
  legal_fun fun _ _ r=>plot_fun fun _ u _ i=>plot_fun fun _ v _ l=>Score.legal_atom.map
    ((tc12.map (((pg12 E).map ((r.reindex u).reindex v)).app (i.reindex v))).app l)
private lemma tips12:Legal (fun r i=>Score.sum (fun l:Check=>Score.atom (tiltNote (peg E r i) l))
    (((tip12 E).app (legal_all r)).app (legal_all i))):=by
  refine legal_fun fun _ f r=>plot_fun fun _ u g i=>?_
  exact ps12 (I:=Check) (s:=fun j l=>Score.atom (tiltNote (peg E (f (u j)) (g j)) l))
    (((tip12 E).map (r.reindex u)).app i)
def pen (r: Row) :=
  Score.scale (Q 1100) (Score.sum (fun i: Col =>
    Score.sum (fun l:Check=>Score.atom (tiltNote (peg E r i) l))
      (((tip12 E).app (legal_all r)).app (legal_all i)))
    ((tips12 E).app (legal_all r))) (q12 (by decide))
def ign (r: Row) (t: (fixed ℝ)) :=
  j E r t+pen E r
def flash (r: Row) (t: (fixed ℝ)) (k: Marker) :=
  axial E r t (hsingle (markCol k) 1)+Score.scale hedge (j E r t) (qi12 _)+pen E r
def proxy (r: Row) (t: (fixed ℝ)) :=
  Score.scale (Q 900) (bank E r t) (q12 (by decide))+pen E r
theorem legal_j: Legal (j E) := 
  legal_fun fun _ _ r=>plot_fun fun _ u _ t=>pk12 mi12
    ((Score.legal_add.map (pk12 (qi12 900) (((legal_bank E).map (r.reindex u)).app t))).app
      (((legs12 E ex12).map (r.reindex u)).app t))
theorem legal_axial: Legal (axial E) := 
  legal_fun fun _ _ r=>plot_fun fun _ u _ t=>plot_fun fun _ v _ i=>
    (((legal_stem E).map ((r.reindex u).reindex v)).app (t.reindex v)).app (ph12.map i)
theorem legal_pen: Legal (pen E) :=by
  refine legal_fun fun _ f r=>pk12 (q12 (i:=1100) (by decide)) ?_
  exact ps12 (I:=Col) ((tips12 E).map r)
theorem legal_ign: Legal (ign E) := 
  legal_fun fun _ _ r=>plot_fun fun _ u _ t=>
    (Score.legal_add.map (((legal_j E).map (r.reindex u)).app t)).app ((legal_pen E).map (r.reindex u))
theorem legal_flash: Legal (flash E) := by
  refine legal_fun fun _ _ r=>plot_fun fun _ u _ t=>plot_fun fun _ v _ k=>?_
  have b:=(r.reindex u).reindex v
  have e:=t.reindex v
  have x:=(((legal_axial E).map b).app e).app (mk12.map k)
  exact (Score.legal_add.map ((Score.legal_add.map x).app (pk12 (qi12 900)
    (((legal_j E).map b).app e)))).app ((legal_pen E).map b)
theorem legal_proxy: Legal (proxy E) := 
  legal_fun fun _ _ r=>plot_fun fun _ u _ t=>(Score.legal_add.map (pk12 (q12 (i:=900) (by decide))
    (((legal_bank E).map (r.reindex u)).app t))).app ((legal_pen E).map (r.reindex u))
end OAI.NumberTheory.RankCircuits.Harp
end
end
