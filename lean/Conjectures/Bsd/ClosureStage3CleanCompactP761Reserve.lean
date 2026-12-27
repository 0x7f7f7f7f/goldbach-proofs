import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.CleanFront

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Mix/{Action,Core,Transfer}, C15/Endpoint/Combine, Hub/Spine,
   LitMult/{Proof,Wall}, EC/Width, C05 coupling and P03 tower existence,
   with p709, W32 tickets, S3RowGauge and S3CleanFront. -/

noncomputable section
namespace Conjectures.Bsd.S3LocalData

open Filter
open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedEcTower (Tower Curve HMat KB divFilter)
open MegaC14C15 SpineP677 S3MixV5Bridge S3RowGauge
open MegaC14C15.Mix (Frame)
open MegaC14C15.LitMult (Coord Adm)
open MegaC14C15.Endpoint.W32
open MegaC14C15.Endpoint.W32.L
open SpineP677.P709 (ForRooms JointAt MarkerTransfer WallAdmissible)
open S3VerbatimGauge (gauge gauge_good_iff)
open scoped Classical

variable {T : Tower} {W : Coh} {a : ℕ} {P : GoodSet}
  {M : Mix T W a} {b c : Frame a} {Q R d e : HMat ℕ}

/-- The wall law in the local input is independent of the number of lanes.
    Only the marker set matters. No validity or fitting assumption is added. -/
theorem wall_iff {E : Curve} (i j : ℕ) :
    WallAdmissible (gauge E) i ↔ WallAdmissible (gauge E) j := by
  have go : ∀ m n, WallAdmissible (gauge E) m → WallAdmissible (gauge E) n := by
    intro m n law f v r p row hr
    exact law (b := ⟨f.mark, ∅⟩) p ⟨row.integral,row.cols,row.ne⟩ hr
  exact ⟨go i j,go j i⟩

theorem together (ap : b.Apart c) (f : b.Fits Q d) (g : c.Fits R e) :
    (b ⊔ c).Fits (Q+R) (d+e) := by
  refine ⟨TicketProof.okAdd ap f.ok g.ok,?_,?_⟩
  · rw [← sub_add_sub_comm]
    exact TicketProof.okAdd ap f.sub g.sub
  exact (f.onMark.mono (le_sup_left : b ≤ b ⊔ c).1).add
    (g.onMark.mono (le_sup_right : c ≤ b ⊔ c).1)

theorem chain (f : b.Fits Q d) (g : b.Fits (Q-d) e) :
    b.Fits Q (d+e) := by
  refine ⟨f.ok,?_,f.onMark.add g.onMark⟩
  rw [← sub_sub]
  exact g.sub

def reuse (M : Mix T W a) : Proposal M :=
  fun b A B m => ⟨M.act b A B m,M.act_typed b A B m⟩

section
variable [T.Bridge] [Coh.Coords W] {h : HorizontalData W T.E}

/-- Extension overwrites stationary entries. It consults the proposal
    only at a representative, so agreement requires both core laws. -/
theorem agrees [T.Levels] (j : JointAt P (gauge T.E) h M)
    {m : LitMult T.E} (f : b.Fits Q d) (ad : Adm (gauge T.E) d m) :
    (extend M (reuse M)).mult b Q d m = M.mult b Q d m := by
  by_cases st : stationary T d m
  · obtain ⟨x,hx,eq⟩ := st
    rw [atSection (reuse M) hx eq,j.1.mult_congr f ad eq.symm,j.1.mult_baseMult f hx]
  have ns : ¬ stationary T d (representative m) := by
    rintro ⟨x,hx,eq⟩
    exact st ⟨x,hx,eq.trans (representative_eq m).symm⟩
  rw [j.1.mult_congr f ad (representative_eq m)]
  simp only [Mix.mult,extend,extendArrow,sub_sub_cancel,dite_eq_right ns,reuse]

theorem admittedSum {E : Curve} {m n : LitMult E}
    (u : Adm (gauge E) d m) (v : Adm (gauge E) d n) : Adm (gauge E) d (m+n) := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨max x y,(gauge_good_iff ..).mpr
    ((((gauge_good_iff ..).mp hx).mono (le_max_left x y)).add
     (((gauge_good_iff ..).mp hy).mono (le_max_right x y)))⟩

variable [T.Levels]

theorem reuseChecks (j : JointAt P (gauge T.E) h M) :
    checks (extend M (reuse M)) := by
  have rules := j.2.2.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b Q d m c f good _ _
    rw [agrees j f ⟨c,good⟩]
    exact j.1.integral f good
  · intro b Q d e m n f g u v _
    rw [agrees j (chain f g) (rules.product u v),agrees j f u,agrees j g v]
    exact j.1.mult_mul f g u v
  · intro b Q d m n f u v _
    rw [agrees j f (admittedSum u v),agrees j f u,agrees j f v]
    exact j.1.mult_add f u v
  · intro b Q R d m s f g u hs _ _
    rw [agrees j f u,agrees j g u]
    exact j.1.mult_natural f g u hs
  · intro b c Q R d e m n ap f g u v _
    rw [agrees j (together ap f g) (rules.product u v),agrees j f u,agrees j g v]
    exact j.1.mult_tensor ap f g u v

/-- The two wall conclusions of transfer are unconditional on admission.
    The wall input is used exactly at those two places. -/
theorem reuseTransfer (j : JointAt P (gauge T.E) h M)
    (wall : WallAdmissible (gauge T.E) a) :
    Mix.Transfer (extend M (reuse M)) (gauge T.E) where
  im_le {ι _ b Q d m e t} f u g v cmp := by
    have eq := fun i => agrees j (g i) (v i)
    simp only [agrees j f u,eq]
    exact j.2.2.1.im_le f u g v cmp
  wall_mono p row hr f := by
    rw [Mix.wallMult,agrees j f (wall p row hr)]
    exact j.2.2.1.wall_mono p row hr f
  im_le_at {p z S ι _ b Q d m e t} hp hz f u g v cmp := by
    have eq := fun i => agrees j (g i) (v i)
    simp only [Mix.redMult,agrees j f u,eq]
    exact j.2.2.1.im_le_at hp hz f u g v cmp
  wall_red_mono p hp hz row hr f := by
    rw [Mix.redMult,agrees j f (wall p row hr)]
    exact j.2.2.1.wall_red_mono p hp hz row hr f

theorem reuseWindow (j : JointAt P (gauge T.E) h M) {n : ℕ} (hn : 10 < n)
    {L : ℝ} {u : Fin a → ℚ} {x : Fin a → Coord → Option KB}
    (pr : pricesAt L u x) (win : window M L u x n) :
    window (extend M (reuse M)) L u x n := by
  intro i
  obtain ⟨m,lo,hi,V,reg,nz,bound,ker⟩ := win i
  refine ⟨m,lo,hi,V,reg,nz,bound,fun d => ?_⟩
  have fit := TicketProof.axisFits i (u i) m (hn.trans_le lo) d
  have adm := j.2.2.2.2.2.2.2.1 i d (x i d) (pr.2.2 i d)
  simp only [Mix.test,Mix.short,marker,agrees j fit adm]
  simpa only [Mix.test,Mix.short,marker] using ker d

end

section
variable [T.Bridge] [Coh.Coords W] {h : HorizontalData W T.E}

theorem allPatches (ok : checks M) (mark : MarkerTransfer M (gauge T.E))
    (S : Blocks a) : patches S M :=
  ⟨fun _ => ok.1,fun _ => ok.2.1,fun _ => ok.2.2.1,fun _ => ok.2.2.2.1,
   fun _ => ok.2.2.2.2,fun _ => mark⟩

theorem singlePlan (F : Proposal M) (ok : checks (extend M F))
    (mark : MarkerTransfer (extend M F) (gauge T.E))
    {L : ℝ} {u : Fin a → ℚ} {x : Fin a → Coord → Option KB}
    (pr : pricesAt L u x) (tail : ∀ᶠ n : ℕ in atTop, window (extend M F) L u x n) :
    plans M := by
  obtain ⟨B,after⟩ := eventually_atTop.1 tail
  refine ⟨B,{(L,u,x)},fun _ => F,?_,fun j => ?_⟩
  · intro b A C m
    exact (Set.finite_singleton (F b A C m)).subset (by rintro _ ⟨_,rfl⟩; exact rfl)
  exact ⟨allPatches ok mark j.1,_,Finset.mem_singleton_self _,pr,fun n hn _ => after n hn⟩

theorem plans_iff : plans M ↔ ∃ F : Proposal M, checks (extend M F) ∧
    MarkerTransfer (extend M F) (gauge T.E) ∧
    Endpoint.W32.Supported (gauge T.E) (extend M F) := by
  refine ⟨paste,?_⟩
  rintro ⟨F,ok,mark,s⟩
  obtain ⟨_,_,_,pr,ev⟩ := windowsOfSupport s
  exact singlePlan F ok mark pr ev

theorem geometryOfJoint (j : JointAt P (gauge T.E) h M) : geometry h M := by
  let := j.2.1
  have cfg := j.2.2.2.2.1
  exact ⟨cfg.sat,cfg.book,cfg.scalars,j.1.pen_marker,j.1.toLaws,j.1.toLinear,
    S3RowGauge.markerEnergy M,S3RowGauge.auxEnergy M,laneCopies j.2.2.2.1⟩

theorem reusePlans [T.Levels] (j : JointAt P (gauge T.E) h M)
    (wall : WallAdmissible (gauge T.E) a) (s : Endpoint.W32.Supported (gauge T.E) M) :
    plans M := by
  obtain ⟨L,u,x,pr,ev⟩ := windowsOfSupport s
  have tr := reuseTransfer j wall
  have mark : MarkerTransfer (extend M (reuse M)) (gauge T.E) :=
    fun _ _ => ⟨tr.im_le,tr.wall_mono,tr.im_le_at,tr.wall_red_mono⟩
  apply singlePlan (reuse M) (reuseChecks j) mark pr
  filter_upwards [ev,eventually_gt_atTop 10] with n win hn
  exact reuseWindow j hn pr win

end

section
variable [T.Bridge] [T.Levels]

/-- Recover both conjuncts on the very pencils of the supported witness. -/
theorem ofTarget (out : atTarget T P a) (wall : WallAdmissible (gauge T.E) a) :
    localData T P a := by
  obtain ⟨D,dc,dt,ds,dr,h,N,j,s⟩ := out
  have rules := j.2.2.2.2.2
  exact ⟨⟨(S3VerbatimGauge.rules_iff T).mp rules.1,rules.2.1,rules.2.2.1,wall⟩,
    D,dc,dt,ds,dr,h,N,geometryOfJoint j,reusePlans j wall s⟩

end

/-- Exact cost of the local target over the original room quantifiers.
    Zero lanes in the last factor only indexes the pure marker test. -/
theorem room_iff :
    ForRooms localData ↔ (CalibrationTask ∧ AlignedStep) ∧
      ForRooms (fun T _ _ _ => WallAdmissible (gauge T.E) 0) := by
  rw [← exactTarget]
  constructor
  · intro jobs
    refine ⟨realizeLocal jobs,?_⟩
    intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit fixed tapes r same good
    have out := @jobs ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
      Y K book sep input G R F full haar trc ready unit fixed tapes r same good
    intro f v t point row nonneg
    exact (wall_iff n 0).mp out.1.2.2.2 point row nonneg
  rintro ⟨jobs,walls⟩ ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  have out := @jobs ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  have wall := @walls ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  exact ofTarget out ((wall_iff 0 n).mp wall)

open RankLowerIndependentRational

theorem ofSpectrum [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]
    [W.TorComplete] [W.Scaled] [Coh.RRegular W P]
    (S : Seeding.Spectrum T W a) (hs : Seeding.SpectrumLaws S)
    (cfg : C15.Final T W P a) (h : HorizontalData W T.E)
    (pr : prices T a) (build : S3VerbatimGauge.extendAt S P h) :
    localData T P a := by
  obtain ⟨N,j,real,data⟩ :=
    S3VerbatimGauge.fromSpectrum S hs cfg h pr.1 pr.2.1 pr.2.2.1 build
  have s := S3VerbatimGauge.supportAtRows j hs real data
  exact ofTarget ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,h,N,j,s⟩ pr.2.2.2

/- Generic image transport using the split frame and comparison of the
   fitted pencils. Based on p709 S3_72f, S3_72j and S3_72r, with the
   generic image calculation separated from the two wall calculations. -/
section

open SeedC03.Sheet
open ClosureC07LocalTheoryAux
open LowerMixFixP461RestorationFixed
open SpineP677.Transport
open C13Verbatim.EnergyPort.ExactFrame

private theorem tensorBound {C : SeedC03.Sheet} [C.Tensor] [C.Rectangle]
    {ι : Type} [Fintype ι] {V : C.Cut} {f : ι → C.Arr}
    (g : C.Arr) (le : V ≤ Finset.univ.sup fun i => (f i).im) :
    V * g.im ≤ Finset.univ.sup fun i => (f i * g).im := by
  have dist (s : Finset ι) :
      (s.sup fun i => (f i).im) * g.im = s.sup fun i => (f i).im * g.im := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty,Finset.sup_empty,Rectangle.bot_mul]
    | insert i s h ih => rw [Finset.sup_insert,Rectangle.sup_mul,ih,Finset.sup_insert]
  have bound := sup_eq_right.mp
    ((Rectangle.sup_mul V (Finset.univ.sup fun i => (f i).im) g.im).symm.trans
      (congrArg (· * g.im) (sup_of_le_right le)))
  rw [dist] at bound
  simpa only [im_mul] using bound

/-- No wall admission is needed for the generic inclusion, even on a
    non-split frame. Both comparisons use the original marker entries. -/
theorem genericImage [T.Laws] [Coh.Coords W] [M.Laws] [Mix.Action M (gauge T.E)]
    [M.Energy] (sat : Coh.IsoSat W W.place) (mark : MarkerTransfer M (gauge T.E))
    {ι : Type} [Fintype ι] {m : LitMult T.E} {w : ι → HMat ℕ} {t : ι → LitMult T.E}
    (fit : b.Fits R d) (ad : Adm (gauge T.E) d m)
    (fits : ∀ i, b.Fits R (w i)) (ads : ∀ i, Adm (gauge T.E) (w i) (t i))
    (cmp : LitMult.ImgLE (hmatOnSet (↑b.mark) R) d m w t) :
    (M.mult b R d m).im ≤ Finset.univ.sup fun i => (M.mult b R (w i) (t i)).im := by
  obtain ⟨A,ok,split,eq,empty⟩ := exists_split fit.ok
  obtain ⟨c⟩ := Matching.comparison (gs := gauge T.E) M sat ok fit.ok eq empty
    (fun i : Option ι => i.elim m t)
  have h := c.fits.mpr fit
  have hs := fun i => c.fits.mpr (fits i)
  have src := mark (front_ok ok) rfl
  have unit : Adm (gauge T.E) 0 1 :=
    ⟨0,(gauge_good_iff ..).mpr S3VerbatimGauge.Good.one⟩
  have right : clip (clip A b.mark) (front b).mark = clip R b.mark :=
    (clip_eq (clipWidth ok.allowed b.mark).on).trans eq
  have inc := src.im_le (front_fits h) ad (fun i => front_fits (hs i)) ads
    (by change LitMult.ImgLE (clip (clip A b.mark) (front b).mark) d m w t
        rw [right]
        exact cmp)
  have step : (M.mult b A d m).im ≤ Finset.univ.sup fun i => (M.mult b A (w i) (t i)).im := by
    rw [mult_split M unit split h ad,im_mul]
    refine (tensorBound _ inc).trans (Finset.sup_mono_fun fun i _ => ?_)
    rw [mult_split M unit split (hs i) (ads i)]
  erw [← (c.conj none fit ad).im]
  refine (SheetAux.map_mono c.f step).trans ?_
  rw [SheetAux.map_finset_sup]
  exact Finset.sup_mono_fun fun i _ => (c.conj (some i) (fits i) (ads i)).im.le

end

section
variable [T.Laws] [T.Levels] [T.Bridge] [Coh.Coords W]

theorem rawFibres (sat : Coh.IsoSat W W.place) (laws : Mix.Laws M)
    (me : Mix.MarkerEnergy M) (aux : Mix.AuxEnergy M) (base : baseGood T)
    (F : Proposal M) (check : checks (extend M F))
    (mark : MarkerTransfer (extend M F) (gauge T.E)) :
    Fibres (extend M F) (gauge T.E) (canonical T) := by
  have en := C13Verbatim.energyService.build M me aux
  let : Mix.Laws (extend M F) :=
    ⟨laws.supp,laws.dom,laws.ex,laws.bundle,laws.colors,laws.unit,laws.obj_add,laws.map_mul⟩
  let : Mix.Energy (extend M F) := ⟨en.rank,en.semi⟩
  let := freshAction F laws base check
  exact ⟨fun _ hx => genuine F hx,genericImage sat mark,en.semi⟩

/-- The price and plan fields already force rational independence using
    only saturation, the pencil laws and the two pure energy bounds.
    No prime set, horizontal realization, copy witness or wall law occurs. -/
theorem planPoints (ha : 0 < a) (base : baseGood T)
    (center : CenterBounds T a (gauge T.E)) (test : TestAdmissible a (gauge T.E))
    (sat : Coh.IsoSat W W.place) (laws : Mix.Laws M) (me : Mix.MarkerEnergy M)
    (aux : Mix.AuxEnergy M) (plan : plans M) :
    ∃ z : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • z i) = 0 → v = 0 := by
  obtain ⟨F,check,mark,s⟩ := paste plan
  let : Mix.Laws (extend M F) :=
    ⟨laws.supp,laws.dom,laws.ex,laws.bundle,laws.colors,laws.unit,laws.obj_add,laws.map_mul⟩
  let := freshAction F laws base check
  let := rawFibres sat laws me aux base F check mark
  exact DirectC13C15.pointsOfSupport ha (S3VerbatimGauge.rulesOfBase T base) center test s

omit [Coh.Coords W] in
theorem localPoints (ha : 0 < a) (data : localData T P a) :
    ∃ z : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • z i) = 0 → v = 0 := by
  obtain ⟨pr,_,_,_,_,_,_,_,⟨sat,_,_,_,laws,_,me,aux,_⟩,plan⟩ := data
  exact planPoints ha pr.1 pr.2.1 pr.2.2.1 sat laws me aux plan

omit [Coh.Coords W] in
theorem noCubic (eq : T.E = cubic) (ha : 0 < a) : ¬ localData T P a := by
  intro data
  have hit := localPoints ha data
  rw [eq] at hit
  obtain ⟨z,free⟩ := hit
  exact cubicTest ha le_rfl z fun v rel _ => free v rel

end

/-- Nonempty tower inputs for the standalone arithmetic problem.
    The same example rules out universal local data before the room. -/
theorem testTower :
    ∃ T : Tower, T.E = cubic ∧ ∃ (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge),
      ∀ a : ℕ, 0 < a → ∀ P : GoodSet, ¬ localData T P a := by
  obtain ⟨U,e,laws,levels,⟨bridge⟩⟩ := ClosureP03TowerExistence.exists_tower cubic
  exact ⟨U,e,laws,levels,bridge,fun _ pos _ => noCubic e pos⟩

/- A sample records actual arrow arguments, not just output blocks.
   A universal bound or containment using only these arrows may still
   have infinitely many instances. Keep every such instance. -/
section
open SeedC03.Sheet (Arr)
variable [T.Bridge] [Coh.Coords W]

abbrev Readings (T : Tower) (a : ℕ) :=
  Finset (Frame a × HMat ℕ × HMat ℕ × LitMult T.E)

def inspect (I : Readings T a) (N : Mix T W a) : Prop :=
  (∀ {b Q d m c}, (b,Q,d,m) ∈ I → Frame.Fits b Q d → LitMult.Good (gauge T.E) d m c →
    ¬ (m =ᶠ[divFilter] 0) → (stationary T d m → c < 0) →
    W.Integral (N.obj b (Q-d)) ((W.place none).shift c (N.obj b Q)) (N.mult b Q d m)) ∧
  (∀ {b Q d e m n}, (b,Q,d,m) ∈ I → (b,Q-d,e,n) ∈ I → (b,Q,d+e,m*n) ∈ I →
    Frame.Fits b Q d → b.Fits (Q-d) e → Adm (gauge T.E) d m → Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult b Q (d+e) (m*n) = Arr.comp (N.mult b Q d m) (N.mult b (Q-d) e n)) ∧
  (∀ {b Q d m n}, (b,Q,d,m) ∈ I → (b,Q,d,n) ∈ I → (b,Q,d,m+n) ∈ I →
    Frame.Fits b Q d → Adm (gauge T.E) d m → Adm (gauge T.E) d n →
    ¬ (stationary T d m ∧ stationary T d n) →
    N.mult b Q d (m+n) = N.mult b Q d m + N.mult b Q d n) ∧
  (∀ {b Q R d m s}, (b,Q,d,m) ∈ I → (b,R,d,m) ∈ I → Frame.Fits b Q d → b.Fits R d →
    Adm (gauge T.E) d m → s ∈ T.H (R-Q) → ¬ stationary T d m → ¬ (R-Q).On b.mark →
    Arr.comp (W.η.arr ((N.pen b).map Q R s)) (N.mult b Q d m) =
      Arr.comp (N.mult b R d m) (W.η.arr ((N.pen b).map (Q-d) (R-d) s))) ∧
  (∀ {b c Q R d e m n}, (b,Q,d,m) ∈ I → (c,R,e,n) ∈ I → (b ⊔ c,Q+R,d+e,m*n) ∈ I →
    Frame.Apart b c → b.Fits Q d → c.Fits R e → Adm (gauge T.E) d m → Adm (gauge T.E) e n →
    ¬ (stationary T d m ∧ stationary T e n) →
    N.mult (b ⊔ c) (Q+R) (d+e) (m*n) = N.mult b Q d m * N.mult c R e n) ∧
  ∀ {b Q}, Frame.OK b Q → b.slots = ∅ →
    (∀ {ι : Type} [Fintype ι] {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E},
      (b,Q,d,m) ∈ I → (∀ i, (b,Q,e i,t i) ∈ I) →
      b.Fits Q d → Adm (gauge T.E) d m →
      (∀ i, b.Fits Q (e i)) → (∀ i, Adm (gauge T.E) (e i) (t i)) →
      LitMult.ImgLE (hmatOnSet (↑b.mark) Q) d m e t →
      (N.mult b Q d m).im ≤ Finset.univ.sup fun i => (N.mult b Q (e i) (t i)).im) ∧
    (∀ {v r} (p : Ec.dyadic T.E),
      (b,Q,(r : ℚ) • v.sq,LitMult.wall T.E (gauge T.E) .E v p.val r) ∈ I →
      b.Row v → 0 ≤ r → b.Fits Q (r • v.sq) → (N.wallMult (gauge T.E) b Q v p r).Mono) ∧
    (∀ {p h} {S : Zone (some p)} {ι : Type} [Fintype ι]
      {d m} {e : ι → HMat ℕ} {t : ι → LitMult T.E},
      (b,Q,d,m) ∈ I → (∀ i, (b,Q,e i,t i) ∈ I) →
      CurveGood T.E p → 0 ≤ h → b.Fits Q d → Adm (gauge T.E) d m →
      (∀ i, b.Fits Q (e i)) → (∀ i, Adm (gauge T.E) (e i) (t i)) →
      (∀ z ∈ S, LitMult.ImgLEAt (gauge T.E) z h (hmatOnSet (↑b.mark) Q) d m e t) →
      Coh.part W S ((W.place (some p)).red h (N.obj b Q))
        (N.redMult (W.place (some p)) h b Q d m).im ≤
        Finset.univ.sup fun i => (N.redMult (W.place (some p)) h b Q (e i) (t i)).im) ∧
    (∀ {p h v r} (u : Ec.dyadic T.E),
      (b,Q,(r : ℚ) • v.sq,LitMult.wall T.E (gauge T.E) .E v u.val r) ∈ I →
      CurveGood T.E p → 0 ≤ h → b.Row v → 0 ≤ r → b.Fits Q (r • v.sq) →
      (N.redMult (W.place (some p)) h b Q (r • v.sq)
        (LitMult.wall T.E (gauge T.E) .E v u.val r)).Mono)

theorem inspectAll (ok : checks M) (mark : MarkerTransfer M (gauge T.E))
    (I : Readings T a) : inspect I M := by
  refine ⟨fun _ => ok.1,fun _ _ _ => ok.2.1,fun _ _ _ => ok.2.2.1,
    fun _ _ => ok.2.2.2.1,fun _ _ _ => ok.2.2.2.2,?_⟩
  intro b Q hq he
  have tr := mark hq he
  exact ⟨fun _ _ => tr.im_le,fun p _ => tr.wall_mono p,fun _ _ => tr.im_le_at,
    fun p _ => tr.wall_red_mono p⟩

/-- Take a simultaneous limit. Every arrow in one equation, including
    the result of a product and every summand of an image bound, must
    occur in the same sample. -/
theorem readLimit {ι : Type*} {U : Ultrafilter ι} {F : ι → Proposal M} {G : Proposal M}
    (fixed : settles U F G) {I : ι → Readings T a}
    (seen : ∀ t, ∀ᶠ j in U, t ∈ I j) (valid : ∀ j, inspect (I j) (extend M (F j))) :
    checks (extend M G) ∧ MarkerTransfer (extend M G) (gauge T.E) := by
  have both := fun b Q d m => (seen (b,Q,d,m)).and (fixed b Q d m)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro b Q d m c hf good nz neg
    obtain ⟨j,hj,x⟩ := (both b Q d m).exists
    rw [← x]
    exact (valid j).1 hj hf good nz neg
  · intro b Q d e m n hf hg am an gen
    obtain ⟨j,⟨r,x⟩,⟨s,y⟩,t,z⟩ :=
      ((both b Q d m).and ((both b (Q-d) e n).and (both b Q (d+e) (m*n)))).exists
    rw [← x,← y,← z]
    exact (valid j).2.1 r s t hf hg am an gen
  · intro b Q d m n hf am an gen
    obtain ⟨j,⟨r,x⟩,⟨s,y⟩,t,z⟩ :=
      ((both b Q d m).and ((both b Q d n).and (both b Q d (m+n)))).exists
    rw [← x,← y,← z]
    exact (valid j).2.2.1 r s t hf am an gen
  · intro b Q R d m s hf hg am hs gen out
    obtain ⟨j,⟨u,x⟩,v,y⟩ := ((both b Q d m).and (both b R d m)).exists
    rw [← x,← y]
    exact (valid j).2.2.2.1 u v hf hg am hs gen out
  · intro b c Q R d e m n ap hf hg am an gen
    obtain ⟨j,⟨r,x⟩,⟨s,y⟩,t,z⟩ :=
      ((both b Q d m).and ((both c R e n).and (both (b ⊔ c) (Q+R) (d+e) (m*n)))).exists
    rw [← x,← y,← z]
    exact (valid j).2.2.2.2.1 r s t ap hf hg am an gen
  intro b Q ok empty
  have tr := fun j => (valid j).2.2.2.2.2 ok empty
  constructor
  · intro α fi d m e t hf am hg atest cmp
    obtain ⟨j,⟨s,x⟩,h⟩ :=
      ((both b Q d m).and (eventually_all.mpr (fun i => both b Q (e i) (t i)))).exists
    have y := fun i => (h i).2
    have l := (tr j).1 s (fun i => (h i).1) hf am hg atest cmp
    simp only [x,y] at l
    exact l
  · intro v r u hv hr hf
    obtain ⟨j,s,x⟩ := (both b Q (r • v.sq) (LitMult.wall T.E (gauge T.E) .E v u.val r)).exists
    rw [Mix.wallMult,← x]
    exact (tr j).2.1 u s hv hr hf
  · intro p z S α fi d m e t hp hz hf am hg atest cmp
    obtain ⟨j,⟨s,x⟩,h⟩ :=
      ((both b Q d m).and (eventually_all.mpr (fun i => both b Q (e i) (t i)))).exists
    have y := fun i => (h i).2
    have l := (tr j).2.2.1 s (fun i => (h i).1) hp hz hf am hg atest cmp
    simp only [Mix.redMult,x,y] at l
    exact l
  · intro p z v r u hp hz hv hr hf
    obtain ⟨j,s,x⟩ := (both b Q (r • v.sq) (LitMult.wall T.E (gauge T.E) .E v u.val r)).exists
    rw [Mix.redMult,← x]
    exact (tr j).2.2.2 u s hp hz hv hr hf

end

section
variable [T.Bridge] [Coh.Coords W]

theorem takeSamples (F : Readings T a × ℕ → Proposal M)
    (small : ∀ b A C m, (Set.range fun j => F j b A C m).Finite)
    (ok : ∀ j, inspect j.1 (extend M (F j))) :
    ∃ G : Proposal M, checks (extend M G) ∧ MarkerTransfer (extend M G) (gauge T.E) ∧
      ∀ (L : ℝ) (u : Fin a → ℚ) (x : Fin a → Coord → Option KB) (n k : ℕ),
        (∀ j : Readings T a × ℕ, k ≤ j.2 → window (extend M (F j)) L u x n) →
          window (extend M G) L u x n := by
  obtain ⟨U,lim⟩ := Ultrafilter.exists_le (atTop : Filter (Readings T a × ℕ))
  obtain ⟨G,st⟩ := settle U F small
  have seen : ∀ t : Frame a × HMat ℕ × HMat ℕ × LitMult T.E,
      ∀ᶠ j in (U : Filter (Readings T a × ℕ)), t ∈ j.1 := by
    intro t
    filter_upwards [(eventually_ge_atTop (({t} : Readings T a),0)).filter_mono lim] with j hj
    exact hj.1 (Finset.mem_singleton_self _)
  obtain ⟨ok',mk⟩ := readLimit st (I := fun j => j.1) seen ok
  refine ⟨G,ok',mk,?_⟩
  intro L u x n k data
  apply takeWindow st
  filter_upwards [(eventually_ge_atTop ((∅ : Readings T a),k)).filter_mono lim] with j hj
  exact data j hj.2

/-- Only finitely many input arrows at once, and a finite interval of
    scales. A single price and pointwise finite palettes must work for
    every demand. There is no compatibility assumption between samples. -/
def samples (M : Mix T W a) : Prop :=
  ∃ (B : ℕ) (L : ℝ) (u : Fin a → ℚ) (x : Fin a → Coord → Option KB)
    (F : Readings T a × ℕ → Proposal M),
    pricesAt L u x ∧ (∀ b A C m, (Set.range fun j => F j b A C m).Finite) ∧
    ∀ j, inspect j.1 (extend M (F j)) ∧
      ∀ n, B ≤ n → n ≤ j.2 → window (extend M (F j)) L u x n

theorem plans_iff_samples : plans M ↔ samples M := by
  constructor
  · intro plan
    obtain ⟨G,ok,mk,s⟩ := paste plan
    obtain ⟨L,u,x,pr,ev⟩ := windowsOfSupport s
    obtain ⟨B,after⟩ := eventually_atTop.mp ev
    refine ⟨B,L,u,x,fun _ => G,pr,?_,fun j => ⟨inspectAll ok mk j.1,fun n hn _ => after n hn⟩⟩
    intro b A C m
    exact (Set.finite_singleton (G b A C m)).subset (by rintro _ ⟨_,rfl⟩; exact rfl)
  rintro ⟨B,L,u,x,F,pr,small,ok⟩
  obtain ⟨G,ck,mk,pass⟩ := takeSamples F small (fun j => (ok j).1)
  refine singlePlan G ck mk pr (eventually_atTop.mpr ⟨B,?_⟩)
  exact fun n hn => pass L u x n n fun j big => (ok j).2 n hn big

theorem finiteWindow (A : Set (Proposal M))
    (small : ∀ b Q R m, (A.image fun F => F b Q R m).Finite)
    {L : ℝ} {u : Fin a → ℚ} {x : Fin a → Coord → Option KB} {n : ℕ}
    (hit : ∀ I : Readings T a, ∃ F ∈ A, inspect I (extend M F) ∧ window (extend M F) L u x n) :
    ∃ G : Proposal M, checks (extend M G) ∧ MarkerTransfer (extend M G) (gauge T.E) ∧
      window (extend M G) L u x n := by
  choose F mem ok win using hit
  let H : Readings T a × ℕ → Proposal M := fun j => F j.1
  have fin : ∀ b Q R m, (Set.range fun j => H j b Q R m).Finite := by
    intro b Q R m
    refine (small b Q R m).subset ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨F j.1,mem _,rfl⟩
  obtain ⟨G,ck,mk,pass⟩ := takeSamples H fin (fun j => ok j.1)
  exact ⟨G,ck,mk,pass L u x n 0 (fun j _ => win j.1)⟩

end

def prepared (T : Tower) [T.Bridge] (P : GoodSet) (a : ℕ) : Prop :=
  ∃ (D : Coh) (_ : Coh.Coords D) (_ : D.TorComplete) (_ : D.Scaled)
    (_ : Coh.RRegular D P) (h : HorizontalData D T.E) (M : Mix T D a),
    geometry h M ∧ samples M

theorem assemble (pr : ForRooms (fun T _ _ a => prices T a)) (rows : ForRooms prepared) :
    ForRooms localData := by
  intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  have cost := @pr ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  obtain ⟨C,cc,tc,ss,rc,h,N,geo,ok⟩ :=
    @rows ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
      Y K book sep input G R F full haar trc ready unit fixed tapes r same good
  exact ⟨cost,C,cc,tc,ss,rc,h,N,geo,plans_iff_samples.mpr ok⟩

section
open MegaC14C15.Endpoint LowerDirectFasttrack MixStage
variable [T.Laws] [T.Levels] [T.Bridge]

/-- Uniform one-scale exclusion with no joint witness. The finite
    demand may depend on the proposal family, prices and scale.
    Only the threshold is uniform. -/
theorem finiteCubic (e : T.E = cubic) (ha : 0 < a) :
    ∃ B : ℕ, ∀ {D : Coh} [Coh.Coords D] {N : Mix T D a},
      baseGood T → CenterBounds T a (gauge T.E) → TestAdmissible a (gauge T.E) →
      Coh.IsoSat D D.place → Mix.Laws N → Mix.MarkerEnergy N → Mix.AuxEnergy N →
      ∀ (A : Set (Proposal N)), (∀ b Q R m, (A.image fun F => F b Q R m).Finite) →
      ∀ {L : ℝ} {u : Fin a → ℚ} {x : Fin a → Coord → Option KB} {n : ℕ},
        pricesAt L u x → B ≤ n → (B : ℝ) ≤ a * L * n →
        ∃ I : Readings T a, ∀ F ∈ A, inspect I (extend N F) → ¬ window (extend N F) L u x n := by
  by_cases cen : CenterBounds T a (gauge T.E)
  · have axis := (Stage3AxisCenterL1 T a ha).2.2.2 (gauge T.E) cen
    obtain ⟨C,rate⟩ := splitFromAxis ha axis (Stage3AxisRectangleL2 T a ha (gauge T.E))
    obtain ⟨b,big⟩ := exists_nat_gt (2 * C)
    refine ⟨max b (720*a+11),?_⟩
    intro D co N base _ test sat laws me aux A small L u x n pr low high
    by_contra! bad
    obtain ⟨G,ck,mk,win⟩ := finiteWindow A small bad
    let : Mix.Laws (extend N G) :=
      ⟨laws.supp,laws.dom,laws.ex,laws.bundle,laws.colors,laws.unit,laws.obj_add,laws.map_mul⟩
    let := freshAction G laws base ck
    let := rawFibres sat laws me aux base G ck mk
    have rules := S3VerbatimGauge.rulesOfBase T base
    have ops := (Stage3AxisTicketsL3 T a D (gauge T.E)).2 (extend N G)
      (ofAction (gauge T.E) (extend N G)) (unitAdm rules) test
    choose m lo hi cuts using win
    choose points sites using fun i => rationalSite (E := T.E) (pr.2.2 i)
    have bn := (max_le_iff.mp low).2
    have pay : 2 * C ≤ a * L * n :=
      big.le.trans ((Nat.cast_le.mpr (le_max_left ..)).trans high)
    have free := separate ha ops (descentFromRules rules) rate pr.1 pr.2.1 pr.2.2
      (show 10 < n by omega) pay lo hi cuts points sites
    have fam : ∃ z : Fin a → T.E.Point ℚ, freeTo z n := ⟨points,free⟩
    rw [e] at fam
    exact cubicTest ha (by omega : 720*a ≤ n) fam.choose fam.choose_spec
  exact ⟨0,by intro D co N base center; exact (cen center).elim⟩

end

/- The unary translation in the gauge agrees definitionally with the
   deck operation from C05. The exponent here is the original multiple
   of eight, and the normalization scalar stays inside the power. -/
section
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15.LitMult
open S3VerbatimGauge (Good)

variable {E : Curve} {v : QRow ℕ} {r s : ℚ}

theorem killPoint (p : Ec.dyadic E) :
    ∃ n : ℕ, 0 < n ∧ n • -(E.points KB p.val) = 0 := by
  obtain ⟨i,hi⟩ := p.property
  change (2 ^ i : ℕ) • p.val = 0 at hi
  refine ⟨2 ^ i,by positivity,?_⟩
  rw [smul_neg,← map_nsmul,hi,map_zero,neg_zero]

theorem wallSectionMem (p : Ec.dyadic E) (row : b.Row v) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, wall E (gauge E) .E v p.val r D ∈
      (Ec.dLine E D (r • v.sq)).sects := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  have vi : v.Integral kbI.isSome (fun _ => Color.E) color :=
    ⟨row.integral.color,fun i j => row.integral.mem i j⟩
  obtain ⟨n,hn,kill⟩ := killPoint p
  filter_upwards [P709.wallDegrees hr (n^2) (pow_pos hn _)] with D hd
  have even : Even (k r D) := (show Even (8 : ℕ) by decide).mul_right _
  have eq : (D^2 : ℕ) • (r • v.sq) = k r D • v.sq := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.cast_pow,← hd.1,Nat.cast_smul_eq_nsmul]
  rw [Ec.dLine,eq]
  have thetaMem : theta E (gauge E) .E KB ∈ (E.theta KB).sects := by
    change (((gauge E).normScale .E : ℕ) : KB) • E.sz KB ∈ (E.theta KB).sects
    rw [Nat.cast_smul_eq_nsmul]
    exact (E.theta KB).sects.nsmul_mem (E.sz_mem KB) _
  exact (E.ready_row kbI (a := .E) vi even).cpull_mem
    (C05Coupling.Deck.thetaDeck_mem E hn kill hd.2 (Line.pow_mem thetaMem _))

end

section
open SeedEcTower

theorem rowWitness : (⟨{0},∅⟩ : Frame 0).Row (QMat.unitRow 0) := by
  have u := QMat.Graded.unitRow (K := Color.intCoeff True) (c := color) 0
  refine ⟨⟨u.color,fun i j => u.mem i j⟩,QMat.cols_unitRow (Finset.mem_singleton_self _),?_⟩
  intro eq
  have h := congrArg (fun f : QRow ℕ => f () 0) eq
  simp [QMat.unitRow,QMat.single_apply] at h

end

section
open SeedEcTower

/-- Nonzero dyadic sites occur in every curve at every positive
    binary order, with an actual nonzero marker row. -/
theorem depthWitness (E : Curve) (j : ℕ) :
    ∃ p : Ec.dyadic E, p.val ≠ 0 ∧ addOrderOf p.val = 2^(j+1) ∧
      ∃ (b : Frame 0) (v : QRow ℕ), b.Row v ∧
        ∀ᶠ D in divFilter, LitMult.wall E (gauge E) .E v p.val 1 D ∈
          (Ec.dLine E D ((1 : ℚ) • v.sq)).sects := by
  let := AG.cohigher
  let := cubeLaw
  let := jetDivision
  let := Curve.thetaPositive
  let := unaryRR
  let := unary
  let := unaryDivide
  let := unaryFactor
  let := unaryCover
  obtain ⟨x,h⟩ := C05Coupling.exists_addOrderOf_prime_pow E KB Nat.prime_two
    (by norm_num) (j+1)
  have mem : x ∈ Ec.dyadic E := by
    refine ⟨j+1,?_⟩
    change (2 ^ (j+1) : ℕ) • x = 0
    rw [← h,addOrderOf_nsmul_eq_zero]
  let p : Ec.dyadic E := ⟨x,mem⟩
  refine ⟨p,?_,h,_,_,rowWitness,wallSectionMem p rowWitness zero_le_one⟩
  change x ≠ 0
  intro z
  have gt : 1 < (2 : ℕ) ^ (j+1) := one_lt_pow₀ (by decide) (by omega)
  rw [← h,z,addOrderOf_zero] at gt
  exact (lt_irrefl 1) gt

end

section
open SeedEcTower SeedEcTower.AG
open MegaC14C15.LitMult (wall k theta)
open S3VerbatimGauge (Good)
variable {E : Curve} {v : QRow ℕ} {r : ℚ} {C : ℝ} {d : ℕ}

/-- A square level where the exponent is exact and the translation
    is killed with the square divisibility needed by the deck. -/
def usable (p : Ec.dyadic E) (d : ℕ) : Prop :=
  0 < d ∧ k 1 d = d^2 ∧
    ∃ n : ℕ, 0 < n ∧ n • -(E.points KB p.val) = 0 ∧ n^2 ∣ d^2

theorem manyLevels (p : Ec.dyadic E) : ∀ᶠ d in divFilter, usable p d := by
  obtain ⟨n,hn,kill⟩ := killPoint p
  filter_upwards [divFilter.eventually_pos,P709.wallDegrees zero_le_one (n^2)
    (pow_pos hn _)] with D pos hd
  have exactD : k 1 D = D^2 := by
    apply Nat.cast_injective (R := ℚ)
    rw [hd.1,mul_one,Nat.cast_pow]
  exact ⟨pos,exactD,n,hn,kill,exactD ▸ hd.2⟩

private theorem deckPower (p : Ec.dyadic E) (hd : usable p d)
    (f : (E.X KB).Fn) (l : ℕ) :
    C05Coupling.Deck.thetaDeck E (l*d^2) (-(E.points KB p.val)) (f^(l*d^2)) =
      (C05Coupling.Deck.thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2)))^l := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  obtain ⟨n,hn,kill,dv⟩ := hd.2.2
  induction l with
  | zero => simp [C05Coupling.Deck.thetaDeck_def,C05Coupling.Deck.shiftFactor]
  | succ l ih =>
    rw [Nat.succ_mul,pow_add,C05Coupling.Deck.thetaDeck_mul E hn kill
      (dvd_mul_of_dvd_right dv l) dv,ih,pow_succ _ l]

private theorem powerPull (E : Curve)
    (vi : v.Integral True (fun _ => Color.E) color)
    (even : Even (d^2)) (std : (d^2 • v.sq).Standard True color)
    (s : ((Color.E.curve E).X KB).Fn) (l : ℕ) :
    C05Coupling.rowPull E .E v (l*d^2) (s^l) = (C05Coupling.rowPull E .E v (d^2) s)^l := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  unfold C05Coupling.rowPull
  rw [mul_smul,mul_smul,E.width_nsmul kbI std]
  exact (E.ready_row kbI (a := .E) vi even).cpull_pow s l

private theorem powerDegree (p : Ec.dyadic E) (hd : usable p d)
    (vi : v.Integral True (fun _ => Color.E) color)
    (even : Even (d^2)) (std : (d^2 • v.sq).Standard True color)
    (f : (E.X KB).Fn) (l : ℕ) :
    C05Coupling.rowPull E .E v (l*d^2)
      (C05Coupling.Deck.thetaDeck E (l*d^2) (-(E.points KB p.val)) (f^(l*d^2))) =
      (C05Coupling.rowPull E .E v (d^2)
        (C05Coupling.Deck.thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2))))^l := by
  erw [deckPower p hd f l]
  exact powerPull E vi even std
    (C05Coupling.Deck.thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2))) l

/-- Every nonnegative rational depth uses powers of a single
    unit-depth wall on a cofinal set, including the zero power. -/
theorem wallPower (p : Ec.dyadic E) (row : b.Row v) (hd : usable p d) (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, ∃ l : ℕ, l*d^2 = k r D ∧
      (l : ℝ) * d^2 = (r : ℝ) * D^2 ∧
      Ec.dLine E D (r • v.sq) = l • Ec.dLine E d v.sq ∧
      wall E (gauge E) .E v p.val r D = (wall E (gauge E) .E v p.val 1 d)^l := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  have vi : v.Integral True (fun _ => Color.E) color :=
    ⟨row.integral.color,fun i j => row.integral.mem i j⟩
  have even : Even (d^2) := by
    rw [← hd.2.1]
    exact (show Even (8 : ℕ) by decide).mul_right _
  have std : (d^2 • v.sq).Standard True color := by
    obtain ⟨m,hm⟩ := even
    rw [hm,← mul_two,mul_smul]
    exact vi.sq.doubled.standard.nsmul _
  filter_upwards [P709.wallDegrees hr (d^2) (pow_pos hd.1 _)] with D h
  obtain ⟨l,eq⟩ := h.2
  rw [mul_comm] at eq
  have sq : (D^2 : ℕ) • (r • v.sq) = k r D • v.sq := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.cast_pow,← h.1,Nat.cast_smul_eq_nsmul]
  refine ⟨l,eq.symm,?_,?_,?_⟩
  · have rat : (l : ℚ) * d^2 = r * D^2 := by
      rw [← Nat.cast_pow,← Nat.cast_mul,← eq,h.1,mul_comm]
    have cast := congrArg (fun t : ℚ => (t : ℝ)) rat
    push_cast at cast
    exact cast
  · unfold Ec.dLine Ec.wLine
    rw [sq,eq,mul_smul]
    exact E.width_nsmul kbI std l
  let f : (E.X KB).Fn := theta E (gauge E) .E KB
  let W (i : ℕ) := C05Coupling.rowPull E .E v i
    (C05Coupling.Deck.thetaDeck E i (-(E.points KB p.val)) (f^i))
  change W (k r D) = W (k 1 d)^l
  rw [eq,hd.2.1]
  exact powerDegree p hd vi even std f l

private theorem lossPower {t : SeedC03.RP} (l D : ℕ)
    (he : (l : ℝ)*d^2 = (r : ℝ)*D^2) :
    archLoss t (Real.exp (C * (d : ℝ)^2)) ^ l =
      archLoss t (Real.exp ((r : ℝ)*C * D^2)) := by
  cases t with
  | some p => exact one_pow _
  | none =>
    unfold archLoss
    rw [← Real.exp_nat_mul, mul_left_comm,he]
    ring_nf

/-- A single section, with no bounded denominator allowed at a
    finite place, supplies all large levels at every depth. -/
theorem ofLevel (p : Ec.dyadic E) (row : b.Row v) (hd : usable p d)
    {F : SeedC03.NF} (fieldDef : (wall E (gauge E) .E v p.val 1 d).Over F)
    (nice : (Ec.dLine E d v.sq).Nice (wall E (gauge E) .E v p.val 1 d)
      (C*(d : ℝ)^2)) (hr : 0 ≤ r) :
    Good (r • v.sq) (wall E (gauge E) .E v p.val r) ((r : ℝ)*C) := by
  have vi : v.Integral True (fun _ => Color.E) color :=
    ⟨row.integral.color,fun i j => row.integral.mem i j⟩
  refine ⟨vi.sq.coeff.rat_smul _,wallSectionMem p row hr,⟨F,?_⟩,1,one_pos,?_⟩
  · filter_upwards [wallPower p row hd hr] with D h
    obtain ⟨l,_,_,_,eq⟩ := h
    rw [eq]
    exact fieldDef.pow l
  filter_upwards [wallPower p row hd hr] with D h
  obtain ⟨l,_,he,line,eq⟩ := h
  intro t w x
  rw [line,eq,Line.size_pow,S3VerbatimGauge.kCost_one,one_mul,← lossPower l D he]
  exact pow_le_pow_left₀ (Line.size_nonneg ..) (nice.le w x) _

private theorem dropCharge {x y z : ℝ} (hy : 0 < y)
    (h : ∀ N : ℕ, ∃ l : ℕ, N ≤ l ∧ x^l ≤ z*y^l) : x ≤ y := by
  by_contra! lt
  have above : 1 < x / y := (one_lt_div hy).mpr lt
  obtain ⟨m,big⟩ := pow_unbounded_of_one_lt z above
  obtain ⟨l,ml,le⟩ := h m
  have larger := big.trans_le (pow_le_pow_right₀ above.le ml)
  rw [div_pow] at larger
  exact larger.not_ge ((div_le_iff₀ (pow_pos hy _)).mpr le)

/-- Taking unbounded powers removes every fixed local loss, including
    the finite-place part. No limit or continuity assumption on the
    chosen gauge is used. -/
theorem toLevel (p : Ec.dyadic E) (row : b.Row v) (hd : usable p d)
    (good : Good ((1 : ℚ) • v.sq) (wall E (gauge E) .E v p.val 1) C) :
    (Ec.dLine E d v.sq).Nice (wall E (gauge E) .E v p.val 1 d) (C*(d : ℝ)^2) := by
  have mem : wall E (gauge E) .E v p.val 1 d ∈ (Ec.dLine E d v.sq).sects := by
    let _ : CubeLaw := SeedEcTower.cubeLaw
    have vi : v.Integral kbI.isSome (fun _ => Color.E) color :=
      ⟨row.integral.color,fun i j => row.integral.mem i j⟩
    obtain ⟨n,hn,kill,dv⟩ := hd.2.2
    have even : Even (d^2) := by
      rw [← hd.2.1]
      exact (show Even (8 : ℕ) by decide).mul_right _
    have th : theta E (gauge E) .E KB ∈ (E.theta KB).sects := by
      change (((gauge E).normScale .E : ℕ) : KB) • E.sz KB ∈ (E.theta KB).sects
      rw [Nat.cast_smul_eq_nsmul]
      exact (E.theta KB).sects.nsmul_mem (E.sz_mem KB) _
    unfold wall
    rw [hd.2.1]
    exact (E.ready_row kbI (a := .E) vi even).cpull_mem
      (C05Coupling.Deck.thetaDeck_mem E hn kill dv (Line.pow_mem th _))
  refine ⟨mem,?_⟩
  intro t w x
  obtain ⟨m,_,hb⟩ := good.bound
  apply dropCharge (z := kCost t m) (by cases t <;> simp [archLoss,Real.exp_pos])
  intro N
  obtain ⟨D,⟨⟨h,hw⟩,deg⟩,pos,dv⟩ :=
    (((hb.and (wallPower p row hd zero_le_one)).and (P709.wallDegrees zero_le_one 1 one_pos)).and
      (divFilter.eventually_pos.and
        (divFilter.eventually_dvd (show 0 < (N+1)*d by exact mul_pos (by omega) hd.1)))).exists
  obtain ⟨l,eq,he,line,power⟩ := hw
  refine ⟨l,?_,?_⟩
  · have eqD : k 1 D = D^2 := by
      apply Nat.cast_injective (R := ℚ)
      rw [deg.1,mul_one,Nat.cast_pow]
    have bound := Nat.pow_le_pow_left (Nat.le_of_dvd pos dv) 2
    rw [mul_pow,← eqD,← eq] at bound
    have big := le_of_mul_le_mul_right bound (pow_pos hd.1 _)
    exact le_trans (by nlinarith : N ≤ (N+1)^2) big
  have h' := h w x
  rw [line,power,Line.size_pow] at h'
  rw [lossPower l D he,Rat.cast_one,one_mul]
  exact h'

/-- Only one genuine section on each row and at each dyadic point.
    The level and the number field may depend on both inputs. -/
def singleLevel (E : Curve) : Prop :=
  ∀ {b : Frame 0} {v : QRow ℕ} (p : Ec.dyadic E), b.Row v →
    ∃ d : ℕ, usable p d ∧
      (∃ F : SeedC03.NF, (wall E (gauge E) .E v p.val 1 d).Over F) ∧
      ∃ C : ℝ, (Ec.dLine E d v.sq).Nice (wall E (gauge E) .E v p.val 1 d) (C*(d : ℝ)^2)

theorem level_iff (E : Curve) (a : ℕ) :
    WallAdmissible (gauge E) a ↔ singleLevel E := by
  rw [wall_iff a 0]
  constructor
  · intro all b v p row
    obtain ⟨C,h⟩ := all p row (le_of_lt one_pos)
    have ok := (gauge_good_iff ..).mp h
    obtain ⟨F,f⟩ := ok.isOver
    obtain ⟨d,hd,fieldDef⟩ := ((manyLevels p).and f).exists
    exact ⟨d,hd,⟨F,fieldDef⟩,C,toLevel p row hd ok⟩
  intro data b v r p row hr
  obtain ⟨d,hd,⟨F,fieldDef⟩,C,nice⟩ := data p row
  exact ⟨_,(gauge_good_iff ..).mpr (ofLevel p row hd fieldDef nice hr)⟩

end

theorem stitch (walls : ∀ E : Curve, singleLevel E) (joint : ForRooms atTarget) :
    ForRooms localData := by
  refine room_iff.mpr ⟨exactTarget.mp joint,?_⟩
  intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit fixed tapes r same good
  exact (level_iff U.E 0).mpr (walls U.E)

section
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15.LitMult (wall k theta)

/-- At nonzero dyadic sites the literal wall section is nonzero.
    The deck factor is a unit, and evaluation
    at the origin avoids the translated divisor. -/
theorem wallAtOrigin {E : Curve} (p : Ec.dyadic E) (nz : p.val ≠ 0)
    (v : QRow ℕ) (r : ℚ) (D : ℕ) :
    wall E (gauge E) .E v p.val r D (R := LR.self KB) 0 ≠ 0 := by
  let n := k r D
  let t := -(E.points KB p.val)
  let f : (E.X KB).Fn := theta E (gauge E) .E KB
  have z : (Space.translate t).comap (E.sz KB) (R := LR.self KB) 0 ≠ 0 := by
    change E.zAt p.val.toProj (R := .of KB KB) (0 : E.Point KB).toProj ≠ 0
    exact mt (Curve.zAt_eq_zero_point p.val 0).mp (Ne.symm nz)
  have q : f (Space.translate t (R := LR.self KB) 0) ≠ 0 := by
    change ((((gauge E).normScale .E : ℕ) : KB) • E.sz KB)
      (Space.translate t (R := LR.self KB) 0) ≠ 0
    rw [Fn.smul_apply]
    change (((gauge E).normScale .E : ℕ) : KB) *
      ((Space.translate t).comap (E.sz KB) (R := LR.self KB) 0) ≠ 0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr ((gauge E).normScale_pos .E).ne') z
  have translated : C05Coupling.Deck.thetaDeck E n t (f^n) (R := LR.self KB) 0 ≠ 0 := by
    rw [C05Coupling.Deck.thetaDeck_def,Fn.mul_apply,Hom.comap_apply,Fn.pow_apply]
    exact mul_ne_zero ((C05Coupling.Deck.shiftFactor_isUnit ..).map
      (Fn.eval (X := E.X KB) (R := LR.self KB) 0)).ne_zero (pow_ne_zero n q)
  change LitMult.rowPull E .E v n (C05Coupling.Deck.thetaDeck E n t (f^n))
    (R := LR.self KB) 0 ≠ 0
  erw [LitMult.rowPull,Line.cpull_apply,CenterProof.canonO,one_mul,
    (E.row_additive kbI .E color v).map_zero]
  exact translated

theorem inhabitedLevel (E : Curve) (j : ℕ) :
    ∃ (b : Frame 0) (v : QRow ℕ) (p : Ec.dyadic E) (d : ℕ),
      b.Row v ∧ p.val ≠ 0 ∧ addOrderOf p.val = 2^(j+1) ∧ usable p d ∧
      wall E (gauge E) .E v p.val 1 d ∈ (Ec.dLine E d v.sq).sects ∧
      wall E (gauge E) .E v p.val 1 d (R := LR.self KB) 0 ≠ 0 := by
  obtain ⟨p,nz,order,b,v,row,mem⟩ := depthWitness E j
  obtain ⟨d,hd,inside⟩ := ((manyLevels p).and mem).exists
  rw [one_smul] at inside
  exact ⟨b,v,p,d,row,nz,order,hd,inside,wallAtOrigin p nz v 1 d⟩

end

/- Route B uses the corrected all-determinants input. The fixed
   p709 quantifiers above are never converted to these quantifiers. -/
theorem clean_iff :
    S3CleanFront.ForRooms localData ↔ S3CleanFront.ForRooms atTarget ∧
      S3CleanFront.ForRooms (fun T _ _ _ => singleLevel T.E) := by
  constructor
  · intro job
    constructor
    · intro ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
        book sep input G R F full haar trc ready unit det tapes r same good
      obtain ⟨pr,D,co,tc,scaled,rc,h,M,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,plan⟩ :=
        @job ev up U laws levels bridge n hn W dc dense trim monster tor sc Ps reg Y K
          book sep input G R F full haar trc ready unit det tapes r same good
      have cfg := P709.finalOfInput input hn sat bk lin
      obtain ⟨L,ok,mark,s⟩ := paste plan
      have j := buildAt L cfg pr k ml ll me aux cp ok mark
      exact ⟨D,co,tc,scaled,rc,_,_,j,s⟩
    intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
      book sep input G R F full haar trc ready unit det tapes r same good
    have data := @job ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
      Y K book sep input G R F full haar trc ready unit det tapes r same good
    intro b v p row
    exact (level_iff U.E n).mp data.1.2.2.2 p row
  rintro ⟨job,walls⟩ ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit det tapes r same good
  have out := @job ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit det tapes r same good
  have wall := @walls ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit det tapes r same good
  exact ofTarget out ((level_iff U.E n).mpr wall)

theorem cleanStitch (walls : ∀ E : Curve, singleLevel E)
    (joint : S3CleanFront.ForRooms atTarget) : S3CleanFront.ForRooms localData := by
  refine clean_iff.mpr ⟨joint,?_⟩
  intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit det tapes r same good
  exact walls U.E

theorem cleanAssemble (pr : S3CleanFront.ForRooms (fun T _ _ a => prices T a))
    (rows : S3CleanFront.ForRooms prepared) : S3CleanFront.ForRooms localData := by
  intro ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg Y K
    book sep input G R F full haar trc ready unit det tapes r same good
  have cost := @pr ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
    Y K book sep input G R F full haar trc ready unit det tapes r same good
  obtain ⟨C,cc,tc,ss,rc,h,N,geo,ok⟩ :=
    @rows ev up U laws levels bridge n hn D co dense trim monster tor sc Ps reg
      Y K book sep input G R F full haar trc ready unit det tapes r same good
  exact ⟨cost,C,cc,tc,ss,rc,h,N,geo,plans_iff_samples.mpr ok⟩

theorem cleanRank (supply : P709Front.CommonSupply)
    (seeds : @S3CleanFront.ReadoutSeeds P709Front.evaluation)
    (rooms : RoomTask) (trace : TraceTask)
    (walls : ∀ E : Curve, singleLevel E)
    (joint : S3CleanFront.ForRooms atTarget) :
    LowerDirectFasttrack.RankLowerIndependentRationalProp :=
  S3CleanFront.rankOfReadout supply seeds rooms trace (cleanStitch walls joint)

end Conjectures.Bsd.S3LocalData
end

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM EC/Coord/OverWidth, EC/Metric/{Canon,Deck,Theta}, EC/Local/V
   and LitMult/Proof. All operations use the compact room interfaces. -/

noncomputable section

namespace Conjectures.Bsd.S3ForRoomsSingleLevel

open CategoryTheory Filter
open SeedC03 (NF RP Abs)
open SeedEcTower SeedEcTower.AG SeedEcTower.AG.Space
open MegaC14C15 MegaC14C15.LitMult
open C05Coupling.Deck
open S3LocalData
open S3VerbatimGauge (gauge)
open scoped Classical

variable {E : Curve} {b : Mix.Frame 0} {v : QRow ℕ} {d : ℕ}

private theorem marked (h : b.Row v) :
    v.Integral kbI.isSome (fun _ => Color.E) color :=
  ⟨h.integral.color, fun i j => h.integral.mem i j⟩

private theorem squareEven {p : Ec.dyadic E} (hd : usable p d) : Even (d^2) := by
  rw [← hd.2.1]
  exact (show Even (8 : ℕ) by decide).mul_right _

/- A single finite extension suffices for the coordinate system and the point.
   The degree and the choice of the row do not enter this field. -/
private theorem fixes (P : E.Point KB) :
    ∃ F : NF, ∀ σ ∈ F.field.fixingSubgroup,
      kbI.map σ.toRingHom = kbI ∧ E.map σ.toRingHom P = P := by
  have aux (x y : KB) : ∃ F : NF, ∀ σ ∈ F.field.fixingSubgroup,
      kbI.map σ.toRingHom = kbI ∧ σ x = x ∧ σ y = y := by
    have fin : ({kbRootI.val,x,y} : Set KB).Finite := Set.toFinite _
    refine ⟨NF.adjoin fin, fun σ h => ?_⟩
    have eq (z : KB) (hz : z ∈ ({kbRootI.val,x,y} : Set KB)) : σ z = z :=
      ((NF.adjoin fin).field.mem_fixingSubgroup_iff σ).mp h z (NF.subset_adjoin fin hz)
    have hI : kbRootI.map σ.toRingHom = kbRootI := RootI.ext (eq kbRootI.val (by simp))
    exact ⟨congrArg OptI.some hI,eq x (by simp),eq y (by simp)⟩
  cases P with
  | zero =>
    obtain ⟨F,h⟩ := aux 0 0
    exact ⟨F, fun σ e => ⟨(h σ e).1,rfl⟩⟩
  | some x y h =>
    obtain ⟨F,hF⟩ := aux x y
    refine ⟨F, fun σ e => ?_⟩
    obtain ⟨i,hx,hy⟩ := hF σ e
    refine ⟨i,?_⟩
    change WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ =
      WeierstrassCurve.Affine.Point.some x y h
    simp only [hx,hy]

private theorem canonFixed {L : Line (E.X KB)} (h : L.Ready 0)
    (φ : KB →+* KB) (e : L.base φ = L) :
    (E.X KB).extend φ (L.canon 0) = L.canon 0 := by
  rw [h.extend_canon, e]
  rfl

private theorem deckFixed (P : E.Point KB) (φ : KB →+* KB) (hp : E.map φ P = P)
    (f : (E.X KB).Fn) (hf : (E.X KB).extend φ f = f)
    {n m : ℕ} (hn : 0 < n) (kill : n • -(E.points KB P) = 0) :
    (E.X KB).extend φ (thetaDeck E (n^2*m) (-(E.points KB P)) f) =
      thetaDeck E (n^2*m) (-(E.points KB P)) f := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  have h := ready_theta_deg (A := KB) E n m
  have eq : ((n^2*m) • E.theta KB - (m • E.theta KB).pull (n • 𝟙 _)).base φ =
      (n^2*m) • E.theta KB - (m • E.theta KB).pull (n • 𝟙 _) := by
    rw [Line.base_sub,Line.base_pull,Line.base_nsmul,Line.base_nsmul,Hom.base_nsmul,
        E.base_theta]
    rfl
  have sym : ((m • E.theta KB).pull (n • 𝟙 _) - (n^2*m) • E.theta KB).base φ =
      (m • E.theta KB).pull (n • 𝟙 _) - (n^2*m) • E.theta KB := by
    rw [Line.base_sub,Line.base_pull,Line.base_nsmul,Line.base_nsmul,Hom.base_nsmul,
        E.base_theta]
    rfl
  rw [thetaDeck_eq E hn kill,shift_def',map_mul,canonFixed h φ eq,extend_comap,
    map_mul,canonFixed h.symm φ sym,hf,base_translate,Hom.base_neg,E.base_points,hp]
  rfl

theorem fieldAt (p : Ec.dyadic E) : ∃ F : NF, ∀ {b : Mix.Frame 0} {v : QRow ℕ}
    {d : ℕ}, b.Row v → usable p d → (wall E (gauge E) .E v p.val 1 d).Over F := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  obtain ⟨F,hF⟩ := fixes p.val
  refine ⟨F,?_⟩
  intro b v d row hd σ hσ
  obtain ⟨hi,hp⟩ := hF σ hσ
  let f : (E.X KB).Fn := theta E (gauge E) .E KB
  have hf : (E.X KB).extend σ.toRingHom (f^(d^2)) = f^(d^2) := by
    unfold f theta
    erw [map_pow,extend_smul,map_natCast,E.extend_sz]
    rfl
  have hs : (E.X KB).extend σ.toRingHom
      (thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2))) =
      thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2)) := by
    obtain ⟨n,hn,kill,m,hm⟩ := hd.2.2
    exact hm.symm ▸ deckFixed (m := m) p.val σ.toRingHom hp _ hf hn kill
  have h := E.ready_row kbI (a := .E) (marked row) (squareEven hd)
  unfold wall
  rw [hd.2.1]
  change (E.powX KB color).extend σ.toRingHom
    ((d^2 • E.theta KB).cpull (E.row kbI .E color v) (E.width kbI color (d^2 • v.sq)) 0
      (thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2)))) = _
  erw [h.extend_cpull,Line.base_nsmul,E.base_theta,E.base_row,E.base_width,hi,hs]
  rfl

section Isometry
variable {X Y : Space KB} [X.Group] [Y.Group] [X.ProperConnected] [X.ValProper]
    [Y.ProperConnected] [Y.ValProper] {r : RP}

private theorem sizeCanon {L M : Line X} (h : (M-L).Ready 0) (w : Abs r)
    (s : X.Fn) (x : X (LR.self KB)) :
    M.size w ((M-L).canon 0 * s) x = L.size w s x :=
  Line.size_rigid_mul h.rigid.mem h.rigid.isUnit
    (congrArg (Fn.eval (⟨⟩ : pt KB (LR.self KB))) h.rigid.comap_eq) w s x

private theorem sizePull {L : Line X} {M : Line Y} {f : Y ⟶ X}
    (h : (M - L.pull f).Ready 0) (hl : L.Canonical) (hf : f.Additive)
    (w : Abs r) (s : X.Fn) (y : Y (LR.self KB)) :
    M.size w (L.cpull f M 0 s) y = L.size w s (f y) := by
  rw [Line.cpull_def,sizeCanon h,hl.size_pull hf]

private theorem sizeShift {L M : Line X} {n : ℕ} {t : pt KB ⟶ X}
    (h : (L - M.pull (n • 𝟙 X)).Ready 0) (hm : M.Canonical) (ht : n • t = 0)
    (w : Abs r) (s : X.Fn) (x : X (LR.self KB)) :
    L.size w (shift L (M.pull (n • 𝟙 X)) t s) x = L.size w s (Space.translate t x) := by
  rw [shift_def',sizeCanon h,← sizeCanon h.symm]
  simp only [Line.size,Hom.comap_apply,hm.gauge_pull (Hom.Additive.id.nsmul n)]
  rw [← Space.comp_apply, translate_nsmul ht]

private theorem sizeDeck (hl : (E.theta KB).Canonical) {n k : ℕ} {t : pt KB ⟶ E.X KB}
    (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ k) (w : Abs r)
    (f : (E.X KB).Fn) (x : E.X KB (.self KB)) :
    (k • E.theta KB).size w (thetaDeck E k t f) x =
      (k • E.theta KB).size w f (Space.translate t x) := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  obtain ⟨m,rfl⟩ := hd
  rw [thetaDeck_eq E hn ht]
  exact sizeShift (ready_theta_deg E ..) (hl.nsmul m) ht w f x

/-- Exact metric identity at a usable level, including zero translation. -/
theorem wallSize (hl : (E.theta KB).Canonical) (p : Ec.dyadic E)
    (row : b.Row v) (hd : usable p d) (w : Abs r) (x : Ec.world E (.self KB)) :
    (Ec.dLine E d v.sq).size w (wall E (gauge E) .E v p.val 1 d) x =
      (E.theta KB).size w (theta E (gauge E) .E KB)
        (Space.translate (-(E.points KB p.val)) (E.row kbI .E color v x)) ^ (d^2) := by
  let _ : CubeLaw := SeedEcTower.cubeLaw
  obtain ⟨n,hn,kill,dv⟩ := hd.2.2
  have h := E.ready_row kbI (a := .E) (marked row) (squareEven hd)
  unfold wall
  rw [hd.2.1]
  let f : (E.X KB).Fn := theta E (gauge E) .E KB
  change (E.width kbI color (d^2 • v.sq)).size w
    ((d^2 • E.theta KB).cpull (E.row kbI .E color v) _ 0
      (thetaDeck E (d^2) (-(E.points KB p.val)) (f^(d^2)))) x = _
  erw [sizePull h (hl.nsmul _) (E.row_additive ..),sizeDeck hl hn kill dv,Line.size_pow]

end Isometry

private theorem niceOfTheta (hl : (E.theta KB).Canonical)
    {C : ℝ} (ht : (E.theta KB).Nice (theta E (gauge E) .E KB) C)
    (p : Ec.dyadic E) (row : b.Row v) (hd : usable p d) :
    (Ec.dLine E d v.sq).Nice (wall E (gauge E) .E v p.val 1 d) (C * (d : ℝ)^2) := by
  constructor
  · let _ : CubeLaw := SeedEcTower.cubeLaw
    obtain ⟨n,hn,kill,dv⟩ := hd.2.2
    unfold wall
    rw [hd.2.1]
    exact (E.ready_row kbI (a := .E) (marked row) (squareEven hd)).cpull_mem
      (thetaDeck_mem E hn kill dv (Line.pow_mem ht.mem _))
  intro r w x
  rw [wallSize hl p row hd]
  refine (pow_le_pow_left₀ (Line.size_nonneg ..) (ht.le w _) (d^2)).trans ?_
  cases r with
  | none =>
    simp only [S3VerbatimGauge.archLoss_none, ← Real.exp_nat_mul, Nat.cast_pow]
    exact le_of_eq (congrArg Real.exp (mul_comm ..))
  | some p => simp

/- Normalize the Kummer pencil first. Its doubling error is uniformly
   bounded at every place by a single arithmetic cost. Summing this
   error along the orbit gives the rigidified metric. -/
section Orbit

private def series {α : Type} (D : α → α) (e : α → ℝ) (x : α) : ℝ :=
  ∑' i : ℕ, (1/4 : ℝ)^i * e (D^[i] x)

private theorem seriesSpec {α : Type} (D : α → α) {e : α → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ x, |e x| ≤ B) (x : α) :
    |series D e x| ≤ 4 * B ∧ series D e x = e x + (1/4) * series D e (D x) := by
  have maj := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num)
    (by norm_num)).mul_right B
  have le (i : ℕ) : ‖(1/4 : ℝ)^i * e (D^[i] x)‖ ≤ (1/4 : ℝ)^i * B := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (1/4 : ℝ)^i by positivity)]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  have summ := Summable.of_norm_bounded maj.summable le
  constructor
  · rw [← Real.norm_eq_abs]
    exact (tsum_of_norm_bounded maj le).trans (by linarith)
  unfold series
  rw [summ.tsum_eq_zero_add, pow_zero, one_mul, Function.iterate_zero_apply, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [Function.iterate_succ_apply,pow_succ', mul_assoc]

private theorem multiples {X : Space KB} {L : Line X} {g : Gauge X}
    (h : Gauge.Tame L g) (n : ℕ) : Gauge.Tame (n • L) (n • g) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact Gauge.Tame.zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

private theorem unitBounds {X : Space KB} [X.ValProper] {L : Line X} {g : Gauge X}
    {u : X.Fn} (ht : Gauge.Tame L g) (hu : u ∈ L.sects) (un : IsUnit u) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (w : Abs r) x, w.abs (u x) * g.weight w x ∈
      Set.Icc (kCost r N)⁻¹ (kCost r N) := by
  obtain ⟨n,hn,up⟩ := ht.bound hu
  obtain ⟨m,hm,lo⟩ := ht.lower (fun _ : Unit => u) (fun _ => hu)
    (fun _ x => ⟨(),(Fn.isUnit_iff u).mp un x⟩)
  have pos := Nat.mul_pos hn hm
  refine ⟨n*m,pos,?_⟩
  intro r w x
  obtain ⟨_,low⟩ := lo w x
  have step := one_div_le_one_div_of_le (S3VerbatimGauge.kCost_pos r hm)
    (S3VerbatimGauge.kCost_mono r pos (dvd_mul_left ..))
  rw [one_div,one_div] at step
  exact ⟨step.trans low,
    (up w x).trans (S3VerbatimGauge.kCost_mono r pos (dvd_mul_right ..))⟩

end Orbit

section Kummer

open S3VerbatimGauge (kCost_pos one_le_kCost kCost_mono kCost_mul kCost_pow)

private def height (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) : ℝ :=
  max (w.abs (E.sk KB false x)) (w.abs (E.sk KB true x))

private theorem gen (E : Curve) {R : LR KB} (x : E.X KB R) :
    IsUnit (E.sk KB false x) ∨ IsUnit (E.sk KB true x) := by
  obtain ⟨_|_,h⟩ := x.kum_prim
  · exact .inl h
  · exact .inr h

private theorem heightPos (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) :
    0 < height E w x := by
  rcases gen E x with h | h
  · exact lt_max_of_lt_left (w.abs.pos h.ne_zero)
  · exact lt_max_of_lt_right (w.abs.pos h.ne_zero)

private def naive (E : Curve) : Gauge (E.X KB) :=
  fun _ w x => -Real.log (height E w x) / 2

private theorem normalized (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) :
    height E w x * (naive E).weight w x ^ 2 = 1 := by
  unfold Gauge.weight naive
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ) * (-Real.log (height E w x) / 2) = -Real.log (height E w x) by ring,
    Real.exp_neg,Real.exp_log (heightPos ..),mul_inv_cancel₀ (heightPos ..).ne']

private theorem naiveTame (E : Curve) : Gauge.Tame (E.theta KB) (naive E) := by
  apply Gauge.Tame.pencil (s := E.sk KB false) (t := E.sk KB true)
  refine ⟨E.sk_mem ..,E.sk_mem ..,fun _ x => gen E x,1,one_pos,?_⟩
  intro r w x
  change height E w x * (naive E).weight w x ^ 2 ∈ _
  simp only [normalized, S3VerbatimGauge.kCost_one,inv_one,Set.mem_Icc,le_refl,and_self]

private def ratio (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) : ℝ :=
  w.abs (Curve.sqFactor (E := E) (𝟙 (E.X KB)) (𝟙 _) x) *
    ((naive E).weight w x ^ 8 / (naive E).weight w (2 • x) ^ 2)

private theorem ratioPos (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) :
    0 < ratio E w x :=
  mul_pos (w.abs.pos (Units.ne_zero _))
    (div_pos (pow_pos (Gauge.pos ..) _) (pow_pos (Gauge.pos ..) _))

private theorem doublingMem (E : Curve) :
    Curve.sqFactor (E := E) (𝟙 (E.X KB)) (𝟙 _) ∈
      (8 • E.theta KB - (2 • E.theta KB).pull (2 • 𝟙 _)).sects := by
  rw [two_nsmul (𝟙 _), Line.pull_nsmul]
  exact Curve.dupFactor_mem (𝟙 _)

private theorem logBound (E : Curve) :
    ∃ N, 0 < N ∧ ∀ ⦃r⦄ (w : Abs r) x, |Real.log (ratio E w x)| ≤ Real.log (kCost r N) := by
  have h := naiveTame E
  have t := (multiples h 8).add (((multiples h 2).pull (2 • 𝟙 _)).neg)
  obtain ⟨N,hn,bound⟩ := unitBounds t (doublingMem E) (Curve.sqFactor_isUnit ..)
  refine ⟨N,hn,?_⟩
  intro r w x
  have cmp : ratio E w x ∈ Set.Icc (kCost r N)⁻¹ (kCost r N) := by
    have z := bound w x
    rw [Gauge.weight_add,Gauge.weight_neg,Gauge.weight_pull,Gauge.weight_nsmul,
      Gauge.weight_nsmul,Hom.nsmul_apply,Space.id_apply,← div_eq_mul_inv] at z
    exact z
  refine abs_le.mpr ⟨?_, Real.log_le_log (ratioPos ..) cmp.2⟩
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr (kCost_pos _ hn)) cmp.1

private def adj (E : Curve) {r : RP} (w : Abs r) :=
  series (fun x : E.X KB (.self KB) => 2 • x) (fun x => Real.log (ratio E w x))

private def metric (E : Curve) : Gauge (E.X KB) :=
  fun r w x => naive E r w x - adj E w x / 8

private theorem corrected (E : Curve) {r : RP} (w : Abs r) (x : E.X KB (.self KB)) :
    (metric E).weight w x = (naive E).weight w x / Real.exp (adj E w x / 8) :=
  Real.exp_sub ..

private theorem thetaMetric (E : Curve) : Gauge.IsCanonical (E.theta KB) (metric E) := by
  obtain ⟨N,hn,bound⟩ := logBound E
  have h {r : RP} (w : Abs r) (x : E.X KB (.self KB)) :
      |adj E w x| ≤ 4 * Real.log (kCost r N) ∧
        adj E w x = Real.log (ratio E w x) + (1/4) * adj E w (2 • x) :=
    seriesSpec (fun x => 2 • x) (Real.log_nonneg (one_le_kCost _ hn)) (bound w) x
  constructor
  · apply Gauge.Tame.pencil (s := E.sk KB false) (t := E.sk KB true)
    refine ⟨E.sk_mem ..,E.sk_mem ..,fun _ x => gen E x,N,hn,?_⟩
    intro r w x
    change height E w x * (metric E).weight w x ^ 2 ∈ _
    rw [corrected,div_pow,← mul_div_assoc,normalized,one_div,← Real.exp_nat_mul,
      ← Real.exp_neg]
    have hb := abs_le.mp (h w x).1
    have eq := Real.exp_log (kCost_pos r hn)
    push_cast
    constructor
    · rw [← eq, ← Real.exp_neg, Real.exp_le_exp]
      linarith [hb.2]
    · exact (Real.exp_le_exp.mpr (by linarith [hb.1])).trans_eq eq
  refine ⟨_,doublingMem E,Curve.sqFactor_isUnit ..,?_,?_⟩
  · change ((0 : E.Proj KB).sqFactor 0 : KB) = 1
    simp
  intro r w x
  have num := (h w x).2
  have eq : ratio E w x = Real.exp (adj E w x / 8) ^ 8 / Real.exp (adj E w (2 • x) / 8) ^ 2 := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_log (ratioPos E w x)]
    push_cast
    congr 1
    linarith
  unfold ratio at eq
  rw [corrected,corrected,div_pow,div_pow,← mul_div_assoc]
  rw [← mul_div_assoc] at eq
  have pos := (naive E).pos w (2 • x)
  exact (div_eq_div_iff (pow_pos (Real.exp_pos _) _).ne'
    (pow_pos (Real.exp_pos _) _).ne').mpr
      ((div_eq_div_iff (pow_pos pos _).ne' (pow_pos (Real.exp_pos _) _).ne').mp eq
        |>.trans (mul_comm ..))

theorem thetaCanonical (E : Curve) : (E.theta KB).Canonical := ⟨_,thetaMetric E⟩

end Kummer

section Local

open SeedC03.RankCircuits (Cp)
open scoped SeedC03.RankCircuits
open S3VerbatimGauge (kCost_some kCost_none kCost_pow one_le_kCost kCost_pos kCost_mono kCost_p)

variable {p : Nat.Primes} (w : Abs (some p))

private theorem absNat (n : ℕ) : w.abs n = ‖(n : ℚ_[p.val])‖ := by
  obtain ⟨σ,hσ⟩ := w.isEmb
  rw [hσ,map_natCast]
  change ‖(n : Cp p)‖ = _
  simpa using norm_algebraMap (Cp p) (n : ℚ_[p.val])

private theorem absInt (n : ℤ) : w.abs n = ‖(n : ℚ_[p.val])‖ := by
  obtain ⟨σ,hσ⟩ := w.isEmb
  rw [hσ,map_intCast]
  change ‖(n : Cp p)‖ = _
  simpa using norm_algebraMap (Cp p) (n : ℚ_[p.val])

private def valuationRing : ValuationSubring KB :=
  { add_mem' := fun hx hy => (w.nonarch _ _).trans (max_le hx hy)
    carrier := {x | w.abs x ≤ 1}
    zero_mem' := show w.abs 0 ≤ 1 by simp
    one_mem' := show w.abs 1 ≤ 1 by simp
    mul_mem' := by
      intro x y hx hy
      change w.abs _ ≤ _
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.abs.nonneg _) hx).trans hy
    neg_mem' := by
      intro x hx
      change w.abs (-x) ≤ _
      rwa [AbsoluteValue.map_neg]
    mem_or_inv_mem' := by
      intro x
      rcases le_total (w.abs x) 1 with hx|hx
      · exact .inl hx
      · right
        change w.abs _ ≤ _
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ hx }

private theorem intLe (x : valuationRing w) : w.abs ((valuationRing w).subtype x) ≤ 1 :=
  x.property

private theorem unitIff (x : valuationRing w) :
    IsUnit x ↔ w.abs ((valuationRing w).subtype x) = 1 := by
  let φ := (valuationRing w).subtype
  constructor
  · intro h
    obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp h
    refine le_antisymm (intLe w x) ?_
    calc
      1 = w.abs (φ (x*y)) := by rw [← hy,map_one,map_one]
      _ ≤ _ := by
        rw [map_mul,map_mul]
        exact mul_le_of_le_one_right (w.abs.nonneg _) (intLe w y)
  intro h
  have ne : φ x ≠ 0 := fun z => one_ne_zero (h.symm.trans ((congrArg w.abs z).trans (map_zero _)))
  have inv : (φ x)⁻¹ ∈ valuationRing w := by
    change w.abs (φ x)⁻¹ ≤ 1
    rw [map_inv₀,show w.abs (φ x) = 1 from h, inv_one]
  refine isUnit_iff_dvd_one.mpr ⟨⟨_,inv⟩,?_⟩
  apply (valuationRing w).subtype_injective
  rw [map_one,map_mul]
  exact (mul_inv_cancel₀ ne).symm

private theorem smooth (hp : CurveGood E p) : E.Smooth (valuationRing w) := by
  have h (m : ℕ) (hm : 0 < m) (hm' : m < 5) : IsUnit (m : valuationRing w) := by
    rw [unitIff,map_natCast,absNat,Padic.norm_natCast_eq_one_iff]
    exact p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (hm'.trans_le hp.1))
  refine ⟨by simpa using h 2 (by decide) (by decide),
    by simpa using h 3 (by decide) (by decide),?_⟩
  rw [unitIff,map_intCast,absInt]
  exact le_antisymm (Padic.norm_int_le_one _) (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp hp.2))

/- Apply the section identity to a single base change. In particular
   the unit comparison for doubling is valid over the valuation ring. -/
section Change
variable {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]

private theorem transport (φ : A →+* KB) (Q : E.Proj A) :
    ((Q.map φ).sqFactor (Q.map φ) : KB) =
      ((Q.factor φ : KB)⁻¹ ^ 8 / (((2:ℕ) • Q).factor φ : KB)⁻¹ ^ 2) *
        φ (Q.sqFactor Q : A) := by
  have hd : Curve.sqFactor (E := E) (𝟙 (E.X A)) (𝟙 _) ∈
      (8 • E.theta A - (2 • E.theta A).pull (2 • 𝟙 _)).sects := by
    rw [two_nsmul (𝟙 _),Line.pull_nsmul]
    exact Curve.dupFactor_mem (𝟙 _)
  let R := (LR.self KB).restrict φ
  let f : (LR.self A) →ₐ[A] R := Algebra.ofId A R
  let t : (E.X A).Test R := ⟨.one f,fun _ => Q⟩
  have z := hd t
  rw [Line.sub_act,Line.nsmul_act,Line.pull_nsmul,Line.nsmul_act] at z
  change ((Q.map φ).sqFactor (Q.map φ) : KB) =
    ((((Q.factor φ)⁻¹ ^ 8 / (((2:ℕ) • Q).factor φ)⁻¹ ^ 2) : KBˣ) : KB) *
      φ (Q.sqFactor Q : A) at z
  erw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val] at z
  exact z

end Change

private theorem modelWeight (Q : E.Proj (valuationRing w)) :
    (naive E).weight w (Q.map (valuationRing w).subtype) =
      w.abs (Q.factor (valuationRing w).subtype : KB) := by
  let φ := (valuationRing w).subtype
  have hu : max (w.abs (φ Q.x)) (w.abs (φ Q.z)^2) = 1 := by
    refine le_antisymm (max_le (intLe w _) (pow_le_one₀ (w.abs.nonneg _) (intLe w _))) ?_
    rcases Q.x_or_z with hx | hz
    · exact ((unitIff w Q.x).mp hx).symm.le.trans (le_max_left ..)
    · have hz' : w.abs (φ Q.z) = 1 := (unitIff w _).mp hz
      rw [hz',one_pow]
      exact le_max_right ..
  rw [Q.map_x φ,Q.map_z φ,map_mul,map_mul,map_pow,mul_pow,
      ← max_mul_of_nonneg _ _ (sq_nonneg _)] at hu
  have he : height E w (Q.map φ) * w.abs (Q.factor φ : KB)^2 = 1 := by
    change max (w.abs (Q.map φ).x) (w.abs ((Q.map φ).z^2)) * _ = 1
    rw [map_pow]
    exact hu
  apply (sq_eq_sq₀ (Gauge.pos ..).le (w.abs.nonneg _)).mp
  exact mul_left_cancel₀ (heightPos E w (Q.map φ)).ne'
    ((normalized E w (Q.map φ)).trans he.symm)

private theorem modelRatio (hp : CurveGood E p) (x : E.X KB (.self KB)) :
    ratio E w x = 1 := by
  let _ : E.Smooth (valuationRing w) := smooth w hp
  obtain ⟨Q,rfl⟩ := (Curve.Proj.map_val_bijective (E := E) (valuationRing w)).surjective x
  let φ := (valuationRing w).subtype
  change w.abs ((Q.map φ).sqFactor (Q.map φ) : KB) *
    ((naive E).weight w (Q.map φ) ^ 8 /
      (naive E).weight w ((2:ℕ) • Q.map φ) ^ 2) = 1
  have u : w.abs (φ (Q.sqFactor Q : valuationRing w)) = 1 :=
    (unitIff w _).mp (Units.isUnit _)
  rw [transport, map_mul, u, mul_one, map_div₀, map_pow, map_pow, map_inv₀, map_inv₀,
      ← Curve.Proj.map_nsmul,modelWeight,modelWeight]
  have a := w.abs.pos (Units.ne_zero (Q.factor φ))
  have b := w.abs.pos (Units.ne_zero (((2:ℕ) • Q).factor φ))
  dsimp only [φ] at *
  field_simp

private theorem goodGauge (hp : CurveGood E p) (Q : E.Proj (valuationRing w)) :
    (E.theta KB).gauge w (Q.map (valuationRing w).subtype) =
      w.abs (Q.factor (valuationRing w).subtype : KB) := by
  rw [Line.gauge_eq (thetaMetric E),corrected,modelWeight]
  have z (x : E.X KB (.self KB)) : adj E w x = 0 := by
    simp [adj,series,modelRatio w hp]
  rw [z,zero_div,Real.exp_zero,div_one]

end Local

section Normalization

open S3VerbatimGauge (kCost_pos kCost_some kCost_none kCost_pow kCost_mono
  one_le_kCost kCost_p archLoss_none archLoss_some normChoice Proper)
open scoped SeedC03.RankCircuits

private theorem originBound (E : Curve) (p : Nat.Primes) (hp : CurveGood E p)
    (w : Abs (some p)) : (E.theta KB).LE w (E.sz KB) 1 := by
  intro x
  obtain ⟨Q,rfl⟩ := (Curve.Proj.map_val_bijective (E := E) (valuationRing w)).surjective x
  rw [Line.size,goodGauge w hp]
  have le := intLe w Q.z
  rw [Q.map_z,map_mul] at le
  exact le

private theorem coordBound (E : Curve) (a : Coord) (p : Nat.Primes) (hp : CurveGood E p)
    (w : Abs (some p)) : (a.deg • E.theta KB).LE w (a.num E KB) 1 := by
  intro x
  obtain ⟨Q,rfl⟩ := (Curve.Proj.map_val_bijective (E := E) (valuationRing w)).surjective x
  rw [Line.size,Line.gauge_nsmul,goodGauge w hp]
  cases a with
  | X =>
    have le := intLe w Q.x
    rw [Q.map_x,map_mul,map_pow] at le
    exact le
  | Y =>
    have le := intLe w Q.y
    rw [Q.map_y,map_mul,map_pow] at le
    exact le

private theorem costCap (r : RP) (n : ℕ) (h : 0 < n) : kCost r n ≤ n := by
  cases r with
  | none => exact le_rfl
  | some p =>
    rw [kCost_some, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr h.ne'),
      zpow_neg, inv_inv, Padic.valuation_natCast, zpow_natCast]
    exact_mod_cast Nat.le_of_dvd h (pow_multiplicity_dvd p.val n)

private theorem niceMono {L : Line (E.X KB)} {f : (E.X KB).Fn} {x y : ℝ}
    (h : L.Nice f x) (le : x ≤ y) : L.Nice f y := by
  refine ⟨h.mem,?_⟩
  intro r w t
  refine (h.le w t).trans ?_
  cases r with
  | none => exact Real.exp_le_exp.mpr le
  | some p => exact le_rfl

private theorem cleared {L : Line (E.X KB)} {f : (E.X KB).Fn} (hl : L.Canonical)
    (hf : f ∈ L.sects) {n : ℕ} (hn : 0 < n)
    (bound : ∀ p (w : Abs (some p)), L.LE w f (kCost (some p) n)) :
    ∃ c, L.Nice ((n : KB) • f) c := by
  have mem : (n : KB) • f ∈ L.sects := by
    rw [Nat.cast_smul_eq_nsmul]
    exact L.sects.nsmul_mem hf n
  obtain ⟨k,_,hk⟩ := hl.bound mem
  refine ⟨k,mem,?_⟩
  rintro (_|p) w x
  · rw [archLoss_none]
    exact (hk w x).trans (by rw [kCost_none]; linarith [Real.add_one_le_exp (k:ℝ)])
  rw [archLoss_some,Line.size_smul]
  refine (mul_le_mul_of_nonneg_left (bound p w x) (w.abs.nonneg _)).trans ?_
  rw [kCost_some, ← absNat w,mul_inv_cancel₀ (w.abs.pos (Nat.cast_ne_zero.mpr hn.ne')).ne']

private theorem eventuallyScale {B : ℕ} (hb : 0 < B)
    (bad : ∀ p, ¬ CurveGood E p → p.val ∣ B)
    {L : Line (E.X KB)} {f : (E.X KB).Fn} (hl : L.Canonical) (hf : f ∈ L.sects)
    (good : ∀ p, CurveGood E p → ∀ w : Abs (some p), L.LE w f 1)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∃ c, L.Nice (((B^m : ℕ) : KB)^k • f) c := by
  obtain ⟨n,hn,le⟩ := hl.bound hf
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.cast_pow]
  refine cleared hl hf (by positivity) ?_
  intro p w x
  by_cases hp : CurveGood E p
  · exact (good p hp w x).trans (one_le_kCost _ (by positivity))
  have dvd : p.val ^ m ∣ (B ^ m) ^ k :=
    dvd_pow (pow_dvd_pow_of_dvd (bad p hp) _) hk.ne'
  have he := kCost_mono (some p) (by positivity) dvd
  rw [kCost_pow,kCost_p] at he
  refine (le w x).trans ((costCap _ n hn).trans (le_trans ?_ he))
  exact_mod_cast hm.trans ((Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left p.prop.two_le _))

/- The room supplies a cofinite set of good primes. Take only the bad
   primes from its complement, so no good prime divides the scale. -/
private theorem badProduct (P : SeedC04.GoodSet) (primes : ∀ p ∈ P, CurveGood E p) :
    ∃ B : ℕ, 0 < B ∧ ∀ p : Nat.Primes, p.val ∣ B ↔ ¬ CurveGood E p := by
  have h : {p | ¬ CurveGood E p}.Finite :=
    eventually_cofinite.mp (P.eventually_mem.mono primes)
  refine ⟨∏ p ∈ h.toFinset, p.val, Finset.prod_pos (fun p _ => p.prop.pos), fun p => ?_⟩
  rw [p.prop.prime.dvd_finsetProd_iff]
  simp only [h.mem_toFinset,Set.mem_ofPred_eq]
  have e (q : Nat.Primes) : p.val ∣ q.val ↔ p = q :=
    (Nat.prime_dvd_prime_iff_eq p.prop q.prop).trans Subtype.ext_iff.symm
  simp [e]

/-- The actual normalization is proper simultaneously for the origin
   and both coordinate sections. -/
theorem properChoice (P : SeedC04.GoodSet) (primes : ∀ p ∈ P, CurveGood E p) :
    Proper E (normChoice E) := by
  apply Classical.epsilon_spec
  obtain ⟨B,hb,hp⟩ := badProduct P primes
  have bad p := (hp p).mpr
  have hl := thetaCanonical E
  have hz := eventuallyScale hb bad hl (E.sz_mem KB) (originBound E) one_pos
  simp only [pow_one] at hz
  have num (a : Coord) : a.num E KB ∈ (a.deg • E.theta KB).sects := by
    cases a
    · exact E.sx_mem KB
    · exact E.sy_mem KB
  have hn (a : Coord) :=
    eventuallyScale hb bad (hl.nsmul _) (num a) (coordBound E a)
      (show 0 < a.deg by cases a <;> decide)
  obtain ⟨m,⟨c,hz⟩,⟨x,hx⟩,⟨y,hy⟩⟩ := (hz.and ((hn .X).and (hn .Y))).exists
  refine ⟨⟨B^m,max 0 (max c (max x y)),pow_pos hb _,le_max_left ..,
    fun p good hd => (hp p).mp (p.prop.dvd_of_dvd_pow hd) good⟩,niceMono hz ?_,?_⟩
  · exact le_max_of_le_right (le_max_left ..)
  · rintro (_|_)
    · exact niceMono hx (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
    · exact niceMono hy (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))

/-- One cost works for all rows, points and usable levels.
    Finite places incur no denominator loss. -/
theorem niceAt (P : SeedC04.GoodSet) (primes : ∀ q ∈ P, CurveGood E q)
    (p : Ec.dyadic E) (row : b.Row v) (hd : usable p d) :
    (Ec.dLine E d v.sq).Nice (wall E (gauge E) .E v p.val 1 d)
      ((gauge E).wallCost * (d : ℝ)^2) := by
  have ht : (E.theta KB).Nice (theta E (gauge E) .E KB) (S3VerbatimGauge.wallCost E) :=
    niceMono (properChoice P primes).theta (le_max_left ..)
  exact niceOfTheta (thetaCanonical E) ht p row hd

end Normalization

/-- For each marked row and dyadic point in the room, including zero,
    the original normalized wall works at one positive square level. -/
theorem forRooms :
    S3CleanFront.ForRooms (fun T _ _ _ => S3LocalData.singleLevel T.E) := by
  intro ev up T laws levels bridge a ha W co dense trim monster tor sc P reg Y K
    book sep input G R F full haar trc ready unit det tapes room same good
  have primes : ∀ p ∈ P, CurveGood T.E p := input.primes .E
  intro b v p row
  obtain ⟨F,defined⟩ := fieldAt p
  obtain ⟨d,hd⟩ := (manyLevels p).exists
  exact ⟨d,hd,⟨F,defined row hd⟩,(gauge T.E).wallCost,niceAt P primes p row hd⟩

/-- With the wall condition proved, only the joint witness remains. -/
theorem localData_iff :
    S3CleanFront.ForRooms S3RowGauge.localData ↔ S3CleanFront.ForRooms S3RowGauge.atTarget :=
  ⟨fun h => (clean_iff.mp h).1,fun h => clean_iff.mpr ⟨h,forRooms⟩⟩

end Conjectures.Bsd.S3ForRoomsSingleLevel
end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Fermat carrier for the compact Stage 3 reserve. -/
theorem Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve : (∀ (n : ℕ), 761 ∣ n ^ 761 - n) := by
  intro n
  have hp : Nat.Prime 761 := by norm_num
  have : Fact (Nat.Prime 761) := ⟨hp⟩
  have hle : n ≤ n ^ 761 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 761 - n : ℕ) : ZMod 761) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 761 - n) 761).mp hcast
