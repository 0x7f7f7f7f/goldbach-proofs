import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V028
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE27, AlmostLE → PL27, Much → PM27
open OAI.NumberTheory.RankCircuits renaming SPD → PD28
noncomputable section
namespace OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.SPD.HChamber
section
section
open Real (exp)
open NSA Growth
variable {n:Type*}[Fintype n][DecidableEq n]
abbrev HChamber(n:Type*):=Hy (Chamber n)
abbrev HPanel(n:Type*):=Hy (Panel n)
abbrev Panel.h(p:Panel n):HPanel n:=std p
abbrev Chamber.h(p:Chamber n):HChamber n:=std p
namespace Panel
def Diagonal(p:Panel n):Prop:= ∃w:n→ℝ,p.c=SPD.diagE w
def diag(a b:ℝ)(w:n→ℝ):Panel n:=⟨a,b,SPD.diagE w⟩
def logDiag(p:Panel n):n→ℝ:=p.c.logm.diag
section
omit [Fintype n]
@[simp] lemma a_diag(a b:ℝ) (w:n→ℝ):(diag a b w).a=a:=rfl
@[simp] lemma b_diag(a b:ℝ) (w:n→ℝ):(diag a b w).b=b:=rfl
@[simp] lemma c_diag(a b:ℝ) (w:n→ℝ):(diag a b w).c=SPD.diagE w:=rfl
@[simp] lemma diag_origin:diag 0 0 0=(0:Panel n):=
 Panel.ext rfl rfl OAI.NumberTheory.RankCircuits.SPD.diagE_zero
@[simp] lemma diagonal_diag(a b:ℝ) (w:n→ℝ):(diag a b w).Diagonal:=⟨w,rfl⟩
@[simp] lemma diagonal_zero:(0:Panel n).Diagonal:=by rw[← diag_origin];exact diagonal_diag ..
end
@[simp] lemma logDiag_diag(a b:ℝ) (w:n→ℝ):(diag a b w).logDiag=w:=by
 simp [logDiag,SPD.logm_diagE]
@[simp] lemma logDiag_zero:(0:Panel n).logDiag=0:=by
 rw[← diag_origin,logDiag_diag]
lemma Diagonal.eq{p:Panel n}(h:p.Diagonal):diag p.a p.b p.logDiag=p:=by
 obtain ⟨w,hw⟩:=h
 refine Panel.ext rfl rfl ?_
 simp [logDiag,hw,SPD.logm_diagE]
lemma chord_diag(a b:ℝ)(w:n→ℝ)(c d:ℝ)(v:n→ℝ)(t:ℝ):
 (diag a b w).chord (diag c d v) t =
 diag ((1-t)*a+t*c) ((1-t)*b+t*d) ((1-t) • w+t • v):=
 Panel.ext rfl rfl (SPD.chord_diagE ..)
lemma Diagonal.chord{p q:Panel n}(hp:p.Diagonal)(hq:q.Diagonal)(t:ℝ):
 (p.chord q t).Diagonal:=by rw[← hp.eq,← hq.eq,chord_diag];exact diagonal_diag ..
lemma flow_diag(a b:ℝ)(w:n→ℝ)(i:n)(t:ℝ):
 (diag a b w).flow (Pi.single i 1) t =
 diag a (b+t) (w+Pi.single i (2*t)):=
 Panel.ext rfl rfl (SPD.arrow_diagE ..)
lemma Diagonal.flow{p:Panel n}(hp:p.Diagonal)(i:n)(t:ℝ):
 (p.flow (Pi.single i 1) t).Diagonal:=by
 rw[← hp.eq,flow_diag];exact diagonal_diag ..
omit [Fintype n] in
lemma Diagonal.swap{p:Panel n}(hp:p.Diagonal):p.swap.Diagonal:=hp
lemma continuous_logDiag:Continuous (logDiag (n:=n)):=by
 exact (SPD.continuous_logm.comp continuous_c).matrix_diag
lemma continuous_diag{α:Type*}[TopologicalSpace α]
 {a b: α→ℝ} {w: α→n→ℝ} (ha:Continuous a) (hb:Continuous b)
 (hw:Continuous w):Continuous fun x=>diag (a x) (b x) (w x):=
 continuous_mk ha hb (SPD.continuous_diagE.comp hw)
end Panel
def Chamber.theta(x:Chamber n):ℝ:=x.row.theta
lemma Chamber.continuous_theta:Continuous (theta (n:=n)):=
 SPD.continuous_theta.comp continuous_row
lemma Panel.isClosed_diagonal:IsClosed {p:Panel n | p.Diagonal}:=by
 have eq: {p:Panel n | p.Diagonal} =
     {p:Panel n | diag p.a p.b p.logDiag=p}:=by
   ext p
   exact ⟨Diagonal.eq,λ h=>h ▸ diagonal_diag ..⟩
 rw[eq];exact isClosed_eq (Panel.continuous_diag Panel.continuous_a Panel.continuous_b Panel.continuous_logDiag) continuous_id
namespace NSA
def hmap₃{A B C D:Type*}(f:A→B→C→D)(x:Hy A)(y:Hy B)(z:Hy C):
 Hy D:=Pin27.map₃ f x y z
variable {A B C D:Type*}[TopologicalSpace A][TopologicalSpace B]
 [TopologicalSpace C] [TopologicalSpace D]
lemma Near.map₃{x:Hy A}{a:A}{y:Hy B}{b:B}{z:Hy C}{c:C}
 (h:Near x a) (k:Near y b) (l:Near z c) {f:A→B→C→D}
 (hf:ContinuousAt (fun v:A×B×C=>f v.1 v.2.1 v.2.2) (a,b,c)):
 Near (hmap₃ f x y z) (f a b c):=
 (h.pair (k.pair l)).map' _ hf (Pin27.tripleMap f x y z)
lemma NS.map₃{x:Hy A}{y:Hy B}{z:Hy C}(h:NS x)(k:NS y)(l:NS z)
 {f:A→B→C→D} (hf:Continuous (fun v:A×B×C=>f v.1 v.2.1 v.2.2)):
 NS (hmap₃ f x y z):=
 (h.choose_spec.map₃ k.choose_spec l.choose_spec hf.continuousAt).ns
end NSA
namespace HPanel
def a(p:HPanel n):(Hy ℝ):=hmap Panel.a p
def b(p:HPanel n):(Hy ℝ):=hmap Panel.b p
def c(p:HPanel n):Hy (PD28 n):=hmap Panel.c p
def mk(t:(Hy ℝ))(s:(Hy ℝ))(d:Hy (PD28 n)):HPanel n:=hmap₃ Panel.mk t s d
def dsq(p:HPanel n)(q:HPanel n):(Hy ℝ):=hmap₂ Panel.dsq p q
def chord(p:HPanel n)(q:HPanel n)(t:(Hy ℝ)):HPanel n:=hmap₃ Panel.chord p q t
def chamber(p:HPanel n)(t:(Hy ℝ)):HChamber n:=hmap₂ Panel.chamber p t
def price(p:HPanel n)(x:Hy (n→ℝ)):(Hy ℝ):=hmap₂ Panel.price p x
def flow(p:HPanel n)(x:Hy (n→ℝ))(t:(Hy ℝ)):HPanel n:=hmap₃ Panel.flow p x t
def swap(p:HPanel n):HPanel n:=hmap Panel.swap p
def Diagonal(p:HPanel n):Prop:=Pin27.pred Panel.Diagonal p
def logDiag(p:HPanel n):Hy (n→ℝ):=hmap Panel.logDiag p
def diag(t:(Hy ℝ))(s:(Hy ℝ))(x:Hy (n→ℝ)):HPanel n:=hmap₃ Panel.diag t s x
@[simp] lemma a_std(p:Panel n):
 a (std p)=std (Panel.a p):=
 Pin27.mapStd Panel.a p
@[simp] lemma b_std(p:Panel n):
 b (std p)=std (Panel.b p):=
 Pin27.mapStd Panel.b p
@[simp] lemma c_std(p:Panel n):
 c (std p)=std (Panel.c p):=
 Pin27.mapStd Panel.c p
@[simp] lemma mk_std(t:ℝ) (s:ℝ) (d:PD28 n):
 mk (std t) (std s) (std d)=std (Panel.mk t s d):=
 Pin27.mapStd₃ Panel.mk t s d
@[simp] lemma dsq_std(p:Panel n) (q:Panel n):
 dsq (std p) (std q)=std (Panel.dsq p q):=
 Pin27.mapStd₂ Panel.dsq p q
@[simp] lemma chord_std(p:Panel n) (q:Panel n) (t:ℝ):
 chord (std p) (std q) (std t)=std (Panel.chord p q t):=
 Pin27.mapStd₃ Panel.chord p q t
@[simp] lemma chamber_std(p:Panel n) (t:ℝ):
 chamber (std p) (std t)=std (Panel.chamber p t):=
 Pin27.mapStd₂ Panel.chamber p t
@[simp] lemma price_std(p:Panel n) (x:n→ℝ):
 price (std p) (std x)=std (Panel.price p x):=
 Pin27.mapStd₂ Panel.price p x
@[simp] lemma flow_std(p:Panel n) (x:n→ℝ) (t:ℝ):
 flow (std p) (std x) (std t)=std (Panel.flow p x t):=
 Pin27.mapStd₃ Panel.flow p x t
@[simp] lemma swap_std(p:Panel n):
 swap (std p)=std (Panel.swap p):=
 Pin27.mapStd Panel.swap p
@[simp] lemma Diagonal_std(p:Panel n):
 Diagonal (std p)↔Panel.Diagonal p:=by
 exact (Pin27.predRep Panel.Diagonal (rep_std .first p)).trans Filter.eventually_const
@[simp] lemma logDiag_std(p:Panel n):
 logDiag (std p)=std (Panel.logDiag p):=
 Pin27.mapStd Panel.logDiag p
@[simp] lemma diag_std(t:ℝ) (s:ℝ) (x:n→ℝ):
 diag (std t) (std s) (std x)=std (Panel.diag t s x):=
 Pin27.mapStd₃ Panel.diag t s x
end HPanel
namespace HChamber
def row(p:HChamber n):Hy (PD28 (Fin 2)):=hmap Chamber.row p
def c(p:HChamber n):Hy (PD28 n):=hmap Chamber.c p
def mk(r:Hy (PD28 (Fin 2)))(d:Hy (PD28 n)):HChamber n:=hmap₂ Chamber.mk r d
def dsq(p:HChamber n)(q:HChamber n):(Hy ℝ):=hmap₂ Chamber.dsq p q
def chord(p:HChamber n)(q:HChamber n)(t:(Hy ℝ)):HChamber n:=hmap₃ Chamber.chord p q t
def panel(p:HChamber n):HPanel n:=hmap Chamber.panel p
def theta(p:HChamber n):(Hy ℝ):=hmap Chamber.theta p
@[simp] lemma row_std(p:Chamber n):
 row (std p)=std (Chamber.row p):=
 Pin27.mapStd Chamber.row p
@[simp] lemma c_std(p:Chamber n):
 c (std p)=std (Chamber.c p):=
 Pin27.mapStd Chamber.c p
@[simp] lemma mk_std(r:PD28 (Fin 2)) (d:PD28 n):
 mk (std r) (std d)=std (Chamber.mk r d):=
 Pin27.mapStd₂ Chamber.mk r d
@[simp] lemma dsq_std(p:Chamber n) (q:Chamber n):
 dsq (std p) (std q)=std (Chamber.dsq p q):=
 Pin27.mapStd₂ Chamber.dsq p q
@[simp] lemma chord_std(p:Chamber n) (q:Chamber n) (t:ℝ):
 chord (std p) (std q) (std t)=std (Chamber.chord p q t):=
 Pin27.mapStd₃ Chamber.chord p q t
@[simp] lemma panel_std(p:Chamber n):
 panel (std p)=std (Chamber.panel p):=
 Pin27.mapStd Chamber.panel p
@[simp] lemma theta_std(p:Chamber n):
 theta (std p)=std (Chamber.theta p):=
 Pin27.mapStd Chamber.theta p
end HChamber
namespace NSA
lemma Near.pan_a{p:HPanel n}
 {p₀:Panel n}
 (hp:Near p p₀):
 Near (HPanel.a p) (Panel.a p₀):=
 Near.map (f:=Panel.a) hp (Panel.continuous_a).continuousAt
lemma NS.pan_a{p:HPanel n}
 (hp:NS p):
 NS (HPanel.a p):=
 NS.map (f:=Panel.a) hp (Panel.continuous_a)
lemma Near.pan_b{p:HPanel n}
 {p₀:Panel n}
 (hp:Near p p₀):
 Near (HPanel.b p) (Panel.b p₀):=
 Near.map (f:=Panel.b) hp (Panel.continuous_b).continuousAt
lemma NS.pan_b{p:HPanel n}
 (hp:NS p):
 NS (HPanel.b p):=
 NS.map (f:=Panel.b) hp (Panel.continuous_b)
lemma Near.pan_c{p:HPanel n}
 {p₀:Panel n}
 (hp:Near p p₀):
 Near (HPanel.c p) (Panel.c p₀):=
 Near.map (f:=Panel.c) hp (Panel.continuous_c).continuousAt
lemma NS.pan_c{p:HPanel n}
 (hp:NS p):
 NS (HPanel.c p):=
 NS.map (f:=Panel.c) hp (Panel.continuous_c)
lemma Near.pan_mk{t:(Hy ℝ)}{s:(Hy ℝ)}{d:Hy (PD28 n)}
 {t₀:ℝ} {s₀:ℝ} {d₀:PD28 n}
 (ht:Near t t₀) (hs:Near s s₀) (hd:Near d d₀):
 Near (HPanel.mk t s d) (Panel.mk t₀ s₀ d₀):=
 Near.map₃ (f:=Panel.mk) ht hs hd (Panel.continuous_mk continuous_fst continuous_snd.fst continuous_snd.snd).continuousAt
lemma NS.pan_mk{t:(Hy ℝ)}{s:(Hy ℝ)}{d:Hy (PD28 n)}
 (ht:NS t) (hs:NS s) (hd:NS d):
 NS (HPanel.mk t s d):=
 NS.map₃ (f:=Panel.mk) ht hs hd (Panel.continuous_mk continuous_fst continuous_snd.fst continuous_snd.snd)
lemma Near.pan_dsq{p:HPanel n}{q:HPanel n}
 {p₀:Panel n} {q₀:Panel n}
 (hp:Near p p₀) (hq:Near q q₀):
 Near (HPanel.dsq p q) (Panel.dsq p₀ q₀):=
 Near.map₂ (f:=Panel.dsq) hp hq (Panel.continuous_dsq continuous_fst continuous_snd).continuousAt
lemma NS.pan_dsq{p:HPanel n}{q:HPanel n}
 (hp:NS p) (hq:NS q):
 NS (HPanel.dsq p q):=
 NS.map₂ (f:=Panel.dsq) hp hq (Panel.continuous_dsq continuous_fst continuous_snd)
lemma Near.pan_chord{p:HPanel n}{q:HPanel n}{t:(Hy ℝ)}
 {p₀:Panel n} {q₀:Panel n} {t₀:ℝ}
 (hp:Near p p₀) (hq:Near q q₀) (ht:Near t t₀):
 Near (HPanel.chord p q t) (Panel.chord p₀ q₀ t₀):=
 Near.map₃ (f:=Panel.chord) hp hq ht (Panel.continuous_chord continuous_fst continuous_snd.fst continuous_snd.snd).continuousAt
lemma NS.pan_chord{p:HPanel n}{q:HPanel n}{t:(Hy ℝ)}
 (hp:NS p) (hq:NS q) (ht:NS t):
 NS (HPanel.chord p q t):=
 NS.map₃ (f:=Panel.chord) hp hq ht (Panel.continuous_chord continuous_fst continuous_snd.fst continuous_snd.snd)
lemma Near.pan_chamber{p:HPanel n}{t:(Hy ℝ)}
 {p₀:Panel n} {t₀:ℝ}
 (hp:Near p p₀) (ht:Near t t₀):
 Near (HPanel.chamber p t) (Panel.chamber p₀ t₀):=
 Near.map₂ (f:=Panel.chamber) hp ht (Panel.continuous_chamber continuous_fst continuous_snd).continuousAt
lemma NS.pan_chamber{p:HPanel n}{t:(Hy ℝ)}
 (hp:NS p) (ht:NS t):
 NS (HPanel.chamber p t):=
 NS.map₂ (f:=Panel.chamber) hp ht (Panel.continuous_chamber continuous_fst continuous_snd)
lemma Near.pan_price{p:HPanel n}{x:Hy (n→ℝ)}
 {p₀:Panel n} {x₀:n→ℝ}
 (hp:Near p p₀) (hx:Near x x₀):
 Near (HPanel.price p x) (Panel.price p₀ x₀):=
 Near.map₂ (f:=Panel.price) hp hx (Panel.continuous_price continuous_fst continuous_snd).continuousAt
lemma NS.pan_price{p:HPanel n}{x:Hy (n→ℝ)}
 (hp:NS p) (hx:NS x):
 NS (HPanel.price p x):=
 NS.map₂ (f:=Panel.price) hp hx (Panel.continuous_price continuous_fst continuous_snd)
lemma Near.pan_swap{p:HPanel n}
 {p₀:Panel n}
 (hp:Near p p₀):
 Near (HPanel.swap p) (Panel.swap p₀):=
 Near.map (f:=Panel.swap) hp (Panel.continuous_swap).continuousAt
lemma NS.pan_swap{p:HPanel n}
 (hp:NS p):
 NS (HPanel.swap p):=
 NS.map (f:=Panel.swap) hp (Panel.continuous_swap)
lemma Near.pan_logDiag{p:HPanel n}
 {p₀:Panel n}
 (hp:Near p p₀):
 Near (HPanel.logDiag p) (Panel.logDiag p₀):=
 Near.map (f:=Panel.logDiag) hp (Panel.continuous_logDiag).continuousAt
lemma NS.pan_logDiag{p:HPanel n}
 (hp:NS p):
 NS (HPanel.logDiag p):=
 NS.map (f:=Panel.logDiag) hp (Panel.continuous_logDiag)
lemma Near.pan_diag{t:(Hy ℝ)}{s:(Hy ℝ)}{x:Hy (n→ℝ)}
 {t₀:ℝ} {s₀:ℝ} {x₀:n→ℝ}
 (ht:Near t t₀) (hs:Near s s₀) (hx:Near x x₀):
 Near (HPanel.diag t s x) (Panel.diag t₀ s₀ x₀):=
 Near.map₃ (f:=Panel.diag) ht hs hx (Panel.continuous_diag continuous_fst continuous_snd.fst continuous_snd.snd).continuousAt
lemma NS.pan_diag{t:(Hy ℝ)}{s:(Hy ℝ)}{x:Hy (n→ℝ)}
 (ht:NS t) (hs:NS s) (hx:NS x):
 NS (HPanel.diag t s x):=
 NS.map₃ (f:=Panel.diag) ht hs hx (Panel.continuous_diag continuous_fst continuous_snd.fst continuous_snd.snd)
lemma Near.ch_row{p:HChamber n}
 {p₀:Chamber n}
 (hp:Near p p₀):
 Near (HChamber.row p) (Chamber.row p₀):=
 Near.map (f:=Chamber.row) hp (Chamber.continuous_row).continuousAt
lemma NS.ch_row{p:HChamber n}
 (hp:NS p):
 NS (HChamber.row p):=
 NS.map (f:=Chamber.row) hp (Chamber.continuous_row)
lemma Near.ch_c{p:HChamber n}
 {p₀:Chamber n}
 (hp:Near p p₀):
 Near (HChamber.c p) (Chamber.c p₀):=
 Near.map (f:=Chamber.c) hp (Chamber.continuous_c).continuousAt
lemma NS.ch_c{p:HChamber n}
 (hp:NS p):
 NS (HChamber.c p):=
 NS.map (f:=Chamber.c) hp (Chamber.continuous_c)
lemma Near.ch_mk{r:Hy (PD28 (Fin 2))}{d:Hy (PD28 n)}
 {r₀:PD28 (Fin 2)} {d₀:PD28 n}
 (hr:Near r r₀) (hd:Near d d₀):
 Near (HChamber.mk r d) (Chamber.mk r₀ d₀):=
 Near.map₂ (f:=Chamber.mk) hr hd (Chamber.continuous_mk continuous_fst continuous_snd).continuousAt
lemma NS.ch_mk{r:Hy (PD28 (Fin 2))}{d:Hy (PD28 n)}
 (hr:NS r) (hd:NS d):
 NS (HChamber.mk r d):=
 NS.map₂ (f:=Chamber.mk) hr hd (Chamber.continuous_mk continuous_fst continuous_snd)
lemma Near.ch_dsq{p:HChamber n}{q:HChamber n}
 {p₀:Chamber n} {q₀:Chamber n}
 (hp:Near p p₀) (hq:Near q q₀):
 Near (HChamber.dsq p q) (Chamber.dsq p₀ q₀):=
 Near.map₂ (f:=Chamber.dsq) hp hq (Chamber.continuous_dsq continuous_fst continuous_snd).continuousAt
lemma NS.ch_dsq{p:HChamber n}{q:HChamber n}
 (hp:NS p) (hq:NS q):
 NS (HChamber.dsq p q):=
 NS.map₂ (f:=Chamber.dsq) hp hq (Chamber.continuous_dsq continuous_fst continuous_snd)
lemma Near.ch_chord{p:HChamber n}{q:HChamber n}{t:(Hy ℝ)}
 {p₀:Chamber n} {q₀:Chamber n} {t₀:ℝ}
 (hp:Near p p₀) (hq:Near q q₀) (ht:Near t t₀):
 Near (HChamber.chord p q t) (Chamber.chord p₀ q₀ t₀):=
 Near.map₃ (f:=Chamber.chord) hp hq ht (Chamber.continuous_chord continuous_fst continuous_snd.fst continuous_snd.snd).continuousAt
lemma NS.ch_chord{p:HChamber n}{q:HChamber n}{t:(Hy ℝ)}
 (hp:NS p) (hq:NS q) (ht:NS t):
 NS (HChamber.chord p q t):=
 NS.map₃ (f:=Chamber.chord) hp hq ht (Chamber.continuous_chord continuous_fst continuous_snd.fst continuous_snd.snd)
lemma Near.ch_panel{p:HChamber n}
 {p₀:Chamber n}
 (hp:Near p p₀):
 Near (HChamber.panel p) (Chamber.panel p₀):=
 Near.map (f:=Chamber.panel) hp (Panel.continuous_panel).continuousAt
lemma NS.ch_panel{p:HChamber n}
 (hp:NS p):
 NS (HChamber.panel p):=
 NS.map (f:=Chamber.panel) hp (Panel.continuous_panel)
lemma Near.ch_theta{p:HChamber n}
 {p₀:Chamber n}
 (hp:Near p p₀):
 Near (HChamber.theta p) (Chamber.theta p₀):=
 Near.map (f:=Chamber.theta) hp (Chamber.continuous_theta).continuousAt
lemma NS.ch_theta{p:HChamber n}
 (hp:NS p):
 NS (HChamber.theta p):=
 NS.map (f:=Chamber.theta) hp (Chamber.continuous_theta)
end NSA
namespace NSA
open Pin27 ShelfModel
lemma Near.pan_flow{p:HPanel n}{p₀:Panel n}{t:(Hy ℝ)}{t₀:ℝ}
 (hp:Near p p₀) (x:n→ℝ) (ht:Near t t₀):
 Near (p.flow (std x) t) (p₀.flow x t₀):=
 (hp.pair ht).map' (fun z=>z.1.flow x z.2) (Panel.continuous_flow_const x continuous_fst continuous_snd).continuousAt (fixedMid Panel.flow p x t)
lemma NS.pan_flow{p:HPanel n}{t:(Hy ℝ)}(hp:NS p)(x:Hy (n→ℝ))(ht:NS t):
 NS (p.flow x t):=by
 rw[ns_iff_hdist (0:Panel n)] at hp ⊢
 rw[ns_real] at ht
 have b:NSA.hdist (p.flow x t) p≤2*|t|:=by
   obtain ⟨j,u,v,w,h,k,l⟩:=reps₃ p x t
   rw[internal_abs]
   refine (predRep₂ (·≤·) (mapRep₂ dist (mapRep₃ Panel.flow h k l) h)
     (mapRep₂ (·*·) (rep_std j (2:ℝ)) (mapRep abs l))).mpr ?_
   refine Filter.Eventually.of_forall λ i=>?_
   generalize u i=p'
   generalize v i=x'
   generalize w i=t'
   refine le_of_sq_le_sq ?_ (by positivity)
   rw[Panel.dist_sq,mul_pow,sq_abs]
   by_cases hx:x'=0
   · simp [hx,Panel.flow,Panel.dsq]
     linarith [sq_nonneg t']
   · have e:=p'.dsq_flow hx t' 0
     simp only [Panel.flow_zero,zero_sub,even_two.neg_pow] at e
     rw[e];gcongr;norm_num
 have:=hdist_triangle (p.flow x t) p (std 0)
 have hs:Grow 2 |t| 1:=(Grow.of_abs_le (by rw[abs_abs])).trans ht
 rw[two_mul] at b
 have m:=((hs.add hs).add hp)
 refine Grow.trans (Grow.of_abs_le ?_) m
 rw[abs_of_nonneg (hdist_nonneg ..)]
 exact (this.trans (add_le_add b le_rfl)).trans (le_abs_self _)
lemma Near.pan_diagonal{p:HPanel n}{p₀:Panel n}(hp:Near p p₀)
 (h:p.Diagonal):p₀.Diagonal:=
 hp.mem_of_closed Panel.isClosed_diagonal h
end NSA
open NSA.Pin27 NSA.ShelfModel
namespace HPanel
variable (p q:HPanel n)
lemma ns_zero:NS (0:HPanel n):=by simpa using ns_std (0:Panel n)
lemma hdist_sq:hdist p q^2=p.dsq q:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p q
 have r:=mapRep₂ dist h k
 rw[sq]
 exact congrArgRep (mapRep₂ (·*·) r r) (mapRep₂ Panel.dsq h k)
   λ _=>by rw[← sq,Panel.dist_sq]
lemma dsq_nonneg:0≤p.dsq q:=by rw[← hdist_sq];positivity
lemma dsq_comm:p.dsq q=q.dsq p:=by rw[← hdist_sq,← hdist_sq,hdist_comm]
@[simp] lemma dsq_self:p.dsq p=0:=by simp [← hdist_sq]
@[simp] lemma chord_zero:p.chord q 0=p:=rightConst Panel.chord p q 0 (by intros;simp)
@[simp] lemma chord_one:p.chord q 1=q:=leftConst Panel.chord p q 1 (by intros;simp)
lemma dsq_chord(s t:(Hy ℝ)):
 (p.chord q s).dsq (p.chord q t)=(t-s)^2*p.dsq q:=by
 obtain ⟨j,u,v,w,r,h,k,l,m⟩:=reps₄ p q s t
 have a:=mapRep₂ (· - ·) m l
 rw[sq]
 refine congrArgRep (mapRep₂ Panel.dsq (mapRep₃ Panel.chord h k l) (mapRep₃ Panel.chord h k m))
   (mapRep₂ (·*·) (mapRep₂ (·*·) a a) (mapRep₂ Panel.dsq h k)) ?_
 intro i
 rw[← sq,Panel.dsq_chord]
lemma hdist_chord(s t:(Hy ℝ)):
 hdist (p.chord q s) (p.chord q t)=|t-s| *hdist p q:=by
 obtain ⟨j,u,v,w,r,h,k,l,m⟩:=reps₄ p q s t
 rw[internal_abs]
 exact congrArgRep (mapRep₂ dist (mapRep₃ Panel.chord h k l) (mapRep₃ Panel.chord h k m))
   (mapRep₂ (·*·) (mapRep abs (mapRep₂ (· - ·) m l)) (mapRep₂ dist h k))
   λ _=>Panel.dist_chord ..
end HPanel
namespace HChamber
variable (p q:HChamber n)
lemma ns_zero:NS (0:HChamber n):=by simpa using ns_std (0:Chamber n)
lemma hdist_sq:hdist p q^2=p.dsq q:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p q
 have r:=mapRep₂ dist h k
 rw[sq]
 exact congrArgRep (mapRep₂ (·*·) r r) (mapRep₂ Chamber.dsq h k)
   λ _=>by rw[← sq,Chamber.dist_sq]
lemma dsq_nonneg:0≤p.dsq q:=by rw[← hdist_sq];positivity
lemma dsq_comm:p.dsq q=q.dsq p:=by rw[← hdist_sq,← hdist_sq,hdist_comm]
@[simp] lemma dsq_self:p.dsq p=0:=by simp [← hdist_sq]
@[simp] lemma chord_zero:p.chord q 0=p:=rightConst Chamber.chord p q 0 (by intros;simp)
@[simp] lemma chord_one:p.chord q 1=q:=leftConst Chamber.chord p q 1 (by intros;simp)
lemma dsq_chord(s t:(Hy ℝ)):
 (p.chord q s).dsq (p.chord q t)=(t-s)^2*p.dsq q:=by
 obtain ⟨j,u,v,w,r,h,k,l,m⟩:=reps₄ p q s t
 have a:=mapRep₂ (· - ·) m l
 rw[sq]
 refine congrArgRep (mapRep₂ Chamber.dsq (mapRep₃ Chamber.chord h k l) (mapRep₃ Chamber.chord h k m))
   (mapRep₂ (·*·) (mapRep₂ (·*·) a a) (mapRep₂ Chamber.dsq h k)) ?_
 intro i
 rw[← sq,Chamber.dsq_chord]
lemma hdist_chord(s t:(Hy ℝ)):
 hdist (p.chord q s) (p.chord q t)=|t-s| *hdist p q:=by
 obtain ⟨j,u,v,w,r,h,k,l,m⟩:=reps₄ p q s t
 rw[internal_abs]
 exact congrArgRep (mapRep₂ dist (mapRep₃ Chamber.chord h k l) (mapRep₃ Chamber.chord h k m))
   (mapRep₂ (·*·) (mapRep abs (mapRep₂ (· - ·) m l)) (mapRep₂ dist h k))
   λ _=>Chamber.dist_chord ..
end HChamber
namespace HChamber
@[simp] lemma row_zero:(0:HChamber n).row=1:=mapStd Chamber.row (0:Chamber n)
@[simp] lemma c_zero:(0:HChamber n).c=1:=mapStd Chamber.c (0:Chamber n)
@[simp] lemma chamber_panel(p:HChamber n):p.panel.chamber p.theta=p:=by
 obtain ⟨j,u,h⟩:=exists_rep_hy p
 exact congrArgRep (mapRep₂ Panel.chamber (mapRep Chamber.panel h)
   (mapRep Chamber.theta h)) h fun _=>Panel.chamber_panel _
end HChamber
namespace HPanel
variable (p q:HPanel n)
@[simp] lemma a_zero:(0:HPanel n).a=0:=mapStd Panel.a (0:Panel n)
@[simp] lemma b_zero:(0:HPanel n).b=0:=mapStd Panel.b (0:Panel n)
@[simp] lemma c_zero:(0:HPanel n).c=1:=mapStd Panel.c (0:Panel n)
@[simp] lemma chamber_origin:(0:HPanel n).chamber 0=0:=by
 simpa using chamber_std (0:Panel n) 0
@[simp] lemma panel_chamber(θ:(Hy ℝ)):(p.chamber θ).panel=p:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p θ
 exact congrArgRep (mapRep Chamber.panel (mapRep₂ Panel.chamber h k)) h λ _=>by simp
@[simp] lemma theta_chamber(θ:(Hy ℝ)):(p.chamber θ).theta=θ:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p θ
 exact congrArgRep (mapRep Chamber.theta (mapRep₂ Panel.chamber h k)) k
   λ _=>by simp [Chamber.theta]
lemma dsq_chamber(θ:(Hy ℝ)):(p.chamber θ).dsq (q.chamber θ)=p.dsq q:=by
 obtain ⟨j,u,v,w,h,k,l⟩:=reps₃ p q θ
 exact congrArgRep (mapRep₂ Chamber.dsq (mapRep₂ Panel.chamber h l) (mapRep₂ Panel.chamber k l))
   (mapRep₂ Panel.dsq h k) fun _=>Panel.dsq_chamber ..
lemma hdist_chamber(θ:(Hy ℝ)):hdist (p.chamber θ) (q.chamber θ)=hdist p q:=by
 obtain ⟨j,u,v,w,h,k,l⟩:=reps₃ p q θ
 exact congrArgRep (mapRep₂ dist (mapRep₂ Panel.chamber h l) (mapRep₂ Panel.chamber k l))
   (mapRep₂ dist h k) fun _=>Panel.dist_chamber ..
lemma price_nonneg(x:Hy (n→ℝ)):0≤p.price x:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p x
 exact (predRep₂ (·≤·) (rep_std j (0:ℝ)) (mapRep₂ Panel.price h k)).mpr
   (.of_forall fun _=>Panel.price_nonneg ..)
lemma price_pos{x:Hy (n→ℝ)}(hx:x≠0):0<p.price x:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p x
 exact (predRep₂ (·<·) (rep_std j (0:ℝ)) (mapRep₂ Panel.price h k)).mpr
   ((P743Read.neq_std k 0 hx).mono fun _ e=>Panel.price_pos _ e)
@[simp] lemma price_zero:p.price 0=0:=by
 obtain ⟨j,u,h⟩:=exists_rep_hy p
 exact congrArgRep (mapRep₂ Panel.price h (rep_std j 0)) (rep_std j 0) λ _=>by simp
@[simp] lemma flow_zero(x:Hy (n→ℝ)):p.flow x 0=p:=rightConst Panel.flow p x 0 (by intros;simp)
lemma price_flow(x:Hy (n→ℝ))(t:(Hy ℝ)):
 (p.flow x t).price x=hexp (3*t)*p.price x:=by
 obtain ⟨j,u,v,w,h,k,l⟩:=reps₃ p x t
 exact congrArgRep (mapRep₂ Panel.price (mapRep₃ Panel.flow h k l) k)
   (mapRep₂ (·*·) (mapRep Real.exp (mapRep₂ (·*·) (rep_std j (3:ℝ)) l))
     (mapRep₂ Panel.price h k)) fun _=>Panel.price_flow ..
lemma dsq_flow{x:Hy (n→ℝ)}(hx:x≠0)(s t:(Hy ℝ)):
 (p.flow x s).dsq (p.flow x t)=3*(t-s)^2:=by
 obtain ⟨j,u,v,w,r,h,k,l,m⟩:=reps₄ p x s t
 have a:=mapRep₂ (· - ·) m l
 rw[sq]
 refine ((mapRep₂ Panel.dsq (mapRep₃ Panel.flow h k l) (mapRep₃ Panel.flow h k m)).eq_iff
   (mapRep₂ (·*·) (rep_std j (3:ℝ)) (mapRep₂ (·*·) a a))).mpr ?_
 exact (P743Read.neq_std k 0 hx).mono λ _ e=>by rw[← sq,Panel.dsq_flow _ e]
@[simp] lemma diagonal_zero:(0:HPanel n).Diagonal:=(Diagonal_std (0:Panel n)).mpr Panel.diagonal_zero
lemma Diagonal.eq{p:HPanel n}(h:p.Diagonal):diag p.a p.b p.logDiag=p:=by
 obtain ⟨j,u,hp⟩:=exists_rep_hy p
 exact ((mapRep₃ Panel.diag (mapRep Panel.a hp) (mapRep Panel.b hp)
   (mapRep Panel.logDiag hp)).eq_iff hp).mpr
   (((predRep Panel.Diagonal hp).mp h).mono fun _ e=>e.eq)
lemma Diagonal.chord{p q:HPanel n}(hp:p.Diagonal)(hq:q.Diagonal)(t:(Hy ℝ)):
 (p.chord q t).Diagonal:=by
 obtain ⟨j,u,v,w,h,k,l⟩:=reps₃ p q t
 exact (predRep Panel.Diagonal (mapRep₃ Panel.chord h k l)).mpr
   ((((predRep Panel.Diagonal h).mp hp).and ((predRep Panel.Diagonal k).mp hq)).mono
     λ _ e=>e.1.chord e.2 _)
lemma Diagonal.flow{p:HPanel n}(hp:p.Diagonal)(i:n)(t:(Hy ℝ)):
 (p.flow (std (Pi.single i 1)) t).Diagonal:=by
 obtain ⟨j,u,v,h,k⟩:=pair_rep_hy p t
 exact (predRep Panel.Diagonal (mapRep₃ Panel.flow h (rep_std j (Pi.single i 1)) k)).mpr
   (((predRep Panel.Diagonal h).mp hp).mono fun _ e=>e.flow i _)
variable (u v:(Hy ℝ))(x:Hy (n→ℝ))
@[simp] lemma diag_origin:diag 0 0 0=(0:HPanel n):=by
 simpa using diag_std 0 0 (0:n→ℝ)
@[simp] lemma diagonal_diag:(diag u v x).Diagonal:=by
 obtain ⟨j,a,b,c,h,k,l⟩:=reps₃ u v x
 exact (predRep Panel.Diagonal (mapRep₃ Panel.diag h k l)).mpr
   (.of_forall fun _=>Panel.diagonal_diag ..)
@[simp] lemma a_diag:(diag u v x).a=u:= 
 project₁ Panel.diag Panel.a u v x Panel.a_diag
@[simp] lemma b_diag:(diag u v x).b=v:= 
 project₂ Panel.diag Panel.b u v x Panel.b_diag
@[simp] lemma logDiag_diag:(diag u v x).logDiag=x:= 
 project₃ Panel.diag Panel.logDiag u v x Panel.logDiag_diag
@[simp] lemma logDiag_zero:(0:HPanel n).logDiag=0:=by
 simpa using logDiag_std (0:Panel n)
end HPanel
end
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Refraction
section
namespace Igneous.Freeze
open NSA Growth
open Arena St
variable {g:Scale}{A:Arena g}{V:A.Obj}
variable {n:Type}[Fintype n][DecidableEq n]
def HMirror(Y:HPanel n→V.Pt):=
 ∀⦃p q⦄,NS p→NS q→PE27 (2) ((Y p).d (Y q)) (g.res (hdist p q))
structure HCalibrated (Y:HPanel n→V.Pt)(x:Hy (n→ℝ))(J:Loss V):Prop where
 matches_price:∀⦃p:HPanel n⦄,NS p→PE27 (2) (J (Y p)) (g.res (p.price x))
 supports:∀⦃p:HPanel n⦄,NS p→∀⦃t:(Hy ℝ)⦄,0<t→Growth.Grow (2) (t) (1)→Growth.Grow (2) (1) (t)→
   SupportLine (Y p) (Y (p.flow x t)) (g.res (p.price x)) (g.res t) J
variable {Y:HPanel n→V.Pt}{x:n→ℝ}{J:Loss V}
namespace Mine
private lemma vn2{u:Hy ℝ}(m:Grow 2 u 1)(g:Scale):
 AlmostEq 2 u (g.res u).val:=fun z=>Scale.res_approx (G:=g) m.weaken z.weaken
private lemma vg2{u:Hy ℝ}(m:Grow 2 u 1)(g:Scale):
 Grow 2 (g.res u) 1:=(vn2 m g).symm.bounded m
private lemma vs2{u:Hy ℝ}(m:Much 2 u 1)(g:Scale):
 Much 2 (g.res u) 1:=by
 have q:AlmostEq 2 u 0:=by simpa only [AlmostEq,sub_zero] using m
 have t:=(vn2 m.grow g).symm.trans q
 change Much 2 (g.res u).val 1
 simpa only [AlmostEq,sub_zero] using t
private lemma near_pos{u:Hy ℝ}{r:ℝ}(p:Near u r)(m:0<u)(h:Grow 2 1 u):
 0<r:=by
 by_contra! t
 have z:std r≤0:=by simpa using (std_le.mpr t)
 apply p.almost
 exact h.trans (Grow.of_abs_le (by rw[abs_of_pos m];exact (show u≤u-std r by linarith).trans (le_abs_self _)))
private lemma w_pos{t:ℝ}(ht:0<t):0<std t:=by
 simpa using (std_lt.mpr ht)
private lemma w_small{s t:g.R}(e:Much 2 s 1)(v: |t|≤s):Much 2 t 1:=
 (Grow.of_abs_le (v.trans (le_abs_self _))).trans_much e
private lemma nr2{u:Hy ℝ}{a:ℝ}(h:Near u a)(g:Scale):
 HasSt (g.res u) a:=
 HasSt.val.mp ((vn2 h.ns.bounded g).symm.trans h.almost)
private lemma t_lower{u:Hy ℝ}{a:ℝ}(h:Near u a)(p:0<std a):Grow 2 1 u:=by
 by_contra t
 have e:Much 2 u 1:=t
 have k:=(AlmostEq.symm h.almost).trans (show AlmostEq 2 u 0 by simpa only [AlmostEq,sub_zero] using e)
 have z:=((HasSt.of_std a).eq (HasSt.zero)).mpr k
 simp [z] at p
private lemma t_price{x:g.R}(k:AlmostEq 2 x 3):
 AlmostEq 2 (1:g.R) (1+(0^2+3*1^2 - x)/(2*1)):=by
 change Much 2 _ _
 rw[show (1:g.R) - (1+(0^2+3*1^2 - x)/(2*1))=(x-3)*(2: g.R)⁻¹ by ring]
 exact Much.mul_bounded k (HasSt.inv (HasSt.ofNat (K:=g.R) 2) (by norm_num)).bdd
lemma nearby{x:(Hy ℝ)}{a:ℝ}(h:Near x a)(g:Scale):
 HasSt (g.res x) a:=by
 change PE27 (2) (_) (g.ofReal a)
 exact nr2 h g
lemma nearby_pos{x:(Hy ℝ)}{a:ℝ}(h:Near x a)(p:0<x)(n:Growth.Grow (2) (1) (x)):0<a:=by
 exact near_pos h p n
end Mine
namespace HMirror
lemma bounded(h:HMirror Y){p q}(hp:NS p)(hq:NS q):
 Growth.Grow (2) ((Y p).d (Y q)) (1):=AlmostEq.bounded (h hp hq) (Mine.vg2 (hp.hdist hq) g)
lemma dsq(h:HMirror Y){p q:HPanel n}(hp:NS p)(hq:NS q):
 PE27 (2) ((Y p).d (Y q)^2) (g.res (p.dsq q)):=by
 rw[← HPanel.hdist_sq,Scale.res_pow (hp.hdist hq).weaken]
 exact AlmostEq.pow (h hp hq) (h.bounded hp hq) _
lemma mirror(h:HMirror Y):Mirror fun p=>Y (std p):=by
 intro p q
 have:=h.dsq (ns_std p) (ns_std q)
 rw[HPanel.dsq_std,Scale.res_std] at this
 exact this
lemma near(h:HMirror Y){p a}(hp:Near p a):
 PM27 (2) ((Y p).d (Y (std a))) (1):=by
 have k:=Mine.vs2 hp.hdist g
 have t:AlmostEq 2 (g.res (hdist p (std a))) 0:=by simpa only [AlmostEq,sub_zero] using k
 simpa only [AlmostEq,sub_zero] using! (AlmostEq.trans (h hp.ns (ns_std a)) t)
lemma ui(h:HMirror Y)(u:∀a b,(Y (std a)).UI (Y (std b)))
 {p q} (hp:NS p) (hq:NS q):(Y p).UI (Y q):=by
 obtain ⟨a,ha⟩:=hp
 obtain ⟨b,hb⟩:=hq
 exact (Pt.UI.of_tiny (h.near ha)).trans ((u a b).trans (Pt.UI.of_tiny (h.near hb)).symm)
lemma mk(h:Mirror fun p=>Y (std p))
 (c:∀⦃p a⦄,Near p a→PM27 (2) ((Y p).d (Y (std a))) (1)):HMirror Y:=by
 rintro p q ⟨a,ha⟩ ⟨b,hb⟩
 let hp:=c ha;let hq:=c hb
 have m':=h a b
 rw[← Panel.dist_sq] at m'
 have m:PE27 (2) ((Y (std a)).d (Y (std b))) (g.res (hdist p q)):=by
   have k:=Mine.nearby (ha.dist hb) g
   have i:=(m'.eq (k.pow 2)).mp rfl
   have n:0≤g.res (hdist p q):=by
     rw[← Scale.res_zero (G:=g)]
     exact (Scale.res_le_iff g.mod_zero (ha.ns.hdist hb.ns).weaken).mpr (.of_le (hdist_nonneg ..))
   suffices ∀x y:g.R,0≤x→0≤y→PE27 (2) (x^2) (y^2)→PE27 (2) (x) (y) from
     this _ _ (Pt.d_nonneg ..) n i
   intro x y hx hy h
   have:(x-y)^2≤|x^2-y^2|:=by
     rcases le_total x y with e|e
     · linarith only [mul_le_mul_of_nonneg_right e hx,neg_le_abs (x^2-y^2)]
     · linarith only [mul_le_mul_of_nonneg_right e hy,le_abs_self (x^2-y^2)]
   intro e
   have k:Grow 2 1 ((x-y)^2):=by simpa only [one_pow] using e.pow 2
   exact h (k.trans (.of_abs_le (by rwa[abs_of_nonneg (sq_nonneg _)])))
 refine AlmostEq.trans ?_ m
 have r:=Mine.w_small hp ((Y p).abs_d_sub (Y (std a)) (Y q))
 have t:=Mine.w_small hq ((Y q).abs_d_sub (Y (std b)) (Y (std a)))
 rw[(Y q).d_comm (Y (std a)),← (Y (std a)).d_comm (Y (std b))] at t
 exact AlmostEq.trans r t
end HMirror
lemma HCalibrated.std_calibrated(h:HCalibrated Y (std x) J):
 Calibrated (fun p=>Y (std p)) x J where
 matches_price p:=by
   have:=h.matches_price (ns_std p)
   rw[HPanel.price_std,Scale.res_std] at this
   exact this
 supports p t ht:=by
   have a:0<std t:=Mine.w_pos ht
   have:=h.supports (ns_std p) a (grow_std t) ((trop_std t).2.resolve_left a.ne')
   rwa[HPanel.flow_std,HPanel.price_std,Scale.res_std,Scale.res_std] at this
lemma Calibrated.supports_near(c:Calibrated (fun p=>Y (std p)) x J)
 (m:HMirror Y)
 {p:HPanel n} (hp:NS p) {t:(Hy ℝ)} (ht:0<t) (hu:Growth.Grow (2) (t) (1)) (hl:Growth.Grow (2) (1) (t)):
 SupportLine (Y p) (Y (p.flow (std x) t))
 (g.res (p.price (std x))) (g.res t) J:=by
 intro F f
 obtain ⟨a,hp⟩:=hp
 obtain ⟨s,hs⟩:=ns_real.mpr hu
 have ps:=Mine.nearby_pos hs ht hl
 have hn:=hp.pan_flow x hs
 have i:=has_sts f
 have j:=has_sts (show Growth.Grow (2) ((Y (p.flow (std x) t)).d F) (1) by
   apply Grow.trans _ ((m.bounded hn.ns hp.ns).add f)
   exact Grow.of_abs_le (by rw[abs_of_nonneg (Pt.d_nonneg ..)];exact ((Y (p.flow (std x) t)).d_triangle (Y p) F).trans (le_abs_self _)))
 have ne {X X':V.Pt} {r:ℝ} (e:PM27 (2) (X.d X') (1)) (k:HasSt (X.d F) r):
     HasSt (X'.d F) r:=
   AlmostEq.trans (AlmostEq.symm (Mine.w_small e (X.abs_d_sub X' F))) k
 have i':=ne (m.near hp) i
 have j':=ne (m.near hn) j
 have den:2*s≠0:=by positivity
 refine AlmostLE.trans ?_ (c.supports a ps F i'.bdd)
 have rhs:=(HasSt.ofReal g (a.price x)).mul ((HasSt.one).add
   ((((i'.pow 2).add ((HasSt.ofNat 3).mul ((HasSt.ofReal g s).pow 2))).sub (j'.pow 2)).div
     ((HasSt.ofNat 2).mul (HasSt.ofReal g s)) den))
 have ts:=Mine.nearby hs g
 have lhs:=(Mine.nearby (hp.pan_price (near_std x)) g).mul (HasSt.one.add
   ((((i.pow 2).add ((HasSt.ofNat 3).mul (ts.pow 2))).sub (j.pow 2)).div
     ((HasSt.ofNat 2).mul ts) den))
 exact (lhs.le rhs).mp le_rfl
lemma Calibrated.extend(c:Calibrated (fun p=>Y (std p)) x J)
 (m:HMirror Y) (hx:x≠0)
 (u:∀⦃p:HPanel n⦄,NS p→PL27 (2) (J (Y p)) (g.res (p.price (std x)))):
 HCalibrated Y (std x) J where
 supports {_} hp {_}:=c.supports_near m hp
 matches_price {p} hp:=by
   refine AlmostLE.antisymm (u hp) (AlmostLE.trans ?_ (c.supports_near m hp zero_lt_one
     (.refl _) (.refl _) (Y p) (by rw[Pt.d_self];exact .zero _)))
   rw[Pt.d_self,Scale.res_one]
   have k:PE27 (2) ((Y (p.flow (std x) 1)).d (Y p)^2) (3):=by
     apply AlmostEq.trans (m.dsq (hp.pan_flow _ (ns_real.mpr (Grow.refl _))) hp)
     have h:=p.dsq_flow (show std x≠0 by simpa only [← std_zero] using std_injective.ne hx) 1 0
     norm_num at h
     rw[h,Scale.res_ofNat];exact .refl _
   have b:PE27 (2) ((1:g.R)) (1+(0^2+3*1^2 - (Y (p.flow (std x) 1)).d (Y p)^2)/(2*1)):=
     Mine.t_price k
   simpa only [mul_one] using AlmostEq.le (AlmostEq.mul_left b (show Growth.Grow (2) (g.res (p.price (std x))) (1) by
     exact Mine.vg2 (hp.pan_price (ns_std x)).bounded g))
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.Reads
section
namespace Arena
namespace ScaleFacts
open NSA Growth
variable {G g:Scale}{x y:G.R}{a b:g.R}{u v:Hy ℝ}
private lemma fit(e:g.Tiny (u - a.val)):g.Mod u:=by
 simpa only [sub_add_cancel] using e.mod.add a.mod
private lemma read(g:Scale)(u:Hy ℝ)(a:g.R):
 g.Mod u∧g.res u=a↔g.Tiny (u - a.val):=by
 constructor
 · rintro ⟨h,rfl⟩
   exact Scale.res_approx h
 · exact λ e=>⟨fit e,Scale.res_eq e⟩
private lemma mul(h:g.Mod u∧g.res u=a)(k:g.Tiny (v - b.val)):
 g.Mod (v*u)∧g.res (v*u)=b*a:=by
 have m:=fit k
 exact ⟨m.mul h.1,by rw[Scale.res_mul m h.1,Scale.res_eq k,h.2]⟩
private lemma shrink(h:g.Mod x.val∧g.res x.val=a)(p:0≤y)(e:y≤x):
 (g.Mod y.val∧g.res y.val=g.res y.val)∧g.res y.val≤a:=by
 have l:=Scale.R.val_le.mpr e
 have k:=Scale.R.val_le.mpr p
 rw[Scale.R.val_zero] at k
 have m:g.Mod y.val:=(Grow.of_abs_le (g:=g.v) (by
   rw[abs_of_nonneg k];exact l.trans (le_abs_self _))).trans h.1
 exact ⟨⟨m,rfl⟩,h.2 ▸ (Scale.res_le_iff m h.1).mpr (AlmostLE.of_le l)⟩
end ScaleFacts
end Arena
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
variable (V:(C.views g).Obj)
structure Projects (X:V.carrier.Flag)(p:V.Pt):Prop where
 fits:X.Fits g
 eq:V.project X fits=p
lemma projects_project(X:V.carrier.Flag)(hx:X.Fits g):
 V.Projects X (V.project X hx):=⟨hx,rfl⟩
end Arena.Obj
section
namespace Arena
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
lemma Pt.lift_raw{V:(C.views g).Obj}(p:V.Pt):
 ∃X,V.Projects X p:=
 let ⟨X,h,e⟩:=V.exists_project p;⟨X,h,e⟩
end Arena
end
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
variable (V:(C.views g).Obj)
def Reads(x:G.R)(a:g.R):Prop:=
 V.Small x∧V.read x=a
lemma reads_dim:V.Reads V.carrier.dim V.mass:=⟨V.small_dim,V.mass_eq.symm⟩
lemma reads_zero:V.Reads 0 0:=by
 simp only [Reads,Chart.Small,Chart.read,Chart.rel,zero_div,Scale.R.val_zero]
 exact ⟨g.mod_zero,Scale.res_zero⟩
lemma reads_unit:V.Reads V.unit 1:=by
 simp only [Reads,Chart.Small,Chart.read,Chart.rel,div_self V.pos.ne',Scale.R.val_one]
 exact ⟨Grow.refl 1,Scale.res_one⟩
lemma reads_zero_iff{x}:V.Reads x 0↔V.Tiny x:=by
 simpa only [Reads,Chart.Small,Chart.read,Chart.Tiny,Scale.R.val_zero,sub_zero] using ScaleFacts.read g (V.rel x).val 0
lemma reads_iff{x a}:V.Reads x a↔g.Tiny ((V.rel x).val - a.val):=ScaleFacts.read ..
variable {V}{x y:G.R}{a b:g.R}
namespace Reads
lemma eq(h:V.Reads x a)(k:V.Reads y b)(e:x=y):a=b:=by rw[← h.2,← k.2,e]
lemma le(h:V.Reads x a)(k:V.Reads y b)(e:x≤y):a≤b:=
 h.2 ▸ k.2 ▸ V.read_mono h.1 k.1 e
lemma nonneg(h:V.Reads x a)(e:0≤x):0≤a:=V.reads_zero.le h e
lemma add(h:V.Reads x a)(k:V.Reads y b):V.Reads (x+y) (a+b):=by
 simp only [Reads,Chart.Small,Chart.read,Chart.rel,add_div,Scale.R.val_add]
 exact ⟨h.1.add k.1,(Scale.res_add h.1 k.1).trans (congrArg₂ (· + ·) h.2 k.2)⟩
lemma sub(h:V.Reads x a)(k:V.Reads y b):V.Reads (x-y) (a-b):=by
 simp only [Reads,Chart.Small,Chart.read,Chart.rel,sub_div,Scale.R.val_sub]
 exact ⟨h.1.sub k.1,(Scale.res_sub h.1 k.1).trans (congrArg₂ (· - ·) h.2 k.2)⟩
lemma neg(h:V.Reads x a):V.Reads (-x) (-a):=by simpa using V.reads_zero.sub h
lemma mul(h:V.Reads x a)(k:g.Tiny (y.val - b.val)):V.Reads (y*x) (b*a):=by
 simp only [Reads,Chart.Small,Chart.read,Chart.rel,mul_div_assoc,Scale.R.val_mul]
 exact ScaleFacts.mul h k
variable {κ₁:HX.Sig G}{D:HX G κ₁}(W:(D.views g).Obj)
lemma move(h:V.Reads x a)(e:W.unit=V.unit):W.Reads x a:=by
 simpa only [Reads,Chart.Small,Chart.read,Chart.rel,e] using h
lemma shrink(h:V.Reads x a)(n:0≤x)(l:V.unit≤W.unit):
 ∃c,W.Reads x c∧c≤a:=by
 have k:0≤W.rel x:=div_nonneg n W.pos.le
 have e:W.rel x≤V.rel x:=div_le_div_of_nonneg_left n V.pos l
 exact ⟨W.read x,ScaleFacts.shrink h k e⟩
end Reads
open HX.Obj
variable {X Y:V.carrier.Flag}{p q:V.Pt}
namespace Projects
lemma le_iff(h:V.Projects X p)(k:V.Projects Y q):
 p≤q↔V.Tiny (X.over Y):=by rw[← h.eq,← k.eq,V.project_le]
lemma le(h:V.Projects X p)(k:V.Projects Y q)(l:X≤Y):
 p≤q:=by rw[← h.eq,← k.eq];exact V.project_mono l
lemma eq_iff(h:V.Projects X p)(k:V.Projects Y q):
 p=q↔V.Tiny (X.d₁ Y):=by rw[← h.eq,← k.eq,V.project_eq]
lemma uniq(h:V.Projects X p)(k:V.Projects X q):p=q:=
 h.eq.symm.trans k.eq
lemma pair(h:V.Projects X p)(k:V.Projects Y q):
 V.Reads (X.pair Y) (p.pair q):=
 ⟨V.small_pair h.fits k.fits,by rw[← h.eq,← k.eq,V.pair_project]⟩
lemma d₁(h:V.Projects X p)(k:V.Projects Y q):
 V.Reads (X.d₁ Y) (p.d₁ q):=
 ⟨V.small_d₁ h.fits k.fits,by rw[← h.eq,← k.eq,V.d₁_project]⟩
end Projects
lemma Projects.over(h:V.Projects X p)(k:V.Projects Y q):
 V.Reads (X.over Y) (p.owe q 0):=
 ⟨V.small_over h.fits k.fits,by rw[← h.eq,← k.eq,V.owe_zero_project]⟩
namespace Projects
lemma tr(h:V.Projects X p):V.Reads X.tr p.tr:=
 ⟨V.small_tr h.fits,by rw[← h.eq,V.tr_project]⟩
lemma add(h:V.Projects X p)(k:V.Projects Y q):
 V.Projects (X+Y) (p+q):=
 ⟨h.fits.add k.fits,by rw[V.project_add h.fits k.fits,h.eq,k.eq]⟩
lemma inf(h:V.Projects X p)(k:V.Projects Y q):
 V.Projects (X ⊓ Y) (p ⊓ q):=
 ⟨h.fits.inf k.fits,by rw[V.project_inf h.fits k.fits,h.eq,k.eq]⟩
lemma sup(h:V.Projects X p)(k:V.Projects Y q):
 V.Projects (X ⊔ Y) (p ⊔ q):=
 ⟨h.fits.sup k.fits,by rw[V.project_sup h.fits k.fits,h.eq,k.eq]⟩
lemma zero(V:(C.views g).Obj):V.Projects 0 0:=⟨Flag.fits_zero,V.project_zero⟩
variable {t:(Hy ℝ)}
lemma const(V:(C.views g).Obj)(e:g.Tiny (t - a.val))
 (mt:G.Mod t:=by first | assumption | exact Scale.R.mod _ | exact Scale.mod_zero _ | exact Scale.mod_one _):V.Projects (V.carrier.const t mt) (V.const a):=by
 have m:g.Mod t:=ScaleFacts.fit e
 exact ⟨Flag.fits_const m,by
   rw[V.project_const m,Scale.res_eq e]⟩
lemma scale(h:V.Projects X p)(e:g.Tiny (t - a.val))
 (mt:G.Mod t:=by first | assumption | exact Scale.R.mod _ | exact Scale.mod_zero _ | exact Scale.mod_one _):V.Projects (X.scale t mt) (a • p):=by
 have m:g.Mod t:=ScaleFacts.fit e
 exact ⟨h.fits.scale m,by
   rw[V.project_scale h.fits m,h.eq,Scale.res_eq e]⟩
lemma shift(h:V.Projects X p)(e:g.Tiny (t - a.val))
 (mt:G.Mod t:=by first | assumption | exact Scale.R.mod _ | exact Scale.mod_zero _ | exact Scale.mod_one _):V.Projects (X.shift t mt) (p.shift a):=by
 have m:g.Mod t:=ScaleFacts.fit e
 exact ⟨h.fits.shift m,by
   rw[V.project_shift h.fits m,h.eq,Scale.res_eq e]⟩
lemma seg(h:V.Projects X p)(k:V.Projects Y q)(e:g.Tiny (t - a.val))
 : V.Projects (X.seg Y t) (p.seg q a):=by
 have m:g.Mod t:=ScaleFacts.fit e
 exact ⟨h.fits.seg k.fits t,by
   rw[V.project_seg h.fits k.fits m,h.eq,k.eq,Scale.res_eq e]⟩
lemma clip(h:V.Projects X p)(e:g.Tiny (t - a.val))
 (mt:G.Mod t:=by first | assumption | exact Scale.R.mod _ | exact Scale.mod_zero _ | exact Scale.mod_one _):V.Projects (X.clip t mt) (p.clip a):=
 (h.sup (const V (a:= -a) (by
   rw[Scale.R.val_neg,show -t - -a.val=-(t - a.val) by ring]
   exact e.neg) mt.neg)).inf (const V e mt)
lemma box(h:V.Projects X p)(e:g.Tiny (t - a.val))(b:X.box t):
 p.box a:=by
 rw[← h.eq,← Scale.res_eq e];exact V.box_project (ScaleFacts.fit e) b
end Projects
lemma up_val(V:(C.views g).Obj)(a:g.R):G.Mod a.val:=V.up a.mod
lemma projects_choose{I:NSA.Obj}[Testable I]{v:I→C.View g}{p:∀i,(v i).Pt}
 (h:Legal p):
 ∃X:∀i,(v i).carrier.Flag,Legal X∧∀i,(v i).Projects (X i) (p i):=
 let ⟨X,l,b,e⟩:=projects h
 ⟨X,l,fun i=>⟨b i,congrFun e.symm _⟩⟩
end Arena.Obj
section
namespace Arena
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
variable (V:(C.views g).Obj)
variable {V}{x y:G.R}{a b:g.R}
open HX.Obj
lemma Pt.box.lift_raw{p:V.Pt}(h:p.box a){t}
 (n:0≤t) (e:g.Tiny (t - a.val)):
 ∃X,V.Projects X p∧X.box t:=
 let ⟨X,hx,b,k⟩:=V.exists_project_box (ScaleFacts.fit e) n
  (p:=p) (by rwa[Scale.res_eq e])
 ⟨X,⟨hx,k⟩,b⟩
end Arena
end
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
variable (V:(C.views g).Obj)
variable {V}{x y:G.R}{a b:g.R}
open HX.Obj
end Arena.Obj
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.Descend
section
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {κ₁:HX.Sig G}{D:HX G κ₁}
def Descends(V:(C.views g).Obj)(W:(D.views g).Obj)
 (f:CutMap V.carrier W.carrier):Prop:=
 ∀X Y:V.carrier.Flag,X.Fits g→Y.Fits g→V.Tiny (X.over Y)→
   W.Tiny ((f.map X).over (f.map Y))
variable {V:(C.views g).Obj}{W:(D.views g).Obj}
 {f:CutMap V.carrier W.carrier}
def Descends.map(_:V.Descends W f)(p:V.Pt):W.Pt:=
 W.project (f.map p.lift_raw.choose) (p.lift_raw.choose_spec.fits.map f)
variable (h:V.Descends W f)
lemma Projects.map{p:V.Pt}{X}(x:V.Projects X p):
 W.Projects (f.map X) (h.map p):=
 let y:=p.lift_raw.choose_spec
 ⟨x.fits.map f,le_antisymm
   (W.project_le.mpr (h _ _ x.fits y.fits ((x.le_iff y).mp le_rfl)))
   (W.project_le.mpr (h _ _ y.fits x.fits ((y.le_iff x).mp le_rfl)))⟩
namespace Descends
lemma map_project(X)(hx:Flag.Fits X g):
 h.map (V.project X hx)=W.project (f.map X) (hx.map f):=
 ((V.projects_project X hx).map h).eq.symm
set_option synthInstance.maxSize 2048 in
lemma legal_map:Legal (@map G g κ C κ₁ D):=by
 refine legal_fun λ SI0 oI0 hI0=>?_
 refine plot_fun λ SI1 rI1 oI1 hI1=>?_
 refine plot_fun λ SI2 rI2 oI2 hI2=>?_
 refine plot_fun λ SI3 rI3 oI3 hI3=>?_
 refine plot_fun λ I rI4 p hp=>?_
 let v:=λ i₀:I=>oI0 (rI1 (rI2 (rI3 (rI4 i₀))))
 have hv:Plot v:=((((hI0.reindex rI1).reindex rI2).reindex rI3).reindex rI4)
 let w:=λ i₀:I=>oI1 (rI2 (rI3 (rI4 i₀)))
 have hw:Plot w:=(((hI1.reindex rI2).reindex rI3).reindex rI4)
 let k:=λ i₀:I=>oI2 (rI3 (rI4 i₀))
 have hk:Plot k:=((hI2.reindex rI3).reindex rI4)
 let d:=λ i₀:I=>oI3 (rI4 i₀)
 have hd:Plot d:=(hI3.reindex rI4)
 obtain ⟨x,l,b,rfl⟩:=projects hp.asLegal
 simp only [map_project]
 have t:=((CutMap.legal_map.map hv.1).app hw.1).app hk
 exact ((legal_project.map hw).app (t.app (l.map (plot_id _)))).app (plot_proof _)
lemma mono:Monotone h.map:=by
 intro p q e
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact ((hp.map h).le_iff (hq.map h)).mpr (h _ _ hp.fits hq.fits ((hp.le_iff hq).mp e))
@[simp] lemma const(a):h.map (V.const a)=W.const a:=by
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 apply ((Projects.const V e (V.up_val a)).map h).uniq
 rw[f.map_const];exact Projects.const W e _
@[simp] lemma zero:h.map 0=0:=h.const 0
lemma shift(p:V.Pt)(a):h.map (p.shift a)=(h.map p).shift a:=by
 let ⟨P,hp⟩:=p.lift_raw
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 apply ((hp.shift e (V.up_val a)).map h).uniq
 rw[f.map_shift];exact (hp.map h).shift e _
lemma scale(p:V.Pt)(a:g.R):h.map (a • p)=a • h.map p:=by
 let ⟨P,hp⟩:=p.lift_raw
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 apply ((hp.scale e (V.up_val a)).map h).uniq
 rw[f.map_scale];exact (hp.map h).scale e _
end Descends
lemma small_sub_leak(V:(C.views g).Obj)(x y:V.carrier.Sub):
 V.Small (x.leak y):=by
 have l:=div_le_div_of_nonneg_right ((x.leak_le_dim y).trans x.dim_le) V.pos.le
 have n:=div_nonneg (x.leak_nonneg y) V.pos.le
 exact (Grow.of_abs_le (by exact (abs_of_nonneg (Scale.R.val_le.mpr n)).le.trans ((Scale.R.val_le.mpr l).trans (le_abs_self _)))).trans V.small_dim
section
variable {h:Scale}
private lemma bt2(e:g≤h):
 g.Mod (h.res g.v).val∧Grow (h.res g.v).val g.v 1:=by
 have q:g.Tiny (g.v-(h.res g.v).val):=
   (show h.Tiny _ from Scale.res_approx (G:=h) (show h.Mod g.v from e)).mono e
 constructor
 · simpa only [sub_sub_cancel] using (show g.Mod g.v from le_refl g).sub q.mod
 · have u:Grow (h.res g.v).val (g.v-(h.res g.v).val) 1:=
     Grow.of_abs_le (Much.abs_lt q).le
   simpa only [sub_add_cancel] using u.add (Grow.base_of_le (le_refl |(h.res g.v).val|))
private lemma gr2{s x y:h.R}:Grow s x y↔Grow s.val x.val y.val:=by
 unfold Grow
 apply exists_congr
 intro n
 rw[← Scale.R.val_le]
 simp only [Scale.R.val_mul,Scale.R.val_pow,Scale.R.val_abs,Scale.R.val_max,Scale.R.val_ofNat]
private lemma cmp2{x y:h.R}(e:g≤h)(a:g.Mod x.val)(b:g.Mod y.val):
 g.res x.val=g.res y.val↔AlmostEq (h.res g.v) x y:=by
 obtain ⟨r,s⟩:=bt2 e
 rw[Scale.res_eq_iff a b]
 unfold AlmostEq Much
 rw[gr2,Scale.R.val_one,Scale.R.val_sub]
 exact not_congr ⟨λ k=>Grow.change k s,λ k=>Grow.change k r⟩
private lemma win2{b t:Hy ℝ}(e:g≤h)(m:g.Mod b)(a: -b<t)(c:t≤b):
 Grow (h.res g.v).val t 1:=
 Grow.change ((Grow.of_abs_le ((abs_le.mpr ⟨a.le,c⟩).trans (le_abs_self _))).trans m)
   (bt2 e).2
end
def CutIsometry(V:(C.views g).Obj)(W:(D.views g).Obj)
 (f:CutMap V.carrier W.carrier):Prop:=
 ∀x y,W.read ((f x).leak (f y))=V.read (x.leak y)
variable (k:V.CutIsometry W f)
include k
lemma CutIsometry.over{X Y}(hx:Flag.Fits X g)(hy:Flag.Fits Y g):
 W.read ((f.map X).over (f.map Y))=V.read (X.over Y):=by
 suffices PE27 (G.res g.v) (((f.map X).over (f.map Y))/W.unit) (X.over Y/V.unit) by
   exact (cmp2 V.le (W.small_over (hx.map f) (hy.map f)) (V.small_over hx hy)).mpr this
 obtain ⟨b,_,m,x,y⟩:=hx.both hy
 rw[Flag.over_layer,Flag.over_layer,← Piece.integral_div,← Piece.integral_div]
 apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.div_val,Flag.overDensity_val]
 rw[f.cut_map,f.cut_map]
 rcases le_or_gt t (-b) with a|a
 · simp [x.low a,y.low a]
 rcases lt_or_ge b t with c|c
 · simp [x.high c,y.high c]
 right
 exact ⟨(cmp2 V.le (W.small_sub_leak _ _) (V.small_sub_leak _ _)).mp (k _ _),win2 V.le m a c⟩
namespace CutIsometry
lemma descends:V.Descends W f:=by
 intro X Y hx hy
 rw[← V.read_eq_zero (V.small_over hx hy),
   ← W.read_eq_zero (W.small_over (hx.map f) (hy.map f)),k.over hx hy]
 exact id
lemma owe_zero(p q:V.Pt):(h.map p).owe (h.map q) 0=p.owe q 0:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 rw[← (hp.over hq).2,← ((hp.map h).over (hq.map h)).2]
 exact k.over hp.fits hq.fits
lemma owe(p q:V.Pt)(a):(h.map p).owe (h.map q) a=p.owe q a:=by
 simpa [h.shift,Pt.owe_shift] using k.owe_zero h (p.shift a) q
lemma embeds:Embeds h.map where
 mono:=h.mono
 const:=h.const
 d p q:=by
   apply le_antisymm <;> apply Pt.d_le_of_owe_le <;> intro t _ <;> rw[k.owe]
end CutIsometry
end Arena.Obj
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.ViewLeak
section
namespace Arena
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {V W U:(C.views g).Obj}{X X':V.carrier.Flag}{Y Y':W.carrier.Flag}
namespace Obj
abbrev jointUnit(V W:(C.views g).Obj):C.View g:=
 ⟨V.carrier,max V.unit W.unit,lt_of_lt_of_le V.pos (le_max_left ..),by
   have e:=div_le_div_of_nonneg_left V.carrier.dim_nonneg V.pos (le_max_left V.unit W.unit)
   have n:=div_nonneg V.carrier.dim_nonneg (V.pos.le.trans (le_max_left V.unit W.unit))
   exact (Grow.of_abs_le (by rw[abs_of_nonneg (Scale.R.val_le.mpr n)];exact (Scale.R.val_le.mpr e).trans (le_abs_self _))).trans V.small_dim,V.le⟩
lemma legal_jointUnit:Legal (@jointUnit G g κ C):=by
 refine legal_fun λ _ v hv=>plot_fun λ _ r w hw=>?_
 exact ⟨(hv.reindex r).1,(Scale.legal_max.map (hv.reindex r).2).app hw.2⟩
end Obj
end Arena
section
section
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
lemma HX.Obj.Flag.leak_const
 {A B:C.Obj} (f:HX.Hom A B) (a ma):
 (A.const a ma).leak f (B.const a ma)=0:=by
 apply Flag.leak_eq_zero
 intro t;simp;split <;> simp
end
end
namespace Arena
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {V W U:(C.views g).Obj}{X X':V.carrier.Flag}{Y Y':W.carrier.Flag}
namespace Obj
variable (f:HX.Hom V.carrier W.carrier)
lemma small_leak(hx:X.Fits g)(hy:Y.Fits g):
 (V.jointUnit W).Small (X.leak f Y):=by
 rw[Flag.leak_d₁]
 let T:=W.jointUnit V
 have r:=T.small_d₁ hy (hx.feed hy f)
 rwa[Chart.Small,Chart.rel,show (V.jointUnit W).unit=T.unit from max_comm ..]
variable {p p':V.Pt}{q q':W.Pt}
private lemma leak_triangle'(x:V.Projects X p)(y:W.Projects Y q)
 (x':V.Projects X' p') (y':W.Projects Y' q'):
 (V.jointUnit W).read (X.leak f Y)≤
 p.owe p' 0+(V.jointUnit W).read (X'.leak f Y')+q'.owe q 0:=by
 let J:=V.jointUnit W
 obtain ⟨_,r,l⟩:=(x.over x').shrink J (X.over_nonneg X') (le_max_left ..)
 obtain ⟨_,s,k⟩:=(y'.over y).shrink J (Y'.over_nonneg Y) (le_max_right ..)
 exact (Reads.le ⟨small_leak f x.fits y.fits,rfl⟩
   ((r.add ⟨small_leak f x'.fits y'.fits,rfl⟩).add s)
   (X.leak_triangle f Y X' Y')).trans (add_le_add (add_le_add l le_rfl) k)
private lemma leak_eq'(x:V.Projects X p)(y:W.Projects Y q)
 (x':V.Projects X' p) (y':W.Projects Y' q):
 (V.jointUnit W).read (X.leak f Y)=(V.jointUnit W).read (X'.leak f Y'):=by
 have h:=leak_triangle' f x y x' y'
 have k:=leak_triangle' f x' y' x y
 simp at h k;exact le_antisymm h k
end Obj
def Pt.leak(p:V.Pt)(f:HX.Hom V.carrier W.carrier)(q:W.Pt):=
 (V.jointUnit W).read (p.lift_raw.choose.leak f q.lift_raw.choose)
namespace Obj
variable {p:V.Pt}{q:W.Pt}
lemma Projects.leak(x:V.Projects X p)(f:HX.Hom V.carrier W.carrier)(y:W.Projects Y q):
 (V.jointUnit W).Reads (X.leak f Y) (p.leak f q):=
 ⟨small_leak f x.fits y.fits,leak_eq' f x y p.lift_raw.choose_spec q.lift_raw.choose_spec⟩
lemma Projects.leak_left(x:V.Projects X p)(f:HX.Hom V.carrier W.carrier)
 (y:W.Projects Y q) (e:V.unit=W.unit):
 V.Reads (X.leak f Y) (p.leak f q):=
 (x.leak f y).move V (max_eq_left e.ge).symm
lemma leak_project(f:HX.Hom V.carrier W.carrier){hx:X.Fits g}{hy:Y.Fits g}:
 (V.project X hx).leak f (W.project Y hy)=(V.jointUnit W).read (X.leak f Y):=
 ((V.projects_project X hx).leak f (W.projects_project Y hy)).2.symm
end Obj
namespace Pt
set_option synthInstance.maxSize 2048 in
lemma legal_leak:Legal (@leak G g κ C):=by
 refine legal_fun λ SI0 oI0 hI0=>?_
 refine plot_fun λ SI1 rI1 oI1 hI1=>?_
 refine plot_fun λ SI2 rI2 oI2 hI2=>?_
 refine plot_fun λ SI3 rI3 oI3 hI3=>?_
 refine plot_fun λ I rI4 q lq=>?_
 let v:=λ i₀:I=>oI0 (rI1 (rI2 (rI3 (rI4 i₀))))
 have lv:Plot v:=((((hI0.reindex rI1).reindex rI2).reindex rI3).reindex rI4)
 let w:=λ i₀:I=>oI1 (rI2 (rI3 (rI4 i₀)))
 have lw:Plot w:=(((hI1.reindex rI2).reindex rI3).reindex rI4)
 let p:=λ i₀:I=>oI2 (rI3 (rI4 i₀))
 have lp:Plot p:=((hI2.reindex rI3).reindex rI4)
 let f:=λ i₀:I=>oI3 (rI4 i₀)
 have lf:Plot f:=(hI3.reindex rI4)
 obtain ⟨x,lx,hx,E⟩:=Obj.projects lp.asLegal
 obtain ⟨y,ly,hy,rfl⟩:=Obj.projects lq.asLegal
 change Plot (fun i=>(p i).leak (f i) _)
 rw[E]
 simp only [Obj.leak_project]
 have t:=((((Flag.legal_leak.map lv.1).app lw.1).app (lx.map (plot_id _))).app lf).app (ly.map (plot_id _))
 exact ((Chart.legal_read'.map ((Obj.legal_jointUnit.map lv).app lw)).app t).app (plot_proof λ i=>Obj.small_leak (f i) (hx i) (hy i))

variable (p:V.Pt)(f:HX.Hom V.carrier W.carrier)(q:W.Pt)(p':V.Pt)(q':W.Pt)
lemma leak_nonneg:0≤p.leak f q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact (hp.leak f hq).nonneg (Flag.leak_nonneg ..)
lemma leak_triangle:
 p.leak f q≤p.owe p' 0+p'.leak f q' + q'.owe q 0:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 obtain ⟨P',hp'⟩:=p'.lift_raw
 obtain ⟨Q',hq'⟩:=q'.lift_raw
 rw[← (hp.leak f hq).2,← (hp'.leak f hq').2]
 exact Obj.leak_triangle' f hp hq hp' hq'
lemma leak_mono{p p':V.Pt}{q q':W.Pt}
 (l:p≤p') (k:q'≤q):p.leak f q≤p'.leak f q':=by
 refine (p.leak_triangle f q p' q').trans ?_
 rw[show p.owe p' 0=0 by simpa,show q'.owe q 0=0 by simpa];simp
@[simp] lemma leak_id:p.leak (Hom.id V.carrier) p'=p.owe p' 0:=by
 let ⟨P,hp⟩:=p.lift_raw
 obtain ⟨P',hp'⟩:=p'.lift_raw
 exact (hp.leak_left _ hp' rfl).eq (hp.over hp') Flag.leak_id
@[simp] lemma leak_zero:p.leak 0 q=0:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact (hp.leak _ hq).eq (Obj.reads_zero _) (Flag.leak_zero ..)
@[simp] lemma leak_neg:p.leak (-f) q=p.leak f q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact (hp.leak _ hq).eq (hp.leak _ hq) (Flag.leak_neg ..)
lemma leak_add(f'):
 p.leak (f+f') q≤p.leak f q+p.leak f' q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact (hp.leak _ hq).le ((hp.leak f hq).add (hp.leak f' hq)) (Flag.leak_add ..)
lemma leak_comp_le(k:HX.Hom W.carrier U.carrier)(r:U.Pt)
 (l:W.unit≤max V.unit U.unit):
 p.leak (k.comp f) r≤p.leak f q+q.leak k r:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 let ⟨R,hr⟩:=r.lift_raw
 obtain ⟨_,a,b⟩:=(hp.leak f hq).shrink (V.jointUnit U) (Flag.leak_nonneg ..)
   (max_le (le_max_left ..) l)
 obtain ⟨_,c,d⟩:=(hq.leak k hr).shrink (V.jointUnit U) (Flag.leak_nonneg ..)
   (max_le l (le_max_right ..))
 exact ((hp.leak _ hr).le (a.add c) (Flag.leak_comp ..)).trans (add_le_add b d)
lemma leak_comp(k:HX.Hom W.carrier U.carrier)(r:U.Pt)
 (e:V.unit=W.unit:=by rfl):
   p.leak (k.comp f) r≤p.leak f q+q.leak k r:=
 p.leak_comp_le f q k r (e.ge.trans (le_max_left ..))
lemma leak_sort:
 (p ⊓ p').leak f (q ⊓ q')+(p ⊔ p').leak f (q ⊔ q')≤
 p.leak f q+p'.leak f q':=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 obtain ⟨P',hp'⟩:=p'.lift_raw
 obtain ⟨Q',hq'⟩:=q'.lift_raw
 exact (((hp.inf hp').leak f (hq.inf hq')).add ((hp.sup hp').leak f (hq.sup hq'))).le
   ((hp.leak f hq).add (hp'.leak f hq')) (Flag.leak_sort ..)
lemma leak_add_add:
 (p+p').leak f (q+q')≤p.leak f q+p'.leak f q':=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 obtain ⟨P',hp'⟩:=p'.lift_raw
 obtain ⟨Q',hq'⟩:=q'.lift_raw
 exact ((hp.add hp').leak f (hq.add hq')).le ((hp.leak f hq).add (hp'.leak f hq'))
   (Flag.leak_add_add ..)
variable (a:g.R)
@[simp] lemma leak_const:(V.const a).leak f (W.const a)=0:=by
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 have m:=V.up_val a
 exact ((Obj.Projects.const V e m).leak f (Obj.Projects.const W e m)).eq
   (Obj.reads_zero _) (Flag.leak_const ..)
@[simp] lemma leak_zero_zero:(0:V.Pt).leak f (0:W.Pt)=0:=leak_const f 0
@[simp] lemma leak_shift:(p.shift a).leak f (q.shift a)=p.leak f q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 have m:=V.up_val a
 exact ((hp.shift e m).leak f (hq.shift e m)).eq (hp.leak f hq) (Flag.leak_shift ..)
lemma leak_clip:(p.clip a).leak f (q.clip a)≤p.leak f q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 have m:=V.up_val a
 exact ((hp.clip e m).leak f (hq.clip e m)).le (hp.leak f hq) (Flag.leak_clip ..)
@[simp] lemma leak_smul:(a • p).leak f (a • q)=max a 0*p.leak f q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 have e:g.Tiny (a.val - a.val):=by rw[sub_self];exact g.tiny_zero
 have m:=V.up_val a
 exact ((hp.scale e m).leak f (hq.scale e m)).eq
   ((hp.leak f hq).mul (by simp only [Scale.R.val_max,Scale.R.val_zero];exact (show AlmostEq g.v (G.res a.val).val a.val from (show AlmostEq g.v a.val (G.res a.val).val from (Scale.Tiny.mono (Scale.res_approx m) V.le)).symm).max (.refl 0))) (Flag.leak_scale ..)
lemma leak_seg{a:g.R}(l:0≤a)(u:a≤1):
 (p.seg p' a).leak f (q.seg q' a)≤(1-a)*p.leak f q+a*p'.leak f q':=by
 unfold seg;rw[max_eq_left l,min_eq_left u]
 refine (leak_add_add ..).trans ?_
 rw[leak_smul,leak_smul,max_eq_left l,max_eq_left (sub_nonneg.mpr u)]
end Pt
end Arena
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.ViewMove
section
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
variable {V W U:(C.views g).Obj}(u:HX.Obj.Iso V.carrier W.carrier)(e:V.unit=W.unit)
variable {P:V.carrier.Flag}{p:V.Pt}
include e in
lemma move_isometry:V.CutIsometry W u.cutMap:=by
 intro x y
 change W.read ((u.image x).leak (u.image y))=_
 simp only [u.leak_image,Chart.read,Chart.rel,e]
private lemma move_rep(hp:V.Projects P p):
 W.Projects (u.move P) ((move_isometry u e).descends.map p):=hp.map _
private lemma inverse_move(p:V.Pt):
 (move_isometry u.symm e.symm).descends.map ((move_isometry u e).descends.map p)=p:=by
 let ⟨P,hp⟩:=p.lift_raw
 apply (move_rep u.symm e.symm (move_rep u e hp)).uniq
 rwa[u.symm_move_move]
lemma rich_desc_move{I:NSA.Obj.{3}}{v w:I→(C.views g).Obj}
 {u:∀i,HX.Obj.Iso (v i).carrier (w i).carrier}
 {d:∀i,(v i).Descends (w i) (u i).cutMap} {x:∀i,(v i).Pt}
 (hw:Petit w) (hu:Petit u) (hx:Richly x):
 Richly (fun i=>(d i).map (x i)):=by
 have hv:=(C.views g).petit_ambient hx
 have a:=hv.small.and (hw.small.and hu.small)
 have t:Petit (λ i=>(w i).carrier):=
  ⟨legal_fun fun _ _ k=>Chart.legal_carrier.map (hw.legal.map k),hw.small.mp fun _ _ e=>by rw[eq_of_heq e]⟩
 by_cases c:C.Wealth
 · obtain ⟨a,ha,_,rfl⟩:=rich_projects hx
   simp only [Descends.map_project]
   apply rich_project hw
   change Richly (fun i=>(u i).move (a i))
   apply HX.Obj.Flag.rich_move t _ ha
   apply HX.Obj.Sub.rich_petit
   · refine ⟨legal_fun λ _ _ l=>(HX.Obj.legal_prod.map (Chart.legal_carrier.map (hv.legal.map l))).app
      (Chart.legal_carrier.map (hw.legal.map l)),(hv.small.and hw.small).mp ?_⟩
     intro i j e
     rw[eq_of_heq e.1,eq_of_heq e.2]
   · refine ⟨legal_fun λ _ _ l=>?_,(hv.small.and (hw.small.and hu.small)).mp ?_⟩
     · have A:=Chart.legal_carrier.map (hv.legal.map l)
       have B:=Chart.legal_carrier.map (hw.legal.map l)
       exact ((Hom.legal_graph.map A).app B).app (((HX.Obj.Iso.legal_hom.map A).app B).app (hu.legal.map l))
     · intro i j e
       grind
 · have k:=petit_of_not hx c
   apply (C.views g).rich_petit hw
   refine ⟨legal_fun λ _ r l=>?_,?_⟩
   · have A:=hv.legal.map l
     have B:=hw.legal.map l
     have U:=((HX.Obj.Iso.legal_cutMap.map (Chart.legal_carrier.map A)).app (Chart.legal_carrier.map B)).app (hu.legal.map l)
     exact ((((Descends.legal_map.map A).app B).app U).app (plot_proof λ i=>d (r i))).app (k.legal.map l)
   · apply (a.and k.small).mp
     intro i j e
     grind
def move(V W:(C.views g).Obj)(u:HX.Obj.Iso V.carrier W.carrier)
 (e:V.unit=W.unit):V.Iso W where
 toFun:=(move_isometry u e).descends.map
 invFun:=(move_isometry u.symm e.symm).descends.map
 left_inv:=inverse_move u e
 right_inv q:=by
   let ⟨_,hq⟩:=q.lift_raw
   apply (move_rep u e (move_rep u.symm e.symm hq)).uniq
   rwa[u.move_symm_move]
 embeds:=(move_isometry u e).embeds _
 legal_to:=(((Descends.legal_map.app (legal_all V)).app (legal_all W)).app (legal_all _)).app (legal_all _)
 legal_inv:=(((Descends.legal_map.app (legal_all W)).app (legal_all V)).app (legal_all _)).app (legal_all _)
 rich_to:=fun J x h=>rich_desc_move ⟨legal_fun fun _ _ _=>(legal_all W).plot,OnKernel.all fun _ _=>HEq.rfl⟩
  ⟨legal_fun fun _ _ _=>(legal_all u).plot,OnKernel.all fun _ _=>HEq.rfl⟩ h
 rich_inv:=fun J x h=>rich_desc_move ⟨legal_fun fun _ _ _=>(legal_all V).plot,OnKernel.all fun _ _=>HEq.rfl⟩
  ⟨legal_fun fun _ _ _=>(legal_all u.symm).plot,OnKernel.all fun _ _=>HEq.rfl⟩ h
lemma legal_move:Legal (@move G g κ C):=by
 refine legal_fun λ SI0 oI0 hI0=>?_
 refine plot_fun λ SI1 rI1 oI1 hI1=>?_
 refine plot_fun λ SI2 rI2 oI2 hI2=>?_
 refine plot_fun λ I rI3 e he=>?_
 let v:=λ i₀:I=>oI0 (rI1 (rI2 (rI3 i₀)))
 have hv:Plot v:=(((hI0.reindex rI1).reindex rI2).reindex rI3)
 let w:=λ i₀:I=>oI1 (rI2 (rI3 i₀))
 have hw:Plot w:=((hI1.reindex rI2).reindex rI3)
 let u:=λ i₀:I=>oI2 (rI3 i₀)
 have hu:Plot u:=(hI2.reindex rI3)
 have A:=Chart.legal_carrier.map hv
 have B:=Chart.legal_carrier.map hw
 have h:=((HX.Obj.Iso.legal_symm.map A).app B).app hu
 refine Iso.plot ?_ ?_ ?_ ?_ <;> dsimp only [move]
 · exact (((Descends.legal_map.map hv).app hw).app (((HX.Obj.Iso.legal_cutMap.map A).app B).app hu)).app (plot_proof _)
 · exact (((Descends.legal_map.map hw).app hv).app (((HX.Obj.Iso.legal_cutMap.map B).app A).app h)).app (plot_proof _)
 · exact λ _ r _ k=>rich_desc_move (hw.asLegal.petit.pull r (isInternal_arr r)) (hu.asLegal.petit.pull r (isInternal_arr r)) k
 · exact λ _ r _ k=>rich_desc_move (hv.asLegal.petit.pull r (isInternal_arr r)) (h.asLegal.petit.pull r (isInternal_arr r)) k
lemma Projects.move(hp:V.Projects P p):
 W.Projects (u.move P) (V.move W u e p):=move_rep u e hp
lemma move_project(hp:P.Fits g):
 V.move W u e (V.project P hp)=W.project (u.move P) (hp.map u.cutMap):=
 ((V.projects_project P hp).move u e).eq.symm
@[simp] lemma move_refl(V:(C.views g).Obj):
 V.move V (.refl _) rfl=Iso.refl V:=by
 apply Iso.ext;intro p
 let ⟨P,hp⟩:=p.lift_raw
 apply (hp.move _ _).uniq
 simpa
lemma move_symm:W.move V u.symm e.symm=(V.move W u e).symm:=by apply Iso.ext;intro x;rfl
lemma move_trans(v:HX.Obj.Iso W.carrier U.carrier)(k:W.unit=U.unit):
 V.move U (u.trans v) (e.trans k)=(V.move W u e).trans (W.move U v k):=by
 apply Iso.ext;intro p
 let ⟨P,hp⟩:=p.lift_raw
 apply (hp.move _ _).uniq
 rw[u.move_trans];exact (hp.move u e).move v k
lemma leak_move(p:V.Pt)(f:HX.Hom W.carrier U.carrier)(q:U.Pt):
 (V.move W u e p).leak f q=p.leak (f.comp u.hom) q:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact ((hp.move u e).leak f hq).eq
   ((hp.leak _ hq).move _ (congrArg₂ max e.symm rfl)) (u.leak_move ..)
lemma leak_move_right(q:U.Pt)(f:HX.Hom U.carrier W.carrier)(p:V.Pt):
 q.leak f (V.move W u e p)=q.leak (u.symm.hom.comp f) p:=by
 let ⟨P,hp⟩:=p.lift_raw
 let ⟨Q,hq⟩:=q.lift_raw
 exact (hq.leak f (hp.move u e)).eq
   ((hq.leak _ hp).move _ (congrArg₂ max rfl e.symm)) (u.leak_move_right ..)
lemma leak_eq_owe(p:V.Pt)(q:W.Pt):
 p.leak u.hom q=(V.move W u e p).owe q 0:=by
 rw[← Pt.leak_id,leak_move,Hom.id_comp]
def act(V:(C.views g).Obj)(a:V.carrier.Aut):V.Aut:=
 V.move V a rfl
lemma legal_act:Legal (@act G g κ C):=by
 refine legal_fun λ _ v h=>plot_fun λ _ r _ a=>?_
 have k:=h.reindex r
 exact (((legal_move.map k).app k).app a).app (plot_proof λ _=>rfl)
variable (a b:V.carrier.Aut)
lemma act_eq:V.act a=V.move V a rfl:=rfl
@[simp] lemma act_one(V:(C.views g).Obj):V.act 1=1:=V.move_refl
@[simp] lemma act_mul:V.act (a*b)=V.act a*V.act b:=move_trans b rfl a rfl
@[simp] lemma act_inv:V.act (a⁻¹)=(V.act a)⁻¹:=move_symm a rfl
lemma Projects.act(hp:V.Projects P p):V.Projects (a.move P) (V.act a p):=
 hp.move a rfl
instance:MulAction V.carrier.Aut V.Pt where
 smul a:=V.act a
 one_smul p:=by
   change V.act 1 p=p
   simp
 mul_smul a b p:=by
   change V.act (a*b) p=V.act a (V.act b p)
   rw[act_mul,Iso.mul_apply]
lemma smul_act(p:V.Pt):a • p=V.act a p:=rfl
lemma legal_smul_act:
 Legal (fun (V:(C.views g).Obj) (a:V.carrier.Aut) (p:V.Pt)=>a • p):=by
 refine legal_fun λ _ v h=>plot_fun λ _ r _ a=>?_
 have k:=h.reindex r
 exact (Iso.legal_smul.map k).app ((legal_act.map k).app a)
lemma rich_smul_act{I:NSA.Obj.{3}}{v:I→(C.views g).Obj}
 {a:∀i,(v i).carrier.Aut} {x:∀i,(v i).Pt} (ha:Petit a) (hx:Richly x):
 Richly (fun i=>a i • x i):=by
 exact rich_desc_move (d:=λ i=>(move_isometry (a i) rfl).descends) ((C.views g).petit_ambient hx) ha hx
end Arena.Obj
end
-- Unit OAI.NumberTheory.RankCircuits.Flags.Refine
section
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {h:Scale}(V:(C.views g).Obj)(e:g≤h∧h≤G)
abbrev refine:C.View h:=
 ⟨V.carrier,V.unit,V.pos,V.bounded.mono e.1,e.2⟩
lemma legal_refine:Legal (@refine G g κ C h):=legal_fun fun _ _ u=>plot_fun fun _ r _ _=>u.reindex r
@[simp] lemma carrier_refine:(V.refine e).carrier=V.carrier:=rfl
@[simp] lemma unit_refine:(V.refine e).unit=V.unit:=rfl
lemma tracks_refine{x a b}(p:(V.refine e).Reads x a)(q:V.Reads x b):
 Tracks a b:=by
 simp only [reads_iff,Chart.rel,unit_refine] at p q
 unfold Tracks
 simpa only [sub_sub_sub_cancel_left] using q.sub (p.mono e.1)
lemma Tiny.of_refine{x}(p:(V.refine e).Tiny x):V.Tiny x:=by
 simp only [Chart.Tiny,Chart.rel,unit_refine] at p
 exact p.mono e.1
private lemma refine_exists{x:(V.refine e).Pt}(p:x.Fits g):
 ∃X,(V.refine e).Projects X x∧X.Fits g:=by
 obtain ⟨a,n,m,b⟩:=p.bound
 have l:=Scale.R.val_le.mpr n
 rw[Scale.R.val_zero] at l
 obtain ⟨X,r,w⟩:=Pt.box.lift_raw (V:=V.refine e) (p:=x) b (t:=a.val) l (by rw[sub_self];exact h.tiny_zero)
 exact ⟨_,r,w.fits m⟩
open Classical in
private def shrink(x:(V.refine e).Pt):V.Pt:=
 if p:x.Fits g then
   V.project _ (V.refine_exists e p).choose_spec.2
 else 0
variable {x y:(V.refine e).Pt}{X Y:V.carrier.Flag}
lemma fits_refine(r:(V.refine e).Projects X x)(f:X.Fits g):
 x.Fits g:=
 let ⟨b,m,w⟩:=f
 have u:h.Tiny (b-(h.res b).val):=Scale.res_approx (m.mono e.1)
 ⟨h.res b,by simpa only [sub_sub_cancel] using m.sub (u.mono e.1).mod,r.box u w⟩
private lemma shrink_proj(r:(V.refine e).Projects X x)(f:X.Fits g):
 V.Projects X (V.shrink e x):=by
 have p:=V.fits_refine e r f
 rw[shrink,dite_eq_left p]
 exact ⟨f,V.project_eq.mpr (Tiny.of_refine V e
   ((r.eq_iff (V.refine_exists e p).choose_spec.1).mp rfl))⟩
private lemma shrink_close(p:x.Fits g)(q:y.Fits g)(u:g.Tiny (x.d₁ y).val):
 V.shrink e x=V.shrink e y:=by
 obtain ⟨_,a,f⟩:=V.refine_exists e p
 obtain ⟨_,b,k⟩:=V.refine_exists e q
 have t:=V.tracks_refine e (a.d₁ b) ((V.shrink_proj e a f).d₁ (V.shrink_proj e b k))
 rw[← Pt.d₁_eq_zero,Scale.R.eq_iff,Scale.R.val_zero]
 unfold Tracks at t
 exact (show AlmostEq _ _ _ from AlmostEq.trans (AlmostEq.symm t)
   (by simp only [AlmostEq,sub_zero];exact u))
variable {A:Arena h}
private def price{U:A.Obj}(x:U.Pt)(t):=
 let b:=h.res' _ (h.capMesh_mod t)
 b+h.res h.v*x.d₁ (x.clip b)
private lemma cap2{b d:h.R}{x:Hy ℝ}(l:g<h)(m:g.Mod b.val)
 (a:h.Mod x) (n: 0≤x) (p: 0≤d) (k:h.res x+h.res h.v*d≤b):
 g.Mod x∧g.Tiny d.val:=by
 have w:h.Mod h.v:=le_refl h
 have v: 0≤h.res h.v:=by
   rw[← h.res_zero,Scale.res_le_iff h.mod_zero w]
   exact .of_le (zero_le_two.trans h.two_le)
 have u: 0≤h.res x:=by
   rw[← h.res_zero,Scale.res_le_iff h.mod_zero a]
   exact .of_le n
 have t: ∀z:h.R,0≤z→z≤b→g.Mod z.val:=λ _ r s=>
   (Grow.of_abs_le (by rw[abs_of_nonneg (Scale.R.val_le.mpr r)];exact (Scale.R.val_le.mpr s).trans (le_abs_self _))).trans m
 have z:=t _ u ((le_add_of_nonneg_right (mul_nonneg v p)).trans k)
 have y:=t _ (mul_nonneg v p) ((le_add_of_nonneg_left u).trans k)
 constructor
 · simpa only [sub_add_cancel] using ((show h.Tiny _ from Scale.res_approx a).mono l.le).mod.add z
 · intro j
   have f:=(Grow.mul (Grow.refl (h.res h.v).val) j).trans y
   rw[mul_one] at f
   apply Scale.lt_def.mp l
   have o:=(show h.Tiny _ from Scale.res_approx w).mono l.le
   simpa only [Scale.Mod,sub_add_cancel] using o.mod.add (show g.Mod _ from f)
private lemma ceiling_cheap{U:A.Obj}{z:U.Pt}{t}
 (l:g<h) (p:z.Fits g) (k:∀s,price z t≤price z s):
 g.Mod (h.capMesh t)∧g.Tiny (z.d₁ (z.clip (h.res (h.capMesh t)))).val:=by
 obtain ⟨b,n,m,w⟩:=p.bound
 have hb:b.val≤h.v:=by
   have s:Much g.v b.val h.v:=Grow.trans_much m (Scale.lt_def.mp l)
   exact (le_abs_self _).trans (s.abs_lt.le.trans (le_of_eq (abs_of_nonneg (zero_le_two.trans h.two_le))))
 obtain ⟨i,r⟩:=h.capMesh_res_surject (x:=b) n (by
   simpa using (Scale.res_le_iff b.mod (le_refl h:h.Mod h.v)).mpr (.of_le hb))
 specialize k i
 unfold price Scale.res' at k
 dsimp only at k
 rw[r,w.clip,Pt.d₁_self] at k
 rw[mul_zero,add_zero] at k
 exact cap2 l m (h.capMesh_mod t) (h.capMesh_nonneg t) (Pt.d₁_nonneg ..) k
universe u
end Arena.Obj
section
namespace Arena
open Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {h:Scale}(V:(C.views g).Obj)(e:g≤h∧h≤G)
variable {x y:(V.refine e).Pt}{X Y:V.carrier.Flag}
variable {A:Arena h}
universe u
set_option synthInstance.maxSize 2048 in
lemma Pt.fit_clips
 {I:NSA.Obj.{u}} [Testable I] {u:I→A.Obj} {z:∀i,(u i).Pt}
 (lu:Legal u) (lz:Legal z) (p:∀i,(z i).Fits g):
 ∃b:I→(Hy ℝ),Legal b∧(∀i,g.Mod (b i))∧(∀i,0≤b i)∧
 ∀i,g.Tiny ((z i).d₁ ((z i).clip (h.res (b i)))).val:=by
 rcases lt_or_ge g h with d | d
 · have lp:Legal (λ i=>price (z i)):=by
     refine legal_fun λ _ _ k=>plot_fun λ _ r t a=>?_
     have v:=(lu.map k).reindex r
     have x:=(lz.map k).reindex r
     have b:=(h.legal_res'.map (h.legal_capMesh.map a)).app (plot_proof λ i=>h.capMesh_mod (t i))
     have w:=((Pt.legal_clip.map v).app x).app b
     exact (Scale.legal_add.map b).app ((Scale.legal_mul.map (legal_all (h.res h.v)).plot).app
       (((Pt.legal_d₁.map v).app x).app w))
   obtain ⟨t,lt,k⟩:=lp.choose_min (legalK MeshIndex)
   exact ⟨λ i=>h.capMesh (t i),legal_fun λ _ _ u=>h.legal_capMesh.map (lt.map u),
     λ i=>(ceiling_cheap d (p i) (k i)).1,λ _=>h.capMesh_nonneg _,
     λ i=>(ceiling_cheap d (p i) (k i)).2⟩
 · obtain ⟨b,n,m⟩:=Pt.bounded lu lz
   have l:=Scale.R.val_le.mpr n
   rw[Scale.R.val_zero] at l
   refine ⟨λ _=>b.val,legalK b.val,λ _=>b.mod.mono d,λ _=>l,λ i=>?_⟩
   rw[Scale.res_val,(m i).clip,Pt.d₁_self,Scale.R.val_zero];exact g.tiny_zero
end Arena
end
namespace Arena.Obj
open NSA Growth HX
variable {G g:Scale}{κ:HX.Sig G}{C:HX G κ}
open HX.Obj
variable {h:Scale}(V:(C.views g).Obj)(e:g≤h∧h≤G)
variable {x y:(V.refine e).Pt}{X Y:V.carrier.Flag}
variable {A:Arena h}
universe u
private lemma legal_shrink{I:NSA.Obj.{u}}[Testable I]{v:I→C.View g}
 {z:∀i,((v i).refine e).Pt}
 (lv:Legal v) (lz:Legal z) (p:∀i,(z i).Fits g):
 Legal (fun i=>(v i).shrink e (z i)):=by
 obtain ⟨b,lb,m,n,t⟩:=Pt.fit_clips (g:=g) (A:=C.views h) (u:=λ i=>(v i).refine e) (z:=z) (legal_fun λ _ _ u=>(legal_refine.map (lv.map u)).app (legal_all e).plot) lz p
 obtain ⟨X,lx,r⟩:=projects_choose (v:=λ i=>(v i).refine e) (p:=z) lz
 have up i:=(v i).up (m i)
 have s i:=(r i).clip (a:=h.res (b i)) (Scale.res_approx ((m i).mono e.1)) (up i)
 have f i:((X i).clip _ (up i)).Fits g:=Flag.fits_clip (m i) (n i)
 rw[funext λ i=>((v i).shrink_close e (p i) ((v i).fits_refine e (s i) (f i)) (t i)).trans
   ((v i).shrink_proj e (s i) (f i)).eq.symm]
 refine legal_fun λ _ r a=>?_
 have k:=lv.map a
 have t:=(((Flag.legal_clip.map (Chart.legal_carrier.map k)).app (lx.map a)).app (lb.map a)).app (plot_proof λ i=>up (r i))
 exact ((legal_project.map k).app t).app (plot_proof λ i=>f (r i))
set_option synthInstance.maxSize 2048 in
def drop:(V.refine e).Drop V where
 map:=V.shrink e
 legal:=by
   refine legal_fun λ SI0 oI0 hI0=>?_
   refine plot_fun λ I rI1 p lp=>?_
   let z:=λ i₀:I=>oI0 (rI1 i₀)
   have lz:Plot z:=(hI0.reindex rI1)
   exact plot_iff_legal.mpr (legal_shrink (v:=λ _=>V) (z:=z) e (legal_fun λ _ _ _=>(legal_all V).plot) lz.asLegal p)
 le:=e.1
 pair p q:=by
   obtain ⟨_,a,f⟩:=V.refine_exists e p
   obtain ⟨_,b,k⟩:=V.refine_exists e q
   exact V.tracks_refine e (a.pair b) ((V.shrink_proj e a f).pair (V.shrink_proj e b k))
 const {a b} t:=by
   have m:=V.up t.mod
   exact (V.shrink_proj e (Projects.const _ (by rw[sub_self];exact h.tiny_zero) m) (Flag.fits_const t.mod)).uniq
     (Projects.const _ t m)
 add p q:=by
   obtain ⟨_,a,f⟩:=V.refine_exists e p
   obtain ⟨_,b,k⟩:=V.refine_exists e q
   exact (V.shrink_proj e (a.add b) (f.add k)).uniq
     ((V.shrink_proj e a f).add (V.shrink_proj e b k))
 sup p q:=by
   obtain ⟨_,a,f⟩:=V.refine_exists e p
   obtain ⟨_,b,k⟩:=V.refine_exists e q
   exact (V.shrink_proj e (a.sup b) (f.sup k)).uniq
     ((V.shrink_proj e a f).sup (V.shrink_proj e b k))
 inf p q:=by
   obtain ⟨_,a,f⟩:=V.refine_exists e p
   obtain ⟨_,b,k⟩:=V.refine_exists e q
   exact (V.shrink_proj e (a.inf b) (f.inf k)).uniq
     ((V.shrink_proj e a f).inf (V.shrink_proj e b k))
 smul p t:=by
   obtain ⟨_,a,f⟩:=V.refine_exists e p
   exact (V.shrink_proj e (a.scale (by rw[sub_self];exact h.tiny_zero) (V.up t.mod)) (f.scale t.mod)).uniq
     ((V.shrink_proj e a f).scale t _)
set_option synthInstance.maxSize 2048 in
lemma legal_drop:Legal (@drop G g κ C h):=by
 refine legal_fun λ SI0 oI0 hI0=>?_
 refine plot_fun λ I rI1 d ld=>?_
 let v:=λ i₀:I=>oI0 (rI1 i₀)
 have lv:Plot v:=(hI0.reindex rI1)
 change Plot (fun i x (_:Pt.Fits x g)=>(v i).shrink (d i) x)
 apply plot_iff_legal.mpr
 refine legal_fun λ SJ0 oJ0 hJ0=>?_
 refine plot_fun λ SJ1 rJ1 oJ1 hJ1=>?_
 refine plot_fun λ J rJ2 p lp=>?_
 let i:=λ i₀:J=>oJ0 (rJ1 (rJ2 i₀))
 have li:Plot i:=((hJ0.reindex rJ1).reindex rJ2)
 let x:=λ i₀:J=>oJ1 (rJ2 i₀)
 have lx:Plot x:=(hJ1.reindex rJ2)
 rcases isEmpty_or_nonempty J with _ | ⟨j⟩
 · rw[funext λ j=>show (v (i j)).shrink (d (i j)) (x j)=0 from isEmptyElim j]
   exact Pt.legal_zero.map (lv.asLegal.map li)
 exact plot_iff_legal.mpr (legal_shrink (v:=λ j=>v (i j)) (z:=x) (d (i j.some))
   (legal_fun fun _ _ u=>lv.asLegal.map (li.asLegal.map u)) lx.asLegal p)
lemma drops(p:x.Fits g):
 ∃X,(V.refine e).Projects X x∧V.Projects X (V.drop e x):=
 let ⟨_,r,f⟩:=V.refine_exists e p
 ⟨_,r,V.shrink_proj e r f⟩
lemma drop_rep(r:(V.refine e).Projects X x)(f:X.Fits g):
 V.Projects X (V.drop e x):=V.shrink_proj e r f
lemma drop_project(f:X.Fits g):
 V.drop e ((V.refine e).project X (f.up e.1))=V.project X f:=
 (V.drop_rep e ((V.refine e).projects_project _ _) f).eq.symm
lemma drop_onto(p:V.Pt):
 ∃z,z.Fits g∧V.drop e z=p:=by
 obtain ⟨_,f,rfl⟩:=V.exists_project p
 exact ⟨_,V.fits_refine e ((V.refine e).projects_project _ _) f,V.drop_project e f⟩
variable (W:(C.views g).Obj)
lemma drop_leak{z:(W.refine e).Pt}(p:x.Fits g)
 (u:HX.Hom V.carrier W.carrier) (q:z.Fits g):
 Tracks (x.leak u z) ((V.drop e x).leak u (W.drop e z)):=by
 obtain ⟨_,a,f⟩:=V.drops e p
 obtain ⟨_,b,k⟩:=W.drops e q
 exact (V.jointUnit W).tracks_refine e (a.leak (V:=V.refine e) (W:=W.refine e) u b) (f.leak u k)
lemma drop_move(p:x.Fits g)(u:HX.Obj.Iso V.carrier W.carrier)(d:V.unit=W.unit):
 W.drop e ((V.refine e).move (W.refine e) u d x)=V.move W u d (V.drop e x):=by
 obtain ⟨_,a,f⟩:=V.drops e p
 exact (W.drop_rep e (a.move (V:=V.refine e) (W:=W.refine e) u d) (f.move u d).fits).uniq (f.move u d)
lemma drop_act(p:x.Fits g)(u:V.carrier.Aut):
 V.drop e ((V.refine e).act u x)=V.act u (V.drop e x):=V.drop_move e V p u rfl
end Arena.Obj
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Quartz
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena St
open scoped Surf
variable {E:Env}
variable {g:Scale}{A:Arena g}{V:A.Obj}
namespace Reef
variable (R:Reef E V)
def loss(rate:g.R)(u:Wave E):Loss V:=
 rate • Loss.owe (R.act u) 0
lemma loss_apply{r:g.R}(hr:0≤r)(u:Wave E)(X):
 R.loss r u X=r*R.splash X u:=by
 rw[loss,Loss.smul_apply,max_eq_left hr,Loss.owe_apply,min_self,splash_eq]
lemma legal_loss:Legal R.loss:=by
 refine legal_fun λ _ r u=>plot_fun λ J f _ v=>?_
 have h:=(legal_all V).plot (I:=J)
 exact ((Loss.legal_smul.map h).app (u.reindex f)).app
   (((Loss.legal_owe.map h).app (R.legal.map v)).app (legal_all _).plot)
lemma act_comm{u v}(hu:Buoy u)(hv:Buoy v)(X):
 R.act u (R.act v X)=R.act v (R.act u X):=by
 rw[← Obj.Iso.mul_apply,← R.mul hu hv,mul_comm,R.mul hv hu,Obj.Iso.mul_apply]
lemma loss_act(r:g.R){u v}(hu:Buoy u)(hv:Buoy v)(X):
 R.loss r u (R.act v X)=R.loss r u X:=by
 simp only [loss,Loss.smul_apply,Loss.owe_apply,R.act_comm hu hv,Obj.Iso.owe]
variable [A.BoxCompact]{a b c d u:Wave E}
lemma splash_envelope(r s:g.R)(ha:Buoy a)(hu:Buoy u)(X):
 R.splash ((s • R.loss r a).envelope.P X) u≤R.splash X u:=by
 let L:=s • R.loss r a
 have k (Y):L (R.act u Y)=L Y:=by
   simp only [L,Loss.smul_apply,R.loss_act r ha hu]
 rw[splash_eq,splash_eq,← L.envelope_P_map _ _ _ k]
 exact Envelope.owe ..
lemma calm_envelope(r s:g.R)(ha:Buoy a){δ:g.R}{X}
 (h:R.Calm X δ):
 R.Calm ((s • R.loss r a).envelope.P X) δ:=by
 rw[calm_iff] at h ⊢
 exact λ x hx nx=>(R.splash_envelope r s ha (.salt hx nx) X).trans (h x hx nx)
private lemma prox_bridge(Ju Ja:Loss V)(X){m k z w C:g.R}
 (hm:0<m) (hz:0<z) (hw:0<w)
 (hmz:m≤k*z)
 (h:let F:=((w/z) • Ja).envelope.P X;Ju F≤k*Ja F+C):
   m*((w/m) • Ju).envelope.D X≤k*z*((w/z) • Ja).envelope.D X+w*C:=by
 rw[Loss.envelope_eq ((w/z) • Ja)]
 dsimp only at h
 generalize ((w/z) • Ja).envelope.P X=F at *
 apply (mul_le_mul_of_nonneg_left (((w/m) • Ju).envelope_le X F) hm.le).trans
 simp only [Loss.smul_apply,max_eq_left (div_nonneg hw.le hm.le),
   max_eq_left (div_nonneg hw.le hz.le)]
 rw[mul_add,mul_add,← mul_assoc m,mul_div_cancel₀ _ hm.ne',
     ← mul_assoc (k*z),mul_assoc k,mul_div_cancel₀ _ hz.ne']
 linarith only [mul_le_mul_of_nonneg_left h hw.le,
   mul_le_mul_of_nonneg_right hmz (div_nonneg (sq_nonneg (F.d X)) (by norm_num:(0:g.R)≤2))]
lemma cut_price{r:g.R}(hr:0≤r)
 (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d) (hu:Buoy u)
 {k:ℕ} (cut:Cut k a b c d u 1)
 {δ X} (h:R.Calm X δ)
 {m z w:g.R} (hm:0<m) (hz:0<z) (hw:0<w) (hmz:m≤k*z):
 m*((w/m) • R.loss r u).envelope.D X≤
 k*z*((w/z) • R.loss r a).envelope.D X +
 w*(2*(R.loss r b X+Fintype.card (Recto k) *
 (r*δ+(k*R.loss r c X+R.loss r d X)))):=by
 apply prox_bridge _ _ X hm hz hw hmz
 intro F
 simp only [R.loss_apply hr]
 refine (mul_le_mul_of_nonneg_left (R.cut_bound F ha hb hc hd
   (R.calm_envelope _ _ ha h) hu .one cut) hr).trans ?_
 calc
   _≤r*(k*R.splash F a+2*(R.splash X b+Fintype.card (Recto k) *
         (δ+(k*R.splash X c+R.splash X d)))):=by
     gcongr
     · exact R.splash_envelope _ _ ha hb _
     · exact R.splash_envelope _ _ ha hc _
     · exact R.splash_envelope _ _ ha hd _
   _=_:=by ring
def residue(k:ℕ):ℝ:=
 1/(Fintype.card (Recto k)*(k+1):ℝ)
lemma residue_pos(k):0<residue k:=by unfold residue;positivity
lemma cut_std{r:g.R}(hr:0≤r)
 (ha:Buoy a) (hb:Buoy b) (hc:Buoy c) (hd:Buoy d) (hu:Buoy u)
 {k:ℕ} (cut:Cut k a b c d u 1)
 {δ X} (h:R.Calm X δ) (hδ:PM27 (2) (r*δ) (1))
 {m z w:ℝ} (hm:0<m) (hz:0<z) (hw:0<w) (hmz:m≤k*z)
 (bu:PL27 (2) (5/2) ((g.ofReal (w/m) • R.loss r u).envelope.D X))
 {S:ℝ} (ba:PL27 (2) ((g.ofReal (w/z) • R.loss r a).envelope.D X) (g.ofReal S))
 (bb:PL27 (2) (R.loss r b X) (g.ofReal z))
 (bc:PL27 (2) (R.loss r c X) (g.ofReal (residue k)))
 (bd:PL27 (2) (R.loss r d X) (g.ofReal (residue k))):
 m*(5/2)≤k*z*S+w*(2*(z+1)):=by
 have e:(Fintype.card (Recto k):ℝ)*(0+(k*residue k+residue k))=1:=by
   unfold residue
   field_simp;simp
 have hk:Growth.Grow (2) ((k:g.R)) (1):=(HasSt.natCast k).bdd
 have ms:=HasSt.ofReal g m
 have zs:=HasSt.ofReal g z
 have ws:=HasSt.ofReal g w
 have ss:=HasSt.ofReal g S
 have tw:=HasSt.ofNat (K:=g.R) 2
 apply ((ms.mul ((HasSt.ofNat 5).div tw (by norm_num))).le
   ((((HasSt.natCast k).mul zs).mul ss).add (ws.mul (tw.mul (zs.add HasSt.one))))).mpr
 have hm:=(cast_lt g 0 m).mpr hm
 rw[cast_zero] at hm
 have hz:=(cast_lt g 0 z).mpr hz
 rw[cast_zero] at hz
 have hw:=(cast_lt g 0 w).mpr hw
 rw[cast_zero] at hw
 have hmz:=(cast_le g m (k*z)).mpr hmz
 simp only [cast_zero,cast_one,cast_mul,cast_natCast] at hmz
 have e:=congrArg g.ofReal e
 simp only [cast_mul,cast_add,cast_natCast,cast_zero,cast_one] at e
 rw[cast_div] at bu ba
 have d0:AlmostEq 2 (r*δ) 0:=by simpa only [AlmostEq,sub_zero] using! hδ
 refine AlmostLE.trans (AlmostLE.mul_left_nonneg bu hm.le ms.bdd) ?_
 refine AlmostLE.trans (.of_le (R.cut_price hr ha hb hc hd hu cut h hm hz hw hmz)) ?_
 rw[← e]
 refine AlmostLE.add (AlmostLE.mul_left_nonneg ba (by positivity) ((HasSt.natCast k).mul zs).bdd) ?_
 refine AlmostLE.mul_left_nonneg ?_ hw.le ws.bdd
 refine AlmostLE.mul_left_nonneg ?_ (by norm_num) tw.bdd
 refine AlmostLE.add bb (AlmostLE.mul_left_nonneg ?_ (by positivity) (HasSt.natCast _).bdd)
 exact AlmostLE.add d0.le (AlmostLE.add (AlmostLE.mul_left_nonneg bc (by positivity) hk) bd)
end Reef
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Refract
section
namespace Igneous.Freeze
open NSA Growth
open Arena St
variable {g h:Scale}{A:Arena h}{B:Arena g}{V:A.Obj}{W:B.Obj}
namespace Mine
section
variable {K:Type*}[Field K][LinearOrder K][IsStrictOrderedRing K]
private lemma clip_point{a x:K}(hx: |x|≤a)(y z:K):
   |((x-y)^2 - (x-z)^2) - (y^2 - z^2)|≤2*a*|y-z|:=by
 rw[show ((x-y)^2 - (x-z)^2) - (y^2 - z^2)=-(2*x*(y-z)) by ring,
   abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:K)<2)]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two) (abs_nonneg _)
private lemma tail_point{a b x:K}(hx: |x|≤a)(hab:a≤b)(y:K):
 (b-a)*|y-min (max y (-b)) b|≤(x-y)^2:=by
 have na:=(abs_nonneg x).trans hx
 have nb:=na.trans hab
 obtain ⟨p,q⟩:=abs_le.mp hx
 rcases le_total y (-b) with l|l
 · rw[max_eq_right l,min_eq_left (neg_le_self nb),abs_of_nonpos (sub_nonpos.mpr l)]
   exact (mul_le_mul (by linarith:b-a≤x-y) (by linarith: -(y- -b)≤x-y)
     (neg_nonneg.mpr (sub_nonpos.mpr l)) (by linarith)).trans_eq (sq _).symm
 rw[max_eq_left l]
 rcases le_total y b with h|h
 · rw[min_eq_left h,sub_self,abs_zero,mul_zero];exact sq_nonneg _
 rw[min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h),sub_sq_comm x y]
 exact (mul_le_mul (by linarith:b-a≤y-x) (by linarith:y-b≤y-x)
   (sub_nonneg.mpr h) (by linarith)).trans_eq (sq _).symm
end
private lemma clip_error{a b:h.R}{X:V.Pt}(hx:X.box a)(F:V.Pt):
   |(X.d F^2 - X.d (F.clip b)^2) - (F.norm^2 - (F.clip b).norm^2)|≤
 2*a*F.d₁ (F.clip b):=by
 rw[abs_le]
 let j:=X.joint F
 have p:=j.rep_clip b j.rep_Y
 have u:=j.stat_sub (j.stat_sub (j.stat_d j.rep_X j.rep_Y) (j.stat_d j.rep_X p))
   (j.stat_sub (j.stat_norm j.rep_Y) (j.stat_norm p))
 have v:=j.stat_mul (2*a) (j.stat_d₁ j.rep_Y p)
 have k:=(j.rep_box a j.rep_X).mp hx
 exact ⟨j.stat_le (j.stat_neg v) u (j.ae_mono k λ _ _ e=>(abs_le.mp (clip_point e _ _)).1),
   j.stat_le u v (j.ae_mono k fun _ _ e=>(abs_le.mp (clip_point e _ _)).2)⟩
private lemma tail_d₁{a b:h.R}{X:V.Pt}(hx:X.box a)
 (hab:a≤b) (F:V.Pt):
 (b-a)*F.d₁ (F.clip b)≤X.d F^2:=by
 let j:=X.joint F
 exact j.stat_le (j.stat_mul (b-a) (j.stat_d₁ j.rep_Y (j.rep_clip b j.rep_Y)))
   (j.stat_d j.rep_X j.rep_Y)
   (j.ae_mono ((j.rep_box a j.rep_X).mp hx) fun x y e=>tail_point e hab y)
private lemma t_both{u:Hy ℝ}(e:g≤h)(m:g.Mod u):g.Mod (h.res u).val:=by
 have a:h.Tiny (u-(h.res u).val):=Scale.res_approx (m.mono e)
 simpa only [sub_sub_cancel] using m.sub (a.mono e).mod
private lemma t_mod(hi:g≤h):g.Mod (h.res g.v).val:=
 t_both hi (le_refl g)
private lemma t_big(hi:g≤h)(lo: ⊥<g):Much 2 1 (h.res g.v):=by
 rw[Scale.lt_def,Scale.v_bot] at lo
 have m:h.Tiny (g.v-(h.res g.v).val):=Scale.res_approx (G:=h) hi
 intro f
 apply lo
 have t:Grow 2 (g.v-(h.res g.v).val) 1:=(show Much 2 (g.v-(h.res g.v).val) 1 from λ e=>m e.weaken).grow
 simpa only [sub_add_cancel] using t.add (show Grow 2 (h.res g.v).val 1 from f)
private lemma t_pos(hi:g≤h):0<h.res g.v:=by
 have e:=(Scale.res_le_iff (h.mod_std 2) (show h.Mod g.v from hi)).mpr
   (AlmostLE.of_le (show std (2:ℝ)≤g.v by simpa using g.two_le))
 rw[Scale.res_std,St.cast_ofNat] at e
 exact zero_lt_two.trans_le e
private lemma cl2{h:Scale}{a c d x y u v w:h.R}
 (hd: 0≤d) (p: 0<c) (cp:Much 2 1 c) (k:Grow 2 x 1)
 (t: (1+a)*c*d≤x^2)
 (l: |(x^2-u^2)-w|≤2*a*d) (r: |(y^2-v^2)-w|≤2*a*d):
 AlmostEq 2 (x^2-y^2) (u^2-v^2):=by
 have e:=abs_sub_le ((x^2-u^2)-w) 0 ((y^2-v^2)-w)
 rw[sub_zero,zero_sub,abs_neg,sub_sub_sub_cancel_right,sub_sub_sub_comm] at e
 have b:=mul_le_mul_of_nonneg_right (e.trans (add_le_add l r)) p.le
 have f: |((x^2-y^2)-(u^2-v^2))*c|≤|4*x^2|:=by
   rw[abs_mul,abs_of_pos p]
   apply le_trans _ (le_abs_self _)
   linarith only [b,t,mul_nonneg p.le hd]
 intro z
 apply cp
 have m:=(Grow.of_abs_le f).trans ((HasSt.ofNat (K:=h.R) 4).bdd.mul (k.mul k) |>
   λ m=>by simpa only [sq,one_mul,mul_one] using m)
 simpa only [one_mul] using (Grow.trans (Grow.mul z (Grow.refl c)) m)
lemma replacement{X Z:V.Pt}(hx:X.Fits g)(hz:Z.Fits g)(lo: ⊥<g)
 (hi:g≤h) (J:Loss V) (F:V.Pt) (k:Growth.Grow (2) (X.d F) (1)):
 ∃F':V.Pt,F'.Fits g∧Growth.Grow (2) (X.d F') (1)∧
 PE27 (2) (X.d F^2 - Z.d F^2) (X.d F'^2 - Z.d F'^2)∧J F'≤J F:=by
 obtain ⟨a,ha,ma,x,z⟩:=hx.both hz
 let c:=h.res g.v
 let b:=a+(1+a)*c
 have mc:g.Mod c.val:=t_mod hi
 have p:0<c:=t_pos hi
 have cp:PM27 (2) (1) (c):=t_big hi lo
 have mb:g.Mod b.val:=ma.add ((g.mod_one.add ma).mul mc)
 have ab:a≤b:=by unfold b;exact le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one ha) p.le)
 refine ⟨F.clip b,F.fits_clip mb,?_,?_,J.clip ..⟩
 · have r:=X.d_clip F b
   rw[(x.mono ab).clip] at r
   exact (Grow.of_abs_le (by rw[abs_of_nonneg (Pt.d_nonneg ..)];exact r.trans (le_abs_self _))).trans k
 · have t:=tail_d₁ x ab F
   rw[show b-a=(1+a)*c by unfold b;ring] at t
   exact cl2 (Pt.d₁_nonneg ..) p cp k t (clip_error x F) (clip_error z F)
variable {X Z:V.Pt}{J:Loss V}{P t:ℝ}
set_option maxHeartbeats 800000 in
private lemma support(hx:X.Fits g)(hz:Z.Fits g)(lo: ⊥<g)
 (hi:g≤h)
 (a:∀F:V.Pt,F.Fits g→Growth.Grow (2) (X.d F) (1)→
 PL27 (2) (h.ofReal P*(1+(X.d F^2+3*h.ofReal t^2 - Z.d F^2)/(2*h.ofReal t))) (J F)):
 SupportLine X Z (h.ofReal P) (h.ofReal t) J:=by
 intro F k
 obtain ⟨F',f,j,e,v⟩:=replacement hx hz lo hi J F k
 refine AlmostLE.trans ?_ (AlmostLE.trans (a F' f j) (.of_le v))
 apply AlmostEq.le
 apply AlmostEq.mul_left _ (HasSt.ofReal h P).bdd
 apply AlmostEq.add (.refl _)
 rw[div_eq_mul_inv,div_eq_mul_inv]
 apply AlmostEq.mul_right _ (by rw[← cast_ofNat h 2,← cast_mul,← cast_inv];exact (HasSt.ofReal h ((2*t)⁻¹)).bdd)
 convert AlmostEq.add e (AlmostEq.refl (3*h.ofReal t^2)) using 1 <;> ring
section
variable {a b:h.R}{c d:g.R}
lemma tracks_add(x:Tracks a c)(y:Tracks b d):Tracks (a+b) (c+d):=by
 unfold Tracks at *
 rw[Scale.R.val_add,Scale.R.val_add,add_sub_add_comm]
 exact x.add y
lemma tracks_sub(x:Tracks a c)(y:Tracks b d):Tracks (a-b) (c-d):=by
 unfold Tracks at *
 rw[Scale.R.val_sub,Scale.R.val_sub,sub_sub_sub_comm]
 exact x.sub y
lemma tracks_mul(x:Tracks a c)(y:Tracks b d):Tracks (a*b) (c*d):=by
 have m:=y.mod
 unfold Tracks at *
 rw[Scale.R.val_mul,Scale.R.val_mul,show a.val*b.val-c.val*d.val =
   (a.val-c.val)*b.val+(b.val-d.val)*c.val by ring]
 exact (x.mul_mod m).add (y.mul_mod c.mod)
lemma tracks_sq(x:Tracks a c):Tracks (a^2) (c^2):=by simpa [sq] using tracks_mul x x
private lemma tracks_back(x:Tracks a c)(y:Tracks b d)
 (k:PL27 (2) (c) (d)):PL27 (2) (a) (b):=by
 have u:AlmostEq 2 a.val c.val:=λ q=>x q.weaken
 have v:AlmostEq 2 b.val d.val:=λ q=>y q.weaken
 exact u.le.trans ((show AlmostLE 2 c.val d.val from k).trans v.symm.le)
end
variable {n:Type}[Fintype n]
private lemma link28{a b:h.R}{c d:g.R}(u:Tracks a c)(v:Tracks b d)(P t:ℝ):
 Tracks (h.ofReal P*(1+(a^2+3*h.ofReal t^2-b^2)/(2*h.ofReal t)))
 (g.ofReal P*(1+(c^2+3*g.ofReal t^2-d^2)/(2*g.ofReal t))):=by
   simp only [div_eq_mul_inv]
   refine tracks_mul ?_ (tracks_add ?_ (tracks_mul ?_ ?_))
   · simp only [Tracks,Scale.val_ofReal,sub_self];exact g.tiny_zero
   · simp only [Tracks,Scale.R.val_one,sub_self];exact g.tiny_zero
   · refine tracks_sub (tracks_add (tracks_sq u) ?_) (tracks_sq v)
     simp only [Tracks,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_pow,Scale.val_ofReal,sub_self]
     exact g.tiny_zero
   · simp only [Tracks,Scale.R.val_inv,Scale.R.val_mul,Scale.R.val_ofNat,Scale.val_ofReal,sub_self]
     exact g.tiny_zero
private lemma close28{a:h.R}{c:g.R}(u:Tracks a c):AlmostEq 2 a.val c.val:=fun q=>u q.weaken
private lemma st28{a:h.R}{c:g.R}(u:Tracks a c)(v:HasSt c P):HasSt a P:=
 HasSt.val.mp (HasSt.of_approx (HasSt.val.mpr v) (close28 u))
private lemma bd28{a:h.R}{c:g.R}(u:Tracks a c)(k:Grow 2 a 1):Grow 2 c 1:=
 (HasSt.val.mp ((HasSt.val.mpr (has_sts k)).of_approx (close28 u).symm)).bdd
set_option maxHeartbeats 700000 in
lemma calibrated_pull{Y:Panel n→V.Pt}{x}{K:Loss W}
 (D:V.Drop W) (lo: ⊥<g) (hi:g≤h)
 (fits:∀p,(Y p).Fits g)
 (tracks:∀F:V.Pt,F.Fits g→Tracks (J F) (K (D F)))
 (c:Calibrated (fun p=>D (Y p)) x K):
 Calibrated Y x J where
 matches_price p:=st28 (tracks _ (fits p)) (c.matches_price p)
 supports p t ht:=by
   apply support (fits p) (fits (p.flow x t)) lo hi
   intro F f k
   have u:=D.d (fits p) f
   have v:=D.d (fits (p.flow x t)) f
   exact tracks_back (link28 u v (p.price x) t) (tracks F f)
    (c.supports p ht (D F) (bd28 u k))
end Mine
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Cooled
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
variable {z:Archive}
open EC
def UnitOver{K:NF}(p:HPrime)(x:K.K):Prop:=
 x≠0∧NSA.Transfer.Prog.readProp _ (fun r: Σ _:Pin27.Ext StationField.K,Nat.Primes=>
   ∀σ:FinEmb r.1.1.2.K r.2,‖σ r.1.2‖=1)
   (NSA.Transfer.Prog.push _ (fun _=>Nat.Primes) (fixed Nat.Primes)
     (Pin27.extend StationField.K K x) p)
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Pin27
variable {j:Stage}{k:NF}{p:HPrime}{a:Sample→StationField}{q:Sample→Nat.Primes}
private lemma un2{x:k.K}{b:∀i,(a i).K}(h:Rep j k a)(l:Rep j x b)
 (w:Rep j p q):Tr j (UnitOver p x)
 (fun i=>b i≠0∧∀σ:FinEmb (a i).K (q i),‖σ (b i)‖=1):=by
 let e:=models_push _ (λ _=>Nat.Primes) _ _ p _ q (extModel (F:=StationField.K) h l) w
 apply tr_and _ _ _ _
 · exact tr_not _ _ (l.eq_iff (NF.rep_fieldZero h))
 · exact tr_readProp _ (λ r: Σ _:Pin27.Ext StationField.K,Nat.Primes=>
     ∀σ:FinEmb r.1.1.2.K r.2,‖σ r.1.2‖=1) _ _ e
private lemma unit_inv{x:k.K}(u:UnitOver p x):UnitOver p x⁻¹:=by
 obtain ⟨j,a,b,h,l⟩:=bundle StationField.K k x
 obtain ⟨r,Q,v⟩:=(rep_std j Nat.Primes).exists_rep p
 have m:=h.reidx r
 have n:=l.reidx r
 apply (un2 m (NF.rep_fieldInv m n) v).mpr
 filter_upwards [(un2 m n v).mp u] with i hi
 exact ⟨inv_ne_zero hi.1,λ τ=>by rw[map_inv₀,norm_inv,hi.2,inv_one]⟩
private lemma unit_mul{x y:k.K}(u:UnitOver p x)(v:UnitOver p y):UnitOver p (x*y):=by
 obtain ⟨j,a,b,c,h,l,t⟩:=bundle₂ StationField.K k x y
 obtain ⟨r,Q,w⟩:=(rep_std j Nat.Primes).exists_rep p
 have m:=h.reidx r
 have n:=l.reidx r
 have d:=t.reidx r
 apply (un2 m (NF.rep_fieldMul m n d) w).mpr
 filter_upwards [(un2 m n w).mp u,(un2 m d w).mp v] with i hi gi
 exact ⟨mul_ne_zero hi.1 gi.1,λ τ=>by rw[map_mul,norm_mul,hi.2,gi.2,mul_one]⟩
private lemma unit_cancel{x:k.K}(u:UnitOver p x):x*x⁻¹=1:=by
 obtain ⟨_,_,_,h,l⟩:=bundle StationField.K k x
 exact ((NF.rep_fieldMul h l (NF.rep_fieldInv h l)).eq_iff (NF.rep_fieldOne h)).mpr
   (((tr_not _ _ (l.eq_iff (NF.rep_fieldZero h))).mp u.1).mono fun i f=>mul_inv_cancel₀ f)
end
def Cooled(p:HPrime)(u:Swarm z):Prop:=
 ∀σ i q,UnitOver p (u σ i q)
variable {p:HPrime}{u v:Swarm z}
open NSA.Pin21
lemma Signal.cooled{r}(h:Signal r u)(hp:TestPrime z.E p):
 Cooled p u:=by
 intro σ i q
 have g:=(h σ i).2 q
 have aux {n t x} (g:Ward z.E n t x):UnitOver p x:=by
  have a:=test28 hp
  revert g a
  refine (ask (ad (ad (ad (ad (ad start (job z.E)) n) t) x) p) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,j⟩,n⟩,t⟩,x⟩,q⟩ w h
  exact ⟨w.ne,w.unit h⟩
 exact aux g
lemma Safe.cooled(h:Safe u)(hp:TestPrime z.E p):
 Cooled p u:=Signal.cooled h hp
lemma Cooled.inv(h:Cooled p u):Cooled p u⁻¹:=by
 intro σ i q
 rw[NF.stack_inv,NF.rows_inv,NF.row_inv]
 exact unit_inv (h σ i q)
lemma Cooled.mul_inv(h:Cooled p u):u*u⁻¹=1:=by
 refine arr_ext λ σ=>arr_ext λ i=>arr_ext λ q=>?_
 rw[NF.stack_mul,NF.stack_inv,NF.stack_one,NF.rows_mul,NF.rows_inv,NF.rows_one,
   NF.row_mul,NF.row_inv,NF.row_one]
 exact unit_cancel (h σ i q)
lemma Cooled.mul(h:Cooled p u)(g:Cooled p v):Cooled p (u*v):=by
 intro σ i q
 rw[NF.stack_mul,NF.rows_mul,NF.row_mul]
 exact unit_mul (h σ i q) (g σ i q)
lemma Keys.floor_mat{E:Env}{j:Job E}{L:Type*}[Finite L]
 (a:Keys.Action j L) {p:Nat.Primes} (hp:j.Test p)
 (v:FinEmb j.K p) {u:Keys.Board j→j.K} {t:ℝ}
 (h:∀q,‖v (u q)‖≤t) (x y:L):
 ‖v (Keys.mat a u x y)‖≤t:=by
 classical
 let:=Fintype.ofFinite L
 rw[← spec_mat]
 refine (Keys.spec a).finEmb_of_relPrime v ?_ h _ _
 rw[spec_den]
 exact (((E.clean_coprime hp.1).pow_right j.k).pow_right _).pow_right _
private lemma blk28{E:Env}{j:Job E}{L C:Type}[Finite L](a:Keys.Action j L)
 (w:C→Keys.Board j→j.K) {p:Nat.Primes} (hp:j.Test p)
 (h:∀i q,w i q≠0∧∀v:FinEmb j.K p,‖v (w i q)‖=1) (v:FinEmb j.K p) (i k:C×L):
 ‖v (Pas.bundle (fun t=>Keys.mat a (w t)) i k)‖≤1:=by
 classical
 rw[Pas.bundle_apply];split
 · exact Keys.floor_mat _ hp v (λ q=>((h i.1 q).2 v).le) ..
 · simp
namespace Point
variable {E:Env}{L C:Obj}(a:Console E L)(w:Arr C (Wave E))(p:HPrime)
abbrev ctx:=ad (ad (ad (ad (ad (ad start (job E)) L) C) a) w) p
def wit:Claim (ctx a w p) (∀i q,UnitOver p (w i q)):=askM (ctx a w p) (∀i q,UnitOver p (w i q))
def output:Claim (ctx a w p) ((field E).IntegralAt p (a.cast w)):=
 askM (ctx a w p) ((field E).IntegralAt p (a.cast w))
lemma test (t)(h:(wit a w p).test t)(g:Finite t.1.1.1.1.2)
 (b:t.1.1.1.1.1.2.Test t.2):(output a w p).test t:=
 by
  rcases t with ⟨⟨⟨⟨⟨⟨_,j⟩,L⟩,C⟩,a⟩,w⟩,p⟩
  dsimp only [wit,output,askM,Sigma.casesOn] at h ⊢
  exact @blk28 E j L C g a w p b h
end Point
lemma Console.integral{E:Env}{p:HPrime}{L C:Obj}[f:HFinite L]
 (a:Console E L) (hp:TestPrime E p) {w:NSA.Arr C (Wave E)}
 (h:∀i q,UnitOver p (w i q)):
 (field E).IntegralAt p (a.cast w):=by
 let D:=Point.ctx a w p
 obtain ⟨j,r,z⟩:=D.ok
 have u:=(Point.wit a w p).val.get z
 have t:=(Point.output a w p).val.get z
 have e:=(rep_finite z.1.1.1.1.2).mp f.out
 have k:=(Pin27.predRep₂ (λ (u:Job E) q=>u.Test q) z.1.1.1.1.1.2 z.2).mp hp
 exact t.mpr (((u.mp h).and (e.and k)).mono λ i y=>Point.test a w p (r i) y.1 y.2.1 y.2.2)
variable (T:Torch z)
lemma Cooled.integral(h:Cooled p u)(hp:TestPrime z.E p)(σ):
 z.k.IntegralAt p (T.branch u σ):=by
 rw[T.branch_apply];exact T.keys.integral hp (h σ)
def Still(K:NF)(p:HPrime):Prop:=
 Pin27.pred₂ (fun (k:StationField) q=>
   ∀(v:FinEmb k.K q) g,IsInertia v g→g=1) K p
lemma test_still{E:Env}{p:HPrime}(h:TestPrime E p):
 Still (field E) p:=by
 obtain ⟨_,_,_,a,b⟩:=pair_rep_hy (job E) p
 have u:=NSA.Transfer.Prog.rep_read _ (λ _=>StationField) (λ x:Pin27.Root (Job E)=>Igneous.Job.nf x.2)
  _ (fixed StationField) (NSA.Transfer.Prog.fits _ _ _ _ _ _ (Pin27.model a) (rep_std _ StationField)) _ (Pin27.model a)
 apply (Pin27.predRep₂ (λ (k:StationField) q=>∀(v:FinEmb k.K q) g,IsInertia v g→g=1) u b).mpr
 filter_upwards [(Pin27.predRep₂ (λ (j:Job E) q=>j.Test q) a b).mp h] with i e
 exact EC.Job.unr _ e.1
lemma Still.coherent{s:Station}(h:Still s.k p)(A:s.localMat p):
 s.Coherent A:=by
 obtain ⟨_,_,_,_,_,_,_,g,l,m,u,_,_,_⟩:=FlightRep.getL s.toParams p A A A
 apply (FlightRep.coh g l m u).mpr
 filter_upwards [(Pin27.predRep₂ (λ (k:StationField) q=>∀(v:FinEmb k.K q) g,IsInertia v g→g=1) g m).mp h] with i h
 intro v g σ hg;rw[h v g hg,one_mul]
open HX
lemma flies_integral{s:Station}(h:Still s.k p)(x m)
 {A:s.branch} (ha:∀σ,s.k.IntegralAt p (A σ)):
 s.FliesB x p m m A:=by
 apply s.flies_coherent _ (h.coherent _) le_rfl le_rfl
 exact (FlightRep.okAt s.toParams p A).mpr ha
set_option maxHeartbeats 600000 in
lemma Cooled.flies(h:Cooled p u)(hp:TestPrime z.E p)(x m):
 z.main.FliesB x p m m (T.branch u):=
 flies_integral (s:=z.main) (test_still hp) x m (h.integral T hp)
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Wind
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
variable {z:Archive}
open NSA.Pin27 NSA.ShelfModel NSA.Transfer Square.NF
private lemma local_mul(s:Station)(p)(A B:s.branch):
 s.atPrime p (A*B)=s.atPrime p A*s.atPrime p B:=FlightRep.mulAt s.toParams p A B
private lemma local_one(s:Station)(p):s.atPrime p 1=1:=by
 obtain ⟨j,_,_,_,h,l,m⟩:=reps₃ s.k s.L p
 have g:=rep_Gal h
 have b:=rep_mat h l l
 have t:=rep_iconst (rep_fin h m) (rep_arr g b) (rep_iconst g b (rep_matrixOne h l))
 exact Rep.unique t t
variable (T:Torch z){u v:Swarm z}
lemma Safe.ready(h:Safe u):
 z.main.ReadyPilot (T.branch u):=
 ⟨h.price T,Signal.full T h⟩
open HX
namespace Torch
open HX.Obj.Iso
private lemma leg28:Legal T.branch:=by
 refine legal_fun λ _ x h=>?_
 unfold branch
 apply Transfer.Prog.plot_read
 repeat' first | assumption | exact (legal_all _).plot | apply Transfer.Prog.plot_push
section
def cold(s:Slot)(u:Swarm z):(z.main.X s).Aut:=
 z.main.pilot s (T.branch u)
lemma legal_cold:Legal T.cold:=by
 unfold cold
 exact legal_fun λ _ _ a=>plot_fun λ _ r _ b=>(z.main.legal_pilot.map (a.reindex r)).app ((leg28 T).map b)
variable {s:Slot}
lemma cold_hom(hs:z.main.Live s)(hu:Safe u):
 (T.cold s u).hom=z.main.br s (T.branch u):=
 z.main.pilot_hom hs (hu.ready T)
lemma cold_one(hs:z.main.Live s):T.cold s 1=1:=
 hom_injective (by rw[cold_hom _ hs safe_one,branch_one,z.main.br_one hs];rfl)
lemma cold_uniform_hom(hs:z.main.Live s){w:Vibe z}(hw:Safe (uniform w)):
 (T.cold s (uniform w)).hom=z.main.ver s (T.vertical w):=by
 rw[cold_hom _ hs hw,branch_uniform]
lemma cold_pair(hs:z.main.Live s)(hu:Safe u)(hv:Safe v):
 (T.cold s u*T.cold s v).hom=z.main.br s (T.branch (u*v)):=by
 rw[hom_mul,cold_hom _ hs hu,cold_hom _ hs hv,branch_mul]
 exact (z.main.br_mul hs (hu.cheap T) (hv.cheap T)).symm
lemma cold_mul(hs:z.main.Live s)(hu:Safe u)(hv:Safe v)(huv:Safe (u*v)):
 T.cold s (u*v)=T.cold s u*T.cold s v:=
 hom_injective (by rw[cold_pair _ hs hu hv,cold_hom _ hs huv])
lemma cold_comm(hs:z.main.Live s)(hu:Safe u)(hv:Safe v):
 T.cold s u*T.cold s v=T.cold s v*T.cold s u:=
 hom_injective (by rw[cold_pair _ hs hu hv,cold_pair _ hs hv hu,
   branch_mul,branch_mul,branch_comm])
end
section
def hot(s:Slot)(p:HPrime)(m:Mode)(u:Swarm z):
 (z.main.Y s p m).Aut:=
 z.main.pilotY s p m (z.main.atPrime p (T.branch u))
open NSA.Transfer.Prog in
lemma legal_hot:Legal T.hot:=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ q _ c=>plot_fun λ _ t _ d=>?_
 apply (((z.main.legal_pilotY.map (((a.reindex r).reindex q).reindex t)).app ((b.reindex q).reindex t)).app (c.reindex t)).app
 have h:=(leg28 T).map d
 have k:=(b.reindex q).reindex t
 unfold Params.atPrime iconst NF.fin
 apply plot_read
 refine plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot ?_) (legal_all _).plot) h
 exact plot_readType _ _ (plot_push _ _ (legal_all _).plot k)
end
end Torch
structure Landing (z:Archive)(s:Slot)(p:HPrime)(m:Mode):Prop where
 slot:z.main.Live s
 prime:z.main.Has p
 test:TestPrime z.E p
 mode:z.main.PilotMode m
variable {s:Slot}{p:HPrime}{m:Mode}
lemma Cooled.ready(h:Cooled p u)(hp:TestPrime z.E p)(s m):
 z.main.ReadyPilotY s p m (z.main.atPrime p (T.branch u)):=
 ⟨h.flies T hp s m,_,h.inv.flies T hp s m,by
   rw[← local_mul,← T.branch_mul,h.mul_inv,T.branch_one,local_one]⟩
namespace Torch
open HX.Obj.Iso
variable (d:Landing z s p m)
include d
lemma hot_hom(hu:Cooled p u):
 (T.hot s p m u).hom=z.main.brY s p m m (T.branch u):=
 z.main.pilotY_hom d.slot d.prime d.mode (hu.ready T d.test ..)
lemma hot_uniform_hom{w:Vibe z}(hw:Cooled p (uniform w)):
 (T.hot s p m (uniform w)).hom=z.main.verY s p m m (T.vertical w):=by
 rw[hot_hom _ d hw,branch_uniform]
lemma hot_one:T.hot s p m 1=1:=by
 apply hom_injective
 rw[hot_hom _ d (safe_one.cooled d.test),branch_one]
 unfold Plates.brY
 rw[local_one,z.main.fly_one d.slot d.prime d.mode.valid]
 rfl
lemma hot_mul(hu:Cooled p u)(hv:Cooled p v):
 T.hot s p m (u*v)=T.hot s p m u*T.hot s p m v:=by
 apply hom_injective
 rw[hom_mul,hot_hom _ d (hu.mul hv),hot_hom _ d hu,hot_hom _ d hv,branch_mul]
 unfold Plates.brY
 rw[local_mul]
 exact z.main.fly_mul d.slot d.prime d.mode.valid d.mode.valid d.mode.valid
   (hu.flies T d.test ..) (hv.flies T d.test ..)
lemma hot_comm(hu:Cooled p u)(hv:Cooled p v):
 T.hot s p m u*T.hot s p m v=T.hot s p m v*T.hot s p m u:=by
 apply hom_injective
 rw[← hot_mul _ d hu hv,← hot_mul _ d hv hu,hot_hom _ d (hu.mul hv),hot_hom _ d (hv.mul hu),
   branch_mul,branch_mul,branch_comm]
end Torch
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Scalar
section
namespace Square
open NSA Growth
namespace Params
open Classical
variable (z:Params)
open NSA.ShelfModel NSA.Transfer NSA.Pin27 NF
@[simp] lemma scalar_one:z.scalar 1=1:=by
 obtain ⟨j,_,_,u,v⟩:=pair_rep_hy z.k z.L
 exact ((rep_matrixSMul u v v (rep_fieldOne u) (rep_matrixOne u v)).eq_iff (rep_matrixOne u v)).mpr (.of_forall λ _=>one_smul ..)
@[simp] lemma scalar_zero:z.scalar 0=0:=by
 obtain ⟨j,_,_,u,v⟩:=pair_rep_hy z.k z.L
 exact ((rep_matrixSMul u v v (rep_fieldZero u) (rep_matrixOne u v)).eq_iff (rep_matrixZero u v v)).mpr (.of_forall λ _=>zero_smul ..)
lemma scalar_add(x y):z.scalar (x+y)=z.scalar x+z.scalar y:=by
 obtain ⟨j,_,_,_,u,v,w⟩:=bundle₂ StationField.K z.k x y
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have q:=w.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldAdd h p q) e).eq_iff
   (rep_matrixAdd h l l (rep_matrixSMul h l l p e) (rep_matrixSMul h l l q e))).mpr
   (.of_forall fun i=>add_smul ..)
lemma scalar_neg(x):z.scalar (-x)=-(z.scalar x):=by
 obtain ⟨j,_,_,u,v⟩:=bundle StationField.K z.k x
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldNeg h p) e).eq_iff
   (rep_matrixNeg h l l (rep_matrixSMul h l l p e))).mpr (.of_forall fun i=>neg_smul ..)
set_option maxHeartbeats 1800000 in
private lemma sc_mat(x:z.k.K)(A:z.mat):z.scalar x*A=x • A∧A*z.scalar x=x • A:=by
 obtain ⟨j,_,x₀,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨i,L,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have d:=z.finite.out
 obtain ⟨p,_,f⟩:=reindex_of_eventually ((rep_finite l).mp d)
 obtain ⟨o,_,u⟩:=(rep_mat ((r.reidx i).reidx p) (l.reidx p) (l.reidx p)).exists_rep A
 have h:=((r.reidx i).reidx p).reidx o
 have b:=(l.reidx p).reidx o
 have w:=((t.reidx i).reidx p).reidx o
 have e:=rep_matrixSMul h b b w (rep_matrixOne h b)
 have a:=rep_matrixSMul h b b w u
 exact ⟨((rep_mmul h b b b e u d (λ n=>f (o n))).eq_iff a).mpr
   (.of_forall fun n=>by let:=f (o n);let:=Fintype.ofFinite (L (p (o n)));rw[smul_mul_assoc];exact congrArg (x₀ (i (p (o n))) • ·) (Matrix.one_mul _)),
   ((rep_mmul h b b b u e d (fun n=>f (o n))).eq_iff a).mpr
   (.of_forall fun n=>by let:=f (o n);let:=Fintype.ofFinite (L (p (o n)));rw[Matrix.mul_smul];exact congrArg (x₀ (i (p (o n))) • ·) (Matrix.mul_one _))⟩
lemma scalar_mul(x y):z.scalar (x*y)=z.scalar x*z.scalar y:=by
 rw[(sc_mat z x (z.scalar y)).1]
 obtain ⟨j,_,_,_,u,v,w⟩:=bundle₂ StationField.K z.k x y
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=u.reidx r
 have p:=v.reidx r
 have q:=w.reidx r
 have e:=rep_matrixOne h l
 exact ((rep_matrixSMul h l l (rep_fieldMul h p q) e).eq_iff
   (rep_matrixSMul h l l p (rep_matrixSMul h l l q e))).mpr
   (.of_forall fun _=>(smul_smul ..).symm)
lemma scalar_mul_matrix(x A):z.scalar x*A=x • A:=by
 exact (sc_mat z x A).1
lemma matrix_mul_scalar(A x):A*z.scalar x=x • A:=by
 exact (sc_mat z x A).2
lemma scalar_comm(x A):z.scalar x*A=A*z.scalar x:=by
 rw[scalar_mul_matrix,matrix_mul_scalar]
lemma full_scalar{x}(h:x≠0):z.Full (z.scalar x):=by
 have h₀:=h
 obtain ⟨j,_,x₀,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨i,L,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have d:=z.finite.out
 obtain ⟨p,_,f⟩:=reindex_of_eventually ((rep_finite l).mp d)
 have h:=(r.reidx i).reidx p
 have b:=l.reidx p
 have w:=(t.reidx i).reidx p
 have e:=rep_matrixSMul h b b w (rep_matrixOne h b)
 apply (rep_fullCore h b e d f).mpr
 filter_upwards [(tr_not _ _ (w.eq_iff (rep_fieldZero h))).mp h₀] with n hn
 let:=f n
 let:=Fintype.ofFinite (L (p n))
 intro a c k
 rw[Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at k
 exact smul_right_injective _ hn k
open FlightRep
set_option maxHeartbeats 1600000 in
private lemma scb(x:z.k.K)(A:z.branch):z.vert (z.scalar x)*A=x • A∧A*z.vert (z.scalar x)=x • A:=by
 obtain ⟨j,_,L,X,_,h,l,u,_,d⟩:=getB z A A
 obtain ⟨r,_,v⟩:=(rep_K h).exists_rep x
 have a:=h.reidx r
 have b:=l.reidx r
 have y:=u.reidx r
 have e:=rep_iconst (rep_Gal a) (rep_mat a b b) (rep_matrixSMul a b b v (rep_matrixOne a b))
 have t:=scaleB a b v y
 refine ⟨((mulB a b e y z.finite.out (λ i=>d (r i))).eq_iff t).mpr ?_,
  ((mulB a b y e z.finite.out (fun i=>d (r i))).eq_iff t).mpr ?_⟩
 all_goals
  apply Filter.Eventually.of_forall
  intro i
  letI:=d (r i)
  letI:=Fintype.ofFinite (L (r i))
  funext σ
  simp [smul_mul_assoc,Matrix.mul_smul]
lemma vert_scalar_mul(x A):z.vert (z.scalar x)*A=x • A:=(scb z x A).1
lemma scalar_commB(x A):z.vert (z.scalar x)*A=A*z.vert (z.scalar x):=
 (scb z x A).1.trans (scb z x A).2.symm
@[simp] lemma ok_scalar_iff(x):z.OK (z.scalar x)↔NF.Whole x:=by
 refine ⟨?_,z.ok_scalar⟩
 obtain ⟨j,_,_,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨s,_,l⟩:=(rep_std j (Type 0)).exists_rep z.L
 have h:=r.reidx s
 have e:=t.reidx s
 intro u
 apply (whole h e).mpr
 filter_upwards [(tr_nonempty _ _ l).mp z.nonempty,(rep_OK h l l (rep_matrixSMul h l l e (rep_matrixOne h l))).mp u] with i b f
 obtain ⟨a⟩:=b
 simpa using f a a
lemma ht_scalar_eq(x):z.ht (z.scalar x)=NF.home x/z.n:=by
 apply congrArg (·/(z.n:Hy ℝ))
 obtain ⟨j,a,_,r,t⟩:=bundle StationField.K z.k x
 obtain ⟨s,L,h⟩:=(rep_std j (Type 0)).exists_rep z.L
 have p:=r.reidx s
 have u:=t.reidx s
 have e:=rep_ht p h h (rep_matrixSMul p h h u (rep_matrixOne p h))
 apply (e.eq_iff (rep_home p u)).mpr
 filter_upwards [(tr_nonempty _ _ h).mp z.nonempty,(rep_finite h).mp z.finite.out] with i b f
 obtain ⟨v⟩:=b
 let:=@Fintype.ofFinite _ f
 refine le_antisymm ((rowHt_smul ..).trans (by rw[rowHt_one,add_zero])) ?_
 rw[house_le]
 refine ⟨rowHt_nonneg _,λ σ=>?_⟩
 apply le_trans _ (le_rowHt _ σ v)
 rw[Finset.sum_eq_single v]
 · simp
 · intro k _ hk;simp [Ne.symm hk]
 · simp
lemma clearB(A):
 ∃b:z.k.K,b≠0∧NF.Whole b∧z.OkB (b • A)∧
 NF.home b/z.n≤z.priceB A+1/z.n∧
 z.htB (b • A)≤z.priceB A+1/z.n:=by
 obtain ⟨j,k,L,X,_,h,l,u,_,d⟩:=getB z A A
 have pick (i:Sample):∃c:(k i).K,∀σ,Clear (X i σ) c (commonPrice (X i)+1):=by
  letI:=d i
  exact commonPrice_exists (lt_add_one _)
 choose c hc using pick
 obtain ⟨b,v⟩:=(rep_K h).exists_represented c
 have a:=scaleB h l v u
 have g:=rep_Gal h
 have t:=mapRep₂ (· + ·) (rep_total h l l g u) (rep_std j (1:ℝ))
 refine ⟨b,?_,(whole h v).mpr (.of_forall λ i=>(hc i 1).whole),?_,?_,?_⟩
 · exact (tr_not _ _ (v.eq_iff (rep_fieldZero h))).mpr (.of_forall λ i=>(hc i 1).ne)
 · intro σ
   obtain ⟨r,_,e⟩:=g.exists_rep σ
   have m:=rep_mat h l l
   exact (rep_OK (h.reidx r) (l.reidx r) (l.reidx r) (rep_ieval (g.reidx r) (m.reidx r) (a.reidx r) e)).mpr (.of_forall λ i=>(hc (r i) _).integral)
 · unfold priceB
   rw[← add_div]
   exact div_le_div_of_nonneg_right ((predRep₂ (·≤·) (rep_home h v) t).mpr (.of_forall λ i=>(hc i 1).house)) z.on_n.1.le
 · unfold htB priceB
   rw[← add_div]
   refine div_le_div_of_nonneg_right ((predRep₂ (·≤·) (rep_heightAll h l a) t).mpr ?_) z.on_n.1.le
   exact .of_forall λ i=>ciSup_le λ σ=>(hc i σ).row
lemma clear(A):
 ∃b:z.k.K,b≠0∧NF.Whole b∧z.OK (b • A)∧
 NF.home b/z.n≤z.price A+1/z.n∧
 z.ht (b • A)≤z.price A+1/z.n:=by
 have hv (b:z.k.K):b • z.vert A=z.vert (b • A):=by
  rw[← vert_scalar_mul,← vert_mul,scalar_mul_matrix]
 simpa only [hv,priceB_vert,okB_vert,htB_vert] using z.clearB (z.vert A)
lemma clear_scalar(x):
 ∃b:z.k.K,b≠0∧NF.Whole b∧NF.Whole (b*x)∧
 NF.home b/z.n≤z.price (z.scalar x)+1/z.n∧
 NF.home (b*x)/z.n≤z.price (z.scalar x)+1/z.n:=by
 have h (b):b • z.scalar x=z.scalar (b*x):=by rw[scalar_mul,scalar_mul_matrix]
 simpa only [h,ok_scalar_iff,ht_scalar_eq] using z.clear (z.scalar x)
lemma home_nonneg{k:NF}(x:k.K):0≤NF.home x:=by
 obtain ⟨j,_,_,u,v⟩:=bundle StationField.K k x
 exact (predRep₂ (·≤·) (rep_std j (0:ℝ)) (rep_home u v)).mpr
   (.of_forall fun _=>house_nonneg _)
end Params
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Vertical
section
namespace Square
open NSA Growth
open HX
namespace Plates
open Params
variable {plain:Bool}(z:Plates plain)
variable [ColdPage z]
open NSA.ShelfModel NSA.Transfer
lemma br_zero{s}(hs:z.Live s):z.br s 0=0:=by
 have h₀:z.CheapB 0:=by rw[CheapB,priceB_zero];exact z.d.mod_zero
 have h:=z.br_add hs h₀ h₀
 rw[show (0:z.branch)+0=0 by rw[← z.vert_zero,← vert_add];congr 1;exact matZero28 z.toParams] at h
 exact add_left_cancel ((h.symm).trans (add_zero _).symm)
lemma br_neg{s A}(hs:z.Live s)(hA:z.CheapB A):
 z.br s (-A)=-(z.br s A):=by
 rw[eq_neg_iff_add_eq_zero,← z.br_add hs hA.neg hA,
   show -A+A=0 by
    obtain ⟨_,_,_,_,_,g,l,u,_,_⟩:=FlightRep.getB z.toParams A A
    exact ((FlightRep.addB g l (FlightRep.negB g l u) u).eq_iff
      (rep_iconst (NF.rep_Gal g) (NF.rep_mat g l l) (NF.rep_matrixZero g l l))).mpr
      (.of_forall fun _=>neg_add_cancel _),z.br_zero hs]
lemma ver_zero{s}(hs:z.Live s):z.ver s 0=0:=by
 rw[ver,vert_zero,z.br_zero hs]
lemma ver_one{s}(hs:z.Live s):z.ver s 1=Hom.id _:=by
 rw[ver,vert_one,z.br_one hs]
lemma ver_mul{s A B}(hs:z.Live s)(hA:z.Cheap A)(hB:z.Cheap B):
 z.ver s (A*B)=(z.ver s A).comp (z.ver s B):=by
 rw[ver,vert_mul];exact z.br_mul hs (by simpa) (by simpa)
lemma ver_add{s A B}(hs:z.Live s)(hA:z.Cheap A)(hB:z.Cheap B):
 z.ver s (A+B)=z.ver s A+z.ver s B:=by
 rw[ver,vert_add];exact z.br_add hs (by simpa) (by simpa)
lemma ver_neg{s A}(hs:z.Live s)(hA:z.Cheap A):
 z.ver s (-A)=-(z.ver s A):=by
 rw[ver,vert_neg];exact z.br_neg hs (by simpa)
lemma ver_full{s A}(hs:z.Live s)(hA:z.Cheap A)(hf:z.Full A):
 (z.ver s A).Bijective:=
 z.br_full hs (by simpa) (fun σ=>by simpa)
lemma rad_ver{s A}(hs:z.Live s)(hA:z.Cheap A)(a):
 (z.rad s a).comp (z.ver s A)=(z.ver s A).comp (z.rad s a):=
 z.rad_br hs (by simpa) _
lemma res_ver{s t A}(hs:z.Live s)(ht:t≤s)(hA:z.Cheap A):
 (z.res s t).comp (z.ver s A)=(z.ver t A).comp (z.res s t):=
 z.res_br hs ht (by simpa)
lemma br_smul{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.CheapB A):
 z.br s (b • A)=(z.ver s (z.scalar b)).comp (z.br s A):=by
 rw[← vert_scalar_mul]
 exact z.br_mul hs (by simpa) hA
lemma ver_smul{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.Cheap A):
 z.ver s (b • A)=(z.ver s (z.scalar b)).comp (z.ver s A):=by
 rw[← scalar_mul_matrix]
 exact z.ver_mul hs hb hA
lemma br_scalar_comm{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.CheapB A):
 (z.br s A).comp (z.ver s (z.scalar b))=(z.ver s (z.scalar b)).comp (z.br s A):=by
 have h:z.CheapB (z.vert (z.scalar b)):=by simpa
 rw[ver,← z.br_mul hs hA h,← z.br_mul hs h hA,scalar_commB]
lemma ver_scalar_comm{s b A}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (hA:z.Cheap A):
 (z.ver s A).comp (z.ver s (z.scalar b))=(z.ver s (z.scalar b)).comp (z.ver s A):=
 z.br_scalar_comm hs hb (by simpa)
lemma ver_scalar_bijective{s b}(hs:z.Live s)
 (hb:z.Cheap (z.scalar b)) (h:b≠0):(z.ver s (z.scalar b)).Bijective:=
 z.ver_full hs hb (z.full_scalar h)
end Plates
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Plain
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Square
private lemma dn28{x y b:Hy ℝ}(p:0≤x)(l:x≤y)(m:Grow 2 y b):Grow 2 x b:=
 (Grow.of_abs_le (by rw[abs_of_nonneg p];exact l.trans (le_abs_self _))).trans m
private lemma al28{x y g:Hy ℝ}(p:0≤x)(l:AlmostLE g x y)(m:Grow 2 y (Q 27000000)):
 Grow 2 x (Q 27000000):=by
 have w:=(Much.abs_lt l)
 rw[abs_one] at w
 exact dn28 p (sub_le_iff_le_add'.mp (((le_max_left (x-y) 0).trans (le_abs_self _)).trans w.le))
   (m.add (Q_large _).2.grow)
private lemma div28{x:Hy ℝ}(m:Grow 2 x (Q 1000000000*Q 27000000)):
 Grow 2 (x/Q 1000000000) (Q 27000000):=by
 have r:=m.mul (Grow.refl (Q 1000000000)⁻¹)
 rw[mul_right_comm,mul_inv_cancel₀ (Q_pos _).ne',one_mul] at r
 exact (div_eq_mul_inv x _).symm ▸ r
private lemma small28:Grow 2 (1/Q 1000000000) (Q 27000000):=by
 have h:=(Q_large 1000000000).2.abs_lt
 rw[abs_one,abs_of_pos (Q_pos _)] at h
 exact dn28 (div_nonneg zero_le_one (Q_pos _).le) (div_le_self zero_le_one h.le)
   (Q_large _).2.grow
private lemma cap2{d:Scale}{x:Hy ℝ}(g:QS 200000000<d)
 (h:Grow 2 x (Q 27000000)):d.Mod x∧x≤d.v:=by
 have k:(QS 27000000).Mod (Q 27000000):=(QS_cmp _).2
 have u:(QS 200000000).Mod x:=h.weaken.trans (k.mono (QS_strictMono.monotone (by decide)))
 have p:=(Grow.trans_much u (Scale.lt_def.mp g)).abs_lt
 rw[abs_of_nonneg (zero_lt_two.trans_le d.two_le).le] at p
 exact ⟨u.mono g.le,(le_abs_self _).trans p.le⟩
private lemma gap28{g:Scale}(p:QS 1000000≤g): ⊥<g:=
 lt_of_le_of_lt bot_le ((QS_strictMono (show 0<1000000 by decide)).trans_le p)
variable {z:Archive}
def steady(z:Archive)(u:Wave z.E):Vibe z:=iconst _ u
def plain(z:Archive)(u:Wave z.E):Swarm z:=uniform (steady z u)
variable {u v:Wave z.E}
lemma steady_apply(i):steady z u i=u:=iconst_apply ..
lemma plain_one:plain z 1=1:=by
 refine arr_ext λ σ=>arr_ext λ i=>?_
 rw[plain,uniform_apply,steady_apply,NF.stack_one,NF.rows_one]
lemma plain_mul:plain z (u*v)=plain z u*plain z v:=by
 refine arr_ext λ σ=>arr_ext λ i=>?_
 simp only [plain,uniform_apply,steady_apply,NF.stack_mul,NF.rows_mul]
lemma plain_signal{r}(h:Watch r u):Signal r (plain z u):=
 signal_uniform fun i=>by rw[steady_apply];exact h
lemma plain_safe{r}(h:Watch r u)(m:r≤Q 100000000):Safe (plain z u):=
 (plain_signal h).safe m
namespace Torch
variable (T:Torch z)
def emit(u:Wave z.E):z.main.mat:=T.vertical (steady z u)
lemma branch_plain:T.branch (plain z u)=z.main.vert (T.emit u):=T.branch_uniform _
lemma emit_mul:T.emit (u*v)=T.emit u*T.emit v:=by
 have p:steady z (u*v)=steady z u*steady z v:=by
   refine arr_ext λ i=>?_
   simp only [NF.rows_mul,steady_apply]
 rw[emit,p]
 exact T.keys.cast_mul ..
open Keys in
private lemma keys_add{E:EC.Env}{j:EC.Job E}{L:Type}
 (a:Action j L) (u v:Board j→j.K):
 mat a (u+v)=mat a u+mat a v:=by
 classical
 exact a.mat_add (tone j) (λ t=>u t.2) (λ t=>v t.2)
open Keys in
private lemma pass{E:EC.Env}{j:EC.Job E}{I L:Type}
 [DecidableEq (I×L)] (a:Action j L) (x:j.K):
 Pas.bundle (fun _:I=>mat a (fun _=>x))=x • (1:Matrix _ _ j.K):=by
 classical
 have h:mat a (λ _=>x)=Matrix.diagonal (λ _=>x):=
   a.color_mat (tone_perfect j) (fun _=>x)
 ext ⟨i,p⟩ ⟨k,q⟩
 by_cases e:i=k<;>simp [Pas.bundle_apply,h,Matrix.diagonal_apply,Matrix.one_apply,e]
open NSA.Pin21
set_option maxHeartbeats 850000 in
private lemma ca28{E:EC.Env}{I L:Obj}(A:Console E L)(x y:Wave E):
 A.cast (iconst I (x+y))=A.cast (iconst I x)+A.cast (iconst I y):=by
 let z:Wave E:=by
   refine (im (ad (ad (ad start (job E)) x) y) _).pick ?_
   rintro ⟨⟨⟨_,j⟩,u⟩,v⟩;exact u+v
 have h:x+y=z:=by
   apply arr_ext;intro i;rw[NF.row_add]
   exact (askM (ad (ad (ad (ad start (job E)) x) y) i) _).use λ _=>rfl
 rw[h]
 refine (askM (ad (ad (ad (ad (ad (ad start (job E)) L) I) A) x) y) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,j⟩,L⟩,I⟩,a⟩,u⟩,v⟩
 exact (congrArg Pas.bundle (funext λ _:I=>keys_add a u v)).trans (Pas.bundle_add ..)
lemma emit_add:T.emit (u+v)=T.emit u+T.emit v:=ca28 (I:=z.Spect) T.keys u v
private lemma cf28{E:EC.Env}{L:Obj}(I:Obj)(A:Console E L)(x:(field E).K):
 A.cast (iconst I (foam x))=NF.scalar (ProdObj I L) x:=by
 refine (askM (ad (ad (ad (ad (ad start (job E)) L) I) A) x) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,j⟩,L⟩,I⟩,a⟩,x⟩
 exact @pass E j I L (Classical.typeDecidableEq _) a x
lemma emit_foam(x:z.k.K):T.emit (foam x)=z.main.scalar x:=cf28 z.Spect T.keys x
lemma emit_zero:T.emit 0=0:=by
 rw[← foam_zero,T.emit_foam]
 exact z.main.scalar_zero
lemma emit_full(h:Lit u):z.main.Full (T.emit u):=
 T.keys.cast_full (fun _=>by rw[steady_apply];exact h)
lemma price_emit{r}(h:Watch r u):PL27 (z.main.G.v) (z.main.price (T.emit u)) (r):=by
 have f:=(plain_signal h).price_st T
 rwa[T.branch_plain,z.main.priceB_vert] at f
variable [PlaceAPI]
lemma thin_price(h:Thin u):Growth.Grow (2) (z.main.price (T.emit u)) (breeze):=by
 induction h with
 | watch p b=>exact al28 (z.main.price_nonneg _) (T.price_emit p) b
 | @salt a l=>
   rw[emit_foam]
   have r:=z.main.price_scalar_le_weil a
   rw[z.main_n,pencilWidthN_cast] at r
   exact al28 (z.main.price_nonneg _) r (div28 l)
 | add _ _ i j=>
   rw[emit_add]
   exact dn28 (z.main.price_nonneg _) (z.main.price_add _ _) ((i.add j).add small28)
 | mul _ _ i j=>
   rw[emit_mul]
   exact dn28 (z.main.price_nonneg _) (z.main.price_mul _ _) (i.add j)
lemma thin_cheap(h:Thin u):z.main.Cheap (T.emit u):=(cap2 z.main.gaps_d.1 (T.thin_price h)).1
lemma plain_ready(h:Buoy u):z.main.ReadyPilot (T.branch (plain z u)):=by
 rw[T.branch_plain]
 refine ⟨?_,λ σ=>?_⟩
 · rw[z.main.priceB_vert];exact (cap2 z.main.gaps_d.1 (T.thin_price h.thin)).2
 · rw[z.main.vert_apply]
   exact T.emit_full h.lit
open HX
variable {s:Slot}
lemma cold_plain_hom(hs:z.main.Live s)(h:Buoy u):
 (T.cold s (plain z u)).hom=z.main.ver s (T.emit u):=by
 rw[cold,z.main.pilot_hom hs (T.plain_ready h),T.branch_plain]
lemma cold_plain_mul(hs:z.main.Live s)(hu:Buoy u)(hv:Buoy v):
 T.cold s (plain z (u*v))=T.cold s (plain z u)*T.cold s (plain z v):=by
 apply HX.Obj.Iso.hom_injective
 rw[HX.Obj.Iso.hom_mul,T.cold_plain_hom hs hu,T.cold_plain_hom hs hv,
   T.cold_plain_hom hs (hu.mul hv),T.emit_mul]
 exact z.main.ver_mul hs (T.thin_cheap hu.thin) (T.thin_cheap hv.thin)
end Torch
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Wharf
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX
variable {g:Scale}{z:Archive}{s:Slot}
abbrev wharfAt(z:Archive)(s:Slot)(l:g≤Camp.main.G):=
 (z.main.X s).volView g l
abbrev wharf(z:Archive)(s:Slot):=wharfAt z s le_rfl
open NSA NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Pin27 Growth
private lemma ic2(A B:NSA.Obj.{0}):Legal (fun x:B=>iconst A x):=by
 let T:=Σ _:Root Type,Type
 let D (p:T):=p.2
 let E (x:B):=push T D B (env₂ A B) x
 let f (p:Sigma D):p.1.1.2→p.1.2:=λ _=>p.2
 let K (p:Sigma D):=p.1.1.2→p.1.2
 have fit (x:B):Fits _ K f (E x) (Arr A B):=by
   obtain ⟨j,a,b,u,v⟩:=pair_rep_hy A B
   obtain ⟨r,_,h⟩:=v.exists_rep x
   have l:=u.reidx r
   have m:=v.reidx r
   exact fits _ _ _ _ _ _ (models_push T D B _ x _ _ (model₂ l m) h) (rep_arr l m)
 have e (x:B):iconst A x=Prog.read _ K f (E x) (Arr A B) (fit x):=by
   obtain ⟨j,a,b,u,v⟩:=pair_rep_hy A B
   obtain ⟨r,_,h⟩:=v.exists_rep x
   have l:=u.reidx r
   have m:=v.reidx r
   exact Rep.unique (rep_iconst l m h) (rep_read _ K f _ _ (fit x) _
     (models_push T D B _ x _ _ (model₂ l m) h))
 simp_rw[e]
 refine legal_fun λ _ _ h=>?_
 apply plot_read
 exact plot_push T D (legal_all (env₂ A B)).plot h
private lemma nn2{g:Scale}{u:Hy ℝ}(e:0<u):0≤g.res ((2*u)⁻¹):=by
 by_cases m:g.Mod ((2*u)⁻¹)
 · rw[← g.res_zero,Scale.res_le_iff g.mod_zero m]
   exact AlmostLE.of_le (inv_nonneg.mpr (mul_pos zero_lt_two e).le)
 · rw[Scale.res_of_not_mod m]
private lemma pl2(z:Archive):Legal (plain z):=
 legal_fun fun _ _ a=>(ic2 z.k.Gal (Vibe z)).map ((ic2 z.Spect (Wave z.E)).map a)
lemma legal_wharfAt:Legal (wharfAt (g:=g) z):=by
 exact legal_fun λ _ _ a=>HX.Obj.legal_volView.map (z.main.legal_X.map a)
lemma legal_wharf:Legal (wharf z):=by
 exact legal_fun λ _ _ a=>((legal_wharfAt (g:=Camp.main.G) (z:=z)).map a).app (legal_all le_rfl).plot
namespace Torch
abbrev dock(T:Torch z)(s:Slot)(l:g≤Camp.main.G)(u:Swarm z):=
 (wharfAt z s l).act (T.cold s u)
lemma legal_dock(T:Torch z):Legal (T.dock (g:=g)):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ s _ c=>?_
 have p:=(a.reindex r).reindex s
 exact (Arena.Obj.legal_act.map ((legal_wharfAt.map p).app (b.reindex s))).app
   ((T.legal_cold.map p).app c)
variable [PlaceAPI](T:Torch z)(hs:z.main.Live s)
set_option synthInstance.maxSize 2048 in
def reefAt(T:Torch z)(hs:z.main.Live s)(l:g≤Camp.main.G):
 Reef z.E (wharfAt z s l) where
 act u:=T.dock s l (plain z u)
 thru u X Y:=X.leak (z.main.ver s (T.emit u)) Y
 legal:=legal_fun fun _ _ h=>(((T.legal_dock.app (legal_all s)).app (legal_all l)).map
   ((pl2 z).map h))
 one:=by rw[dock,plain_one,T.cold_one hs,Arena.Obj.act_one]
 mul hu hv:=by rw[dock,T.cold_plain_mul hs hu hv,Arena.Obj.act_mul]
 cost hu X Y:=by
   dsimp only
   rw[← T.cold_plain_hom hs hu]
   exact Arena.Obj.leak_eq_owe _ rfl X Y
 zero X Y:=by dsimp only;rw[T.emit_zero,z.main.ver_zero hs,X.leak_zero]
 sum hu hv X Y:=by
   dsimp only
   rw[T.emit_add,z.main.ver_add hs (T.thin_cheap hu) (T.thin_cheap hv)]
   exact X.leak_add ..
 comp hu hv X Y Z:=by
   dsimp only
   rw[T.emit_mul,z.main.ver_mul hs (T.thin_cheap hu) (T.thin_cheap hv)]
   exact X.leak_comp _ Y _ Z
abbrev reef(T:Torch z)(hs:z.main.Live s):
 Reef z.E (wharf z s):=T.reefAt hs le_rfl
lemma reefAt_act(l:g≤Camp.main.G)(u):
 (T.reefAt hs l).act u=T.dock s l (plain z u):=rfl
lemma reef_act(u):
 (T.reef hs).act u=T.dock s le_rfl (plain z u):=rfl
lemma reefAt_calm(l:g≤Camp.main.G)(X:(wharfAt z s l).Pt)(δ:g.R):
 (T.reefAt hs l).Calm X δ↔
 ∀a,Light a→X.leak (z.main.ver s (z.main.scalar a)) X≤δ:=by
 simp only [Reef.Calm,reefAt,emit_foam]
end Torch
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Tide
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX
variable {g:Scale}{z:Archive}{s:Slot}
abbrev skim(z:Archive)(s:Slot)(l:g≤Camp.main.G):
 (wharf z s).Drop (wharfAt z s l):=
 (wharfAt z s l).drop ⟨l,le_rfl⟩
namespace Torch
variable (T:Torch z)
def toll(g:Scale):g.R:=g.res ((2*T.eta)⁻¹)
def tideAt(s:Slot)(l:g≤Camp.main.G)(u:Wave z.E):Loss (wharfAt z s l):=
 T.toll g • Loss.owe (T.dock s l (plain z u)) 0
abbrev tide(s:Slot)(u:Wave z.E):Loss (wharf z s):=T.tideAt s le_rfl u
lemma legal_tideAt:Legal (T.tideAt (g:=g)):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ s _ c=>?_
 have p:=(a.reindex r).reindex s
 have q:=b.reindex s
 have x:=((legal_wharfAt (g:=g) (z:=z)).map p).app q
 have y:=(((T.legal_dock (g:=g)).map p).app q).app ((pl2 z).map c)
 exact ((Loss.legal_smul.map x).app (legal_all (T.toll g)).plot).app
   (((Loss.legal_owe.map x).app y).app (legal_all _).plot)
lemma legal_tide:Legal T.tide:=by
 exact legal_fun λ _ _ a=>((T.legal_tideAt (g:=Camp.main.G)).map a).app (legal_all le_rfl).plot
lemma tideAt_eq [PlaceAPI](hs:z.main.Live s)(l:g≤Camp.main.G)(u):
 T.tideAt s l u=(T.reefAt hs l).loss (T.toll g) u:=rfl
lemma tide_apply(s)(u)(X:(wharf z s).Pt):
 T.tide s u X=T.toll Camp.main.G *
 (T.dock s le_rfl (plain z u) X).owe X 0:=by
 rw[tide,tideAt,Loss.smul_apply,max_eq_left (show 0≤T.toll Camp.main.G from nn2 T.eta_pos),Loss.owe_apply,min_self]
lemma skim_dock(l:g≤Camp.main.G){X:(wharf z s).Pt}(hx:X.Fits g)(u):
 skim z s l (T.dock s le_rfl u X)=T.dock s l u (skim z s l X):=
 (wharfAt z s l).drop_act ⟨l,le_rfl⟩ hx _
private lemma et2{g h:Scale}(p:QS 1000000≤g)(l:g≤h)
 {u x:Hy ℝ} (t: 0<u) (k:Grow 2 x 1) (b: (Q 2000)⁻¹<u*x^2):
 g.Tiny ((h.res ((2*u)⁻¹)).val-(g.res ((2*u)⁻¹)).val):=by
 have m:g.Mod (Q 2000):=(show (QS 2000).Mod _ from (QS_cmp 2000).2).mono
   ((QS_strictMono.monotone (by decide)).trans p)
 have e:g.Mod (x^2):=by simpa [Scale.Mod] using (k.pow 2).weaken (g:=g.v)
 have w:g.Mod ((2*u)⁻¹):=by
   apply (Grow.of_abs_le _).trans (m.mul e)
   rw[abs_of_pos (inv_pos.mpr (mul_pos zero_lt_two t))]
   apply le_trans _ (le_abs_self _)
   rw[inv_le_iff_one_le_mul₀ (mul_pos zero_lt_two t)]
   have a:=(inv_lt_iff_one_lt_mul₀ (Q_pos 2000)).mp b
   linarith
 have s:h.Tiny ((2*u)⁻¹-(h.res ((2*u)⁻¹)).val):=Scale.res_approx (w.mono l)
 simpa only [sub_sub_sub_cancel_left] using (show g.Tiny _ from Scale.res_approx w).sub (s.mono l)
lemma skim_tide(p:gS≤g)(l:g≤Camp.main.G)
 {X:(wharf z s).Pt} (hx:X.Fits g) (u):
 Tracks (T.tide s u X) (T.tideAt s l u (skim z s l X)):=by
 rw[T.tide_apply,tideAt,Loss.smul_apply,max_eq_left (show 0≤T.toll g from nn2 T.eta_pos),
   Loss.owe_apply,min_self,← T.skim_dock l hx]
 have b:=(levelPrice_bound z.E T.level ver).2
 rw[targetPrice_ver] at b
 refine Mine.tracks_mul (et2 p l T.eta_pos (primeBase_size z.E).2 b) ((skim z s l).owe_zero ?_ hx)
 obtain ⟨a,h,f⟩:=hx
 exact ⟨a,h,(Arena.Obj.Iso.box ..).mpr f⟩
lemma tide_calibrated(p:gS≤g)(l:g≤Camp.main.G)
 {n:Type} [Fintype n] {Y:Panel n→(wharf z s).Pt}
 (fits:∀P,(Y P).Fits g) {x u}
 (c:Calibrated (fun P=>skim z s l (Y P)) x (T.tideAt s l u)):
 Calibrated Y x (T.tide s u):=
 Mine.calibrated_pull _ (gap28 p) l fits (fun _ f=>T.skim_tide p l f _) c
end Torch
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.SPD.Charge
section
section
open Real (exp)
open NSA Growth
variable {n:Type*}[Fintype n][DecidableEq n]
namespace Panel
def charge(p:Panel n):ℝ:=exp p.a*p.c.mat.trace
omit [DecidableEq n] in
lemma charge_mk(a b:ℝ)(c:PD28 n):
 (mk a b c).charge=exp a*c.mat.trace:=rfl
lemma charge_sum(p:Panel n):
 p.charge=∑ i,p.swap.price (Pi.single i 1):=by
 simp [charge,swap,price,Matrix.trace,Finset.mul_sum]
lemma charge_nonneg(p:Panel n):0≤p.charge:=by
 rw[charge_sum]
 exact Finset.sum_nonneg λ _ _=>price_nonneg ..
lemma charge_pos [Nonempty n](p:Panel n):0<p.charge:=by
 rw[charge_sum]
 exact Finset.sum_pos (λ _ _=>price_pos _ (by simp)) Finset.univ_nonempty
@[simp] lemma charge_zero:(0:Panel n).charge=Fintype.card n:=by simp [charge]
lemma charge_diag(a b:ℝ)(x:n→ℝ):(diag a b x).charge=exp a*∑ i,exp (x i):=by
 simp [charge,SPD.mat_diagE]
lemma charge_const(a b c:ℝ):
 (diag a b (fun _:n=>c)).charge=Fintype.card n*exp (a+c):=by
 simp [charge_diag,Real.exp_add,mul_left_comm]
lemma continuous_charge:Continuous (charge (n:=n)):=by
 exact continuous_a.rexp.mul (SPD.continuous_mat.comp continuous_c).matrix_trace
end Panel
namespace HPanel
def charge(p:HPanel n):(Hy ℝ):=hmap Panel.charge p
omit [DecidableEq n] in
@[simp] lemma charge_std(p:Panel n):charge (std p)=std p.charge:=Pin27.mapStd Panel.charge p
@[simp] lemma charge_zero:(0:HPanel n).charge=Fintype.card n:=by
 simpa using charge_std (0:Panel n)
omit [DecidableEq n] in
lemma charge_nonneg(p:HPanel n):0≤p.charge:=by
 classical
 obtain ⟨j,u,h⟩:=exists_rep_hy p
 exact (Pin27.predRep₂ (·≤·) (rep_std j (0:ℝ)) (Pin27.mapRep Panel.charge h)).mpr
   (.of_forall fun _=>Panel.charge_nonneg ..)
end HPanel
namespace NSA
lemma Near.pan_charge{p:HPanel n}{p₀:Panel n}(h:Near p p₀):
 Near p.charge p₀.charge:=h.map Panel.continuous_charge.continuousAt
lemma NS.pan_charge{p:HPanel n}(h:NS p):NS p.charge:=
 h.map Panel.continuous_charge
end NSA
end
end
-- Unit OAI.NumberTheory.RankCircuits.Freeze.Beacon
section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Harp
variable {g:Scale}{z:Archive}{s:Slot}
def idir{E}(v:Dot E→ℤ):Dir E:=Pin27.fixedArrow (std v)
open ShelfModel Transfer Transfer.Prog in
lemma idir_spike{E}(i:Dot E):
 idir (Pi.single i 1)=spike (std i):=by
  let v:Dot E→ℤ:=Pi.single i 1
  have h (A:Obj) (e:fixed (Dot E→ℤ)=A):
     Rep .first (I:=A) (e ▸ std v) (λ _=>v):=by
    subst A;exact rep_std _ _
  refine Rep.unique (h _ (Pin27.fixedArrEq _ _).symm) ?_
  unfold spike Pin21.Image.pick
  exact rep_read _ _ _ _ _ _ _ (Pin27.model (rep_std .first i))
def phase(u:(Hy ℝ))(j:(NSA.fixed Int)):(Hy ℝ):=
 (j:(Hy ℝ))/shearBase/hsqrt u
def antiTest{n:Type}[DecidableEq n]:Panel n:=⟨-1,1,1⟩
abbrev Dome(E:EC.Env):=HPanel (Dot E)
def Remote(T:Torch z)(Y:Dome z.E→(wharf z s).Pt):=
 ∀⦃p q:Dome z.E⦄,NS p→NS q→
   ∀j:(NSA.fixed Int),Growth.Grow (2) (phase s.a j) (1)→
     PL27 (2) ((T.dock s le_rfl (T.rock (iconst _ j)) (Y p)).d (Y q)) (Camp.main.G.res (hdist (p.chamber (phase s.a j)) (q.chamber 0)))
variable [PlaceAPI]
structure Beacon (T:Torch z)(Y:Dome z.E→(wharf z s).Pt):Prop where
 mirror:HMirror Y
 ui:∀⦃p q⦄,NS p→NS q→(Y p).UI (Y q)
 anti (x:ℝ):
   PE27 (2) ((Y 0).tail (Y (std antiTest)) (Camp.main.G.ofReal x)) (Camp.main.G.ofReal (Normal.tail (Real.sqrt 2) x))
 calibrated (v:Dot z.E→ℤ) (hv:v≠0) {t}:Blue t→
   HCalibrated Y (std (fun i=>(v i:ℝ))) (T.tide s (test T.c (idir v) t))
 paid (hs:z.main.Live s):∀⦃p:Dome z.E⦄,NS p→
   ∀r,r ∣ masterN z.E→Growth.Grow (2) (T.heat r) (1)→
     (T.reef hs).Paid (Y p) r (Camp.main.G.res (chill+(20*p.swap.charge)*T.heat r))
lemma Beacon.single{T:Torch z}{Y:Dome z.E→(wharf z s).Pt}
 (h:Beacon T Y) (i:Dot z.E) {t} (ht:Blue t):
 HCalibrated Y (std (Pi.single i 1))
 (T.tide s (test T.c (spike (std i)) t)):=by
 have k:=h.calibrated (Pi.single i 1) (by simp) ht
 have e:(λ j=>(((Pi.single i 1:Dot z.E→ℤ) j):ℝ))=Pi.single i 1:=by
   funext j
   by_cases hj:j=i <;> simp [hj]
 rwa[e,idir_spike] at k
omit [PlaceAPI] in
lemma charge_rate{E}{p:Dome E}(hp:NS p):Growth.Grow (2) (p.charge) (1)∧Growth.Grow (2) (1) (p.charge):=by
 have:Nonempty (Dot E):=⟨⟨0,E.r_pos⟩⟩
 obtain ⟨p₀,h⟩:=hp
 have pp:0<std p₀.charge:=Mine.w_pos p₀.charge_pos
 exact ⟨h.ns.pan_charge.bounded,Mine.t_lower h.pan_charge pp⟩
private lemma bk2:QS 3000≤SlackS 600000000:=by
 refine le_trans (QS_strictMono.monotone (show 3000≤509999999 by decide)) ?_
 apply Scale.of_le.mpr
 refine (Grow.of_abs_le ?_).trans (SlackS_cmp _).2
 by_contra! h
 apply Q_Slack_gap 600000000
 exact (Grow.of_abs_le (h.le.trans (le_max_right _ _ |>.trans (le_abs_self _)))).trans (Grow.scale_self _)
private lemma rt2{x:Hy ℝ}(e:Grow 2 x 1):Grow 2 (20*x) 1:=by
 simpa using (HasSt.ofNat (K:=Hy ℝ) 20).bdd.mul e
private lemma ht2{x y z:Hy ℝ}(k: 0<x*y^2)(e:x*z^2≤1):
 Grow 2 (x*z^2) 1:=by
 have h:=pos_of_mul_pos_left k (sq_nonneg _)
 exact Grow.of_abs_le (by rw[abs_of_nonneg (mul_nonneg h.le (sq_nonneg _)),abs_one];exact e)
lemma Beacon.banked{T:Torch z}{Y:Dome z.E→(wharf z s).Pt}
 (h:Beacon T Y) (hs:z.main.Live s):
 ∀⦃p:Dome z.E⦄,NS p→(T.reef hs).Banked T (Y p):=by
 intro p hp
 refine ⟨bk2,20*p.swap.charge,mul_nonneg (by norm_num) (HPanel.charge_nonneg _),
   rt2 (charge_rate hp.pan_swap).1,fun r hr he=>h.paid hs hp r hr ?_⟩
 exact ht2 (x:=T.baseHeat) (y:=(T.c:Hy ℝ)) (z:=(r:Hy ℝ)) T.eta_pos he
end Igneous.Freeze
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.Track
section
namespace Square
open NSA Growth
open HX NumberField Classical
namespace Chassis
variable (z:Chassis)
open NSA.ShelfModel NSA.Transfer NF
lemma track_zero:z.track 0=0:=by
 have t:=z.track_add z.ok_zero z.ok_zero
 have H:(0:z.mat)+0=0:=by
   obtain ⟨_,_,_,u,v⟩:=pair_rep_hy z.k z.L
   have z':=rep_matrixZero u v v
   exact ((rep_matrixAdd u v v z' z').eq_iff z').mpr (.of_forall λ _=>zero_add _)
 rw[H] at t
 exact add_left_cancel (t.symm.trans (add_zero _).symm)
lemma track_neg{A}(h:z.OK A):z.track (-A)=-z.track A:=by
 rw[eq_neg_iff_add_eq_zero,← z.track_add h.neg h,
   show -A+A=0 by
     obtain ⟨_,_,_,h,l⟩:=pair_rep_hy z.k z.L
     obtain ⟨r,_,u⟩:=(rep_mat h l l).exists_rep A
     have v:=h.reidx r
     have w:=l.reidx r
     exact ((rep_matrixAdd v w w (rep_matrixNeg v w w u) u).eq_iff (rep_matrixZero v w w)).mpr
       (.of_forall fun _=>neg_add_cancel _),track_zero]
end Chassis
end Square
end
end OAI.NumberTheory.RankCircuits
end
