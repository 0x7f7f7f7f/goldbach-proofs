import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D066
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D064
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems
theorem Gems.Shape.finite_code (g: Grid) (h: ∀ c,0 < g.mass c) (x: ℝ) :
  Finite {a: Shape.Code g // a.shape.vol ≤ x}:=by
 classical
 let:= Fintype.ofFinite g.C
 let m:= (∑ c,(g.mass c)⁻¹) + 1
 have hm: 0 ≤ m:= add_nonneg (Finset.sum_nonneg fun c _ => inv_nonneg.mpr (h c).le) zero_le_one
 have hm' (c: g.C): 1 ≤ g.mass c * m:=by
  rw [← div_le_iff₀' (h c),one_div]
  apply le_add_of_le_of_nonneg _ zero_le_one
  exact Finset.single_le_sum (fun c _ => inv_nonneg.mpr (h c).le) (Finset.mem_univ c)
 obtain ⟨N,hN⟩:= exists_nat_gt (x * m)
 have H (a: Shape.Code g) (ha: a.shape.vol ≤ x): a.n < N:=by
  have h₁: (a.n: ℝ) ≤ a.shape.vol * m:=by
   change _ ≤ (∑ᶠ i,g.mass (a.cell i)) * m
   rw [finsum_eq_sum_of_fintype,Finset.sum_mul]
   simpa using Finset.sum_le_sum (s:= Finset.univ) (fun i _ => hm' (a.cell i))
  exact_mod_cast lt_of_le_of_lt (h₁.trans (mul_le_mul_of_nonneg_right ha hm)) hN
 let p: (Σ i: Fin N,Fin i.val → g.C) → Shape.Code g:=
  fun z => ⟨z.1,z.2⟩
 exact Finite.of_injective (fun a => (⟨⟨a.val.n,H a.val a.property⟩,a.val.cell⟩ :
  Σ i: Fin N,Fin i.val → g.C)) (fun _ _ e => Subtype.ext (congrArg p e))
namespace Inv.Roll
open scoped BigOperators
def dyadic (bits: ℕ): Roll where
 Ω:= Fin (2^bits) × Bool
 bit:= Prod.snd
 fair f:=by
  simp [Finset.expect,Fintype.sum_prod_type,NNRat.smul_def]
  field_simp
  ring
@[simp] theorem card_dyadic (bits: ℕ) :
  Fintype.card (dyadic bits).Ω = 2^(bits+1):=by
 change Fintype.card (Fin _ × Bool) = _
 simp [pow_succ]
end Inv.Roll
namespace Gate
namespace Stage
variable (t: Stage)
abbrev SmallCode:= {a: Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M}
instance: Finite (SmallCode t):=
 Shape.finite_code _ (fun c => div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos) _
def Line (U: Type) (roll: Inv.Roll):=
 Σ (n: Fin (t.I.M+1)) (_: Fin n.val → Option U)
  (src: t.SmallCode) (dst: roll.Ω → t.SmallCode),
   (j: roll.Ω) →
    (src.val.shape.prod (.pi fun _: Fin n.val => t.Pair .one)).Hom (dst j).val.shape
variable {t} {U: Type} {roll: Inv.Roll}
local instance {R A B: Type} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B] [Finite A] [Finite B]: Finite (A →ₗ[R] B):=
 Finite.of_injective _ DFunLike.coe_injective
set_option synthInstance.maxSize 2048 in
instance [Finite U]: Finite (t.Line U roll):=by unfold Line; infer_instance
abbrev Line.demand (l: t.Line U roll): Demand t U roll where
 src:= l.2.2.1.1.shape
 dst i:= (l.2.2.2.1 i).1.shape
 noise:= .ofFamily l.2.1
 test:= l.2.2.2.2
 src_le:= l.2.2.1.2
 dst_le i:= (l.2.2.2.1 i).2
 noise_le:=by
  change Fintype.card (Fin l.1.val) ≤ _
  simpa using Nat.le_of_lt_succ l.1.isLt
end Stage
namespace Script
variable (t: Script)
def Broad: Prop:=
 ∀ l: t.toStage.Line t.U t.roll,∃ j: t.J,t.demand j = l.demand
def Eligible (k: t.Key): Prop:= ∃ u,k = .mark (.mask u)
private abbrev req (r: Shard) (d: Demand t.toStage t.U t.roll): Inv.Coupon (t.cat r) t.roll where
 src:= t.adjust r d.src
 fog:= .pi fun _: d.noise.I => t.Pair r
 noise:= SlotList.wrap (t.cat r) (d.noise.map fun u => Key.mark (.mask u))
 dst i:= t.adjust r (d.dst i)
 test:= d.test
 S:= 0
open Inv.Palette
theorem rich (b: t.Broad) {r: Shard} {x: Cast t r} {m: x.Meets} {E: (x.palette m).Extra}
  (h: ∀ j,RichAt E (t.request r j 0)): Rich E t.Eligible:=by
 intro src dst n ks
 dsimp only
 intro hs _ hd hn he
 choose u hu using he
 have: ks = fun i => Key.mark (.mask (u i)):= funext hu
 subst ks
 intro test
 have hG: (t.I.G: ℝ) ≤ t.I.M:=
  (le_self_pow₀ (show 1 ≤ (t.I.G: ℝ) by linarith [t.G_large]) (by decide: (64:ℕ) ≠ 0)).trans t.I.G_le
 have gn: n ≤ t.I.M:= hn.trans (by exact_mod_cast hG)
 let l: t.toStage.Line t.U t.roll:= ⟨⟨n,Nat.lt_succ_of_le gn⟩,u,
  ⟨⟨src.n,src.cell⟩,hs.trans hG⟩,
  (fun i => ⟨⟨(dst i).n,(dst i).cell⟩,(hd i).trans hG⟩),test⟩
 obtain ⟨j,hj⟩:= b l
 change RichAt E (req t r l.demand)
 rw [← hj]
 exact h j
end Script
end Gate
end OAI.NumberTheory.EllipticRank
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE86,AlmostLE → PL86,Much → PM86
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Gr86
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace VF.Arrival
variable {z:Archive}{L T H:Slot}{p:HPrime}{k:(NSA.fixed ℕ)}
variable (a:Arrival z L T H p k)
include a
set_option maxHeartbeats 860000 in
lemma depth_scale :
   PE86 (gS.v) (hitDepth L T p * L.mu / hitDim L T p) (1) ∧
   PE86 (gS.v) (hitDepth' L T p * L.mu / hitDim L T p) (1):=by
 have d:=a.error_low
 have q:0≤L.t/T.t:=(div_pos L.t_pos T.t_pos).le
 have u:PE86 (gS.v) (L.t / T.t) (0):=by
   rw [PE86,sub_zero]
   refine Grow.trans_much (Grow.of_abs_le ?_) d
   rw [abs_of_nonneg q]
   exact (le_add_of_nonneg_left L.ell_pos.le).trans (le_abs_self _)
 have e:T.a ≤ T.mu / T.nu ∧ T.mu / T.nu ≤ T.b:=by
   constructor
   · rw [le_div_iff₀ T.nu_pos,mul_comm];exact (le_div_iff₀ T.a_pos).mp T.nu_bounds.2
   · rw [div_le_iff₀ T.nu_pos,mul_comm];exact (div_le_iff₀ T.b_pos).mp T.nu_bounds.1
 have g:PE86 (gS.v) (T.mu / T.nu / T.a) (1) ∧ PE86 (gS.v) (T.mu / T.nu / T.b) (1):=by
   simp only [PE86]
   rw [div_sub_one T.a_pos.ne',div_sub_one T.b_pos.ne']
   have b:=T.rel_width.2
   rw [←a.pair.align.ell] at b
   constructor
   · refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add d d)
     rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr e.1) T.a_pos.le)]
     apply le_trans _ (le_abs_self _)
     rw [div_le_iff₀ T.a_pos]
     nlinarith only [b,e.2,mul_le_mul_of_nonneg_right T.b_le L.ell_pos.le,mul_nonneg q T.a_pos.le]
   · refine Grow.trans_much (Grow.of_abs_le ?_) d
     rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e.2) T.b_pos.le),←neg_div]
     apply le_trans _ (le_abs_self _)
     rw [div_le_iff₀ T.b_pos]
     nlinarith only [b,e.1,mul_nonneg q T.b_pos.le]
 have m:L.mu = L.t * (T.mu / T.t):=by
   rw [Slot.mu,Slot.mu,a.pair.align.ell];field_simp [T.t_pos.ne']
 have f :
     hitDepth L T p * L.mu / hitDim L T p = (1 + L.t/T.t) * (T.mu / T.nu / T.a) ∧
     hitDepth' L T p * L.mu / hitDim L T p = (1 - L.t/T.t) * (T.mu / T.nu / T.b):=by
   rw [m,hitDepth,hitDepth',hitDim]
   constructor <;> field_simp [L.t_pos.ne',p.log_pos.ne',T.t_pos.ne']
 rw [f.1,f.2]
 have l:=AlmostEq.add (AlmostEq.refl 1) u
 have r:=AlmostEq.sub (AlmostEq.refl 1) u
 rw [add_zero] at l
 rw [sub_zero] at r
 have b:Gr86 gS.v 1 1:=Grow.refl _
 constructor
 · have v:=AlmostEq.symm (AlmostEq.mul (AlmostEq.symm l) (AlmostEq.symm g.1) b b)
   rw [one_mul] at v
   exact v
 · have v:=AlmostEq.symm (AlmostEq.mul (AlmostEq.symm r) (AlmostEq.symm g.2) b b)
   rw [one_mul] at v
   exact v
lemma factor :
  let f:=fun x=>((z.main.G)).res x * (z.main.X L).volumeUnit / (z.main.Lens L T p).volumeUnit
  PE86 ((z.main.G.res gS.v)) (f (hitDepth L T p)) (1) ∧ PE86 ((z.main.G.res gS.v)) (f (hitDepth' L T p)) (1):=by
 have v:pin≤z.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
 have w:L.Good z.main.u:=⟨Slot.later35 a.good_low.1 v,a.good_low.2.1.mono v,a.good_low.2.2.mono v⟩
 rw [a.unit_lens,a.dim_lens,Station.volume_X L w]
 have d:=a.sized.2.1.mono (pin_G z)
 have m:=(Slot.mu35 a.good_low.1).mono (pin_G z)
 have n:=a.sized.2.2.mono (pin_G z)
 have i:=C38.nz n a.sized.1
 have cast (x) (h:((z.main.G)).Mod x) (e:PE86 (gS.v) (x * L.mu / hitDim L T p) (1)) :
   PE86 ((z.main.G.res gS.v)) (((z.main.G)).res x * ((z.main.G)).res L.mu / ((z.main.G)).res (hitDim L T p)) (1):=by
  rw [← Scale.res_mul h m,← Scale.res_div (h.mul m) d i]
  have md:z.main.G.Mod (x * L.mu / hitDim L T p):=by
   rw [div_eq_mul_inv]
   exact (h.mul m).mul n
  exact ((Foam.Matches.of_res _ _ md).iff_aeq (Foam.Matches.one _)
   (Foam.Matches.of_res _ _ (Scale.le_def.mp (gS_G z)))).mpr e
 refine ⟨cast _ (a.pair.depth_mod.mono z.main.dg35) a.depth_scale.1,cast _ ?_ a.depth_scale.2⟩
 unfold hitDepth'
 rw [div_eq_mul_inv]
 have t:=a.good_tile.1
 exact (((t.2.2.sub a.good_low.1.2.2).mul a.log).mul (Slot.mi36 t T.lt.le)).mono (pin_G z)
end VF.Arrival
namespace Pas
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κD:HX.Sig G}{D:HX G κD}{U:C.Obj}{V:D.Obj}
variable {X Y:U.Flag}{A B:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma nd_le {b:(NSA.fixed ℝ)} (hb:G.Mod b) (hx:X.box b) (hy:Y.box b) :
  X.nd Y ≤ 2 * |G.res b|:=by
 have h (W:U.Flag) (hw:W.box b):W.unitPt.norm ≤ |G.res b|:=by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  refine (hw.unitPt hb).norm_sq.trans ?_
  exact mul_le_of_le_one_right (sq_nonneg _) U.mass_unitView_le
 rw [two_mul]
 exact (X.unitPt.d_le _).trans (add_le_add (h _ hx) (h _ hy))
set_option synthInstance.maxSize 2048 in
lemma nd_nonneg (X Y:U.Flag):0 ≤ X.nd Y:=Arena.Pt.d_nonneg ..
set_option synthInstance.maxSize 2048 in
lemma nd_mod (g:gS ≤ G) (hx:X.box amplitude) (hy:Y.box amplitude) :
  Gr86 (G.res gS.v) (X.nd Y) (1):=by
 have b:gS.Mod amplitude:=N36.mq (by decide:1100≤1000000)
 exact ((Foam.Matches.of_val G _).iff_grow (Foam.Matches.one _)
  (Foam.Matches.of_res _ _ (Scale.le_def.mp g)) (fun t=>t (Grow.refl _))).mpr
  ((hx.fits b).nd (hy.fits b))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 560000 in
lemma acoustic {a b c r:G.R} (hc:0 < c)
  (l:PE86 (r) (a * c / V.volumeUnit) (1)) (h:PE86 (r) (b * c / U.volumeUnit) (1))
  (m:Gr86 (r) (X.nd Y) (1)) (n:Gr86 (r) (A.nd B) (1))
  (raw:a * X.chordSq Y ≤ b * A.chordSq B) :
  PL86 (r) (X.nd Y ^ 2) (A.nd B ^ 2):=by
 have e:a * c / V.volumeUnit * X.nd Y ^ 2 ≤
   b * c / U.volumeUnit * A.nd B ^ 2:=by
  rw [Flag.nd_sq_chord,Flag.nd_sq_chord,div_mul_div_comm,div_mul_div_comm,
   mul_comm V.volumeUnit,mul_right_comm a,mul_right_comm b]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right raw hc.le)
   (mul_pos U.volumeUnit_pos V.volumeUnit_pos).le
 have sq (x:G.R) (v:Gr86 r x 1):Gr86 r (x^2) 1:=by
  have t:=Grow.mul v v
  rw [←sq,one_mul] at t
  exact t
 have x:=AlmostEq.mul_right l (sq _ m)
 have y:=AlmostEq.mul_right h (sq _ n)
 rw [one_mul] at x y
 exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm x)) (AlmostLE.trans (AlmostLE.of_le e) (AlmostEq.le y))
set_option synthInstance.maxSize 2048 in
lemma Mist.nd_sq {Z W:U.Flag}{r:G.R}
  (h:Mist r X Z) (k:Mist r Y W) (m:Gr86 (r) (X.nd Y) (1)) :
  PE86 (r) (X.nd Y ^ 2) (Z.nd W ^ 2):=by
 exact AlmostEq.pow (h.nd k) m 2
end Pas
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes}{S:Scene}{α:Type}
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
 {ν:FinEmb K p}{J:ℤ}{P:WPrism ν J}
lemma hasColor (ν:FinEmb K p):Function.Surjective (PrismRaw.changeColor ν):=by
 apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
 constructor
 · intro σ τ e
   exact AlgEquiv.ext (fun x=>ν.injective (DFunLike.congr_fun e x))
 · rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
   exact (Embeddings.card _ _).symm
lemma contact_one (P:WPrism ν J) (hu:Unram K p)
  (i:Node K J) (j:Shift J) {n:ℕ} (hn:0 < n) (e:j.val = i.1.val + n)
  (hit:∀ x:𝓞 K,‖ν x - color ν i x ^ (p.val ^ n)‖ < 1) :
  P.c (j,1) i = P.e j:=by
 let τ:=frobeniusAt ν ^ n * i.2
 have lt:i.1 < j:=Subtype.coe_lt_coe.mp (by omega)
 have c:P.c i (j,τ) = P.e j:=P.c_unram_lt hu lt n e i.2
 have pos:0 < P.c i (j,τ):=c.symm ▸ P.e_pos j
 suffices τ = 1 by rw [P.c_symm,← this];exact c
 apply (unram_iff_inertia ν).mp hu
 have r (x:𝓞 K): ‖ν (τ x) - ν x‖ < 1:=by
  rw [← sub_add_sub_cancel (ν (τ x)) (color ν i x ^ (p.val ^ n)) (ν x)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  apply max_lt
  · exact P.c_residue pos n e x (finEmb_norm_le_one (color ν i) x)
  · rw [norm_sub_rev];exact hit x
 intro x hx
 have:=padCongr_ext (w:=padTwist ν τ) (n:=1) one_ne_zero
  (fun x=>by rw [pow_one];exact r x) x hx
 rwa [pow_one] at this
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes}{S:Scene}{α:Type}
variable {F:Type} [Field F][NumberField F] {G:Setup F S}
 {C:Ctx G.flow}{v:FinEmb F p}
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
 {ν:FinEmb K p}{J:ℤ}{P:WPrism ν J}
open Module Analytic Sharp
def solo (f:α → 𝓞 K):α → Unit → 𝓞 K:=fun a _=>f a
variable {D:P.Pane}{w:World S p α}{E:Frame S}{c:Band}
 {f:α → 𝓞 K}
omit [IsGalois ℚ K] in
lemma solo_box {x y:P.T}
   (slab:D.slab ≤ box x y) {n:ℕ} (vol:mult x y = P.q ^ n)
   (waveform:∃ a b,wave w E c f = P.overMap _ x * a + P.overMap _ y * b) :
   Value D w E c (solo f) (n * P.μ):=by
 refine ⟨lanes Unit (box x y),lanes_mono Unit slab,?_,?_⟩
 · obtain ⟨a,b,h⟩:=waveform
   have e:waves w E c (solo f) =
     a • (P.overMap _ ∘ fun _=>x) + b • (P.overMap _ ∘ fun _=>y):=by
    funext
    exact h.trans (congrArg₂ _ (mul_comm ..) (mul_comm ..))
   rw [e]
   exact add_mem
    (Submodule.smul_mem _ a (extend_of (mem_lanes.mpr fun _=>box_left _ _)))
    (Submodule.smul_mem _ b (extend_of (mem_lanes.mpr fun _=>box_right _ _)))
 · have e:lanes Unit (⊤ : Ideal P.T) = ⊤:=Submodule.pi_top _
   rw [← e]
   rw [P.len_lanes,P.len_pow vol];simp
omit [IsGalois ℚ K] in
lemma solo_zero :
  Value D w E c (solo f) 0:=by
 rw [show (0:ℝ) = (0:ℕ) * P.μ by simp]
 refine solo_box (x:=0) (y:=1) (fun _ _=>box_of_dvd_right _ (one_dvd _))
  (by rw [mult_one,pow_zero]) ⟨0,wave w E c f,?_⟩
 simp
lemma solo_limit [PrismAPI][Flow.Laws G.flow][Probing G]
  (x:Desk G α) {h:ℝ} (hs:0 ≤ h) (f:α → 𝓞 K)
  (ν:FinEmb K p) (J:ℤ) (loss:ℝ) {k:ℕ}{r:ℝ}
  (all:∀ (g:Mesh p) (P:WPrism ν J),
   g.Coupon P (x.world ⟨p,v⟩) k h (solo f) (r - g.err*loss)) :
  Local.AddBound x ⟨p,v⟩ k h f (finrank ℚ K * k * (ell p * h) - r):=by
 have pay:=Mesh.limit (RingOfIntegers.basis K) x hs ν J loss all
 rw [Nat.card_prod,Nat.card_unique,one_mul,
  ← finrank_eq_nat_card_basis (RingOfIntegers.basis K),RingOfIntegers.rank] at pay
 let t:Sheet S p α:=Test.exact h (Local.mod (p.val^k) ∘ f)
 have pay':=pay.smaller (a:=t) (by
  apply Test.exact_le.mpr
  intro _ _ ag
  have e:=ag.eq le_rfl
  funext i
  exact congrFun e ((),i))
 intro z
 have zpay:=pay' z
 erw [zero_add] at zpay
 exact zpay
end OAI.NumberTheory.RankCircuits.WPrism
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Eng
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station}{k:Setup z}{I:Type}{Q:Board z I}
variable {m:Scale}{ε lam b:(fixed ℝ)}{a:Slot}
private lemma mf86 (h:m<k.g):m≤k.f:=h.le.trans k.gaps.2.1.le
private lemma mu86 (h:m<k.g):m<z.u:=h.trans_le (k.gaps.2.1.le.trans k.fu37)
private lemma mj86 (h:m<k.g):m≤k.J:=((mf86 h).trans k.ft37).trans k.tj37
private lemma vv86 (m:Scale):m.Mod (20*m.v):=
 Scale.Mod.mul (Grow.weaken (HasSt.ofNat (K:=Hy ℝ) 20).bdd) (B35.selfMod m)
variable (M:Marker z m)
theorem Board.Fair.good (q:Q.Fair ε) (w:Weather k m ε lam b) (i):
  (Q.s i).Good m:=by
 have inv {v u:Hy ℝ} (p:0<v) (l:0<u) (t:Grow 2 u v) (w:m.Mod u⁻¹):m.Mod v⁻¹:=by
  have h:=t.mul (Grow.refl (u⁻¹*v⁻¹))
  rw [←mul_assoc,mul_inv_cancel₀ l.ne',one_mul,mul_left_comm,mul_inv_cancel₀ p.ne',mul_one] at h
  exact (Grow.weaken h).trans w
 have o:m.Mod (1:Hy ℝ)⁻¹:=by rw [inv_one];exact m.mod_one
 exact ⟨⟨Grow.weaken (q.freq i).1,inv (Q.s i).a_pos zero_lt_one (q.freq i).2 o,
  Grow.weaken ((q.thickness i).1.trans (Much.grow w.movement.2.1))⟩,
  inv (Q.s i).t_pos w.movement.1 (q.thickness i).2 w.movement.2.2,
  inv (Q.s i).ell_pos zero_lt_one (q.broad i) o⟩
namespace Marker
variable (hm:m < k.g)
include hm
theorem radial {s} (hs:z.Live s) (t):
  (z.rad s t).comp (M.atSlot s).hom=(M.atSlot s).hom.comp (z.rad s t):=by
 rw [M.eq_ver hs]
 exact z.rad_ver hs (M.cheap.mono ((mu86 hm).le.trans z.gaps_d.1.le)) t
theorem cheapJ:k.J.Mod (z.price M.matrix):=M.cheap.mono (mj86 hm)
theorem cheapf:k.f.Mod (z.price M.matrix):=M.cheap.mono (mf86 hm)
theorem height_move {Z}{C} (box:Flag.box Z C) (c:m.Mod C):
  PE86 (m.v) ((k.height ((M.glob k).move Z)).val) ((k.height Z).val):=by
 have h:=k.height_ver (M.cheapJ hm) (M.eq_ver k.live_B)
  (box.fits (c.mono (mj86 hm)))
 exact Scale.Tiny.mono ((C38.same (k.ju37.trans z.ug35)).mp h) (mj86 hm)
theorem prox_move {Z}{C} (box:Flag.box Z C) (c:m.Mod C) (lam X):
  PE86 (m.v) (prox k lam ((M.glob k).move X) ((M.glob k).move Z)) (prox k lam X Z):=by
 unfold prox
 rw [Iso.nd_move]
 exact AlmostEq.add (M.height_move hm box c) (AlmostEq.refl _)
theorem portrait_move [Soundness] {s} (hs:s.Good k.f) (X U):
  k.Portrait s ((M.glob k).move X) ((M.atSlot s).move U)↔k.Portrait s X U:=
 k.portrait_ver_iff hs (M.cheapf hm) (M.eq_ver k.live_B)
  (M.eq_ver (k.live38 hs)) X U
theorem energy_move {s} (hs:s.Good m) {U} (box:Flag.box U m.v)
  (cost:m.Mod (k.energy s U).val):
  m.Mod (k.energy s ((M.atSlot s).move U)).val:=by
 have h:=(mu86 hm).le
 have l:=Slot.later35 hs.1 h
 have p:(k.body s 0).Budget z.u (k.body s 0) (M.atSlot s).hom
   (2*z.price M.matrix*s.nu):=by
  rw [M.eq_ver (z.live l)]
  exact k.slot_ver_price l z.u.mod_zero k.ready_coat (M.cheap.mono h)
 have u:=p.dg_aut box (zero_le_two.trans m.two_le) ((B35.selfMod m).mono h)
 have d:=B35.twoMod m
 have r:=B35.afford le_rfl (B35.le (abs_nonneg _)) (B35.weaken h u) le_rfl
  ((d.mul (B35.selfMod m)).mul ((d.mul M.cheap).mul (Slot.nu35 hs.1)))
 have j:=h.trans z.ug35
 have i:=Slot.miMu37 hs
 have a:=B35.resMod j i
 rw [Scale.res_inv ((Slot.mu35 hs.1).mono j) (C38.nz (i.mono j) s.mu_pos),Scale.R.val_inv] at a
 simp only [Setup.energy,Scale.R.val_div,Scale.R.val_neg] at cost ⊢
 have e:=((Z37.absmod r le_rfl).neg.mul a).add cost
 rw [←div_eq_mul_inv,←add_div,neg_sub,sub_add_eq_add_sub,add_neg_cancel,zero_sub] at e
 exact e
end Marker
variable {X Y:k.space.Flag}
theorem Prox.mark (hm:m < k.g) (h:Prox k m ε lam X Y) (box:Y.box m.v):
  Prox k m ε lam ((M.glob k).move X) ((M.glob k).move Y):=by
 intro Z cap fixed
 let Z':=(M.glob k)⁻¹.move Z
 have e:(M.glob k).move Z' = Z:=Iso.move_move_inv ..
 have box':Z'.box (20*m.v):=cap.move _
 have fixed':k.FixedFlag Z':=
  (k.fixedFlag_ver_iff (M.cheapJ hm) (M.eq_ver k.live_B) _).mp (e.symm ▸ fixed)
 rw [← e]
 exact B35.seq (B35.left le_rfl (M.prox_move hm box (B35.selfMod m) lam X))
  (B35.seq (h Z' box' fixed') (B35.plus
   (B35.right le_rfl (M.prox_move hm box' (vv86 m) lam X)) (B35.le le_rfl)))
namespace Board
variable {xa ya:(z.X a).Flag}{x y:Q.Flags}
variable [Soundness]
theorem Alignment.mark (h:Q.Alignment k m a X xa x)
  (hm:m < k.g) (anchor:Anchor k m a) (good:∀ i,(Q.s i).Good m)
  (clear:Q.Clear m a) (cross:∀ i,z.PoolCross a (Q.s i)):
  Q.Alignment k m a ((M.glob k).move X) ((M.atSlot a).move xa) (M.localFlags x) where
 box:=h.box.move _
 anchorBox:=h.anchorBox.move _
 mainBox i:=(h.mainBox i).move _
 anchor:=(M.portrait_move hm (Slot.good37 anchor.good k.gaps.2.1.le) _ _).mpr h.anchor
 main i:=(M.portrait_move hm (Slot.good37 (good i) (mf86 hm)) _ _).mpr (h.main i)
 height:=B35.approx (M.height_move hm h.box (B35.selfMod m)) h.height
 cost i:=M.energy_move hm (good i) (h.mainBox i) (h.cost i)
 pool i:=by
  have p:=z.shift_pool_nd₁ (mu86 hm) (good i) anchor.deep
   (cross i) (clear i) M.cheap (M.eq_ver (cross i).low) (M.eq_ver (cross i).high)
   (h.anchorBox.fits (B35.selfMod m)) ((h.mainBox i).fits (B35.selfMod m))
  dsimp only at p
  have t:m.Tiny _:=(C38.same ((mu86 hm).le.trans z.ug35)).mp p
  simpa only [sub_add_cancel,Marker.localFlags] using t.add (h.pool i)
theorem Valid.mark (h:Q.Valid k m ε lam b a X Y xa ya x y):
  Q.Valid k m ε lam b a ((M.glob k).move X) ((M.glob k).move Y)
   ((M.atSlot a).move xa) ((M.atSlot a).move ya)
   (M.localFlags x) (M.localFlags y):=by
 have hm:=h.weather.scales.2
 have g:=h.fair.good h.weather
 exact ⟨h.weather,h.anchor,h.fair,h.clear,h.cross,
  h.first.mark M hm h.anchor g h.clear h.cross,
  h.second.mark M hm h.anchor g h.clear h.cross,
  h.prox.mark M hm h.second.box⟩
variable (h:Q.Valid k m ε lam b a X Y xa ya x y) {L:Q.Flags}
include h
omit [Soundness] in
theorem Ideal.mark (l:Q.Ideal ε y L):
  Q.Ideal ε (M.localFlags y) (M.localFlags L) where
 nudge i:=(l.nudge i).move _
 mean i:=by
  unfold Marker.localFlags
  rw [Iso.ntr_move,Iso.ntr_move]
  exact l.mean i
 meanH i:=by
  have t:=Station.equiv_weave_ntr (h.cross i).high _
   (M.radial h.weather.scales.2 (h.cross i).high)
  unfold Marker.localFlags
  rw [t,t]
  exact l.meanH i
variable [Fintype I] {δ:(fixed ℝ)}
omit [Soundness] in
theorem echoCost_mark (L P):
  Q.echoCost (M.localFlags y) (M.localFlags L) (M.localFlags P)=Q.echoCost y L P:=by
 unfold echoCost
 apply Finset.sum_congr rfl
 intro i _
 have t:=Station.equiv_weave_nd (h.cross i).high _
  (M.radial h.weather.scales.2 (h.cross i).high)
 unfold Marker.localFlags hd
 rw [t,t]
theorem Echo.mark (l:Q.Echo k m ε lam b δ X Y y L):
  Q.Echo k m ε lam b δ ((M.glob k).move X) ((M.glob k).move Y)
    (M.localFlags y) (M.localFlags L):=by
 refine ⟨l.gap,?_⟩
 intro Z P c clean portraits box boxes near
 have hm:=h.weather.scales.2
 obtain ⟨Z,rfl⟩: ∃ Z',(M.glob k).move Z' = Z:=⟨_,Iso.move_move_inv ..⟩
 obtain ⟨P,rfl⟩: ∃ P',M.localFlags P' = P:=
  ⟨fun i=>(M.atSlot (Q.s i))⁻¹.move (P i),funext fun i=>Iso.move_move_inv ..⟩
 rw [Iso.nd_move] at near ⊢
 rw [echoCost_mark M h]
 have cl:=(k.cleanFlag_ver_iff (M.cheapf hm) (M.eq_ver k.live_B) c Z).mp clean
 have ps i:=(M.portrait_move hm (s:=Q.s i) (Slot.good37 (h.fair.good h.weather i) (mf86 hm))
  Z (P i)).mp (portraits i)
 have cz:Z.box (20*m.v):=by
  rw [← Iso.move_inv_move Z (M.glob k)]
  exact box.move _
 have cp (i):(P i).box (20*m.v):=by
  rw [← Iso.move_inv_move (P i) (M.atSlot (Q.s i))]
  exact (boxes i).move _
 have t:=l.bound Z P cl ps cz cp near
 have w:=h.weather.movement
 have mb:m.Mod (b*ε):=Grow.weaken (Much.grow h.weather.slow.2.2)
 have r:=mb.mul w.2.2
 rw [mul_assoc,mul_inv_cancel₀ w.1.ne',mul_one] at r
 have inv:m.Mod (ε^2/b)⁻¹:=by
  rw [inv_div,div_eq_mul_inv,←inv_pow]
  exact r.mul (w.2.2.pow 2)
 have e:=AlmostEq.sub (M.prox_move hm cz (vv86 m) lam X)
  (M.prox_move hm h.second.box (B35.selfMod m) lam X)
 refine AlmostLE.trans t (AlmostEq.le (AlmostEq.symm ?_))
 rw [AlmostEq,←sub_div,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,div_eq_mul_inv]
 exact fun g=>Scale.Tiny.mul_mod (G:=m) e inv (Grow.weaken g)
end Board
end OAI.NumberTheory.RankCircuits.SQ.Eng
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
private lemma cn86 {x y:G.R} (h:PM86 2 x 1) (k:PM86 2 y 1):PE86 2 x y:=by
 rw [PE86,sub_eq_add_neg]
 exact Much.add h (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) k)
namespace Play
variable (p:Play d q ε V)
def prime (r:d.Run):(HX.Obj.prod V V).Flag:=((p.M (nr r)).move p.P).prod 0
lemma preload (S:ℕ→V.Flag) (r:d.Run):
  p.opening S r=(p.center (some r)).prod (p.store S r.val) +
   (p.prime r).scale (std (Prism.rampAmt d q r.val)) (G.mod_std _):=by
 simp [opening,lead,prime,center,no,nr,HX.Obj.Flag.scale_prod,HX.Obj.Flag.add_prod]
lemma dip_prod (j s t h):
  p.dip j s t h=(V.const (std (q.δ d*(s*(t+2*h)))) (G.mod_std _)).prod 0:=by
 simp [dip,duet,couple,bump]
lemma dip_cancel (j s t h) (X Y:V.Flag):
  X.prod Y+p.dip j s t h+p.dip j (-s) t h=X.prod Y:=by
 simp [dip_prod,std_neg,HX.Obj.Flag.add_prod]
end Play
lemma Jog.const (V:C.Obj) (u:ℝ):Jog (V.const (std u) (G.mod_std _)) 0 |u|:=by
 refine Jog.zero_box (abs_nonneg _) ((HX.Obj.Flag.within_iff _ _ _ (G.mod_std |u|).neg (G.mod_std |u|)).mpr
   ⟨HX.Obj.Flag.const_mono ?_,HX.Obj.Flag.const_mono ?_⟩)
 · rw [←std_neg,std_le];exact neg_abs_le _
 · exact std_le.mpr (le_abs_self _)
lemma Jog.move₀ {X:V.Flag}{r} (h:Jog X 0 r) (u:V.Aut):
 Jog (u.move X) 0 r:=by simpa using h.move u
lemma Play.dip_jog (p:Play d q ε V) (j s t h):
  Jog (p.dip j s t h) 0 |q.δ d*(s*(t+2*h))|:=by
 rw [dip_prod,← HX.Obj.Flag.prod_zero]
 exact (Jog.const ..).prod ((Jog.refl _).mono (abs_nonneg _))
lemma Play.dip_small (p:Play d q ε V) (j) {s t h} (hs:IsSign s)
  (tn:0 ≤ t) (hn:0 ≤ h) (le:t+h ≤ q.C):
  Jog (p.dip j s t h) 0 (2*(q.δ d*q.C)):=
 (p.dip_jog ..).mono (by
  rw [abs_mul,abs_mul,hs.abs,one_mul,abs_of_pos (q.δ_pos d),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (show 0≤t+2*h by linarith)];linarith) (q.δ_pos d).le)
lemma Play.Gate.jog {j W} (gw:p.Gate j W):Jog W 0 4:=
 .zero_box (by norm_num) (by rw [show std (4:ℝ)=4 by simp only [std_ofNat]];exact gw.box)
namespace Fit
variable (hp:Fit p z K)
include hp
lemma prime_jog (r:d.Run):Jog (p.prime r) 0 (1/2):=by
 rw [Play.prime,← HX.Obj.Flag.prod_zero]
 exact (hp.jog_P.move₀ _).prod ((Jog.refl _).mono (by norm_num))
lemma shake_jog (j s):Jog (p.shake j s) 0 |s|:=
 p.duet_jog₀ _ fun _=>by simpa using hp.jog_line 0 s
end Fit
def Working (p:Play d q ε V) (a:w.Bundle V V') (K:ℝ) (r:d.Run):=
 Key (a.prod a) ε (p.spot r p.y) (p.spot r p.x) (K*q.premium d)
namespace Laws
variable (h:Laws p a m K z)
include h
lemma gate (r:d.Run):∃ W,p.Gate (nr r) W∧Working p a K r W:=
 let ⟨W,gw,cost⟩:=h.quota.gate (nr r) (Nat.succ_pos _) r.isLt
 ⟨W,gw,gw.jog,cost,h.fit.centered gw⟩
variable [C.Compact][w.Graded]
lemma prime (r:d.Run):Working p a K r (p.prime r):=by
 rw [Working,Play.prime,Play.spot_prod,Play.spot_prod]
 refine Key.pair h.floor
   ⟨?_,h.quota.ramp _ (Nat.succ_pos _) r.isLt,?_⟩
   (.zero (mul_nonneg h.fit.pos.le (q.premium_pos d).le))
 · exact (h.fit.jog_P.move₀ _).mono (by norm_num)
 · rw [Play.pin,Play.pin,reg,move_pair,move_pair]
   exact cn86 (h.fit.swivel_neutral p.live_y (nr r) (nr r) .main) (h.fit.swivel_neutral p.live_x (nr r) (nr r) .main)
lemma shake (r:d.Run) (s) (hs:IsSign s):
  Working p a K r (p.shake (nr r) s):=by
 have bin (i):Key a ε (p.pin r p.y i) (p.pin r p.x i) (K*q.premium d)
    ((p.M (reg (nr r) i)).move (p.line 0 s)):=by
  have b:reg (nr r) i ≤ d.N:=by cases i;exact r.isLt;exact Nat.zero_le _
  refine ⟨?_,h.quota.jitter _ _ b hs,?_⟩
  · exact ((h.fit.jog_line 0 s).move₀ _).mono (by rw [hs.abs];norm_num)
  · rw [Play.pin,Play.pin,move_pair,move_pair]
    exact cn86 (h.fit.swivel_line p.live_y s (nr r) (nr r) i) (h.fit.swivel_line p.live_x s (nr r) (nr r) i)
 exact Key.pair h.floor (bin _) (bin _)
lemma dip_cancel (r:d.Run) (s t k:ℝ):
  PM86 2 (fee (a.prod a) ε (p.dip (nr r) s t k) +
   fee (a.prod a) ε (p.dip (nr r) (-s) t k)) (1):=by
 simp only [Play.dip_prod,neg_mul,mul_neg]
 let u:=q.δ d*(s*(t+2*k))
 have f (r:ℝ):=h.floor.fee_prod a (X:=V.const (std r) (G.mod_std r))
  (HX.Obj.Flag.fits_const (ma:=G.mod_std r) (a:=std r) (Scale.mod_std _ r)) HX.Obj.Flag.fits_zero
 have k₀:fee a ε (V.const (std u) (G.mod_std _))+fee a ε (V.const (std (-u)) (G.mod_std _))=0:=
  Floor.fee_cancel a u
 have e:=AlmostEq.add (f u) (f (-u))
 rw [Floor.fee_zero,add_zero,add_zero,←add_div,k₀,zero_div,AlmostEq,sub_zero] at e
 exact e
end Laws
end OAI.NumberTheory.RankCircuits.Ballet
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
set_option synthInstance.maxSize 2048 in
structure Relay (c:Chute r m M) (N:NSA.Obj.{0}) [z.G.Small N] (X:M.C.Obj) (x:m.C.Obj) where
 D:M.C.Obj
 lucid:X.Lucid
 clean:D.Lucid
 e:Fold (X.pow N) D
 h:Shuttle c D x
namespace Relay
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj}{x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I][z.G.Small J]
variable {N:NSA.Obj.{0}} [z.G.Small N]
variable (p:Relay c N X x) (q:Relay c N Y y) (k:Relay c N Z v)
def send (U:(X.pow N).Sub):=p.h.send (p.e.iso.image U)
theorem legal_send:Legal p.send:=by unfold send;exact fun I=>plot_fun fun J r_1 x_1 a=>Plot.app (Shuttle.legal_send p.h J) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Obj.pow X N) J)) (legal_auto p.D J)) (legal_auto p.e.iso.hom J)) a)
theorem ht_send (U:(X.pow N).Sub) :
  letI:r.high.G.Light r.high.marks:=r.high.marks_light
  (PE86 (z.G.v) ((M.ht U.zone).val) ((m.ht (p.send U).zone).val)):=by
 have:r.high.G.Light r.high.marks:=r.high.marks_light
 have:=p.lucid
 have:=Obj.Lucid.pow X N
 have:=p.clean
 rw [←p.e.weight M.ht_isWeight U]
 exact p.h.ht_send _
theorem dim_send (U:(X.pow N).Sub) :
  (PE86 (z.G.v) (U.dim.val) ((p.send U).dim.val)):=by
 rw [←p.e.iso.dim_image U]
 exact p.h.dim_send _
@[simp] theorem send_bot:p.send ⊥=⊥:=by simp [send]
@[simp] theorem send_top:p.send ⊤=⊤:=by
 change p.h.send (p.e.iso.orderIso ⊤)=⊤
 rw [map_top,Shuttle.send_top]
@[simp] theorem send_inf (U V:(X.pow N).Sub) :
  p.send (U ⊓ V)=p.send U ⊓ p.send V:=by
 simp [send,p.e.iso.image_inf]
@[simp] theorem send_sup (U V:(X.pow N).Sub) :
  p.send (U ⊔ V)=p.send U ⊔ p.send V:=by
 simp [send,Hom.image_sup]
theorem send_mono:Monotone p.send:=
 fun _ _ g=>p.h.send_mono (Hom.image_mono _ g)
def patch (f:(HX.Hom (X) (Y))):=
 q.e.iso.hom.comp ((f.pow N).comp p.e.iso.symm.hom)
def run (f:(HX.Hom (X) (Y))):=p.h.run q.h (p.patch q f)
theorem send_image (f:(HX.Hom (X) (Y))) (U:(X.pow N).Sub) :
  q.send ((f.pow N).image U)=(p.run q f).image (p.send U):=by
 unfold send run patch
 rw [←p.h.send_image,Hom.image_comp,Hom.image_comp,p.e.iso.symm_image_image]
theorem send_preimage (f:(HX.Hom (X) (Y))) (V:(Y.pow N).Sub) :
  p.send ((f.pow N).preimage V)=(p.run q f).preimage (q.send V):=by
 unfold send run patch
 rw [←p.h.send_preimage,Hom.preimage_comp,Hom.preimage_comp,q.e.iso.preimage_image]
 simp [Obj.Iso.preimage_eq]
@[simp] theorem run_id:p.run p (Hom.id X)=Hom.id x:=by
 rw [run,show p.patch p (Hom.id X)=Hom.id p.D from Hom.ext fun _=>by simp [patch]]
 exact p.h.run_id
theorem run_comp (g:(HX.Hom (Y) (Z))) (f:(HX.Hom (X) (Y))) :
  p.run k (g.comp f)=(q.run k g).comp (p.run q f):=by
 unfold run patch
 rw [←Shuttle.run_comp]
 congr 1
 exact Hom.ext fun _=>by simp [← Hom.pow_comp]
@[simp] theorem run_add (f g:(HX.Hom (X) (Y))) :
  p.run q (f+g)=p.run q f + p.run q g:=by
 unfold run patch;rw [←Shuttle.run_add]
 congr 1
 exact Hom.ext fun _=>by simp [Hom.pow_add]
@[simp] theorem run_zero:p.run q 0=0:=by
 simpa using (p.run_add q 0 0).symm
@[simp] theorem run_neg (f:(HX.Hom (X) (Y))):p.run q (-f)=-p.run q f:=by
 apply neg_eq_of_add_eq_zero_left _ |>.symm
 simp only [←run_add]
 simp
@[simp] theorem run_sub (f g:(HX.Hom (X) (Y))) :
 p.run q (f-g)=p.run q f - p.run q g:=by simp [sub_eq_add_neg]
def lift [X.Lucid] (a:Shuttle c (X.pow N) x):Relay c N X x where
 D:=X.pow N
 lucid:=inferInstance
 clean:=Obj.Lucid.pow X N
 e:=Fold.refl _
 h:=a
theorem lift_run [X.Lucid][Y.Lucid] (a:Shuttle c (X.pow N) x) (b:Shuttle c (Y.pow N) y)
  (f:(HX.Hom (X) (Y))) :
  (lift a).run (lift b) f=a.run b (f.pow N):=by
 simp [run,lift,patch,Fold.refl]
 congr 1;exact Hom.ext fun _=>by simp
def prod:Relay c N ((HX.Obj.prod (X) (Y))) ((HX.Obj.prod (x) (y))) where
 D:=(HX.Obj.prod (p.D) (q.D))
 lucid:=by have:=p.lucid;have:=q.lucid;infer_instance
 clean:=by have:=p.clean;have:=q.clean;infer_instance
 e:=(Fold.prodPow X Y N).trans (p.e.prod q.e)
 h:=p.h.prod q.h
def pow (I:NSA.Obj.{0}) [z.G.Small I] :
  Relay c N (X.pow I) (x.pow I) where
 D:=p.D.pow I
 lucid:=by have:=p.lucid;exact Obj.Lucid.pow X I
 clean:=by have:=p.clean;exact Obj.Lucid.pow p.D I
 e:=(Fold.powSwap X I N).trans (p.e.pow I)
 h:=p.h.pow I
theorem patch_eq (f:(HX.Hom (X) (Y))) (g:(HX.Hom (p.D) (q.D)))
  (h:∀ a:(X.pow N).El ⊤,q.e.iso (f.pow N a)=g (p.e.iso a)):p.patch q f=g:=
 Hom.ext fun a=>by simp [patch,h]
@[simp] theorem run_fst :
   (p.prod q).run p (Hom.fst X Y)=Hom.fst x y:=by
 rw [run,patch_eq (p.prod q) p _ (Hom.fst p.D q.D)]
 · exact p.h.run_fst q.h
 intro a;simp [prod,Fold.prodPow,Obj.prodPow]
@[simp] theorem run_snd :
   (p.prod q).run q (Hom.snd X Y)=Hom.snd x y:=by
 rw [run,patch_eq (p.prod q) q _ (Hom.snd p.D q.D)]
 · exact p.h.run_snd q.h
 intro a;simp [prod,Fold.prodPow,Obj.prodPow]
@[simp] theorem run_eval (i:I) :
   (p.pow I).run p (Hom.eval (fun _=>X) i)=Hom.eval (fun _=>x) i:=by
 rw [run,patch_eq (p.pow I) p _ (Hom.eval (fun _=>p.D) i)]
 · exact p.h.run_eval i
 intro a;simp [pow,Fold.powSwap]
 have:r.high.G.Small N:=inferInstance
 exact Obj.El.pi_ext fun _=>by simp
@[simp] theorem run_pair (f:(HX.Hom (X) (Y))) (g:(HX.Hom (X) (Z))) :
  p.run (q.prod k) (f.pair g)=(p.run q f).pair (p.run k g):=by
 have h0:=p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
 rw [show (Hom.fst ..).comp (f.pair g)=f from Hom.ext fun _=>by simp,run_fst] at h0
 have h1:=p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
 rw [show (Hom.snd ..).comp (f.pair g)=g from Hom.ext fun _=>by simp,run_snd] at h1
 rw [h0,h1]
 exact Hom.ext fun _=>by simp
theorem send_pow (U:(X.pow N).Sub) :
  (p.pow I).send ((X.powSwap I N).preimage (U.pow I))=(p.send U).pow I:=by
 simp only [send,pow,Fold.trans_iso,Fold.powSwap,Obj.Iso.image_trans,Obj.Iso.image_preimage]
 change (p.h.pow I).send ((p.e.iso.hom.pow I).image (U.pow I))=_
 rw [Hom.pow_image]
 exact p.h.send_pow (I:=I) _
theorem send_probe (f:(HX.Hom (X) (Y.pow I))) (V:(Y.pow N).Sub) :
  p.send ((((Y.powSwap I N).hom.comp (f.pow N))).preimage (V.pow I)) =
   (p.run (q.pow I) f).preimage ((q.send V).pow I):=by
 rw [Hom.preimage_comp,p.send_preimage (q.pow I),send_pow]
@[simp] theorem run_single (i:I) :
   p.run (p.pow I) (Hom.single (fun _=>X) i)=Hom.single (fun _=>x) i:=by
 have hX:Legal (fun _:I=>X):=legal_fun fun J _ _=>legal_auto X J
 have hx:Legal (fun _:I=>x):=legal_fun fun J _ _=>legal_auto x J
 apply Hom.ext;intro u
 apply Obj.El.pi_ext;intro j
 suffices (Hom.eval (fun _=>x) j).comp (p.run (p.pow I) (Hom.single (fun _=>X) i)) =
     (Hom.eval (fun _=>x) j).comp (Hom.single _ i) by
   rw [←Hom.eval_apply,←Hom.comp_apply,this];simp
 classical
 nth_rw 1 [←run_eval p j]
 rw [←run_comp]
 have hh:(Hom.eval (fun _=>X) j).comp (Hom.single _ i)=if j=i then Hom.id X else 0:=by
   split
   · subst j;exact Hom.ext fun _=>by simp [Hom.eval_single_self (hA:=hX)]
   · next h=>exact Hom.ext fun _=>by simp [Hom.eval_single_of_ne (hA:=hX) h]
 rw [hh];split
 · subst j;exact Hom.ext fun _=>by simp [Hom.eval_single_self (hA:=hx)]
 · next h=>exact Hom.ext fun _=>by simp [Hom.eval_single_of_ne (hA:=hx) h]
def Runs (f:(HX.Hom (X) (Y))) (g:(HX.Hom (x) (y))):Prop:=p.run q f=g
namespace Runs
theorem id:p.Runs p (Hom.id X) (Hom.id x):=p.run_id
theorem eval (i:I):(p.pow I).Runs p (Hom.eval (fun _=>X) i) (Hom.eval (fun _=>x) i):=
 p.run_eval i
variable {p q k}{f:(HX.Hom (X) (Y))}{g:(HX.Hom (x) (y))}
theorem comp {f':(HX.Hom (Y) (Z))}{g':(HX.Hom (y) (v))} (h':q.Runs k f' g') (h:p.Runs q f g) :
  p.Runs k (f'.comp f) (g'.comp g):=by
 unfold Runs at *;rw [p.run_comp q,h',h]
theorem neg (h:p.Runs q f g):p.Runs q (-f) (-g):=by
 unfold Runs at *;rw [run_neg,h]
theorem prod {l:Relay c N T t}{f':(HX.Hom (Z) (T))}{g':(HX.Hom (v) (t))}
  (h:p.Runs q f g) (h':k.Runs l f' g') :
  (p.prod k).Runs (q.prod l) (f.prod f') (g.prod g'):=by
 unfold Runs at *;unfold Hom.prod
 rw [run_pair,(p.prod k).run_comp p,(p.prod k).run_comp k,run_fst,run_snd,h,h']
theorem copair {f':(HX.Hom (Z) (Y))}{g':(HX.Hom (v) (y))}
  (h:p.Runs q f g) (h':k.Runs q f' g') :
  (p.prod k).Runs q (f.copair f') (g.copair g'):=by
 unfold Runs at *;unfold Hom.copair
 rw [run_add,(p.prod k).run_comp p,(p.prod k).run_comp k,run_fst,run_snd,h,h']
theorem copi {a:I→(HX.Hom (X) (Y))}{b:I→(HX.Hom (x) (y))}
  (h:∀ i,p.Runs q (a i) (b i)) (ha:Legal a:=by solve_by_elim [legal_auto,Legal.app,Legal.map,Plot.app]) (hb:Legal b:=by solve_by_elim [legal_auto,Legal.app,Legal.map,Plot.app]) :
  (p.pow I).Runs q (Hom.copi a) (Hom.copi b):=by
 unfold Runs
 have hX:Legal (fun _:I=>X):=legal_fun fun J _ _=>legal_auto X J
 have hx:Legal (fun _:I=>x):=legal_fun fun J _ _=>legal_auto x J
 refine Hom.pi_left_ext (hA:=hx) (fun i=>?_)
 rw [Hom.copi_comp_single (hA:=hx) (hf:=hb),←p.run_single,←run_comp,Hom.copi_comp_single (hA:=hX) (hf:=ha)]
 exact h i
theorem inverse {f':(HX.Hom (Y) (X))}{g':(HX.Hom (y) (x))}
  (h:p.Runs q f g) (f_inv:f.comp f'=Hom.id Y) (g_inv:g'.comp g=Hom.id x) :
  q.Runs p f' g':=by
 unfold Runs at *
 have eq:g.comp (q.run p f')=Hom.id y:=by rw [←h,←run_comp,f_inv,run_id]
 calc
  _=(g'.comp g).comp (q.run p f'):=by rw [g_inv];exact Hom.ext fun _=>by simp
  _=g'.comp (g.comp (q.run p f')):=Hom.ext fun _=>by simp
  _=_:=by rw [eq];exact Hom.ext fun _=>by simp
end Runs
end Relay
end OAI.NumberTheory.EllipticRank.FQ
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param St ScaleSeq Filter
namespace Cab
variable {F:Cab z}
open Collision Pas
variable {k:Steps z}{p:Param}
variable {ε:(fixed ℝ)}{w:ℝ}
set_option synthInstance.maxSize 2048 in
structure Postmarked (k:Steps z) (ε:(fixed ℝ)) (w:ℝ):Prop where
 eps:0 < ε∧(PM86 2 (ε) 1)∧deskScale.Mod ε⁻¹
 load:LoadsRaw k
 pos:0 ≤ w
 phases (i):phase 1 (k i)^2 ≤ std w*ε^2
section
omit [PlaceAPI]
variable (h:Postmarked k ε w)
include h
set_option synthInstance.maxSize 2048 in
lemma Postmarked.pe:0 < (z.main.G.res ε)∧(PM86 2 (z.main.G.res ε) 1)∧(Gr86 (z.main.G.res gS.v) 1 (z.main.G.res ε)):=by
 have g:=gS_G z
 have i:gS.Mod ε⁻¹:=h.eps.2.2.mono (QS_strictMono.monotone (by decide:30000≤1000000))
 have m:z.main.G.Mod ε:=Grow.weaken (Much.grow h.eps.2.1)
 have p:=h.eps.1
 have e:z.main.G.res ε⁻¹*z.main.G.res ε=1:=by
   rw [←Scale.res_mul (i.mono g) m,inv_mul_cancel₀ p.ne',Scale.res_one]
 refine ⟨lt_of_le_of_ne (B35.nonneg m p.le) (fun k=>?_),?_,(C38.changeG g).mpr ?_⟩
 · rw [←k,mul_zero] at e;exact zero_ne_one e
 · have t:PM86 2 (ε-(z.main.G.res ε).val) 1:=fun u=>Scale.res_approx m (Grow.weaken u)
   have y:=Much.add h.eps.2.1 (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) t)
   rw [←sub_eq_add_neg,sub_sub_cancel] at y
   exact y
 · have u:=Grow.mul (B35.resMod g i) (Grow.refl (z.main.G.res ε).val)
   rwa [←Scale.R.val_mul,e,one_mul] at u
set_option synthInstance.maxSize 2048 in
lemma Postmarked.small (i): |phase 1 (k i)| ≤ 1:=by
 have t:=h.eps.2.1
 have m:=Grow.mul (grow_std w) (Much.grow t)
 rw [one_mul] at m
 have v:PM86 2 (std w*ε^2) 1:=by
  refine Grow.trans_much ?_ t
  rw [sq,←mul_assoc]
  simpa only [one_mul] using Grow.mul m (Grow.refl ε)
 have b:std w*ε^2<1:=(le_abs_self _).trans_lt (by simpa only [abs_one] using v.abs_lt)
 exact abs_le.mpr (by constructor <;>nlinarith [h.phases i])
set_option synthInstance.maxSize 2048 in
lemma Postmarked.toll_le (i):toll z k i ≤ (z.main.G.ofReal w)*(z.main.G.res ε)^2:=by
 have m:z.main.G.Mod ε:=Grow.weaken (Much.grow h.eps.2.1)
 have u:z.main.G.Mod (phase 1 (k i)):=Grow.weaken (Grow.of_abs_le (g:=2) (by rw [abs_one];exact h.small i))
 unfold toll
 rw [←Scale.res_std,←Scale.res_pow u,←Scale.res_pow m,←Scale.res_mul (z.main.G.mod_std _) (m.pow 2)]
 exact B35.res (u.pow 2) ((z.main.G.mod_std _).mul (m.pow 2)) (h.phases i)
set_option synthInstance.maxSize 2048 in
lemma Postmarked.ave_le:
  (rexpect (HDist.unif z.Spect)) (toll z k) ≤ (z.main.G.ofReal w)*(z.main.G.res ε)^2:=
 (ave_toll_bounds h.load h.toll_le).2
set_option synthInstance.maxSize 2048 in
lemma Postmarked.bdd (p):(Gr86 2 (postage z p k) 1):=
 postage_bdd h.load (by
  have v:Grow 2 (z.main.G.ofReal w) 1:=(HasSt.of_up (K:=z.main.G.R) w).bdd
  simpa only [one_mul,one_pow] using v.mul ((Much.grow h.pe.2.1).pow 2)) h.toll_le
end
open SQ Eng
set_option synthInstance.maxSize 2048 in
lemma rent_eq (A:(z.main.X boot).Flag):
  rentBoot A=z.torque.hEnergy boot A:=by
 unfold rentBoot Setup.hEnergy
 rw [div_eq_mul_inv]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 950000 in
lemma Ladder.recover [Passage][PassagePlus] (l:Ladder F p ε)
  (h:Postmarked k ε w):
  AnchorRecovery z.torque (deskScale) ε boot (F.spine p k) (postage z p k).val:=by
 let f:=F.binderFolio h.load (lowGrid z) (N36.mq (by decide:1500≤1000000)) p
 have fl (A:(z.main.X boot).Flag) (a:A.On (lowGrid z).mesh):
   -1 ≤ rentBoot A:=by
  have t:=CalSlot.boot'.floor (z:=z) (b:=couponCap) (Q_pos _)
   (N36.mq (by decide:1500≤30000)) A ((lowGrid z).box a)
  rw [rentBoot,← div_eq_mul_inv]
  change -1 ≤ (voucher z boot (z.main.G.res boot.nu) couponCap).cost A
  have v:=Much.abs_lt t
  rw [abs_one,abs_of_nonneg (le_max_right ..),max_lt_iff] at v
  linarith only [v.1]
 have lane (i):∃ A:(z.main.X boot).Flag,A.On (lowGrid z).mesh ∧
   rentBoot A ≤ bill z p k i+(z.main.G.res ε)^10 ∧
   A.nd (F.binder p k (iconst _ i)) ≤ (z.main.G.res ε)^10:=by
  rw [F.binder_const]
  exact l.low _ (h.small i)
 obtain ⟨A,a,c,d⟩:=f.recover h.pe
  (by rw [bill_postage h.load];exact h.bdd p) fl lane
 rw [bill_postage h.load,←div_eq_mul_inv] at c
 change z.torque.hEnergy boot A ≤ _ at c
 rw [F.binder_id] at d
 rw [←Scale.res_pow (B35.unif (Much.grow h.eps.2.1) _)] at c d
 have s:couponCap<deskScale.v:=B35.far (QS_cmp 1500).2
  (Scale.lt_def.mp (QS_strictMono (by decide:1500<30000))) (zero_lt_two.trans_le deskScale.two_le)
 have v:=((QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z))
 have q:=((B35.unif (Much.grow h.eps.2.1) z.main.G).pow 3)
 rw [←Scale.res_val (postage z p k),←Scale.res_add (postage z p k).mod q] at c
 exact ⟨A,((lowGrid z).box a).mono (by linarith only [s,Q_pos 1500]),B35.resLe v q d,
  B35.resLe v ((postage z p k).mod.add q) c⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma Ladder.floor (l:Ladder F p ε) (h:Postmarked k ε w):
  ∃ C:(fixed ℝ),0 ≤ C∧(Gr86 2 (C) 1)∧∀ A:(z.main.X boot).Flag,A.box testCap →
    (PL86 (deskScale.v) ((postage z p k).val) ((z.torque.hEnergy boot A).val +
     C*ε ^ 2*(A.nd (F.spine p k)).val+ε ^ 3)):=by
 have m:gS.Mod 100:=B35.down ((B35.twoMod _).pow 7) (by norm_num) (by norm_num)
 let f:=F.binderFolio h.load (topGrid z) (m.mul (N36.mq (by decide:30000≤1000000))) p
 let C:=(z.main.G.ofReal (rate z p))*(z.main.G.ofReal w)*incline z
 have rp:0 < (z.main.G.ofReal (rate z p)):=boot_floor_rate_nn _
 have ip:=incline_pos (z:=z)
 have cp:0 ≤ C∧(Gr86 2 (C) 1):=by
  constructor
  · unfold C;exact mul_nonneg (mul_nonneg rp.le ((cast_le ..).mpr h.pos)) ip.le
  · have r (x:ℝ):Grow 2 (z.main.G.ofReal x) 1:=(HasSt.of_up (K:=z.main.G.R) x).bdd
    unfold C incline
    simpa only [one_mul] using ((r (rate z p)).mul (r w)).mul (r (Real.sqrt (b z.rankR)))
 refine ⟨C.val,D37.lo cp.1,cp.2,?_⟩
 have lane (i) (Z:(z.main.X boot).Flag) (b:Z.On (topGrid z).mesh):
    bill z p k i ≤ rentBoot Z+C*(z.main.G.res ε)^2*Z.nd (F.binder p k (iconst _ i))+(z.main.G.res ε)^10:=by
  rw [F.binder_const]
  apply (l.top _ (h.small i) _ b).trans
  have a:meter z p (k i)*incline z ≤ C*(z.main.G.res ε)^2:=by
    change (z.main.G.ofReal (rate z p))*toll z k i*incline z ≤ _
    unfold C
    linear_combination (z.main.G.ofReal (rate z p))*(incline z)*(h.toll_le i)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right a (Z.nd_nonneg _))) le_rfl
 intro A b
 obtain ⟨Z,g,n,d⟩:=(topGrid z).snap ((z.torque.body boot 0)) b
 have mε:=B35.unif (Much.grow h.eps.2.1) z.main.G
 have pos:=mul_nonneg cp.1 (sq_nonneg (z.main.G.res ε))
 have cn:Grow 2 (C*(z.main.G.res ε)^2) 1:=by
  simpa only [one_pow,mul_one] using Grow.mul cp.2 ((Much.grow h.pe.2.1).pow 2)
 have t:=f.lower h.pe ⟨pos,cn⟩ lane g
 rw [bill_postage h.load,F.binder_id] at t
 have dd:=mul_le_mul_of_nonneg_right (neg_le_neg d)
  (inv_pos.mpr (CalSlot.boot' (z:=z)).denom.pos).le
 have s:deskScale<z.main.G:=(QS_strictMono (by decide:30000<1000000)).trans_le (gS_G z)
 have p0:0≤z.main.G.v⁻¹:=(inv_pos.mpr z.main.G.v_pos).le
 have im:=B35.down z.main.G.mod_one p0 (inv_le_one_of_one_le₀ (one_le_two.trans z.main.G.two_le))
 have r:PL86 (z.main.G.res deskScale.v) (Z.nd A) 0:=by
  apply (C38.pass s.le).mpr
  rw [Scale.R.val_zero]
  exact B35.seq (B35.resLe s.le im (nudged_nd n p0 im))
    (B35.bound (B35.bigInv (Scale.lt_def.mp s)) (sub_zero _).le)
 have nd:PL86 (z.main.G.res deskScale.v) (Z.nd (F.spine p k)) (A.nd (F.spine p k)):=by
  refine AlmostLE.trans (AlmostLE.of_le (Z.nd_triangle A _)) ?_
  have e:=AlmostLE.add r (AlmostLE.refl (A.nd (F.spine p k)))
  rw [zero_add] at e
  exact e
 have w:=Much.abs_lt h.pe.2.1
 rw [abs_one,abs_of_pos h.pe.1] at w
 have l:=AlmostLE.trans (AlmostLE.of_le t) (AlmostLE.add
  (AlmostLE.add (AlmostLE.of_le dd) (AlmostLE.mul_left_nonneg nd pos (Grow.weaken cn)))
  (AlmostLE.of_le (pow_le_pow_of_le_one h.pe.1.le w.le (by decide:3≤4))))
 rw [←div_eq_mul_inv] at l
 change PL86 (z.main.G.res deskScale.v) (postage z p k) (z.torque.hEnergy boot A+
  C*(z.main.G.res ε)^2*A.nd (F.spine p k)+(z.main.G.res ε)^3) at l
 have m:=C.mod.mul (mε.pow 2)
 have j:=(A.nd (F.spine p k)).mod
 rw [←Scale.res_pow mε,←Scale.res_pow mε,←Scale.res_val C,
  ←Scale.res_mul C.mod (mε.pow 2),←Scale.res_val (A.nd _),←Scale.res_mul m j] at l
 have e:=(C38.pass s.le).mp l
 rw [Scale.R.val_add,Scale.R.val_add] at e
 exact AlmostLE.trans e (AlmostLE.add (AlmostLE.add (AlmostLE.refl _)
  (B35.right s.le (Scale.res_approx (m.mul j)))) (B35.right s.le (Scale.res_approx (mε.pow 3))))
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
namespace Voice
variable {F:Cab z} (V:Voice F)
set_option synthInstance.maxSize 2048 in
def Backed (u:SlotDriver z):Prop:=Caravan u V.w
set_option synthInstance.maxSize 2048 in
def cold (u:SlotDriver z) (s:Slot):=u s • F.lamp s V.q
set_option synthInstance.maxSize 2048 in
lemma box_cold (u s):(V.cold u s).box amplitude:=
 (F.lamp_box s V.ns).move _
variable {V}{u:SlotDriver z}{s:Slot}{p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma Backed.launch (h:V.Backed u) (d:Landing z s p .canon) :
  V.launch d = z.main.dyHome s p .canon (V.cold u s):=
 ((Caravan.taxi h d).dy _).symm
set_option synthInstance.maxSize 2048 in
lemma Backed.reach (h:V.Backed u) {e} (r:Hold z s p e) :
  V.reach r = z.main.engrave s p e (V.cold u s):=
 (Caravan.engrave h r.landing ..).symm
end Voice
set_option synthInstance.maxSize 2048 in
structure Duo (F:Cab z) where
 first:Voice F
 second:Voice F
namespace Duo
variable {F:Cab z} (D:Duo F)
set_option synthInstance.maxSize 2048 in
def tag (j:(NSA.fixed ℤ)):Duo F:=⟨D.first.tag j,D.second.tag j⟩
set_option synthInstance.maxSize 2048 in
lemma untag (j):(D.tag (-j)).tag j = D:=by
 simp [tag,Voice.untag]
set_option synthInstance.maxSize 2048 in
def signal (H:Slot) (p:HPrime):=
 Signal (F.ret D.first.q) H p ∧ Signal (F.ret D.second.q) H p
set_option synthInstance.maxSize 2048 in
def Backed (u v:SlotDriver z):=
 D.first.Backed u ∧ D.second.Backed v
variable {H L T:Slot}{p:HPrime}{k:(NSA.fixed ℕ)} (a:Arrival z L T H p k) (hp:InPacket p)
set_option synthInstance.maxSize 2048 in
def cold (u v:SlotDriver z) (L:Slot):=
 (D.first.cold u L).nd (D.second.cold v L)
set_option synthInstance.maxSize 2048 in
def lowSq (a:Arrival z L T H p k) (hp:InPacket p):=
 (D.first.low a hp).nd (D.second.low a hp) ^ 2
set_option synthInstance.maxSize 2048 in
def highSq (a:Arrival z L T H p k) (hp:InPacket p):=
 (D.first.high a hp).nd (D.second.high a hp) ^ 2
set_option synthInstance.maxSize 2048 in
def reach {e} (r:Hold z H p e):=
 (D.first.reach r).nd (D.second.reach r)
set_option synthInstance.maxSize 2048 in
lemma reach_mod {e} (r:Hold z H p e):Gr86 ((z.main.G.res gS.v)) (D.reach r) (1):=
 nd_mod (gS_G z) (D.first.box_reach r) (D.second.box_reach r)
set_option synthInstance.maxSize 2048 in
lemma reach_nonneg {e} (r:Hold z H p e):0 ≤ D.reach r:=nd_nonneg ..
lemma low_mod :
  Gr86 ((z.main.G.res gS.v)) ((D.first.low a hp).nd (D.second.low a hp)) (1):=
 nd_mod (gS_G z) (D.first.box_low a hp) (D.second.box_low a hp)
set_option synthInstance.maxSize 2048 in
lemma cross (s:D.signal H p) :
  PE86 ((z.main.G.res gS.v)) (D.lowSq a hp) ((D.tag k).highSq a hp):=
 Mist.nd_sq (D.first.cross a hp s.1) (D.second.cross a hp s.2) (D.low_mod a hp)
set_option synthInstance.maxSize 2048 in
lemma low_cold {u v} (b:D.Backed u v) :
   PL86 ((z.main.G.res gS.v)) (D.lowSq a hp) (D.cold u v L ^ 2):=by
 unfold lowSq cold
 apply acoustic (a:=1) _ _ a.factor.1 (D.low_mod a hp)
   (nd_mod (gS_G z) (D.first.box_cold ..) (D.second.box_cold ..))
 · rw [one_mul,Voice.low,Voice.low,← Hom.energy_eq,b.1.launch,b.2.launch]
   exact a.pair.energy_low ..
 · exact volumeUnit_pos _
 · rw [one_mul,div_self (volumeUnit_pos _).ne']
   exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma low_thick {T' H'} (a': Arrival z L T' H' p k) (le:T ≤ T') :
  PL86 ((z.main.G.res gS.v)) (D.lowSq a hp) (D.lowSq a' hp):=by
 unfold lowSq
 apply acoustic (volumeUnit_pos _) a'.factor.2 a.factor.1 (D.low_mod a hp) (D.low_mod a' hp)
 unfold Voice.low
 rw [← Hom.energy_eq,← Hom.energy_eq]
 exact a.pair.energy_thick a'.pair le
  ((a.pair.settled _).smul _) ((a.pair.settled _).smul _)
end Duo
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes}{S:Scene}{α:Type}
variable {F:Type} [Field F][NumberField F] {G:Setup F S}
 {C:Ctx G.flow}{v:FinEmb F p}
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
 {ν:FinEmb K p}{J:ℤ}{P:WPrism ν J}
open Module Analytic Sharp
omit [IsGalois ℚ K] in
lemma e_rate (P:WPrism ν J) (j:Shift J) :
  P.e j * P.μ = ell p / rho p j.val:=by
 rw [P.e_mul,zpow_neg,mul_comm,div_eq_mul_inv];rfl
variable (v:FinEmb F p)
lemma at_tag (x:Desk G α) {g:Mesh p}{i:g.Tile}{I:Band}
  (node:Node K J) (active:g.At I i node.1.val)
  (E:Frame S) {m}{ι:K →+* F}{f}
  (h:PowerTag ι I m x f) (color:color ν node = v.comp ι) :
  P.overMap _ (P.β node ^ m) ∣ wave (x.world ⟨p,v⟩) E (g.cell i) f:=by
 rw [wave_tag,color]
 exact h ⟨p,v⟩ _ _ active
lemma active_single (x:Desk G α) {g:Mesh p}{I:Band}{m}{ι:K →+* F}
   {f} (tag:PowerTag ι I m x f)
   (E:Frame S) {i:g.Tile} (node:Node K J) (active:g.At I i node.1.val)
   (color:color ν node = v.comp ι)
   {s:ℝ} (hs:0 ≤ s) (small:s*I.b ≤ ell p) :
   Value ((g.scanner P E m s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo f)
     ((m * g.depth P s i:ℕ) * P.μ):=by
 have d:g.depth P s i ≤ P.e node.1:=by
   rw [Mesh.depth,ceilDepth_le,P.e_rate,le_div_iff₀ (rho_pos ..),
     mul_comm (g.cell i).b,mul_assoc,mul_comm (g.cell i).b]
   exact (mul_le_mul_of_nonneg_left active.right.le hs).trans small
 apply solo_box (x:=P.β node ^ m) (y:=P.U ^ g.depth P s i)
 · apply box_le _ (box_right _ _)
   have hp:P.pi ∈ box (P.β node) (P.U ^ P.e node.1):=by
     rw [← P.box_switch (P.beta_dvd_X node)]
     exact box_right _ _
   have b:=box_pow hp (Nat.le_refl (m+1))
   rw [pow_one] at b
   exact box_mono (dvd_refl _) (pow_dvd_pow _ d) b
 · rw [(P.beta_U node).mult_powers,P.mult_beta_U]
 · obtain ⟨a,e⟩:=at_tag (P:=P) v x node active E tag color
   exact ⟨a,0,by rw [mul_zero,add_zero];exact e⟩
omit [IsGalois ℚ K] in
lemma solo_coupon (g:Mesh p) {w:World S p α}{k h}{f:α → 𝓞 K}{r}
   (E:Frame S) (s:Finset g.Tile) (a:g.Tile → ℝ)
   (hval:∀ i ∈ s,Value ((g.scanner P E k h).pane i) w E (g.cell i) (solo f) (a i))
   (gain:r ≤ ∑ i ∈ s,(g.cell i).mu * a i) :
   g.Coupon P w k h (solo f) r:=by
 classical
 refine ⟨E,fun i=>if i ∈ s then a i else 0,fun i=>?_,gain.trans ?_⟩
 · dsimp only;split
   · exact hval _ ‹_›
   · exact solo_zero
 · simp [mul_ite]
variable [PrismAPI][Flow.Laws G.flow][Probing G]
lemma tag_rebate (x:Desk G α) {I:Band} (slim:Slim p I) {m}{ι:K →+* F}
   {f} (tag:PowerTag ι I m x f)
   {s:ℝ} (hs:0 ≤ s) (small:s*I.b ≤ ell p) :
   Local.AddBound x ⟨p,v⟩ m s f (s * (finrank ℚ K * m * ell p - m * I.ell)):=by
 obtain ⟨J,b⟩:=rho_high p I.b
 rw [show s * (finrank ℚ K * m * ell p - m * I.ell) =
   finrank ℚ K * m * (ell p * s) - I.ell * (s * m) by ring]
 apply solo_limit x hs f (v.comp ι) J (2 * (s * m))
 intro g P
 let E:=Classical.ofNonempty (α:=Frame S)
 refine solo_coupon g E (g.active I) (fun i=>(m * g.depth P s i:ℕ) * P.μ) ?_ ?_
 · intro i mem
   have a:=Mesh.lap_at mem
   let node:Node K J:=(⟨_,a.bound b⟩,1)
   exact active_single v x tag E node a (RingHom.ext (fun _=>rfl)) hs small
 · calc
     _ = (I.ell - 2*g.err) * (s*m):=by ring
     _ ≤ (∑ i ∈ g.active I,(g.cell i).ell) * (s*m):=
      mul_le_mul_of_nonneg_right (by linarith [(g.clip_ell slim).2,g.δ_err]) (by positivity)
     _ ≤ _:=by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i _=>?_)
      rw [← mul_assoc,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right (g.weighted_depth P hs i) (by positivity)).trans
       (by apply le_of_eq;ring)
end OAI.NumberTheory.RankCircuits.WPrism
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):=@discharge j b p I w a
private abbrev zx (w:I) (a:Type v):=@dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:=@rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zT (e:Prog.Env G) (F:G→Type v):=Prog.readType G F e
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Grow85
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq85, AlmostLE → Le85, Much → Much85
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
abbrev Scene (E:EC.Env):=(NSA.ProdObj (Tile) ((NSA.ProdObj (Facade E) ((NSA.ProdObj (Registry E) (Radio.Dirt))))))
def hue (c:Scene E):=ifst (isnd c)
def seat (c:Scene E) (i:Ear E):Actor E :=
 satActor (ifst c) (ifst (isnd (isnd c))) (isnd (isnd (isnd c))) i
@[simp] theorem seen_seat (c:Scene E) (i:Ear E):seen (seat c i)=i:=by simp [seat]
@[simp] theorem seat_tile (c:Scene E) (i:Ear E):ifst (seat c i)=ifst c:=by simp [seat]
def watch (c:Scene E) (i:Ear E):Span E :=
 ipair (hue c) (seat c i)
section
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private abbrev ae85 (E:EC.Env):=ad (ad start rack) (job E)
private abbrev pf85 (E:EC.Env):=ProdObj Tile (ProdObj (Registry E) (ProdObj Radio.Dirt (Ear E)))
private def seat85 (E:EC.Env):Arr (pf85 E) (Actor E):=by
 refine (im (ae85 E) _).pick ?_;rintro ⟨⟨_,r⟩,j⟩;exact (Rack.stationSeat r j).toFun
set_option maxHeartbeats 800000 in
private theorem se85 (b:Tile) (ρ:Registry E) (d:Radio.Dirt) (w:Ear E):
  seat85 E (ipair b (ipair ρ (ipair d w)))=satActor b ρ d w:=by
 refine (ask (ad (ad (ad (ad (ae85 E) b) ρ) d) w) _).use ?_;rintro ⟨⟨⟨⟨_,b⟩,ρ⟩,d⟩,w⟩;rfl
private theorem sa85:Legal (@satActor E):=by
 change Legal (fun b ρ d w => satActor (E:=E) b ρ d w)
 simp_rw [← se85]
 exact legal_fun fun _ _ a => plot_fun fun _ s _ b => plot_fun fun _ t _ c =>
  plot_fun fun W u _ d => (legal_ieval_const (seat85 E)).map
   ((legal_ipair.map (((a.reindex s).reindex t).reindex u)).app
    ((legal_ipair.map ((b.reindex t).reindex u)).app ((legal_ipair.map (c.reindex u)).app d)))
end
section
variable {F B R D W A:Obj.{0}}
private abbrev rec85 (b f r d:Obj.{0}):= ProdObj b (ProdObj f (ProdObj r d))
private def look85 (v:B→R→D→W→A) (c:rec85 B F R D) (i:W):ProdObj F A:=
 ipair (ifst (isnd c)) (v (ifst c) (ifst (isnd (isnd c))) (isnd (isnd (isnd c))) i)
private theorem lookLegal85 {v:B→R→D→W→A} (k:Legal v): Legal (look85 (F:=F) v):=by
 refine legal_fun fun _ _ a=>plot_fun fun P m _ i=>?_
 have c:=a.reindex m
 have r:=legal_isnd.map c
 have d:=legal_isnd.map r
 exact (legal_ipair.map (legal_ifst.map r)).app
  ((((k.map (legal_ifst.map c)).app (legal_ifst.map d)).app (legal_isnd.map d)).app i)
end
private theorem watch85 : Legal (@watch E):=
 lookLegal85 (F:=Facade E) (B:=Tile) (R:=Registry E) (D:=Radio.Dirt)
  (W:=Ear E) (A:=Actor E) (sa85 (E:=E))
private theorem avg85 {g:Scale} {I:Obj.{0}} [Testable I] [HFinite I] [Nonempty I]:
  Legal (@ravg g I _ _):=
 (((legal_ravg.app (legal_auto I)).app (fun _ =>plot_proof fun _ =>(inferInstance:Testable I))).app
  (fun _ =>plot_proof fun _ =>(inferInstance:HFinite I))).app (fun _ =>plot_proof fun _ =>(inferInstance:Nonempty I))
set_option maxHeartbeats 550000 in
private theorem flip85 {g:Scale} {F B R D W A:Obj.{0}}
   [Testable F] [HFinite F] [Nonempty F]
   [Testable B] [HFinite B] [Nonempty B]
   [Testable R] [HFinite R] [Nonempty R]
   [Testable D] [HFinite D] [Nonempty D]
   [Testable W] [HFinite W] [Nonempty W]
   [Testable A] [HFinite A] [Nonempty A]
   (v:B→R→D→W→A) (hv:Legal v)
   (havg:∀ h:A→ g.R,Legal h→ ravg h=ravg fun b=>ravg fun r=>ravg fun d=>ravg fun i=>h (v b r d i))
   (f:ProdObj F A→ g.R) (l:Legal f):
   ravg f=ravg fun c=>ravg fun i=>f (look85 v c i):=by
 let h :=fun c:rec85 B F R D =>ravg fun i =>f (look85 v c i)
 have lh : Legal h :=legal_fun fun _ _ c =>avg85.map
   (plot_fun fun _ m _ i =>l.map (((lookLegal85 (F:=F) hv).map (c.reindex m)).app i))
 let k :=fun (u:F) (b:B) =>ravg fun x:ProdObj R D =>
   h (ipair b (ipair u x))
 have lk : Legal k :=legal_fun fun _ _ u =>plot_fun fun _ m _ b =>
   avg85.map (plot_fun fun _ n _ x =>lh.map ((legal_ipair.map (b.reindex n)).app
    ((legal_ipair.map ((u.reindex m).reindex n)).app x)))
 rw [ravg_prod.{0,0} l,ravg_prod.{0,0} lh]
 refine Eq.trans (b:=ravg fun u =>ravg (k u)) ?_ ?_
 · apply congrArg ravg
   funext u
   rw [havg _ (legal_fun fun W _ a =>l.map ((legal_ipair.map (legal_auto u W)).app a))]
   apply congrArg ravg
   funext b
   unfold k
   rw [ravg_prod.{0,0} (f:=fun y:ProdObj R D=>h (ipair b (ipair u y))) (legal_fun fun W _ a =>lh.map ((legal_ipair.map (legal_auto b W)).app
    ((legal_ipair.map (legal_auto u W)).app a)))]
   simp only [h,look85,ifst_ipair,isnd_ipair]
 refine (reval_comm (HDist.measure (HDist.unif F)) (HDist.measure (HDist.unif B)) lk).trans ?_
 apply congrArg ravg
 funext b
 exact (ravg_prod.{0,0} (f:=fun y:ProdObj F (ProdObj R D)=>h (ipair b y)) (legal_fun fun W _ a =>lh.map ((legal_ipair.map (legal_auto b W)).app a))).symm
theorem watch_avg {g:Scale} (f:Span E→ g.R) (l:Legal f) :
  ravg f=ravg fun c=>ravg fun i=>f (watch c i):=by
 exact flip85 (F:=Facade E) (B:=Tile) (R:=Registry E) (D:=Radio.Dirt) (W:=Ear E) (A:=Actor E)
  (@satActor E) sa85 ravg_actor f l
variable {I:NSA.Obj.{0}}
def scene (x:Film E I) (c:Scene E):OnEar E I :=
 opack fun i=>x (watch c i)
section
variable {J U V:Obj.{0}} [Testable V]
private theorem packed85 (v:Arr U I) {w:J→V→U} (h:Legal w) (c:J) (i:V):
  (opack fun x=>v (w c x)) i=v (w c i):=
 opack_apply (f:=fun x:V=>v (w c x)) (legal_fun fun P _ a=>(legal_ieval_const v).map ((h.map (legal_auto c P)).app a)) i
private theorem packedLegal85 (v:Arr U I) {w:J→V→U} (h:Legal w):
  Legal (fun c=>opack fun x=>v (w c x)):=
 legal_fun fun P _ q=>plot_opack (legal_auto _ _) (legal_auto _ _)
  (plot_fun fun _ m _ i=>(legal_ieval_const v).map ((h.map (q.reindex m)).app i))
end
@[simp] theorem scene_eval (x:Film E I) (c i) :
 scene x c i=x (watch c i):=packed85 (w:=@watch E) x watch85 c i
private theorem scene85 (v:Film E I) : Legal (scene v) :=
 packedLegal85 (w:=@watch E) v watch85
namespace Pad
def Sceneplays (p:Pad z I) (X:z.Z.Pt) (x:Scene z.E→z.Z.Pt) :=
 ∃ v,p.showreel v=X ∧ ∀ c,p.dab (scene v c)=x c
namespace Sceneplays
open Arena.Pt
variable {p:Pad z I} {X Y W:z.Z.Pt} {x y w:Scene z.E→z.Z.Pt}
variable (h:p.Sceneplays X x) (k:p.Sceneplays Y y)
include h
theorem legal:Legal x:=by
 obtain ⟨v,_,e⟩:=h
 rw [←funext e]
 exact legal_fun fun _ _ a =>p.legal_dab.map ((scene85 v).map a)
omit h in
private lemma bil85 (a b:Scene z.E→z.Z.Pt) (la:Legal a) (lb:Legal b) :
  Legal (fun i =>(a i).pair (b i)) :=
 legal_fun fun _ _ t =>((legal_pair.map (legal_auto z.Z _)).app (la.map t)).app (lb.map t)
include k
theorem pair:X.pair Y=ravg fun c=>(x c).pair (y c):=by
 obtain ⟨v,rfl,e⟩:=h
 obtain ⟨u,rfl,e'⟩:=k
 rw [pair_show,watch_avg]
 swap
 · exact legal_fun fun _ _ a =>((legal_pair.map (legal_auto z.Z _)).app
    (p.legal_value.map ((legal_ieval_const v).map a))).app
     (p.legal_value.map ((legal_ieval_const u).map a))
 simp only [←e,←e',pair_dab,scene_eval]
theorem tail (a):X.tail Y a^2=ravg fun c=>(x c).tail (y c) a^2:=by
 obtain ⟨v,rfl,e⟩:=h
 obtain ⟨u,rfl,e'⟩:=k
 rw [tail_show,watch_avg]
 swap
 · exact legal_fun fun J _ t =>(Scale.legal_pow 2).map
    ((((legal_tail.map (legal_auto z.Z J)).app
    (p.legal_value.map ((legal_ieval_const v).map t))).app
     (p.legal_value.map ((legal_ieval_const u).map t))).app (legal_auto a J))
 simp only [←e,←e',tail_dab,scene_eval]
theorem d:X.d Y^2=ravg fun c=>(x c).d (y c)^2:=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 rw [d_sq_pair,h.pair h,k.pair k,h.pair k]
 have xx :=bil85 x x lx lx
 have yy :=bil85 y y ly ly
 have xy :=bil85 x y lx ly
 have plus : Legal (fun i =>(x i).pair (x i) + (y i).pair (y i)) :=legal_fun (fun J _ t =>(Scale.legal_add.map (xx.map t)).app (yy.map t))
 have tw : Legal (fun i =>2 * (x i).pair (y i)) :=legal_fun (fun J _ t =>(Scale.legal_mul.map (legal_auto (2:topS.R) J)).app (xy.map t))
 rw [←ravg_add xx yy,←ravg_mul _ xy,←ravg_sub plus tw]
 congr 1
 funext i
 exact (d_sq_pair _ _).symm
set_option maxHeartbeats 740000 in
theorem add (m:p.Sceneplays W w) (e: ∀ c,w c=x c+y c):W=X+Y:=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 have lw:Legal w:=m.legal
 symm
 rw [←d_eq_zero,←sq_eq_zero_iff]
 apply le_antisymm _ (sq_nonneg _)
 rw [d_sq,norm_add_sq,←pair_self,←pair_self,←pair_self]
 apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
  (X.pair_superadd Y W) zero_le_two) _)
 rw [h.pair h,k.pair k,h.pair k,m.pair m,h.pair m,k.pair m]
 have plus {f g:Scene z.E→topS.R} (a:Legal f) (b:Legal g) : Legal (fun i=>f i+g i) :=
  legal_fun fun _ _ t =>(Scale.legal_add.map (a.map t)).app (b.map t)
 have tw {f:Scene z.E→topS.R} (a:Legal f) : Legal (fun i=>2*f i) :=
  legal_fun fun J _ t =>(Scale.legal_mul.map (legal_auto (2:topS.R) J)).app (a.map t)
 have xx:=bil85 x x lx lx
 have yy:=bil85 y y ly ly
 have xy:=bil85 x y lx ly
 have ww:=bil85 w w lw lw
 have xw:=bil85 x w lx lw
 have yw:=bil85 y w ly lw
 rw [←ravg_add xx yy,←ravg_mul _ xy,←ravg_add (plus xx yy) (tw xy),
  ←ravg_add (plus (plus xx yy) (tw xy)) ww,←ravg_add xw yw,←ravg_mul _ (plus xw yw)]
 apply sub_nonpos.mpr
 apply ravg_mono (plus (plus (plus xx yy) (tw xy)) ww) (tw (plus xw yw))
 intro i
 rw [e]
 have a:=(x i).pair_superadd_right (x i) (y i)
 have b:=(y i).pair_superadd_right (x i) (y i)
 rw [pair_comm (y i) (x i)] at b
 rw [pair_self (x i+y i),norm_add_sq,←pair_self,←pair_self]
 linarith only [a,b]
theorem d_trap :
  ∃ c c',(x c).d (y c)≤X.d Y∧X.d Y≤(x c').d (y c'):=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 obtain ⟨c,c',a,b⟩:=ravg_trap (fun c=>(x c).d (y c)^2) (legal_fun fun J _ i =>
  (Scale.legal_pow 2).map (((legal_d.map (legal_auto z.Z J)).app (lx.map i)).app (ly.map i)))
 rw [←h.d k] at a b
 exact ⟨c,c',(sq_le_sq₀ (d_nonneg ..) (d_nonneg ..)).mp a,
  (sq_le_sq₀ (d_nonneg ..) (d_nonneg ..)).mp b⟩
theorem tail_trap (t) :
  ∃ c,X.tail Y t≤(x c).tail (y c) t:=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 obtain ⟨_,c,_,a⟩:=ravg_trap (fun c=>(x c).tail (y c) t^2) (legal_fun fun J _ i =>
  (Scale.legal_pow 2).map ((((legal_tail.map (legal_auto z.Z J)).app (lx.map i)).app (ly.map i)).app (legal_auto t J)))
 rw [←h.tail k] at a
 exact ⟨c,(sq_le_sq₀ (tail_nonneg ..) (tail_nonneg ..)).mp a⟩
theorem pair_trap :
  ∃ c c',(x c).pair (y c)≤X.pair Y∧X.pair Y≤(x c').pair (y c'):=by
 have lx:Legal x:=h.legal
 have ly:Legal y:=k.legal
 rw [h.pair k]
 exact ravg_trap _ (bil85 x y lx ly)
end Sceneplays
end Pad
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
class Smelt (z:Archive) [z.Ukulele] [z.Paver] [z.PaverOK] extends Plate z where
 pot:Pot horn
 glossy:pot.Glossy
def fuse (c:Sheet E) (a:SongChip E):OnEar E (Ramp.Ink E) :=
 (opack fun i=>ipair (c i) (a i))
def glazeChip (E:EC.Env):(NSA.Arr (Chip E) (Ramp.Ink E)) :=
 (opack fun a=>ipair (wash E) a)
def glazeCoat (E:EC.Env):(NSA.Arr (Coat E) (Ramp.Ink E)) :=
 (opack fun c=>ipair c (blank E))
variable {I:NSA.Obj.{0}}
open scoped Ramp.Kilnbits
set_option maxHeartbeats 460000 in
private theorem perm85 (e:HPerm I):Legal (fun i=>e i):=by
 exact legal_fun fun W _ a=>plot_read _ _ _
  (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty W)
   (legal_auto I W)) (legal_auto I W)) (legal_auto e W)) a)
set_option maxHeartbeats 460000 in
private theorem fuse85 (c:Sheet E) (a:SongChip E) (i):fuse c a i=ipair (c i) (a i):=by
 unfold fuse
 exact opack_apply (f:=fun j:Ear E=>ipair (c j) (a j)) (legal_fun fun _ _ h=>
  (legal_ipair.map ((legal_ieval_const c).map h)).app ((legal_ieval_const a).map h)) i
def bend (p:HPerm (Packet E)) (v:OnEar E I):OnEar E I :=
 opack fun i=>v (hitEar p i)
set_option maxHeartbeats 460000 in
@[simp] theorem bend_eval (p:HPerm (Packet E)) (v:OnEar E I) (i) :
  bend p v i=v (hitEar p i):=by
 unfold bend
 exact opack_apply (f:=fun j:Ear E=>v (hitEar p j)) (legal_fun fun _ _ h=>(legal_ieval_const v).map ((perm85 (hitEar p)).map h)) i
namespace Smelt
variable (s:Smelt z)
set_option maxHeartbeats 460000 in
theorem dab_fuse (c a) :
   s.pad.dab (fuse c a)=s.horn.coat c+s.horn.chip a:=by
 rw [s.dab,Horn.voice]
 congr 2
 · apply arr_ext;intro i
   rw [opack_apply (f:=fun j:Ear z.E=>ifst (fuse c a j)) (legal_fun fun _ _ h=>legal_ifst.map ((legal_ieval_const (fuse c a)).map h)),fuse85,ifst_ipair]
 · apply arr_ext;intro i
   rw [opack_apply (f:=fun j:Ear z.E=>isnd (fuse c a j)) (legal_fun fun _ _ h=>legal_isnd.map ((legal_ieval_const (fuse c a)).map h)),fuse85,isnd_ipair]
set_option maxHeartbeats 460000 in
theorem chip (a):s.pad.dab (dress (glazeChip z.E) a)=s.horn.chip a:=by
 rw [show dress (glazeChip z.E) a=fuse (opack fun _=>wash z.E) a by
   apply arr_ext;intro i
   rw [dress_eval,fuse85,glazeChip,opack_apply (f:=fun x:Chip z.E=>ipair (wash z.E) x) (legal_fun fun W _ h=>
    (legal_ipair.map (legal_auto (wash z.E) W)).app h),
    opack_apply (f:=fun _:Ear z.E=>wash z.E) (legal_fun fun W _ _=>legal_auto (wash z.E) W)],
  dab_fuse,s.wiped,Arena.Pt.zero_add_pt]
set_option maxHeartbeats 460000 in
theorem coat (c):s.pad.dab (dress (glazeCoat z.E) c)=s.horn.coat c:=by
 rw [show dress (glazeCoat z.E) c=fuse c (opack fun _=>blank z.E) by
   apply arr_ext;intro i
   rw [dress_eval,fuse85,glazeCoat,opack_apply (f:=fun x:Coat z.E=>ipair x (blank z.E)) (legal_fun fun W _ h=>
    (legal_ipair.map h).app (legal_auto (blank z.E) W)),
    opack_apply (f:=fun _:Ear z.E=>blank z.E) (legal_fun fun W _ _=>legal_auto (blank z.E) W)],
  dab_fuse,s.horn.blank_chip,Arena.Pt.add_zero_pt]
theorem twist (p v) :
  s.pad.dab (bend p v)=s.horn.twist p (s.pad.dab v):=by
 rw [Horn.twist,s.act]
 have act:action z (hitEar p) (s.pad.dab (bend p v))=s.pad.dab v :=
  Spot.act _ _ _ fun i=>by rw [Pad.ear,Pad.ear,bend_eval]
 rw [←act]
 simp
variable {f:(NSA.Arr (I) (Ramp.Ink z.E))}
def char (m:(NSA.Arr (((NSA.Arr (Bin E) (I)))) (I)))
  (v:(NSA.Arr (Bin E) (OnEar E I))):OnEar E I :=
 opack fun i=>m (opack fun g=>v g (hitEar (Bin.recode g) i))
set_option maxHeartbeats 460000 in
private theorem jump85:Legal (fun g:Bin E=>hitEar (Bin.recode g)):=by
 refine legal_fun fun W x g=>?_
 have a:=plot_push Unit (fun _=>Igneous.Rack) (legal_auto Prog.empty W) (legal_auto Igneous.rack W)
 have b:=plot_push _ (fun _=>EC.Job E) a (legal_auto (Igneous.job E) W)
 have r:Legal (@Bin.recode E):=by
  unfold Bin.recode
  exact legal_fun fun P _ u=>plot_read _ _ _ (plot_push _ _ (plot_push _ _
   (plot_push _ _ (legal_auto Prog.empty P) (legal_auto Igneous.rack P)) (legal_auto (Igneous.job E) P)) u)
 have f:Plot (fun i=>Radio.feed (Bin.recode (x i))):=by
  unfold Radio.feed
  exact plot_read _ _ _ (plot_push _ _ b (r.map g))
 unfold hitEar Radio.hear XTR.relay XTR.AEP.hact
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty W)
  (legal_auto (Radio.Button E) W)) (legal_auto Radio.replicas W)) (plot_read _ _ _
  (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty W)
   (legal_auto (Radio.Feedstock E) W)) (legal_auto (Radio.Blob E) W)) (legal_auto aepBatch W)) f)))
set_option maxHeartbeats 460000 in
private theorem at85 (v:Arr (Bin E) (OnEar E I)):
  Legal (fun (g:Bin E) (i:Ear E)=>v g (hitEar (Bin.recode g) i)):=by
 refine legal_fun fun _ _ g=>plot_fun fun W r _ i=>?_
 have h:=g.reindex r
 have u:=legal_auto (Ear E) W
 refine (((legal_ieval.map u).app (legal_auto I W)).app ((legal_ieval_const v).map h)).app ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto Prog.empty W) u) u) (jump85.map h)) i)
set_option maxHeartbeats 460000 in
theorem char_bin (m:Medoid (Bin z.E) s.pad f) (v w:(NSA.Arr (Bin z.E) (OnEar z.E I)))
  {p} (b:Binned p)
  (h: ∀ g g',Bin.recode g'=Bin.recode g*p→v g'=w g) (i) :
  char m.pick w (hitEar p i)=char m.pick v i:=by
 obtain ⟨r,hr⟩:=Bin.reindex b
 have eq (t:(NSA.Arr (Bin z.E) (OnEar z.E I))) j :
    char m.pick t j=m.pick (opack fun g=>t g (hitEar (Bin.recode g) j)):=by
  unfold char
  exact opack_apply (f:=fun i:Ear z.E=>m.pick (opack fun g=>t g (hitEar (Bin.recode g) i))) (legal_fun fun W _ h=>(legal_ieval_const m.pick).map
    (plot_opack (legal_auto (Bin z.E) W) (legal_auto I W)
     (plot_fun fun _ r _ g=>(at85 t|>.map g).app (h.reindex r)))) j
 rw [eq,eq]
 refine (m.perm _ _ r ?_).symm
 intro g
 have key:=h g _ (hr g)
 have op:hitEar (Bin.recode (r g)) i=hitEar (Bin.recode g) (hitEar p i):=by
  rw [hr,hitEar_mul,HPerm.mul_apply]
 have e (t:Arr (Bin z.E) (OnEar z.E I)) (j:Ear z.E):Legal (fun g:Bin z.E=>t g (hitEar (Bin.recode g) j)):=
  legal_fun fun W _ a=>((at85 t).map a).app (legal_auto j W)
 rw [opack_apply (e v i),opack_apply (e w _),key,op]
set_option maxHeartbeats 460000 in
theorem char_dab (m:Medoid (Bin z.E) s.pad f)
  (v:(NSA.Arr (Bin z.E) (OnEar z.E I))) (w)
  (h: ∀ g,s.horn.twist (Bin.recode g) (s.pad.dab (dress f (v g))) =
   s.pad.dab (dress f w)) :
  s.pad.dab (dress f (char m.pick v))=s.pad.dab (dress f w):=by
 let a:=opack fun g=>bend (Bin.recode g) (v g)
 have ha (g:Bin z.E):a g=bend (Bin.recode g) (v g):=by
  unfold a
  exact opack_apply (f:=fun g:Bin z.E=>bend (Bin.recode g) (v g)) (legal_fun fun W _ u=>plot_opack (legal_auto (Ear z.E) W) (legal_auto I W) ((at85 v).map u)) g
 rw [show char m.pick v=opack (fun i=>m.pick (opack fun g=>a g i)) by
    unfold char
    simp only [ha,bend_eval]]
 refine m.constant a w fun g =>?_
 rw [show dress f (a g)=bend (Bin.recode g) (dress f (v g)) by
    apply arr_ext;intro i;rw [dress_eval,ha,bend_eval,bend_eval,dress_eval],twist,h]
end Smelt
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
namespace Still
variable {s:Slot} {X Y:(z.X s).Flag} (x:f.Still s X) (g:s.Good f.m)
private theorem weftClose (h:s.Good f.m) {d norm:z.G.R}
  (eq:norm=d/(z.weft s).volumeUnit) (m:f.m.Mod norm.val) :
  Eq85 (z.G.res f.m.v) (z.weftRate s*d) (z.G.res s.nu*norm):=by
 have mg:=f.photo.1.trans z.ug35
 have live:z.Live s:=z.live (Slot.later35 h.1 f.photo.1)
 have e:Eq85 (z.G.res f.m.v) (z.weftRate s*(z.weft s).volumeUnit) (z.G.res s.nu):=by
  rw [(z.weftOK (Slot.good37 h f.photo.1)).unit_weft]
  apply (C38.same mg).mpr
  exact AlmostEq.trans (Scale.Tiny.mono live.weft_dim (f.photo.1.trans z.gaps_d.1.le))
   (Scale.Tiny.mono (Scale.res_approx ((Slot.nu35 h.1).mono mg)) mg)
 have aux:(z.weft s).volumeUnit*norm=d:=by
  rw [eq,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
 rw [←aux,←mul_assoc]
 exact AlmostEq.mul_right e ((C38.changeG mg).mpr m)
include x
theorem pieced:(z.rad s).Pieced f.m X:=.of_cut x.fits fun t=>(x.soft t).split
theorem weftFits {u} (hs:z.Live s) (sub:u.RadSub s) :
  (z.weaveArc s u X).Fits f.m :=
 (x.arc hs sub.le).fits.map (z.weaver u)
include g
theorem tr:f.Charted s (fun u=>z.G.res u.mu*(z.arcFlags s u X).ntr):=by
 have hs:z.Live s:=z.live (Slot.later35 g.1 f.photo.1)
 refine (Charted.fromMass (z.radMass_tr hs x.pieced)).of_close ?_
 intro u _ h
 have hw:=z.weftOK (s:=u) (Slot.good37 h f.photo.1)
 rw [Flag.ntr_eq,←z.dim_X (z.live (Slot.later35 h.1 f.photo.1)),←hw.unit_X,
  mul_div_cancel₀ _ (volumeUnit_pos _).ne']
 exact AlmostEq.refl _
theorem weave_tr :
  f.Charted s (fun u=>z.G.res u.nu*(z.weaveArc s u X).ntr):=by
 have hs:z.Live s:=z.live (Slot.later35 g.1 f.photo.1)
 have w:s.Warm f.m z.G:=⟨g.1,f.range.trans_le (k.gaps.2.1.le.trans (k.fu37.trans z.ug35))⟩
 refine (Charted.fromMass (z.radMass_weave_tr hs w x.pieced x.fits)).of_close ?_
 intro u sub h
 exact weftClose h (Flag.ntr_eq _) (x.weftFits hs sub).ntr
theorem weave_sq (y:f.Still s Y) :
  f.Charted s (fun u=>z.G.res u.nu*(z.weaveArc s u X).nd (z.weaveArc s u Y)^2):=by
 have hs:z.Live s:=z.live (Slot.later35 g.1 f.photo.1)
 have w:s.Warm f.m z.G:=⟨g.1,f.range.trans_le (k.gaps.2.1.le.trans (k.fu37.trans z.ug35))⟩
 refine (Charted.fromMass
  (z.radMass_weave_d_sq hs w x.pieced y.pieced x.fits y.fits)).of_close ?_
 intro u sub h
 exact weftClose h (Flag.nd_sq _ _) (by
  rw [Scale.R.val_pow,sq]
  have v:=(x.weftFits hs sub).nd (y.weftFits hs sub)
  exact v.mul v)
end Still
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
private theorem close_nd {m G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
  (g:m≤G) (v:V.Spacious m) (x:X.Fits m) (y:Y.Fits m)
  (e: ∀ t,(HX.EqAt (NSA.Scale.eye (m) _) (X.cut t) (Y.cut t))) :
  Eq85 (G.res m.v) (X.nd Y) (0):=by
 have lift {a:G.R}:Eq85 (G.res m.v) a 0↔m.Tiny a.val:=by
  rw [C38.same g,Scale.R.val_zero,Eq85,sub_zero]
  rfl
 have h:Eq85 (G.res m.v) (X.d₁ Y) 0:=by
  rw [Flag.d₁,Flag.over_layer,Flag.over_layer,←Piece.integral_add]
  apply Piece.Layer.left (R:=Eq85 (G.res m.v))
  intro t
  rw [Piece.add_val,Flag.overDensity_val,Flag.overDensity_val,Piece.zero_val]
  change _ = _ ∨ _ ∧ _
  by_cases p:m.Mod t
  · right
    refine ⟨lift.mpr ?_,C38.rise g p⟩
    rw [Scale.R.val_add]
    exact (e t).1.tiny.add (e t).2.tiny
  left
  rw [x.far p,y.far p]
  simp
 apply lift.mpr
 apply (x.tiny_nd_iff y).mpr
 rw [Flag.nd₁_eq,v.2.2,Scale.R.val_div,div_eq_mul_inv]
 exact (lift.mp h).mul_mod (Grow.inv_bounded (not_not.mp v.2.1))
namespace Fund
variable {m:Scale} {Z:k.space.Flag}
structure Spot (r:Aperture) (f:k.Fund m r.p r.w Z) (Y:k.space.Flag)
  (B A:(r.chamber z).Flag):Prop where
 trace:Eq85 (z.G.res m.v) (A.ntr) (Z.ntr)
 base_trace:Eq85 (z.G.res m.v) (B.ntr) (Y.ntr)
 close:Le85 (z.G.res m.v) (A.nd B) (2*Z.nd Y)
 neutral {P}:Prism.Suffix m r P→Eq85 (z.G.res m.v) (A.npair P) (B.npair P)
 owes {s V}:r.Fits z s→V.Fits m→k.Receives s Z V →
  Le85 (z.G.res m.v) (A.over (r.φ z s V)) (f.grant r.a r.b*z.G.res r.w)
variable [Soundness] {Y:k.space.Flag} {y: ∀ s,(z.X s).Flag}
theorem spot {r} (f:k.Fund m r.p r.w Z) (d:k.Backdrop m Y y)
   (a:Solid r z m) (n:r.b≤2*r.a) (h:r.h≤1)
   {s} (hs:s.Good k.f) (fit:r.Fits z s) :
   ∃ A,Spot r f Y (r.φ z s (y s)) A:=by
 obtain ⟨u,V,c⟩:=f.bounce a.ok.shell a.2.2.2.2.2.2 n
 have h0:0≤ r.h:=a.ok.screen.2.2.2.1
 have l:r.Backlit z m u:=c.backlit.crop h0 h
 let A:=r.φ z u V
 let B:=r.φ z s (y s)
 let W:=r.φ z u (y u)
 have g:=f.range
 have yu:(y u).Fits m:=(d.boxes u).fits (show m ≤ m from le_rfl)
 have i:=d.portrait c.good
 have close:Eq85 (z.G.res m.v) (W.nd B) (0) :=
   close_nd (l.2.1.trans z.ug35) (a.spacious l.2.1) (l.fits.φFits yu)
     (fit.φFits ((d.boxes s).fits (show m ≤ m from le_rfl))) (d.compat a c.good hs l.fits fit)
 have mf:=g.le.trans k.gaps.2.1.le
 have fg:=k.fu37.trans z.ug35
 have mg:=mf.trans fg
 have wd {D E:z.G.R} (q:Eq85 (z.G.res k.f.v) D E):Eq85 (z.G.res m.v) D E:=
   (C38.same mg).mpr (Scale.Tiny.mono ((C38.same fg).mp q) mf)
 have small:Much85 (z.G.res m.v) (W.nd B) 1:=by
   change Much85 _ (W.nd B-0) 1 at close
   rwa [sub_zero] at close
 change ∃ A,Spot r f Y B A
 refine ⟨A,?_,?_,?_,?_,?_⟩
 · exact AlmostEq.trans (l.ntr a c.fits) (wd (c.portrait.dist c.good).ntr)
 · have t:Eq85 (z.G.res m.v) W.ntr Y.ntr:=AlmostEq.trans (l.ntr a yu) (wd (i.dist c.good).ntr)
   exact AlmostEq.trans (AlmostEq.symm (Grow.trans_much (Grow.of_abs_le
     (((W.abs_ntr_sub_le_nd₁ B).trans (W.nd₁_le_nd B)).trans (le_abs_self _))) small)) t
 · have t:Le85 (z.G.res m.v) (A.nd W) (V.nd (y u)):=l.nd a c.fits yu
   have b:=AlmostLE.add t (AlmostEq.le close)
   rw [add_zero] at b
   exact AlmostLE.trans (AlmostLE.of_le (A.nd_triangle W B)) (AlmostLE.trans b
     ((C38.pass mg).mpr (B35.weaken mf ((C38.pass fg).mp (c.portrait.nd_le c.good i)))))
 · intro P p
   have eq:Eq85 (z.G.res m.v) (A.npair P) (W.npair P):=by
     rw [A.npair_comm,W.npair_comm]
     exact AlmostEq.trans (l.neutral a c.fits p) (AlmostEq.symm (l.neutral a yu p))
   exact AlmostEq.trans eq (Grow.trans_much (Grow.of_abs_le
     ((W.abs_npair_sub B P).trans (le_abs_self _)))
     (Much.mul_bounded small ((C38.changeG mg).mpr p.1.nnorm)))
 · intro _ _ q v b
   exact c.owes (h:=r.h) ⟨c.solid.ok,a.ok.screen.2.1,le_rfl,h0,h⟩ q v b
end Fund
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Smelt
variable (s:Smelt z)
open scoped Kilnbits
def binder:Medoid (Bin z.E) s.pad (glazeCoat z.E):=Classical.choice (medoid ..)
def rebake:(NSA.Arr (Sheet z.E) (Sheet z.E)) :=
 opack fun c=>char s.binder.pick (opack fun _=>c)
section
variable {I:Obj.{0}}
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {G W T:Obj.{0}}
private def turn85 (a:Arr G (Arr W I)):Arr W (Arr G I):=by
 refine (im (ad (ad (ad (ad start G) W) I) a) _).pick ?_
 rintro ⟨_,a⟩ w g;exact a g w
private theorem turnEval85 (a:Arr G (Arr W I)) (w:W) (g:G):turn85 a w g=a g w:=by
 refine (ask (ad (ad (ad (ad (ad (ad start G) W) I) a) w) g) _).use ?_
 rintro ⟨⟨⟨_,a⟩,w⟩,g⟩;rfl
private theorem turnLegal85:Legal (fun a:Arr G (Arr W I)=>turn85 a):=by
 refine legal_fun fun P _ a=>?_
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ P) a)
private theorem postLegal85 (a:Arr W I):Legal (fun u:Arr G W=>icomp a u):=by
 refine legal_fun fun P _ t=>?_
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ P) t)
set_option maxHeartbeats 430000 in
private theorem mix85 (m:Arr (Arr (Bin E) I) I) (a:Arr T (OnEar E I))
  (b:Arr (Bin E) (Arr T T)) (v:T→Arr (Bin E) (OnEar E I))
  (e:∀ t g,v t g=a (b g t)):IsInternal (fun t=>char m (v t)):=by
 let r:=fun (i:Ear E) (g:Bin E)=>turn85 (icomp a (b g)) (hitEar (Bin.recode g) i)
 have lr:Legal r:=by
  refine legal_fun fun _ _ h=>plot_fun fun P n _ g=>?_
  have u:=legal_auto (Ear E) P
  have f:=turnLegal85.map ((postLegal85 a).map ((legal_ieval_const b).map g))
  refine (((legal_ieval.map u).app (legal_auto (Arr T I) P)).app f).app ?_
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
   (plot_push _ _ (legal_auto Prog.empty P) u) u) (jump85.map g)) (h.reindex n))
 let c:=fun i:Ear E=>icomp m (turn85 (opack (r i)))
 have lc:Legal c:=legal_fun fun P _ i=>(postLegal85 m).map (turnLegal85.map
  (plot_opack (legal_auto (Bin E) P) (legal_auto (Arr T I) P) (lr.map i)))
 refine ⟨turn85 (opack c),funext fun t=>?_⟩
 apply arr_ext;intro i
 let w:=v t
 have l:Legal (fun g:Bin E=>w g (hitEar (Bin.recode g) i)):=
  legal_fun fun P _ g=>((at85 w).map g).app (legal_auto i P)
 have eq:char m w i=m (opack fun g=>w g (hitEar (Bin.recode g) i)):=
  opack_apply (f:=fun j:Ear E=>m (opack fun g=>w g (hitEar (Bin.recode g) j)))
   (legal_fun fun P _ h=>(legal_ieval_const m).map
    (plot_opack (legal_auto (Bin E) P) (legal_auto I P)
     (plot_fun fun _ q _ g=>((at85 w).map g).app (h.reindex q)))) i
 refine eq.trans ?_
 rw [turnEval85,opack_apply lc]
 unfold c
 rw [icomp_apply]
 apply congrArg (fun x:Arr (Bin E) I=>m x)
 apply arr_ext;intro g
 have j:Legal (r i):=legal_fun fun P _ g=>(lr.map (legal_auto i P)).app g
 rw [opack_apply l,turnEval85,opack_apply j]
 unfold r w
 rw [turnEval85,icomp_apply,e]
private theorem fixed85 {J:Obj.{0}} [Testable J] (c:I) (j:J):
  (opack fun _:J=>c) j=c:=
 opack_apply (f:=fun _:J=>c) (legal_fun fun W _ _=>legal_auto c W) j
end
theorem rebake_eval (c) :
  s.rebake c=char s.binder.pick (opack fun _=>c):=by
 unfold rebake
 apply ipack_apply_of_internal
 refine mix85 s.binder.pick (iid (Sheet z.E)) (opack fun _:Bin z.E=>iid (Sheet z.E))
  (fun c=>opack fun _=>c) ?_
 intro t g;rw [fixed85,fixed85,iid_apply,iid_apply]
theorem rebake_bin {p} (b:Binned p) (c i) :
  s.rebake c (hitEar p i)=s.rebake c i:=by
 rw [rebake_eval]
 exact s.char_bin _ _ _ b (fun _ _ _=>by rw [fixed85,fixed85]) i
theorem rebake_coat (c)
  (h: ∀ g,s.horn.twist (Bin.recode g) (s.horn.coat c)=s.horn.coat c) :
  s.horn.coat (s.rebake c)=s.horn.coat c:=by
 rw [rebake_eval,←s.coat,←s.coat c]
 apply char_dab
 intro g
 rw [coat,coat,fixed85,h]
theorem rebake_beacon (b) :
  s.horn.coat (s.rebake (s.pot.beacon b))=s.pot.mt b :=
 s.rebake_coat _ fun g =>
  s.glossy.sings.mt b (Bin.codon_rule g) ((Bin.terse g).mono terse_song)
theorem rebake_mask (m b) :
  s.horn.coat (s.rebake (s.pot.mask m b))=s.pot.shade m b :=
 s.rebake_coat _ fun g =>
  s.glossy.sings.shade m b (fun w=>by
   have eq:=Bin.codon_rule g w
   rw [codon_apply,codon_apply] at eq
   apply (partialCodon_iff ..).mpr
   have a:=congrArg ifst eq
   have d:=congrArg isnd eq
   simp only [ifst_ipair,isnd_ipair] at a d
   exact ⟨a,fun j _=>by rw [d]⟩)
   ((Bin.terse g).mono terse_song)
def nib:Medoid (Bin z.E) s.pad (glazeChip z.E):=Classical.choice (medoid ..)
variable {B C:NSA.Obj.{0}}
abbrev Mix (E:EC.Env):=(NSA.Arr (Strokesheet E) (SongChip E))
def rebus (g:Bin E) (X:(NSA.Arr (Packet E) (B))):(NSA.Arr (Packet E) (B)) :=
 opack fun w=>X ((Bin.recode g)⁻¹ w)
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private def pull85 {D:Obj.{0}} (p:HPerm D) (X:Arr D B):Arr D B:=by
 refine (im (ad (ad (ad (ad start D) B) p) X) _).pick ?_
 rintro ⟨⟨_,p⟩,X⟩ w
 exact X (p.symm w)
private theorem readPull85 {D:Obj.{0}} (p:HPerm D) (X:Arr D B) (w:D):
  pull85 p X w=X (p⁻¹ w):=by
 refine (ask (ad (ad (ad (ad (ad start D) B) p) X) w) _).use ?_
 rintro ⟨⟨⟨_,p⟩,X⟩,w⟩;rfl
private theorem rebus85 (g:Bin E) (X:Arr (Packet E) B):rebus g X=pull85 (Bin.recode g) X:=by
 apply arr_ext;intro w
 rw [readPull85]
 exact opack_apply (f:=fun i:Packet E=>X ((Bin.recode g)⁻¹ i))
  (legal_fun fun _ _ a=>(legal_ieval_const X).map ((perm85 (Bin.recode g)⁻¹).map a)) w
private theorem thin85 {D:Obj.{0}} {p:HPerm D} {X:Arr D B} (hp:Terse p) (hx:ThinArrow X):
  ThinArrow (pull85 p X):=by
 refine ⟨hx.dom,hx.cod,?_⟩
 exact brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty hx.dom) hx.cod) hp) hx.plain)
theorem rebus_terse (g:Bin E) {X:(NSA.Arr (Packet E) (B))} (x:ThinArrow X) :
  ThinArrow (rebus g X):=by
 rw [rebus85]
 exact thin85 (Bin.terse g) x
private theorem retract85 {D:Obj.{0}} (p:HPerm D) (w:D):p⁻¹ (p w)=w:=by
 refine (ask (ad (ad (ad start D) p) w) _).use ?_
 rintro ⟨⟨_,p⟩,w⟩;exact p.symm_apply_apply w
theorem rebus_sends (g:Bin E) (X:(NSA.Arr (Packet E) (B))) :
  Sends (Bin.recode g) X (rebus g X):=by
 intro w t
 rw [rebus85,readPull85,readPull85,retract85,retract85]
def recopy (g:Bin E) (k:Strokesheet E):Strokesheet E :=
 (zv (zu (zu (zu (zu Prog.empty (fun ρ=>Igneous.Rack) Igneous.rack) (fun ρ=>EC.Job E) (Igneous.job E)) (fun ρ=>((Igneous.Rack.Packet ρ.1.2 ρ.2)×(Igneous.Rack.Packet ρ.1.2 ρ.2))→Prop) k) (fun ρ=>{p:Equiv.Perm (Igneous.Rack.Packet ρ.1.1.2 ρ.1.2) // Igneous.Rack.Binned p}) g) (fun ρ=>((Igneous.Rack.Packet ρ.1.1.1.2 ρ.1.1.2)×(Igneous.Rack.Packet ρ.1.1.1.2 ρ.1.1.2))→Prop) (fun ρ=>fun w=>ρ.1.2 ((Equiv.symm ρ.2.1) w.1,(Equiv.symm ρ.2.1) w.2)) (Igneous.Strokesheet E) (zc (fun _=>zx Igneous.rack _ (zs Igneous.Rack) (fun _ h5=>zx (Igneous.job E) _ (zs (EC.Job E)) (fun _ h7=>zd g _ (zt (zp (zp zm h5) h7)) (fun r8 _ h10=>zd k _ (zt (zp (zp zm (zt (zp (zp zm (zt (zp (zp zm (zi h5 r8)) (zi h7 r8)))) (zt (zp (zp zm (zi h5 r8)) (zi h7 r8)))))) (zs Prop))) (fun r11 _ h13=>zb (zf (zp (zp (zp (zp zm (zi (zi h5 r8) r11)) (zi (zi h7 r8) r11)) h13) (zi h10 r11)) (zt (zp (zp zm (zt (zp (zp zm (zt (zp (zp zm (zi (zi h5 r8) r11)) (zi (zi h7 r8) r11)))) (zt (zp (zp zm (zi (zi h5 r8) r11)) (zi (zi h7 r8) r11)))))) (zs Prop)))))))))))
private def copier85 (E:EC.Env):Arr (Bin E) (Arr (Strokesheet E) (Strokesheet E)):=by
 refine (im (ad (ad start rack) (job E)) _).pick ?_
 rintro _ g k w
 exact k (g.1.symm w.1,g.1.symm w.2)
set_option maxHeartbeats 550000 in
private theorem copyEval85 (g:Bin E) (k:Strokesheet E):copier85 E g k=recopy g k:=by
 refine (ask (ad (ad (ad (ad start rack) (job E)) g) k) _).use ?_
 rintro ⟨⟨_,g⟩,k⟩;rfl
private theorem copy85:Legal (fun (k:Strokesheet E) (g:Bin E)=>recopy g k):=by
 refine legal_fun fun _ _ k=>plot_fun fun W t _ g=>?_
 unfold recopy
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty W) (legal_auto Igneous.rack W))
   (legal_auto (Igneous.job E) W)) (k.reindex t)) g)
set_option maxHeartbeats 600000 in
private theorem sheet85 (g:Bin E) (X:Arr (Packet E) B):
  recopy g (strokesheet X)=strokesheet (rebus g X):=by
 rw [rebus85]
 refine (ask (ad (ad (ad (ad (ad start rack) (job E)) B) g) X) _).use ?_
 rintro ⟨⟨_,g⟩,X⟩;rfl
private theorem strokes85 (m:Mix E) (X:Arr (Packet E) B):
  Legal (fun g:Bin E=>m (strokesheet (rebus g X))):=by
 simp_rw [←sheet85]
 exact legal_fun fun W _ h=>(legal_ieval_const m).map
  ((copy85.map (legal_auto (strokesheet X) W)).app h)
set_option maxHeartbeats 720000 in
private theorem action85 (p q:HPerm (Packet E)) (X:Arr (Packet E) B) (Y:Arr (Packet E) C)
  (h:Sends p X Y):
  strokesheet (pull85 (q*p) X)=strokesheet (pull85 q Y):=by
 apply strokesheet_same
 rw [Leaf.hSame_iff,Leaf.hFactors_iff,Leaf.hFactors_iff]
 have e (i j:Packet E):
   pull85 (q*p) X i=pull85 (q*p) X j ↔ pull85 q Y i=pull85 q Y j:=by
  simp only [readPull85,mul_inv_rev,HPerm.mul_apply]
  simpa only [HPerm.apply_inv_self] using (h (p⁻¹ (q⁻¹ i)) (p⁻¹ (q⁻¹ j))).symm
 exact ⟨fun i j=>(e i j).mpr,fun i j=>(e i j).mp⟩
def refill (m:Mix z.E):Mix z.E :=
 opack fun k=>char s.nib.pick (opack fun g=>m (recopy g k))
variable (m:Mix z.E) {X:(NSA.Arr (Packet z.E) (B))} {Y:(NSA.Arr (Packet z.E) (C))}
theorem refill_eval (X:(NSA.Arr (Packet z.E) (B))) :
  s.refill m (strokesheet X) =
   char s.nib.pick (opack fun g=>m (strokesheet (rebus g X))):=by
 unfold refill
 simp_rw [←sheet85]
 apply ipack_apply_of_internal
 refine mix85 s.nib.pick m (copier85 z.E) (fun k=>opack fun g=>m (recopy g k)) ?_
 intro k g
 rw [copyEval85]
 exact opack_apply (f:=fun x:Bin z.E=>m (recopy x k)) (legal_fun fun W _ h=>
  (legal_ieval_const m).map ((copy85.map (legal_auto k W)).app h)) g
theorem refill_bin {p} (b:Binned p) (h:Sends p X Y) (i) :
  s.refill m (strokesheet Y) (hitEar p i) =
   s.refill m (strokesheet X) i:=by
 rw [refill_eval,refill_eval]
 refine s.char_bin _ _ _ b ?_ i
 intro g g' e
 rw [opack_apply (strokes85 m Y),opack_apply (strokes85 m X),rebus85,rebus85,e,action85 p _ X Y h]
theorem refill_chip
  (h: ∀ g,s.horn.twist (Bin.recode g) (s.horn.chip (m (strokesheet (rebus g X)))) =
   s.horn.chip (m (strokesheet X))) :
  s.horn.chip (s.refill m (strokesheet X))=s.horn.chip (m (strokesheet X)):=by
 rw [refill_eval,←s.chip,←s.chip (m _)]
 apply char_dab
 intro g
 rw [chip,chip]
 rw [opack_apply (strokes85 m X),h]
theorem refill_light (x:ThinArrow X) :
  s.horn.chip (s.refill s.pot.light (strokesheet X))=s.pot.ray X :=
 s.refill_chip _ fun g =>
  (s.glossy.sings.rays (rebus_sends g X) ((Bin.terse g).mono terse_song) x (rebus_terse g x)).1
theorem refill_dark (x:ThinArrow X) :
  s.horn.chip (s.refill s.pot.dark (strokesheet X))=s.pot.back X :=
 s.refill_chip _ fun g =>
  (s.glossy.sings.rays (rebus_sends g X) ((Bin.terse g).mono terse_song) x (rebus_terse g x)).2
end Smelt
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
def Held (f:Scene k) (l:Side z):Prop :=
 Much85 (2) (l.y.ntr - l.L.ntr) (z.G.res f.h) ∧
 Much85 (2) ((z.weave l.s l.y).ntr - (z.weave l.s l.L).ntr) (z.G.res f.h)
namespace Pair
private def plain (l:Side z) (u:Slot) :=
 z.G.res u.mu*((l.base u).ntr - (l.vote u).ntr)
private def weft (l:Side z) (u:Slot) :=
 z.G.res u.nu*((z.weave u (l.base u)).ntr - (z.weave u (l.vote u)).ntr)
variable {l r:Side z}
private theorem plainChart (a:f.Face l):f.Charted l.s (plain l) :=
 ((a.base.tr a.good).sub (a.vote.tr a.good)).rewrite fun _=>(mul_sub ..).symm
private theorem weftChart (a:f.Face l):f.Charted l.s (weft l) :=
 ((a.base.weave_tr a.good).sub (a.vote.weave_tr a.good)).rewrite fun _=>(mul_sub ..).symm
private lemma units85 {u:Slot} (g:u.Good f.m):
  ¬z.G.Tiny u.mu ∧ ¬z.G.Tiny u.nu:=by
 have b:=f.photo.1.trans z.ug35
 have i:z.G.Mod u.mu⁻¹:=by
  rw [Slot.mu,mul_inv]
  exact (g.2.1.mul g.2.2).mono b
 have nt:¬z.G.Tiny u.mu:=by
  intro e
  have a:=e.mul_mod i
  rw [mul_inv_cancel₀ u.mu_pos.ne'] at a
  exact a (Grow.refl _)
 refine ⟨nt,fun e=>nt ?_⟩
 have v:z.G.Mod u.b:=B35.down ((B35.twoMod z.G).mul (g.1.1.mono b)) u.b_pos.le u.b_le
 exact Grow.trans_much (Grow.of_abs_le ((abs_of_pos u.mu_pos).le.trans
  (((div_le_iff₀ u.b_pos).mp u.nu_bounds.1).trans (le_abs_self _)))) (e.mul_mod v)
private lemma ratio85 {u:Slot} {l:fixed ℝ} (s:Sized f.ε l u):Grow85 2 u.mu u.nu:=by
 have b:Grow85 2 u.b 1:=Grow.trans (Grow.of_abs_le ((abs_of_pos u.b_pos).le.trans
  (u.b_le.trans (le_abs_self _)))) (by simpa only [one_mul] using B35.twice.mul s.2.1)
 have a:=Grow.mul (show Grow85 2 u.nu u.nu from Grow.refl _) b
 rw [mul_one] at a
 exact Grow.trans (Grow.of_abs_le ((abs_of_pos u.mu_pos).le.trans
  (((div_le_iff₀ u.b_pos).mp u.nu_bounds.1).trans (le_abs_self _)))) a
private lemma factor85 {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c d:K} (ab:Grow85 2 a b) (p:b≠0)
  (h:Much85 2 c d):Much85 2 (a*c) (b*d):=by
 intro g
 have q:=Grow.trans g (ab.mul (Grow.refl c))
 have t:=Grow.mul (show Grow85 2 b⁻¹ b⁻¹ from Grow.refl _) q
 rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ p,one_mul,one_mul] at t
 exact h t
private theorem atCell {u} (h:f.SmallMeans l u) (s:Sized f.ε f.ξ u) :
  Much85 (2) (plain l u) (z.G.res u.nu*z.G.res f.h) ∧
  Much85 (2) (weft l u) (z.G.res u.nu*z.G.res f.h):=by
 have g:=f.photo.good s
 have r:=f.photo.1.trans z.ug35
 have n:=(Slot.nu35 g.1).mono r
 have d:=(units85 (f:=f) g).2
 have q:=((Foam.Matches.of_res z.G _ ((Slot.mu35 g.1).mono r)).iff_grow
  (Foam.Matches.of_res z.G _ n) (Foam.Matches.ofNat _ 2) d).mpr (ratio85 (f:=f) s)
 have p:z.G.res u.nu≠0:=by
  intro eq
  have w:=Scale.res_approx n
  rw [eq,Scale.R.val_zero] at w
  change z.G.Tiny (u.nu-0) at w
  rw [sub_zero] at w
  exact d w
 exact ⟨factor85 q p h.1,factor85 (Grow.refl _) p h.2⟩
private theorem full (a:f.Face l)
  (p:Much85 (2) (plain l l.s) (z.G.res f.ε*z.G.res f.h))
  (w:Much85 (2) (weft l l.s) (z.G.res f.ε*z.G.res f.h)) :
  f.Held l:=by
 have k:=f.photo.1.trans z.ug35
 have e:z.G.Mod f.ε:=Grow.weaken (Much.grow f.photo.2.2.2.2.1)
 have r:Grow85 2 f.ε l.s.mu:=by
  simpa only [mul_one,Slot.mu] using a.size.2.2.1.mul a.size.2.2.2.2.1
 have t:=units85 (f:=f) a.good
 have x:=((Foam.Matches.of_res z.G _ e).iff_grow (Foam.Matches.of_res z.G _ ((Slot.mu35 a.good.1).mono k))
  (Foam.Matches.ofNat _ 2) t.1).mpr r
 have y:=((Foam.Matches.of_res z.G _ e).iff_grow (Foam.Matches.of_res z.G _ ((Slot.nu35 a.good.1).mono k))
  (Foam.Matches.ofNat _ 2) t.2).mpr (r.trans (ratio85 (f:=f) a.size))
 simp only [plain,weft,Side.base,Side.vote,z.arcFlags_self a.live] at p w
 exact ⟨fun h=>p (x.mul h),fun h=>w (y.mul h)⟩
theorem held (p:f.Pair l r):f.Held l∧f.Held r:=by
 obtain ⟨a,b⟩:=p.small (plainChart p.left) (plainChart p.right) fun _ _ c=>by
  obtain ⟨x,y⟩:=c.sizes p.left.size p.right.size
  exact ⟨(atCell (p.means c).1 x).1,c.ratio.nu ▸ (atCell (p.means c).2 y).1⟩
 obtain ⟨u,v⟩:=p.small (weftChart p.left) (weftChart p.right) fun _ _ c=>by
  obtain ⟨x,y⟩:=c.sizes p.left.size p.right.size
  exact ⟨(atCell (p.means c).1 x).2,c.ratio.nu ▸ (atCell (p.means c).2 y).2⟩
 exact ⟨full p.left a u,full p.right b v⟩
end Pair
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
structure Play (f:Scene k) where
 Z:k.space.Flag
 Y:k.space.Flag
 y: ∀ s,(z.X s).Flag
 fund:k.Fund f.m f.p f.w Z
 set:k.Backdrop f.m Y y
 close:Grow85 (2) (Z.nd Y) (z.G.res f.h)
namespace Play
variable (t:f.Play)
structure Presents (e:Side z) (V:(z.X e.s).Flag):Prop where
 base:e.y=t.y e.s
 probe:f.Still e.s V
 portrait:k.Portrait e.s t.Z V
 receives:k.Receives e.s t.Z V
abbrev ρ:=t.Z.nd t.Y
abbrev Δ:=t.Z.ntr - t.Y.ntr
end Play
abbrev vat (f:Scene k) (u:Slot):=aperture f.p f.w u
namespace Play
def cellar (t:f.Play) (u:Slot) (B A:((f.vat u).chamber z).Flag) :
  Cellar ((f.vat u).chamber z) where
 ε:=z.G.res f.ε
 h:=z.G.res f.h
 ν:=z.G.res u.nu
 c:=(f.vat u).capacity z
 ρ:=t.ρ
 Δ:=t.Δ
 η:=z.G.res f.η
 B:=B
 A:=A
 r:=t.fund.grant u.a u.b
structure Equipped (t:f.Play) (u:Slot) (B A:((f.vat u).chamber z).Flag):Prop where
 size:Sized f.ε f.ξ u
 spot:Fund.Spot (f.vat u) t.fund t.Y B A
variable {t:f.Play} {u:Slot}
private lemma leGrow85 {a b:fixed ℝ} (p:0≤a) (h:a≤b):Grow85 2 a b:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (h.trans (le_abs_self _)))
theorem safe (s:Sized f.ε f.ξ u):SafeWidth f.p u f.m f.w:=by
 have E:=f.photo.2.2.2.1
 have p:=mul_pos u.t_pos f.p.log_pos
 have r:Grow85 2 u.t (u.t*f.p.log/2):=by
  have v:=B35.twice.mul B35.twice
  have q:=v.mul (show Grow85 2 (u.t*f.p.log/2) (u.t*f.p.log/2) from Grow.refl _)
  rw [one_mul,one_mul] at q
  refine Grow.trans (leGrow85 u.t_pos.le ?_) q
  linarith only [mul_le_mul_of_nonneg_left f.p.log_bounds.1 u.t_pos.le]
 have d:=Much.trans_grow f.width.2.1 (Grow.trans (Much.grow f.target.2.1) (s.2.2.1.trans r))
 exact ⟨f.width.1,f.width.2.2,by simpa only [abs_of_pos f.width.1,abs_of_pos (div_pos p zero_lt_two)] using d.abs_lt.le⟩
theorem solid (s:Sized f.ε f.ξ u):(f.vat u).Solid z f.m :=
 f.photo.solid s (safe s)
theorem equip [Soundness] {l:Side z} (p:f.Face l) (s:Sized f.ε f.ξ u)
  (sub:u≤l.s) (base:l.y=t.y l.s) :
  ∃ A,t.Equipped u (l.shot (f.vat u) u) A:=by
 have hu:u.Good k.f:=Slot.good37 (f.photo.good s) (f.range.le.trans k.gaps.2.1.le)
 have hl:l.s.Good k.f:=Slot.good37 p.good (f.range.le.trans k.gaps.2.1.le)
 unfold Side.shot Side.base
 rw [base,t.set.restriction hl hu sub]
 have d:(f.vat u).h≤1:=by
  unfold vat
  have q:=f.photo.depth s (safe s)
  have l:=Grow.trans_much q.2.1 f.photo.2.2.2.2.1
  simpa only [abs_one,abs_of_pos q.1] using l.abs_lt.le
 obtain ⟨A,h⟩:=Fund.spot (r:=f.vat u) t.fund t.set (solid s) u.b_le d hu
  (f.photo.low s (safe s))
 exact ⟨A,s,h⟩
private lemma mg85 (f:Scene k):f.m≤z.G:=f.photo.1.trans z.ug35
private lemma em85 (f:Scene k):f.m.Mod f.ε:=Grow.weaken (Much.grow f.photo.2.2.2.2.1)
private lemma hm85 (f:Scene k):f.m.Mod f.h:=Grow.trans (Grow.weaken (Much.grow f.target.2.1)) (em85 f)
private lemma hi85 (f:Scene k):f.m.Mod f.h⁻¹:=by
 have e:f.w≤f.h:=by
  simpa only [abs_of_pos f.width.1,abs_of_pos f.target.1] using f.width.2.1.abs_lt.le
 exact B35.down f.width.2.2 (inv_pos.mpr f.target.1).le (inv_anti₀ f.width.1 e)
private lemma no85 {G:Scale} {x:fixed ℝ} (p:0<x) (q:G.Mod x⁻¹):¬G.Tiny x:=by
 intro e
 have v:=e.mul_mod q
 rw [mul_inv_cancel₀ p.ne'] at v
 exact v (Grow.refl _)
private lemma pos85 {G:Scale} {x:fixed ℝ} (p:0<x) (m:G.Mod x) (s:¬G.Tiny x):0<G.res x:=by
 refine lt_of_le_of_ne (B35.nonneg m p.le) fun h=>s ?_
 have t:=Scale.res_approx m
 rw [←h,Scale.R.val_zero] at t
 change G.Tiny (x-0) at t
 rwa [sub_zero] at t
private lemma n85 {u:Slot} (a:u.Good f.m):f.m.Mod u.nu⁻¹:=by
 have i:f.m.Mod u.mu⁻¹:=by rw [Slot.mu,mul_inv];exact a.2.1.mul a.2.2
 have b:=B35.down ((B35.twoMod f.m).mul a.1.1) u.b_pos.le u.b_le
 refine B35.down (b.mul i) (inv_pos.mpr u.nu_pos).le ?_
 rw [←div_eq_mul_inv,←inv_div]
 exact inv_anti₀ (div_pos u.mu_pos u.b_pos) u.nu_bounds.1
private lemma big85 {x:fixed ℝ} (p:0<x) (a:f.m.Mod x) (b:f.m.Mod x⁻¹):
  Grow85 (z.G.res f.m.v) 1 (z.G.res x):=by
 have t:=B35.resMod (mg85 f) b
 have i:=no85 p (b.mono (mg85 f))
 have y:=D37.positive38 (pos85 p (a.mono (mg85 f)) i)
 rw [Scale.res_inv (a.mono (mg85 f)) i,Scale.R.val_inv] at t
 apply (C38.changeG (mg85 f)).mpr
 rw [Scale.R.val_one]
 have v:=Grow.mul t (show Grow85 f.m.v (z.G.res x).val (z.G.res x).val from Grow.refl _)
 rwa [inv_mul_cancel₀ y.ne',one_mul] at v
private lemma lax85 {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {g x y e:K}
   (d:Grow85 g 1 e) (l:Le85 g x y):Lax e x y:=by
 rcases le_total x y with h|h
 · exact .inl h
 · rw [Le85,max_eq_left (sub_nonneg.mpr h)] at l
   exact .inr (fun q=>l (d.trans q.weaken))
private lemma gap85 (f:Scene k) {u:Slot} {c:fixed ℝ}
  (v:Grow85 2 ((u.nu-c)/u.nu) (f.ξ+f.w/f.ε)):
  Much85 2 ((u.nu-c)*f.ε) (u.nu*f.h):=by
 have e:=f.photo.2.2.2.1
 have p:Much85 2 ((u.nu-c)/u.nu*f.ε) f.h:=by
  apply Grow.trans_much (Grow.mul v (Grow.refl f.ε))
  rw [add_mul,div_mul_cancel₀ _ e.ne',mul_comm f.ξ]
  exact Much.add f.target.2.2 f.width.2.1
 have q:=Pair.factor85 (Grow.refl u.nu) u.nu_pos.ne' p
 rwa [←mul_assoc,mul_div_cancel₀ _ u.nu_pos.ne'] at q
namespace Equipped
variable {B A} (e:t.Equipped u B A)
include e
set_option maxHeartbeats 600000 in
theorem scales:(t.cellar u B A).Scales:=by
 dsimp only [Cellar.Scales,cellar,vat,capacity,ρ]
 have i:=f.photo.capacity e.size (safe e.size)
 dsimp only at i
 have cp:0<(aperture f.p f.w u).h*(aperture f.p f.w u).mass:=by
   rw [(f.photo.mass e.size (safe e.size)).1]
   exact mul_pos (f.photo.depth e.size (safe e.size)).1 (div_pos u.ell_pos f.p.log_pos)
 generalize (aperture f.p f.w u).h*(aperture f.p f.w u).mass=c at i cp ⊢
 have j:=gap85 f (u:=u) (c:=c) i.2.2
 have g:=mg85 f
 have good:=f.photo.good e.size
 have nm:=(Slot.nu35 good.1).mono g
 have cm:=B35.down nm cp.le i.1
 have nm0:=no85 u.nu_pos ((n85 (f:=f) good).mono g)
 have cm0:¬z.G.Tiny c:=fun q=>nm0 (Grow.trans_much i.2.1.weaken q)
 have h0:=no85 f.target.1 ((hi85 f).mono g)
 have E:=f.photo.2.2.2.1
 have e0:=no85 E (f.photo.2.2.2.2.2.1.mono g)
 have ah:=Foam.Matches.of_res z.G _ ((hm85 f).mono g)
 have ae:=Foam.Matches.of_res z.G _ ((em85 f).mono g)
 have an:=Foam.Matches.of_res z.G _ nm
 have d:=(ah.iff_much ae (Foam.Matches.ofNat _ 2) e0).mpr f.target.2.1
 have x:=pos85 u.nu_pos nm nm0
 have y:=pos85 cp cm cm0
 have z':z.G.res c≤z.G.res u.nu:=(Scale.res_le_iff cm nm).mpr (B35.le i.1)
 refine ⟨pos85 f.target.1 ((hm85 f).mono g) h0,pos85 E ((em85 f).mono g) e0,d,x,y,z',?_,?_⟩
 · rw [←Scale.res_sub nm cm]
   refine (((Foam.Matches.of_res z.G _ (nm.sub cm)).mul ae).iff_much (an.mul ah)
    (Foam.Matches.ofNat _ 2) ?_).mpr j
   apply no85 (mul_pos u.nu_pos f.target.1)
   rw [mul_inv]
   exact ((n85 (f:=f) good).mul (hi85 f)).mono g
 have mm:=Grow.weaken f.blur.2 (g:=z.G.v)
 exact ⟨B35.nonneg mm f.blur.1,((Foam.Matches.of_res z.G _ mm).iff_grow
   (Foam.Matches.one _) (Foam.Matches.ofNat _ 2) (fun p=>p (Grow.refl _))).mpr f.blur.2,
   t.Z.nd_nonneg _,t.close⟩
theorem sound:(t.cellar u B A).Sound where
 scales:=e.scales
 unit:=((solid e.size).spacious f.photo.1).2.2
 close:=lax85 (big85 (f:=f) f.target.1 (hm85 f) (hi85 f)) e.spot.close
 trace:=by
  dsimp only [cellar,Δ]
  have u:=AlmostEq.sub e.spot.trace e.spot.base_trace
  exact fun h=>u ((big85 (f:=f) f.target.1 (hm85 f) (hi85 f)).trans h.weaken)
theorem rebate [Soundness] :
  let k':=t.cellar u B A
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (k'.ν*k'.h) (0) (k'.r):=by
 have h:Shell f.p u.a u.b:=(solid e.size).ok.shell
 dsimp only [cellar]
 have g:=f.photo.good e.size
 have b:=(big85 (f:=f) u.nu_pos (Slot.nu35 g.1) (n85 (f:=f) g)).mul
  (big85 (f:=f) f.target.1 (hm85 f) (hi85 f))
 rw [one_mul] at b
 exact lax85 b (t.fund.nonneg h)
theorem fee {v X} (fit:(f.vat u).Fits z v)
  (x:X.Fits f.m) (l:k.Receives v t.Z X) :
  Le85 (z.G.res f.m.v) ((t.cellar u B A).c*A.nowe ((f.vat u).φ z v X) 0) ((t.cellar u B A).r):=by
 have i:=e.spot.owes fit x l
 have j:=A.nowe_eq ((f.vat u).φ z v X) 0
 rw [Flag.owe_zero,eq_div_iff (Obj.volumeUnit_pos _).ne',
   (solid e.size).area f.photo.1] at j
 rw [←j] at i
 change Le85 (z.G.res f.m.v) (_*(z.G.res f.w*(t.cellar u B A).c)) (
    (t.cellar u B A).r*z.G.res f.w) at i
 have g:=mg85 f
 have mw:f.m.Mod f.w:=t.fund.width.2.1
 have q:=no85 f.width.1 (f.width.2.2.mono g)
 have p:=pos85 f.width.1 (mw.mono g) q
 have e:=B35.resMod g f.width.2.2
 rw [Scale.res_inv (mw.mono g) q,Scale.R.val_inv] at e
 have a:Grow85 (z.G.res f.m.v) (z.G.res f.w)⁻¹ 1:=(C38.changeG g).mpr (by
  rw [Scale.R.val_one,Scale.R.val_inv];exact e)
 have b:=AlmostLE.mul_right_nonneg i (inv_pos.mpr p).le a
 rw [mul_comm (z.G.res f.w),←mul_assoc,mul_inv_cancel_right₀ p.ne',mul_inv_cancel_right₀ p.ne'] at b
 rw [mul_comm] at b
 exact b
end Equipped
end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Smelt
variable (s:Smelt z)
def plus:(NSA.Arr (Strokesheet z.E) (OnEar z.E (Ramp.Ink z.E))) :=
 opack fun k=>dress (glazeChip z.E) (s.refill s.pot.light k)
def minus:(NSA.Arr (Strokesheet z.E) (OnEar z.E (Ramp.Ink z.E))) :=
 opack fun k=>dress (glazeChip z.E) (s.refill s.pot.dark k)
def land:(NSA.Arr (Tile) (OnEar z.E (Ramp.Ink z.E))) :=
 opack fun b=>dress (glazeCoat z.E) (s.rebake (s.pot.beacon b))
def veil:(NSA.Arr (IPred Bit) ((NSA.Arr (Tile) (OnEar z.E (Ramp.Ink z.E))))) :=
 opack fun m=>opack fun b=>dress (glazeCoat z.E) (s.rebake (s.pot.mask m b))
def spark:(NSA.Arr (Tile) (OnEar z.E (Ramp.Ink z.E))) :=
 opack fun b=>fuse (s.rebake (s.pot.beacon b))
  (s.refill s.pot.light (strokesheet (letterbook z.E)))
section
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {D I J:Obj.{0}}
private def post85 (f:Arr I J) (D:Obj.{0}):Arr (Arr D I) (Arr D J):=by
 refine (im (ad (ad (ad (ad start D) I) J) f) _).pick ?_
 rintro ⟨_,f⟩ v;exact f ∘ v
private theorem postInt85 (f:Arr I J):IsInternal (fun v:Arr D I=>icomp f v):=by
 refine ⟨post85 f D,funext fun v=>?_⟩
 refine (ask (ad (ad (ad (ad (ad start D) I) J) f) v) _).use ?_
 rintro ⟨⟨_,f⟩,v⟩;rfl
end
theorem plus_eq (k):s.plus k=dress (glazeChip z.E) (s.refill s.pot.light k):=by
 unfold plus
 exact ipack_apply_of_internal ((postInt85 _).comp (isInternal_arr _)) _
theorem minus_eq (k):s.minus k=dress (glazeChip z.E) (s.refill s.pot.dark k):=by
 unfold minus
 exact ipack_apply_of_internal ((postInt85 _).comp (isInternal_arr _)) _
theorem land_eq (b):s.land b=dress (glazeCoat z.E) (s.rebake (s.pot.beacon b)):=by
 unfold land
 exact ipack_apply_of_internal ((postInt85 _).comp ((isInternal_arr _).comp (isInternal_arr _))) _
theorem veil_eq (m b):s.veil m b=dress (glazeCoat z.E) (s.rebake (s.pot.mask m b)):=by
 unfold veil
 have h:IsInternal (fun v:Sheet z.E=>dress (glazeCoat z.E) (s.rebake v)):=
  (postInt85 _).comp (isInternal_arr _)
 obtain ⟨a,e⟩:=id h
 have k (u:IPred Bit):
   (opack fun t:Tile=>dress (glazeCoat z.E) (s.rebake (s.pot.mask u t)))=icomp a (s.pot.mask u):=by
  apply arr_ext;intro t
  rw [opack,ipack_apply_of_internal (h.comp (isInternal_arr (s.pot.mask u))),icomp_apply]
  exact congrFun e _
 simp_rw [k]
 rw [opack,ipack_apply_of_internal ((postInt85 a).comp (isInternal_arr s.pot.mask)),icomp_apply]
 exact (congrFun e _).symm
theorem spark_eq (b):s.spark b=fuse (s.rebake (s.pot.beacon b))
  (s.refill s.pot.light (strokesheet (letterbook z.E))):=by
 unfold spark
 apply opack_apply
 let a:=s.refill s.pot.light (strokesheet (letterbook z.E))
 refine legal_fun fun P _ t=>plot_opack (legal_auto (Ear z.E) P) (legal_auto (Ramp.Ink z.E) P)
  (plot_fun fun W r _ i=>?_)
 have k:=(legal_ieval_const s.rebake).map ((legal_ieval_const s.pot.beacon).map (t.reindex r))
 have e:=(((legal_ieval.map (legal_auto (Ear z.E) W)).app (legal_auto (Coat z.E) W)).app k).app i
 exact (legal_ipair.map e).app ((legal_ieval_const a).map i)
theorem fuse_eval (c:Sheet E) (a:SongChip E) (i) :
 fuse c a i=ipair (c i) (a i):=fuse85 c a i
end Smelt
namespace Relay
variable [s:Smelt z]
open Smelt
open NSA.Transfer.Prog in
private theorem filmLegal85 {I:Obj.{0}}:Legal (@printFilm E I):=by
 refine legal_fun fun W _ x=>?_
 unfold printFilm icomp
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ W) x) (legal_auto _ W))
scoped instance printer:z.Printer where
 pigmentType:=Ramp.Ink z.E
 value:=s.pad.value
 legal_value:=s.pad.legal_value
 plant x:=s.pad.showreel (printFilm x)
 legal_plant:=legal_fun fun _ _ x=>s.pad.legal_showreel.map (filmLegal85.map x)
 d_plant:=s.d_print
 box_plant _:=s.show_box _
 light:=s.plus
 dark:=s.minus
 beacon:=s.land
 mask:=s.veil
 ignition:=s.spark
 light_eq b h i:=by
  rw [plus_eq,plus_eq,dress_eval,dress_eval,s.refill_bin _ b h]
 dark_eq b h i:=by
  rw [minus_eq,minus_eq,dress_eval,dress_eval,s.refill_bin _ b h]
 beacon_eq b t i:=by
  rw [land_eq,dress_eval,dress_eval,s.rebake_bin b]
 mask_eq b m t i:=by
  rw [veil_eq,dress_eval,dress_eval,s.rebake_bin b]
 ignition_eq b h t i:=by
  rw [spark_eq,fuse_eval,fuse_eval,s.rebake_bin b,s.refill_bin _ b h]
theorem pigment (u):z.pigment u=s.pad.value u:=rfl
theorem print (x):z.enact x=s.pad.showreel (printFilm x):=rfl
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
namespace Play
def movement (t:f.Play) (l:Side z) (V:(z.X l.s).Flag) (v:Slot) :=
 gain t.Δ l.ρ (z.weave v (l.base v)) (z.weave v (z.arcFlags l.s v V))
  (z.weave v (l.vote v))
def leg (t:f.Play) (l:Side z) (V:(z.X l.s).Flag) (p:z.G.R) (v:Slot) :=
 z.G.res v.nu*(p/(4*l.ρ)*t.movement l V v+2*p*z.G.res f.η*t.ρ)
theorem legal_movement (t:f.Play) (l:Side z) (V) :
  Legal (t.movement l V):=by
 refine legal_fun fun J v h=>?_
 have a:=(z.legal_arcFlags.map (legal_auto l.s J)).app h
 have b:=z.legal_weave.map h
 exact (((((legal_gain.map (z.legal_weft.map h)).app (legal_auto t.Δ J)).app (legal_auto l.ρ J)).app
  (b.app (a.app (legal_auto l.y J)))).app (b.app (a.app (legal_auto V J)))).app
   (b.app (a.app (legal_auto l.L J)))
private lemma bridge85 {G:Scale} {x:fixed ℝ} (p:0<x) (m:G.Mod x) (i:G.Mod x⁻¹) :
  Grow 2 (G.res x).val x∧Grow 2 x (G.res x).val:=by
 have w:=Much.abs_lt ((Scale.Tiny.mul_mod (Scale.res_approx m) (B35.twoMod G)).mul_mod i)
 rw [abs_one,abs_mul,abs_inv,abs_of_pos p,←div_eq_mul_inv,div_lt_iff₀ p,one_mul] at w
 obtain ⟨l,r⟩:=abs_lt.mp w
 have q:=D37.lo (B35.nonneg m p.le)
 have u (z:fixed ℝ):Grow 2 (2*z) z:=by simpa only [one_mul] using B35.twice.mul (Grow.refl z)
 exact ⟨(leGrow85 q (show (G.res x).val≤2*x by linarith only [l,p])).trans (u x),
  (leGrow85 p.le (show x≤2*(G.res x).val by linarith only [r])).trans (u _)⟩
private lemma fast85 (f:Scene k):Grow f.q (z.G.res f.ε).val (z.G.res f.h).val:=
 Grow.trans (bridge85 f.photo.2.2.2.1 ((em85 f).mono (mg85 f)) (f.photo.2.2.2.2.2.1.mono (mg85 f))).1.weaken
  (Grow.trans f.speed.2 (bridge85 f.target.1 ((hm85 f).mono (mg85 f)) ((hi85 f).mono (mg85 f))).2.weaken)
private lemma pay85 {q b c x:fixed ℝ} (p:0<b) (t:Grow q b c) (e:Much85 q (x/b) 1):Much85 2 x c:=by
 intro h
 have j:=(t.trans h.weaken).mul (Grow.refl b⁻¹)
 rw [mul_inv_cancel₀ p.ne',←div_eq_mul_inv] at j
 exact e j
private lemma d85 {l:Side z} (a:f.Face l):f.m.Mod l.d ∧ f.m.Mod l.d⁻¹:=by
 refine ⟨a.radius.2.1.weaken.trans (em85 f),?_⟩
 have j:=Grow.mul a.radius.2.2 (Grow.refl (f.ε⁻¹*l.d⁻¹))
 rw [←mul_assoc,mul_inv_cancel₀ f.photo.2.2.2.1.ne',one_mul,mul_left_comm l.d,
  mul_inv_cancel₀ a.radius.1.ne',mul_one] at j
 exact j.weaken.trans f.photo.2.2.2.2.2.1
private lemma rad85 {t:f.Play} {u B A} {l:Side z} (a:f.Face l):
   (t.cellar u B A).Radius l.ρ:=by
 obtain ⟨m,i⟩:=d85 a
 have g:=mg85 f
 have n:=no85 a.radius.1 (i.mono g)
 have d:=Foam.Matches.of_res _ _ (m.mono g)
 have e:=Foam.Matches.of_res _ _ ((em85 f).mono g)
 refine ⟨pos85 a.radius.1 (m.mono g) n,?_,?_⟩
 · exact (d.iff_grow e (Foam.Matches.ofNat _ 2) (no85 f.photo.2.2.2.1
    (f.photo.2.2.2.2.2.1.mono g))).mpr a.radius.2.1
 exact (e.iff_grow d (Foam.Matches.ofNat _ 2) n).mpr a.radius.2.2
private lemma epsPos85 (f:Scene k):0<z.G.res f.ε:=
 pos85 f.photo.2.2.2.1 ((em85 f).mono (mg85 f)) (no85 f.photo.2.2.2.1
  (f.photo.2.2.2.2.2.1.mono (mg85 f)))
private lemma epsH85 (f:Scene k):Grow85 (z.G.res f.m.v) 1 (z.G.res f.ε*z.G.res f.h):=by
 have a:=(big85 (f:=f) f.photo.2.2.2.1 (em85 f) f.photo.2.2.2.2.2.1).mul
  (big85 (f:=f) f.target.1 (hm85 f) (hi85 f))
 rwa [one_mul] at a
private lemma bary85 {x:z.G.R} {d:fixed ℝ} (dm:z.G.Mod d)
   (h:Le85 f.q (x/z.G.res f.ε).val (d/f.ε)):Lax (z.G.res f.ε) x (z.G.res d):=by
 have m:=(em85 f).mono (mg85 f)
 have i:=f.photo.2.2.2.2.2.1.mono (mg85 f)
 have r:z.G.Mod (d/f.ε):=by rw [div_eq_mul_inv];exact dm.mul i
 have e:=Scale.res_approx r
 rw [Scale.res_div dm m (no85 f.photo.2.2.2.1 i)] at e
 have w:Le85 2 (x/z.G.res f.ε).val (d/f.ε):=fun q=>h q.weaken
 have j:Eq85 2 (d/f.ε) (z.G.res d/z.G.res f.ε).val:=fun q=>e q.weaken
 have b:=AlmostLE.trans w (AlmostEq.le j)
 rcases le_total x (z.G.res d) with a|a
 · exact .inl a
 · right
   have v:=D37.positive38 (epsPos85 f)
   change Much85 (2:fixed ℝ) (max ((x/z.G.res f.ε).val-(z.G.res d/z.G.res f.ε).val) 0) 1 at b
   rw [←Scale.R.val_sub,←sub_div,Scale.R.val_div,
    max_eq_left (div_nonneg (D37.lo (sub_nonneg.mpr a)) v.le)] at b
   change Much85 (2:fixed ℝ) (x-z.G.res d).val (z.G.res f.ε).val
   exact pay85 v (Grow.refl _) b
namespace Equipped
variable {t:f.Play} {u B A} (e:t.Equipped u B A)
include e
theorem owes {v X Y} (fit:(f.vat u).Fits z v) (good:v.Good f.m) (vol:v.nu=u.nu)
  (x:f.Still v X) (y:f.Still v Y) (l:k.Receives v t.Z X)
  {C} (j:Much85 (2) (((f.vat u).φ z v Y).nowe C 0) (z.G.res f.h))
  {q:z.G.R} (p:f.m.Mod q.val) :
  let a:=t.cellar u B A
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (a.ν*a.h) (a.c*A.nowe C q) (a.ν*(z.weave v X).nowe (z.weave v Y) q+a.r):=by
 intro a
 have F:=e.fee fit x.fits l
 have G:=fit.fee_bound (solid e.size) f.photo.1 good x.fits y.fits x.soft y.soft p
 rw [vol] at G
 let D:=(f.vat u).φ z v X
 let E:=(f.vat u).φ z v Y
 change Le85 (_) (a.c*D.nowe E q) (a.ν*_) at G
 change Le85 (_) (a.c*A.nowe D 0) (a.r) at F
 change Much85 (2) (E.nowe C 0) (a.h) at j
 have h:a.Scales:=e.scales
 have m:Grow85 (z.G.res f.m.v) (1) (a.ν*a.h):=by
  dsimp only [a,cellar]
  have k:=f.photo.good e.size
  have d:=(big85 (f:=f) u.nu_pos (Slot.nu35 k.1) (n85 (f:=f) k)).mul
    (big85 (f:=f) f.target.1 (hm85 f) (hi85 f))
  rwa [one_mul] at d
 have i:=mul_le_mul_of_nonneg_left (A.nowe_lipschitz_one_side C D E q) h.2.2.2.2.1.le
 rw [mul_add,mul_add] at i
 have zc:Grow85 2 a.c a.ν:=Grow.of_abs_le ((abs_of_pos h.2.2.2.2.1).le.trans
  (h.2.2.2.2.2.1.trans (le_abs_self _)))
 have z0:Lax (a.ν*a.h) (a.c*E.nowe C 0) 0:=
  Or.inr (by rw [sub_zero]; exact Pair.factor85 zc h.2.2.2.1.ne' j)
 have q0:=(lax85 m G).add ((lax85 m F).add z0)
 rw [add_zero] at q0
 exact Lax.trans (Lax.of_le i) q0
set_option maxHeartbeats 600000 in
theorem win {l:Side z} {V} (face:f.Face l) (play:t.Presents l V)
   {v} (fit:(f.vat u).Fits z v) (sub:v≤l.s) (size:Sized f.ε f.ξ v) (vol:v.nu=u.nu)
   {C} (test:l.Test f.q f.ε (f.vat u) v B C) :
   (t.cellar u B A).Win C l.ρ (t.movement l V v):=by
 have h:=face.read size sub (by rfl) test
 unfold movement
 change Cellar.Win _ _ _ (gain (t.cellar u B A).Δ _ _ _ _)
 apply Cellar.Run.win e.sound
 refine ⟨?_,(z.weftOK (Slot.good37 (f.photo.good size) f.photo.1)).unit_weft,
   h.bound,h.trace_h,h.trace_C,h.power,h.left,h.right,?_⟩
 · exact rad85 (t:=t) (u:=u) (B:=B) (A:=A) face
 · intro s lo hi
   have p:f.m.Mod s.val:=by
     unfold Side.ρ at lo hi
     have d:=B35.resMod (mg85 f) (d85 face).1
     rcases le_total 0 s.val with a|a
     · exact d.of_between a (Scale.R.val_le.mpr hi)
     · have low:=Scale.R.val_le.mpr lo
       rw [Scale.R.val_neg] at low
       have b:=d.of_between (neg_nonneg.mpr a) (by simpa only [neg_neg] using neg_le_neg low)
       simpa only [neg_neg] using b.neg
   exact e.owes fit (f.photo.good size) vol
     (play.probe.arc face.live sub) (face.vote.arc face.live sub)
     (play.receives.arc face.live sub) h.cast p
theorem coupe {l r:Side z} (pair:f.Pair l r)
   {v C E P} (test:Tests l r f.q f.ε f.η (f.vat u) u v B C E P)
   (p:Suffix f.m (f.vat u) P) :
   (t.cellar u B A).Coupe C E P l.ρ r.ρ (mix l r):=by
 have i:=pair.left.radius
 have j:=pair.right.radius
 have s:=add_pos i.1 j.1
 have g:=mg85 f
 have ml:=(d85 pair.left).1.mono g
 have mr:=(d85 pair.right).1.mono g
 have em:=(em85 f).mono g
 have α:z.G.Mod f.η:=Grow.weaken f.blur.2
 refine ⟨(div_pos i.1 s).le,(div_le_one s).mpr (le_add_of_nonneg_right j.1.le),?_,?_,?_,?_⟩
 · unfold mix Side.ρ
   have v:z.G.Mod (l.d+r.d)⁻¹:=B35.down ((d85 pair.left).2.mono g) (inv_pos.mpr s).le
     (inv_anti₀ i.1 (le_add_of_nonneg_right j.1.le))
   rw [Scale.res_div ml (ml.add mr) (no85 s v),Scale.res_add ml mr]
 · have b:=test.2.2.1
   rw [Eq85,sub_zero,Scale.R.val_div,Scale.R.val_pow] at b
   have h:=(Grow.refl (g:=f.q) (z.G.res f.ε).val).mul (fast85 f)
   rw [←sq] at h
   dsimp only [cellar]
   change Much85 (2:fixed ℝ) (gap B C E (mix l r)).val (z.G.res f.ε*z.G.res f.h).val
   rw [Scale.R.val_mul]
   exact pay85 (sq_pos_of_pos (D37.positive38 (epsPos85 f))) h b
 · dsimp only [cellar,Side.ρ]
   have mn:z.G.Mod (min l.d r.d):=B35.down ml (le_min i.1.le j.1.le) (min_le_left ..)
   rw [←Scale.res_min ml mr,←Scale.res_mul α mn]
   exact bary85 (f:=f) (α.mul mn) test.2.2.2
 · exact fun q=>e.spot.neutral p ((epsH85 f).trans q.weaken)
end Equipped
theorem flute [Soundness] {t:f.Play} {l r:Side z} {X Y}
  (pair:f.Pair l r) (x:t.Presents l X) (y:t.Presents r Y)
  {p:z.G.R} (nn:0≤p) (le:p≤1/4) {u v}
  (c:Cell f.ξ l.s r.s u v) :
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res u.nu*z.G.res f.h) (0) (
    t.leg l X p u+t.leg r Y p v+t.fund.grant u.a u.b):=by
 obtain ⟨L,R⟩:=c.sizes pair.left.size pair.right.size
 obtain ⟨_,e⟩:=equip pair.left L c.left.le x.base
 obtain ⟨_,d,s⟩:=pair.diag
 have test:=d u v c
 obtain ⟨lf,rf⟩:=f.photo.fits L (safe L) R (c.bond pair.bond)
 have vol:=c.2.2.2.2.nu
 rw [leg,leg,vol]
 have answer:=Cellar.Coupe.toast e.sound e.rebate nn le
  (e.win pair.left x lf c.left.le L rfl test.1)
  (e.win pair.right y rf c.right.le R vol test.2.1)
  (e.coupe pair test (s u v c))
 exact answer
end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
open Eng
variable {I:Type}
structure Stage (f:Scene k) (Q:Board z (I×Bool))
  (y: ∀ s,(z.X s).Flag) (L:Q.Flags) (Y:k.space.Flag):Prop where
 flash:k.Flash f.m f.p f.ε f.ξ f.η Q y L
 center:k.Backdrop f.m Y y
 diag (i):Illuminated f.p f.m (side Q y L (i,true)) (side Q y L (i,false))
  f.q f.ε f.ξ f.η f.w
namespace Stage
variable {Q:Board z (I×Bool)} {y: ∀ s,(z.X s).Flag} {L:Q.Flags}
 {Y:k.space.Flag} (h:f.Stage Q y L Y)
include h
theorem size (i):Sized f.ε 1 (Q.s i):=by
 have a:=h.flash.fair
 exact ⟨(a.freq i).2,(a.freq i).1,(a.thickness i).2,(a.thickness i).1,a.broad i,
  Play.leGrow85 (Q.s i).ell_pos.le (Q.s i).ell_lt.le⟩
theorem good (i):(Q.s i).Good k.f:=Slot.good37 (f.photo.parent (h.size i)) (f.range.le.trans k.gaps.2.1.le)
variable [Soundness]
theorem still {i V X} (p:k.Portrait (Q.s i) X V) (x:V.Fits f.m) :
   f.Still (Q.s i) V :=
 ⟨x,fun t=>(p.cut t).paid.stable (h.good i)⟩
theorem face (i):f.Face (side Q y L i) :=
 let r:=h.flash.fair.radius i
 let n:=h.flash.nudge i
 let b:=h.center.boxes (Q.s i)
 ⟨h.size i,r,n,h.still (h.center.portrait (h.good i)) (b.fits (show f.m ≤ f.m from le_rfl)),
   (n.box b).fits ((show f.m.Mod f.m.v from Scale.le_def.mp le_rfl).add (Grow.trans r.2.1.weaken (Play.em85 f))),h.flash.stable i⟩
theorem pair (i):f.Pair (side Q y L (i,true)) (side Q y L (i,false)) :=
 ⟨h.face _,h.face _,h.flash.bonds i,h.diag i⟩
theorem held (i):f.Held (side Q y L i):=by
 rcases i with ⟨i,_|_⟩
 · exact (h.pair i).held.2
 · exact (h.pair i).held.1
theorem ideal:Q.Ideal f.ε (fun i=>y (Q.s i)) L:=by
 refine ⟨h.flash.nudge,fun i =>?_,fun i =>?_⟩
 · have t:= (h.held i).1
   apply Grow.trans_much (Grow.of_abs_le (abs_sub_comm _ _).le)
   have g:Much85 2 ((y (Q.s i)).ntr - (L i).ntr).val f.h:=
    ((Foam.Matches.of_val z.G _).iff_much (Foam.Matches.of_res z.G _ ((Play.hm85 f).mono (Play.mg85 f)))
     (Foam.Matches.ofNat _ 2) (Play.no85 f.target.1 ((Play.hi85 f).mono (Play.mg85 f)))).mp t
   rw [Scale.R.val_sub] at g
   exact Much.trans_grow g (Much.grow f.target.2.1)
 · have t:=(h.held i).2
   apply Grow.trans_much (Grow.of_abs_le (abs_sub_comm _ _).le)
   have g:Much85 2 ((z.weave (Q.s i) (y (Q.s i))).ntr - (z.weave (Q.s i) (L i)).ntr).val f.h:=
    ((Foam.Matches.of_val z.G _).iff_much (Foam.Matches.of_res z.G _ ((Play.hm85 f).mono (Play.mg85 f)))
     (Foam.Matches.ofNat _ 2) (Play.no85 f.target.1 ((Play.hi85 f).mono (Play.mg85 f)))).mp t
   rw [Scale.R.val_sub] at g
   exact Much.trans_grow g (Much.grow f.target.2.1)
end Stage
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
variable {B:NSA.Obj.{0}} {X:(NSA.Arr (Packet z.E) (B))}
theorem ray_dab (x:ThinArrow X) :
  s.pad.dab (z.penRay X)=s.pot.ray X:=by
 change s.pad.dab (s.plus _)=_
 rw [s.plus_eq,s.chip,s.refill_light x]
theorem back_dab (x:ThinArrow X) :
  s.pad.dab (z.penBack X)=s.pot.back X:=by
 change s.pad.dab (s.minus _)=_
 rw [s.minus_eq,s.chip,s.refill_dark x]
theorem mt_dab (t) :
  s.pad.dab (z.penMT t)=s.pot.mt t:=by
 change s.pad.dab (s.land _)=_
 rw [s.land_eq,s.coat,s.rebake_beacon]
theorem shade_dab (m t) :
  s.pad.dab (z.penShadow m t)=s.pot.shade m t:=by
 change s.pad.dab (s.veil _ _)=_
 rw [s.veil_eq,s.coat,s.rebake_mask]
section
open NSA.Pin21 hiding ask im ad
open NSA.Pin25 NSA.Transfer.Prog
private def letters85 (E:EC.Env):Arr (Packet E) (Letters E):=by
 refine (im (ad (ad start rack) (job E)) _).pick ?_
 rintro _ p;exact p.2.2.1
private theorem book85 (E:EC.Env):ThinArrow (letterbook E):=by
 have h:letterbook E=letters85 E:=by
   apply arr_ext;intro p;rw [letterbook_apply]
   refine (ask (ad (ad (ad start rack) (job E)) p) _).use ?_
   rintro ⟨_,p⟩;rfl
 rw [h]
 constructor
 · exact brief_readType _ _ _ (brief_push _ _ _ _ _
    (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E))
 · exact brief_readType _ _ _ (brief_push _ _ _ _ _
    (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E))
 · exact brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _
    (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E))
end
theorem seed_dab (t) :
  s.pad.dab (z.penSeed t)=s.pot.seed t:=by
 change s.pad.dab (s.spark _)=_
 rw [s.spark_eq,s.dab_fuse,s.rebake_beacon,s.refill_light (book85 z.E)]
 rfl
theorem enact_dab (v:z.Cast) (q:OnEar z.E z.Ink) (h: ∀ a,v a=q (seen a)) :
  z.enact v=s.pad.dab q:=by
 have eq:printFilm v=stageFilm q :=
  arr_ext fun i=>by rw [print_eval,h,stageFilm_eval];rfl
 rw [print,←s.pad.reel,eq]
theorem ray_pot (x:ThinArrow X):z.ray X=s.pot.ray X :=
 (enact_dab _ _ (z.rayCast_apply X)).trans (ray_dab x)
theorem back_pot (x:ThinArrow X):z.back X=s.pot.back X :=
 (enact_dab _ _ (z.backCast_apply X)).trans (back_dab x)
theorem scene_print (v:z.Cast) (c i) :
  scene (printFilm v) c i=v (seat c i):=by
 rw [scene_eval,print_eval,watch]
 simp
theorem scene_cast (v:z.Cast) (q:Tile→OnEar z.E z.Ink)
  (h: ∀ a,v a=q (ifst a) (seen a)) (c) :
  scene (printFilm v) c=q (ifst c) :=
 arr_ext fun i=>by rw [scene_print,h,seat_tile,seen_seat]
theorem plays_cast (v:z.Cast) (q:Tile→OnEar z.E z.Ink)
   (h: ∀ a,v a=q (ifst a) (seen a))
   (t:Tile→z.Z.Pt) (k: ∀ b,s.pad.dab (q b)=t b) :
   s.pad.Sceneplays (z.enact v) (fun c=>t (ifst c)) :=
 ⟨printFilm v,rfl,fun c=>by rw [scene_cast v q h,k]⟩
theorem plays_ray (x:ThinArrow X) :
  s.pad.Sceneplays (z.ray X) (fun _=>s.pot.ray X) :=
 plays_cast _ (fun _=>z.penRay X) (z.rayCast_apply X) (fun _=>_) (fun _=>ray_dab x)
theorem plays_back (x:ThinArrow X) :
  s.pad.Sceneplays (z.back X) (fun _=>s.pot.back X) :=
 plays_cast _ (fun _=>z.penBack X) (z.backCast_apply X) (fun _=>_) (fun _=>back_dab x)
theorem plays_mt :
  s.pad.Sceneplays z.mt (fun c=>s.pot.mt (ifst c)) :=
 plays_cast _ _ z.mtCast_apply _ mt_dab
theorem plays_shade (m) :
  s.pad.Sceneplays (z.shadowMT m) (fun c=>s.pot.shade m (ifst c)) :=
 plays_cast _ _ (z.shadowCast_apply m) _ (shade_dab m)
theorem plays_seed :
  s.pad.Sceneplays z.seed (fun c=>s.pot.seed (ifst c)) :=
 plays_cast _ _ z.seedCast_apply _ seed_dab
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
namespace Relay
variable [s:Smelt z]
private theorem tag85 (i:Igneous.Span E):actorTag E i=isnd i:=
 opack_apply (f:=fun i:Igneous.Span E=>isnd i) legal_isnd i
theorem gobo (x:z.Cast):z.Gobo (actorTag z.E) (z.enact x) :=
 s.show_gobo _ _ fun i j e=>by
  rw [tag85,tag85] at e
  rw [print_eval,print_eval,e]
scoped instance weld:z.Weld where
 perm p x:=by
  rw [print,print]
  apply Pile.perm
  intro f a
  rw [Pad.grain,Pad.grain]
  rw [print_eval,print_eval,isnd_ipair,isnd_ipair,shuffleCast_apply,Smelt.retract85]
 fixed x A h supp:=by
  rw [print]
  apply Pile.drive _ x _ h supp
  intro i j e
  rw [Pad.grain,Pad.grain,print_eval,print_eval,e]
end Relay
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
open Prism
namespace Scene
variable {f:Scene k}
def Intoned (f:Scene k) (s:Slot) (F:Slot→z.G.R) :=
 f.Charted s (fun u=>z.G.res u.nu*F u)
namespace Intoned
variable {s:Slot} {F G:Slot→z.G.R}
theorem add (l:f.Intoned s F) (r:f.Intoned s G) :
  f.Intoned s (fun u=>F u+G u) :=
 (Charted.add l r).rewrite fun _=>(mul_add ..).symm
theorem sub (l:f.Intoned s F) (r:f.Intoned s G) :
  f.Intoned s (fun u=>F u - G u) :=
 (Charted.sub l r).rewrite fun _=>(mul_sub ..).symm
theorem mul {c:z.G.R} (m:Grow85 (z.G.res f.m.v) (c) (1)) (l:f.Intoned s F) :
  f.Intoned s (fun u=>c*F u) :=
 (Charted.mul l _ m).rewrite fun _=>mul_left_comm ..
theorem const (g:s.Good f.m) {c:z.G.R} (m:Grow85 (z.G.res f.m.v) (c) (1)) :
  f.Intoned s (fun _=>c) :=
 ((Charted.nu g).mul _ m).rewrite fun _=>mul_comm ..
end Intoned
namespace Play
variable {t:f.Play} {l r:Side z} {X:(z.X l.s).Flag} {p:z.G.R}
private lemma combine85 {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g a b:K} (x:Grow85 g a 1) (y:Grow85 g b 1):Grow85 g (a*b) 1:=by
 simpa only [one_mul] using x.mul y
private lemma rateRes85 {a:fixed ℝ} (x:f.m.Mod a):Grow85 (z.G.res f.m.v) (z.G.res a) 1:=
 (C38.changeG (mg85 f)).mpr (by rw [Scale.R.val_one];exact B35.resMod (mg85 f) x)
private lemma two85 (f:Scene k):Grow85 (z.G.res f.m.v) 2 1:=by
 rw [←Scale.res_ofNat]
 exact rateRes85 (f:=f) (B35.twoMod f.m)
theorem smallΔ (t:f.Play):Grow85 (2) (t.Δ) (z.G.res f.h):=by
 unfold Δ
 exact Grow.trans (Grow.of_abs_le (((t.Z.abs_ntr_sub_le_nd₁ t.Y).trans
  (t.Z.nd₁_le_nd t.Y)).trans (le_abs_self _))) t.close
theorem intoned (a:f.Face l) (x:t.Presents l X) :
   f.Intoned l.s (t.movement l X):=by
 unfold movement gain
 refine .add (.sub ?_ ?_) (.mul ?_ (.sub (.sub ?_ ?_) (.const a.good ?_)))
 · exact x.probe.weave_sq a.good a.vote
 · exact a.base.weave_sq a.good a.vote
 · exact combine85 (two85 f) (rateRes85 (f:=f) (d85 a).1)
 · exact x.probe.weave_tr a.good
 · exact a.base.weave_tr a.good
 · exact Grow.trans t.smallΔ.weaken (rateRes85 (f:=f) (hm85 f))
theorem charted (a:f.Face l) (x:t.Presents l X) (m:Grow85 (2) (p) (1)) :
  f.Charted l.s (t.leg l X p):=by
 have w:Grow85 (z.G.res f.m.v) (p/(4*l.ρ)) (1):=by
  have i:Grow85 (z.G.res f.m.v) l.ρ⁻¹ 1:=by
   unfold Side.ρ
   rw [←Scale.res_inv ((d85 a).1.mono (mg85 f)) (no85 a.radius.1 ((d85 a).2.mono (mg85 f)))]
   exact rateRes85 (f:=f) (d85 a).2
  have j:Grow85 (z.G.res f.m.v) (4:z.G.R)⁻¹ 1:=Grow.of_abs_le (by
   rw [abs_of_pos (by norm_num),abs_one];norm_num)
  rw [div_eq_mul_inv,mul_inv]
  exact combine85 m.weaken (combine85 j i)
 have b:Grow85 (z.G.res f.m.v) (2*p*z.G.res f.η*t.ρ) (1):=by
  exact combine85 (combine85 (combine85 (two85 f) m.weaken)
   (rateRes85 (f:=f) (Grow.weaken f.blur.2))) (Grow.trans t.close.weaken
   (rateRes85 (f:=f) (hm85 f)))
 exact Intoned.add (.mul w (intoned a x)) (.const a.good b)
theorem refrain [Soundness] {Y}
  (pair:f.Pair l r) (x:t.Presents l X) (y:t.Presents r Y)
  (nn:0≤p) (le:p≤1/4) :
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (z.G.res f.ε*z.G.res f.h) (0) (
       t.leg l X p l.s+t.leg r Y p r.s+t.fund.grant l.s.a l.s.b):=by
 have span:l.s.b≤l.s.a*f.p.num:=by
  rw [mul_comm]
  exact l.s.b_le.trans (mul_le_mul_of_nonneg_right f.p.num_two_le l.s.a_pos.le)
 have m:Grow85 (2) (p) (1):=Grow.of_abs_le (by
  rw [abs_of_nonneg nn,abs_one];exact le.trans (by norm_num))
 have i:=pair.budget (charted pair.left x m) (charted pair.right y m)
  (t.fund.grant l.s.a) fun u v c=>by
    have s:Shell f.p l.s.a u.b :=
     ⟨l.s.a_pos,c.left.1.trans u.lt.le,c.left.2.1.trans span⟩
    exact Lax.trans (flute pair x y nn le c) (Lax.of_le (by
     linarith only [t.fund.grows s c.left.1 u.lt.le]))
  (t.fund.legal_grant.app (legal_auto _))
 have start:Shell f.p l.s.a l.s.a :=
  ⟨l.s.a_pos,le_rfl,l.s.lt.le.trans span⟩
 have u:=i.add (lax85 (epsH85 f) (t.fund.nonneg start))
 rwa [zero_add,sub_add_cancel] at u
end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
end
