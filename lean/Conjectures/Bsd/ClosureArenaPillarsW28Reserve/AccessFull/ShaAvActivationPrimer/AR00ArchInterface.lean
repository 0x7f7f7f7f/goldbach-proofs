import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Glaze_Column
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A01ParamAndBounds
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV03RecenterToEndgame
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03
import Conjectures.Bsd.ShaAvJetsComplete.M14bBridgeComplete
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ShaFiniteness_Arch_Stripe

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaFiniteness and ShaAV/SF Arch/Interface.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace DependsOn
open Conjectures.Bsd.ShaAvArenaV2

theorem map {α β:Type*} {r:TapeBits → α} {I:Set ℕ}
    (h:DependsOn r I) (f:α → β): DependsOn (fun w => f (r w)) I:=
  fun _ _ e => congrArg f (h e)

theorem prod {α β:Type*} {r:TapeBits → α} {s:TapeBits → β} {I:Set ℕ}
    (h:DependsOn r I) (k:DependsOn s I): DependsOn (fun w => (r w,s w)) I:=
  fun _ _ e => Prod.ext (h e) (k e)
end DependsOn

namespace Conjectures.Bsd
section
open ShaAvArenaV2 ShaAvArenaV2.Jets
open ShaAvCoarseV1 ShaAvCoarseV1.SAV
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaInitialV2.Fixed PriceFixed PriceFixed.Fsq
open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Cross
open ShaAccessExact ShaAvJetsComplete.ArchExt
open Function NSA Pas

open ShaAvActivationPrimer ShaWearFixed
open FsRebuildFixed.OpExt FsRebuildFixed.OpExtras
open ShaOpsSweetspotV2 (opBlockExact)
open MeasureTheory
open ShaAccessExact.SceneVExact (warp)
open Filter
open scoped Topology

local instance arNF {u:ParamV} (a:ActDataV u): NumberField a.K:= a.nf
local instance arGal {u:ParamV} (a:ActDataV u): IsGalois ℚ a.K:= a.gal
local instance arIdx {u:ParamV} (a:ActDataV u): NSA.HIdx a.S:= a.idx

namespace ShaAvImpossibleV1

def Meter.f {X:Type*} [Flags X] (m:Meter X) (u:Param) {α:Type*}
    (r:TapeBits → α): X:= dil (Real.sqrt u.h)⁻¹ (m.read r)

namespace TapeFull

variable {D:Script} {S:SquareFull D} (t:TapeFull S)

class Colors: Prop where
  exists_color (q:Nat.Primes) {w:ℝ} {m:ℕ}: 0<w → 0 < m → Nonempty (t.Color q w m)

/-- The register is built as an ultraproduct. Ordinary convergence suffices here. -/
class Register: Prop where
  total_cut: total t.Cut=1
  act_one: t.act 1=1
  act_add {f g:D.R}: f.Rat D.n → g.Rat D.n → t.act (f+g)=t.act f+t.act g
  act_mul {f g:D.R}: f.Rat D.n → g.Rat D.n → t.act (f*g)=t.act f*t.act g
  len_act_range {f:D.R}: f.Rat D.n → f.Pure → len (t.act f).range=f.rank
  take_bot: t.take ⊥ = ⊥
  take_top: t.take ⊤ = ⊤
  take_inf (X Y): t.take (X ⊓ Y)=t.take X ⊓ t.take Y
  take_sup (X Y): t.take (X ⊔ Y)=t.take X ⊔ t.take Y
  len_take (X:S.LongSeq) {r:ℝ}:
    Tendsto (fun n => len (X n)/(n+1: ℝ)) atTop (𝓝 r) → len (t.take X)=r
  take_act {f:D.R} (hf:f.Rat D.n) (X:S.LongSeq):
    t.take (fun n => ((S.slot _).vert f).map (X n))=(t.act f).map (t.take X)

instance validFact [TapeTheoryFull] (S:SquareFull D): Fact S.tape.Valid:= ⟨S.tape_valid⟩

instance [v:Fact t.Valid]: t.Register where
  total_cut:= v.out.total_cut
  act_one:= v.out.act_one
  act_add:= v.out.act_add
  act_mul:= v.out.act_mul
  len_act_range:= v.out.len_act_range
  take_bot:= v.out.take_bot
  take_top:= v.out.take_top
  take_inf:= v.out.take_inf
  take_sup:= v.out.take_sup
  len_take:= v.out.len_take
  take_act:= v.out.take_act

instance [v:Fact t.Valid]: t.Colors where
  exists_color:= v.out.exists_color

section Motion
variable [t.Register]

theorem act_one: t.act 1=1:= Register.act_one
theorem act_add {f g:D.R}: f.Rat D.n → g.Rat D.n → t.act (f+g)=t.act f+t.act g:=
  Register.act_add
theorem act_mul {f g:D.R}: f.Rat D.n → g.Rat D.n → t.act (f*g)=t.act f*t.act g:=
  Register.act_mul
theorem total_cut: total t.Cut=1:= Register.total_cut

lemma act_gate_one: t.act (Op.gate 1)=1 := by rw [op_gate_one,t.act_one]

lemma act_gate_mul (g h:Gate):
    t.act (Op.gate (g*h))=t.act (Op.gate g)*t.act (Op.gate h) := by
  rw [op_gate_mul,t.act_mul (op_rat_gate _) (op_rat_gate _)]

lemma act_gate_bijective (g:Gate): Bijective (t.act (Op.gate g)) := by
  have hl: t.act (Op.gate g⁻¹)*t.act (Op.gate g)=1 := by
    rw [← t.act_gate_mul,inv_mul_cancel,t.act_gate_one]
  have hr: t.act (Op.gate g)*t.act (Op.gate g⁻¹)=1 := by
    rw [← t.act_gate_mul,mul_inv_cancel,t.act_gate_one]
  exact ⟨(show LeftInverse (t.act (Op.gate g⁻¹)) (t.act (Op.gate g))
      from fun x => DFunLike.congr_fun hl x).injective,
    (show RightInverse (t.act (Op.gate g⁻¹)) (t.act (Op.gate g))
      from fun x => DFunLike.congr_fun hr x).surjective⟩

def motion: GateAction t.Cut where
  toFun g:= homRIso (t.act_gate_bijective g)
  map_one' := by
    apply RIso.ext
    intro U
    change (t.act (Op.gate 1)).map U=U
    rw [t.act_gate_one]
    exact Stage.Obj.Hom.id_map U
  map_mul' g h := by
    apply RIso.ext
    intro U
    change (t.act (Op.gate (g*h))).map U=(t.act (Op.gate g)).map ((t.act (Op.gate h)).map U)
    rw [t.act_gate_mul]
    exact Stage.Obj.Hom.comp_map ..

theorem motion_apply (g X): t.motion g X=(t.act (Op.gate g)).map X:= rfl

theorem motion_valid (v:t.Valid): t.motion=Tp.motion t v := by
  apply MonoidHom.ext
  intro g
  exact RIso.ext fun X => (t.motion_apply g X).trans (Tp.motion_apply t v g X).symm
end Motion

/-- Port-invariant. -/
def Fresh {A:NSA.Obj.{0}} (p:HP D.S A) (X:t.Cut): Prop:=
  ∀ ⦃f: D.R⦄,f.Rat D.n → f.Pure → OnPort p f → t.Stable f X

/-- An automorphism with gate support on bits I. -/
structure Auto (I:Set ℕ) (f:D.R): Prop where
  good: f.Good D.n
  supp: f.Supported {g | Based g I}
  bij: Bijective (t.act f)

variable [FlagTheory.{1}] (m:Meter (F t.Cut))

inductive Recipe (I:Set ℕ): t.Cut → Prop
  | top: Recipe I ⊤
  | bot: Recipe I ⊥
  | ray {z:Chamber} (hz:z.On I) (r:ℝ): Recipe I (cut (m.eval z) r)
  | proj {f:D.R} (h:f.Good D.n) (hp:f.Pure) (hi:f*f=f): Recipe I (t.act f).range
  | map {f} (h:t.Auto I f) {X}: Recipe I X → Recipe I ((t.act f).map X)
  | inf {X Y}: Recipe I X → Recipe I Y → Recipe I (X ⊓ Y)
  | sup {X Y}: Recipe I X → Recipe I Y → Recipe I (X ⊔ Y)

/-- Arch meter hypotheses. -/
structure Calibrated [t.Register]: Prop where
  action: m.action=t.motion
  tensor: m.Tensor
  cheap (a r): t.Cheap (cut (m.dial a) r)
  inv (a r): t.Sp (cut (m.dial a) r)
end TapeFull
end ShaAvImpossibleV1

namespace ShaAvArenaV2.Jets.WorkshopV

variable {u:ParamV} {D:ActDataV u} {s:ℝ} (W:WorkshopV D s)

def label (N:ℕ) [NeZero N]: Arr D.S (HFin (std N)):=
  Buckets.arrComp (Buckets.bucket N _) (hpGet W.probe)

variable {S:SquareFull D.script} [FlagTheory.{1}] (t:TapeFull S) [t.Register]

def offset (N:ℕ) [NeZero N]: F t.Cut:=
  assemble _ (fun r => ⨆ i: Fin N,⨆ _: r≤Mesh.tilt N i,
    (t.act (opBlockExact (W.label N) i)).range)
end ShaAvArenaV2.Jets.WorkshopV

namespace ShaAvActivationPrimer
namespace Arch

def spread {X:Type*} [Flags X] (f:AR.Obj X → ℝ) (x:X): ℝ:=
  ∫ t,layer f x t

variable [FlagTheory.{1}] {u:ParamV} {D:ActDataV u} {S:SquareFull D.script}
    (t:TapeFull S) [t.Register] (m:Meter (F t.Cut)) (J:ArchKitV D.arena)
    {s:ℝ} (W:WorkshopV D s) {M:Type} (l:LayoutV u M)

/-- The seed flag, correlated with the address register. It approximately
absorbs shifts after adding an independent mark reading, and passes all
torsion tests, uniformly in their shift coefficients. -/
structure SeedV (Y:F t.Cut): Prop where
  source: ∃ (z:Chamber) (f:D.script.R),z.On l.y.bits ∧ t.Auto l.y.bits f ∧
    Y=warp (t.act f) (m.eval z)
  recipe_Y (r): t.Recipe m l.y.bits (cut Y r)
  fresh_Y (r): t.Fresh W.port (cut Y r)
  size_Y: size Y≤2
  correlation: 1≤pair (clip Y (-C0) C0) (m.f u.base l.y)
  absorb {α:Type} (q:M → α) (hq:Balanced (q ∘ l.mark)) (a:α → pΓ u):
    let H:= cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H≤fogV u
  testF (β:M → ℤ) (hβ:∀ x,|β x| ≤ u.r) (x:pΓ u):
    dist (warp (t.act (W.testF J l β x)) Y)
      (m.act (l.shift (fun i => β i • x)) Y)≤fogV u

variable (N:ℕ) [NeZero N]

/-- Also an approximation of the clipped seed by a flag with small height;
this approximation passes all formal tests simultaneously up to tiny
(`P` scale) error after addition of the probe offset flag. -/
structure PreparedV (Y Z:F t.Cut): Prop extends SeedV t m J W l Y where
  recipe_Z: ∃ I: Finset ℕ,Disjoint I l.mark.bits ∧ ∀ r,t.Recipe m I (cut Z r)
  fresh_Z (r): t.Fresh W.port (cut Z r)
  simple: Simple Z
  cap: InCap (-C0) C0 Z
  close: dist Z (clip Y (-C0) C0)≤fogV u
  height: spread t.ht Z ≤ s*u.L ^ 4
  testO (i:Fin (pCap u)) (β:M → ℤ) (hβ:∀ x,|β x| ≤ u.r) (axis:Fin u.dim):
    let H:= cadd Z (W.offset t N)
    dist (warp (t.act (W.testO J l i β axis)) H) H≤1/u.P ^ (8*Param.A)
end Arch
end ShaAvActivationPrimer

end
/- Common reading API from ShaFiniteness/Flags/Prob, GateTools, Balanced,
   Reading and ScaledRead. Variance calculation via ShaAccessExact.A05aLeafExact. -/
open ShaAvArenaV2 ShaAvArenaV2.Jets
open ShaAvCoarseV1 ShaAvCoarseV1.SAV
open ShaAvImpossibleV1 ShaAvImpossibleV1.AR
open ShaAvActivationPrimer
open PriceFixed ShaAccessExact
open Function Filter
open scoped Topology

namespace ShaAvActivationPrimer.Photon
section
variable {α β:Type*}

section Frac

lemma frac_congr {p q:α → Prop} (h:∀ x,p x ↔ q x): frac p=frac q:=
  congrArg frac (funext fun x => propext (h x))

lemma frac_equiv (e:α ≃ β) (p:β → Prop): frac (fun x => p (e x))=frac p := by
  unfold frac
  rw [Nat.card_congr e,Nat.card_congr (e.subtypeEquiv (q:= p) fun _ => Iff.rfl)]

lemma frac_nonneg (p:α → Prop): 0≤frac p:=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

@[simp] lemma frac_false: frac (fun _:α => False)=0 := by simp [frac]

lemma frac_card [Fintype α] (p:α → Prop) [DecidablePred p]:
    frac p=(Finset.univ.filter p).card/(Fintype.card α: ℝ) := by
  simp [frac,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma frac_sum [Fintype α] (p:α → Prop) [DecidablePred p]:
    frac p=∑ x,(if p x then 1 else 0)/(Nat.card α: ℝ) := by
  rw [frac_card,← Finset.sum_div,Finset.sum_boole,Nat.card_eq_fintype_card]

variable [Finite α]

lemma frac_mono {p q:α → Prop} (h:∀ x,p x → q x): frac p≤frac q := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (Set.inclusion h) (Set.inclusion_injective _))) (Nat.cast_nonneg _)

@[simp] lemma frac_true [Nonempty α]: frac (fun _:α => True)=1 := by
  classical
  let:= Fintype.ofFinite α
  simp [frac_card,Fintype.card_ne_zero]

lemma frac_le_one [Nonempty α] (p:α → Prop): frac p≤1:=
  (frac_mono (q:= fun _ => True) (fun _ _ => trivial)).trans_eq frac_true

lemma frac_or {p q:α → Prop} (h:∀ x,p x → ¬ q x):
    frac (fun x => p x ∨ q x)=frac p+frac q := by
  classical
  let:= Fintype.ofFinite α
  rw [frac_sum,frac_sum,frac_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp: p x
  · simp [hp,h x hp]
  · simp [hp]
end Frac

private def cylinder (p:TapeBits → Prop) (I:Finset ℕ):=
  frac (fun x:I → Bool => p (truncBits x))

variable {p q:TapeBits → Prop}

private lemma tendsto_prob (p:TapeBits → Prop):
    Tendsto (cylinder p) (Ultrafilter.of atTop).toFilter (𝓝 (prob p)) := by
  apply tendsto_nhds_limUnder
  have h: Set.Icc 0 1 ∈ (Ultrafilter.of atTop).map (cylinder p) := by
    change ∀ᶠ I in (Ultrafilter.of atTop).toFilter,cylinder p I ∈ Set.Icc 0 1
    exact .of_forall fun _ => ⟨frac_nonneg _,frac_le_one _⟩
  obtain ⟨x,-,k⟩:= isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x,k⟩

lemma prob_congr (h:∀ w,p w ↔ q w): prob p=prob q:=
  congrArg prob (funext fun x => propext (h x))

@[simp] lemma prob_true: prob (fun _ => True)=1:=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_true.symm))

@[simp] lemma prob_false: prob (fun _ => False)=0:=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _ => frac_false.symm))

lemma prob_const (a:Prop) [Decidable a]: prob (fun _ => a)=if a then 1 else 0 := by
  by_cases h: a <;> simp [h]

lemma prob_mono (h:∀ w,p w → q w): prob p≤prob q:=
  le_of_tendsto_of_tendsto' (tendsto_prob p) (tendsto_prob q)
    fun _ => frac_mono fun _ => h _

lemma prob_nonneg (p:TapeBits → Prop): 0≤prob p:=
  prob_false ▸ prob_mono (fun _ => False.elim)

lemma prob_le_one (p:TapeBits → Prop): prob p≤1:=
  prob_true ▸ prob_mono (fun _ _ => trivial)

lemma prob_or (h:∀ w,p w → ¬ q w):
    prob (fun w => p w ∨ q w)=prob p+prob q:=
  tendsto_nhds_unique (tendsto_prob _)
    (((tendsto_prob p).add (tendsto_prob q)).congr' (.of_forall fun _ =>
      (frac_or (fun _ => h _)).symm))

lemma prob_split (p q:TapeBits → Prop):
    prob (fun w => p w ∧ q w)+prob (fun w => p w ∧ ¬ q w)=prob p := by
  rw [← prob_or (fun _ a b => b.2 a.2)]
  exact prob_congr fun w => by by_cases q w <;> simp [*]

lemma prob_not (p:TapeBits → Prop): prob (fun w => ¬ p w)=1 - prob p := by
  rw [eq_sub_iff_add_eq,← prob_or (fun _ h => h),← prob_true]
  exact prob_congr fun _ => iff_true_intro (not_or_of_imp (fun h => h))

lemma prob_or_le (p q:TapeBits → Prop):
    prob (fun w => p w ∨ q w)≤prob p+prob q := by
  rw [← prob_split (fun w => p w ∨ q w) p]
  exact add_le_add (prob_mono fun _ h => h.2) (prob_mono fun _ h => h.1.resolve_left h.2)

lemma prob_exists_finset (s:Finset α) (p:α → TapeBits → Prop)
    (h:∀ i ∈ s,∀ j ∈ s,∀ w,p i w → p j w → i=j):
    prob (fun w => ∃ i ∈ s,p i w)=∑ i ∈ s,prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert,exists_eq_or_imp,Finset.sum_insert hi] at *
      rw [prob_or,ih]
      · exact fun _ hj _ hk => h _ (.inr hj) _ (.inr hk)
      · rintro w hw ⟨j,hj,hjw⟩
        exact hi (h j (.inr hj) i (.inl rfl) w hjw hw ▸ hj)

lemma prob_exists [Fintype α] (p:α → TapeBits → Prop)
    (h:∀ i j w,p i w → p j w → i=j):
    prob (fun w => ∃ i,p i w)=∑ i,prob (p i) := by
  simpa using prob_exists_finset Finset.univ p fun _ _ _ _ => h _ _

lemma prob_exists_finset_le (s:Finset α) (p:α → TapeBits → Prop):
    prob (fun w => ∃ i ∈ s,p i w)≤∑ i ∈ s,prob (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert,exists_eq_or_imp,Finset.sum_insert hi]
      exact (prob_or_le ..).trans (add_le_add le_rfl ih)

lemma prob_exists_le [Fintype α] (p:α → TapeBits → Prop):
    prob (fun w => ∃ i,p i w)≤∑ i,prob (p i) := by
  simpa using prob_exists_finset_le Finset.univ p

lemma prob_partition [Fintype α] (r:TapeBits → α) (p:α → TapeBits → Prop):
    prob (fun w => p (r w) w)=∑ a,prob (fun w => r w=a ∧ p a w) := by
  rw [← prob_exists _ (fun _ _ _ h k => h.1.symm.trans k.1)]
  simp


lemma prob_gate (p:TapeBits → Prop) (g:Gate):
    prob (fun w => p (g w))=prob p := by
  refine tendsto_nhds_unique ((tendsto_prob _).congr' ?_) (tendsto_prob p)
  apply Ultrafilter.of_le atTop
  obtain ⟨B,hB⟩:= g.finite
  filter_upwards [eventually_ge_atTop B] with I hI
  have h:= hB.mono (Finset.coe_subset.mpr hI)
  have he (x:I → Bool): g (truncBits x)=truncBits (fun i:I => g (truncBits x) i) := by
    funext i
    by_cases hi: i ∈ I
    · simp only [truncBits,dite_eq_left hi]
    · rw [h.out _ hi]
      simp [truncBits,hi]
  let f (x:I → Bool) (i:I):= g (truncBits x) i
  have inj: Injective f := by
    intro x y hxy
    have ee: g (truncBits x)=g (truncBits y):= (he x).trans
      ((congrArg (fun a:I → Bool => truncBits a) hxy).trans (he y).symm)
    have eq:= g.perm.injective ee
    funext i
    exact (dite_eq_left i.property).symm.trans
      ((congrFun eq i).trans (dite_eq_left i.property))
  let e:= Equiv.ofBijective f (⟨inj,Finite.surjective_of_injective inj⟩)
  unfold cylinder
  refine Eq.trans ?_ (frac_equiv e (fun x => p (truncBits x)))
  exact congrArg frac (funext fun x => congrArg p (he x))

lemma prob_gate_congr (g:Gate) (h:∀ w,p (g w) ↔ q w): prob p=prob q:=
  (prob_gate p g).symm.trans (prob_congr h)

lemma prob_uniform_of_symm [Finite α] (r:TapeBits → α) (p:TapeBits → Prop)
    (h:∀ a b,prob (fun w => r w=a ∧ p w)=prob (fun w => r w=b ∧ p w))
    (a:α):
    prob (fun w => r w=a ∧ p w)=(Nat.card α: ℝ)⁻¹*prob p := by
  let:= Fintype.ofFinite α
  have: Nonempty α:= ⟨a⟩
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      prob_partition r (fun _ => p)]
  rw [Nat.card_eq_fintype_card,← nsmul_eq_mul,← Finset.card_univ,
      ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ _ => h _ _

lemma prob_frac_mul [Finite α] (r:TapeBits → α) (p:TapeBits → Prop)
    (h:∀ a,prob (fun w => r w=a ∧ p w)=(Nat.card α: ℝ)⁻¹*prob p)
    (q:α → Prop):
    prob (fun w => q (r w) ∧ p w)=frac q*prob p := by
  classical
  let:= Fintype.ofFinite α
  rw [prob_partition r (fun a w => q a ∧ p w),frac_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha: q a <;> simp [ha,h]

lemma balanced_prob_eq_frac {r:TapeBits → α} (h:Balanced r) (q:α → Prop):
    prob (fun w => q (r w))=frac q := by
  have:= h.finite
  simpa using prob_frac_mul r (fun _ => True) (by simp [h.prob_eq]) q


lemma local_map {r:TapeBits → α} (h:Local r) (f:α → β): Local (f ∘ r) := by
  obtain ⟨B,hB⟩:= h
  exact ⟨B,fun _ _ e => congrArg f (hB e)⟩

lemma balanced_of_prob_constant {r:TapeBits → α} [Finite α] (lr:Local r)
    (h:∀ a b,prob (fun w => r w=a)=prob (fun w => r w=b)):
    Balanced r where
  isLocal:= lr
  finite:= inferInstance
  prob_eq a := by
    simpa using prob_uniform_of_symm r (fun _ => True) (by simpa using h) a

lemma balanced_gate {r:TapeBits → α} (hr:Balanced r) (g:Gate):
    Balanced (fun w => r (g w)) where
  isLocal := by
    obtain ⟨B,hB⟩:= hr.isLocal
    obtain ⟨C,hC⟩:= g.finite
    refine ⟨B ∪ C,fun x y h => hB ?_⟩
    exact fun i hi => (hC.mono (Finset.coe_subset.mpr Finset.subset_union_right)).agree
      h i (Finset.mem_union_left C hi)
  finite:= hr.finite
  prob_eq a:= (prob_gate (fun w => r w=a) g).trans (hr.prob_eq a)


lemma balanced_prod {r:TapeBits → α} {u:TapeBits → β} {I J:Finset ℕ}
    (hr:Balanced r) (hu:Balanced u) (dr:DependsOn r I) (du:DependsOn u J)
    (d:Disjoint (I:Set ℕ) J): Balanced (fun w => (r w,u w)) where
  isLocal:= ⟨I ∪ J,fun _ _ e => Prod.ext
    (dr fun i hi => e i (Finset.mem_union_left _ hi))
    (du fun i hi => e i (Finset.mem_union_right _ hi))⟩
  finite:= letI:= hr.finite; letI:= hu.finite; inferInstance
  prob_eq := by
    rintro ⟨a,b⟩
    have he: Disjoint I J:= Finset.disjoint_coe.mp d
    have hI (v:TapeBits): Agree I (truncBits (Reg.raw I v)) v:=
      fun i hi => dite_eq_left hi
    have hJ (v:TapeBits): Agree J (truncBits (Reg.raw J v)) v:=
      fun i hi => dite_eq_left hi
    let Q:= (Reg.raw I).prod (Reg.raw J) he
    have hp {γ:Type} (z:Reg γ) (P:γ → Prop):
        prob (fun w => P (z w))=frac P := by
      have: Finite γ:= Finite.of_equiv _ z.code
      have hz: Balanced z.apply := by
        apply balanced_of_prob_constant ⟨z.bits,z.dep⟩
        intro x y
        classical
        refine prob_gate_congr (z.gate (Equiv.swap y x)) fun w => ?_
        rw [show z (z.gate (Equiv.swap y x) w)=Equiv.swap y x (z w) from z.put_apply ..,
          ← Equiv.eq_symm_apply]
        simp
      exact balanced_prob_eq_frac hz P
    have hq:= hp Q (fun x => r (truncBits x.1)=a ∧ u (truncBits x.2)=b)
    have hqv (w:TapeBits): Q w=(Reg.raw I w,Reg.raw J w):= rfl
    simp only [hqv,dr (hI _),du (hJ _)] at hq
    have h₁:= hp (Reg.raw I) (fun x => r (truncBits x)=a)
    have h₂:= hp (Reg.raw J) (fun x => u (truncBits x)=b)
    simp only [dr (hI _),hr.prob_eq] at h₁
    simp only [du (hJ _),hu.prob_eq] at h₂
    simp only [Prod.mk.injEq]
    rw [hq,Nat.card_prod,Nat.cast_mul,mul_inv,h₁,h₂]
    let E: {p:(I → Bool) × (J → Bool) // r (truncBits p.1)=a ∧ u (truncBits p.2)=b} ≃
        {x:I → Bool // r (truncBits x)=a} × {y:J → Bool // u (truncBits y)=b}:=
      ⟨fun p => (⟨_,p.property.1⟩,⟨_,p.property.2⟩),
       fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
    rw [frac,frac,frac,Nat.card_congr E,Nat.card_prod,Nat.card_prod,
      Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

end
end ShaAvActivationPrimer.Photon

/- Balanced recoding. All gates are supported on the original addresses. -/
namespace ShaAvActivationPrimer.Photon

variable {α β:Type*} {r s:TapeBits → α} {I J:Set ℕ}

lemma dep_inter (h:DependsOn r I) (k:DependsOn r J):
    DependsOn r (I ∩ J) := by
  classical
  intro x y e
  let z: TapeBits:= fun i => if i ∈ I then x i else y i
  have zx: r z=r x:= h fun _ hi => ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi': i ∈ I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'

theorem exists_min_bits {P:Set ℕ → Prop} (h:∃ B: Finset ℕ,P B)
    (inter:∀ ⦃I J⦄,P I → P J → P (I ∩ J)):
    ∃ B: Finset ℕ,P B ∧ ∀ I,P I → ↑B ⊆ I := by
  classical
  obtain ⟨B,hB,hmin⟩:= WellFounded.has_min wellFounded_lt
    {B:Finset ℕ | P B} h
  refine ⟨B,hB,fun I hI => ?_⟩
  let J:= ((B:Set ℕ) ∩ I)
  have fin: J.Finite:= B.finite_toSet.inter_of_left I
  have hj: P fin.toFinset := by rw [fin.coe_toFinset]; exact inter hB hI
  have eq: fin.toFinset=B := by
    have sub: fin.toFinset≤B:= fun _ hi => (fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi => (fin.mem_toFinset.mp (by rwa [eq])).2


lemma reg_balanced (z:Reg α): Balanced z.apply := by
  have: Finite α:= Finite.of_equiv _ z.code
  apply balanced_of_prob_constant ⟨z.bits,z.dep⟩
  intro x y
  classical
  refine prob_gate_congr (z.gate (Equiv.swap y x)) fun w => ?_
  rw [show z (z.gate (Equiv.swap y x) w)=Equiv.swap y x (z w) from z.put_apply ..,
    ← Equiv.eq_symm_apply]
  simp

lemma prob_raw {B:Finset ℕ} (h:DependsOn r B) (a:α):
    prob (fun w => r w=a)=frac (fun x:B → Bool => r (truncBits x)=a) := by
  have he (w:TapeBits): r (truncBits (Reg.raw B w))=r w:=
    h (fun i hi => dite_eq_left hi)
  simpa only [he] using balanced_prob_eq_frac (reg_balanced (Reg.raw B))
    (fun x => r (truncBits x)=a)

lemma gate_on_of_law {B:Finset ℕ} (law:∀ a,prob (fun w => s w=a)=prob (fun w => r w=a))
    (dr:DependsOn r B) (ds:DependsOn s B):
    ∃ g: Gate,Based g B ∧ ∀ w,r (g w)=s w := by
  let q:= Reg.raw B
  let R (x:B → Bool):= r (truncBits x)
  let T (x:B → Bool):= s (truncBits x)
  have er (w): r w=R (q w) := by symm; apply dr; exact fun i hi => dite_eq_left hi
  have es (w): s w=T (q w) := by symm; apply ds; exact fun i hi => dite_eq_left hi
  have card (a): Nat.card {b // T b=a} = Nat.card {b // R b=a} := by
    have h:= law a
    rw [prob_raw ds,prob_raw dr,frac,frac,div_left_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
    exact Nat.cast_injective h
  let e:= fun a => (Finite.card_eq.mp (card a)).some
  refine ⟨q.gate (Equiv.ofFiberEquiv e),q.based _,fun w => ?_⟩
  rw [er,es,show q (q.gate (Equiv.ofFiberEquiv e) w)=Equiv.ofFiberEquiv e (q w)
    from q.put_apply ..,Equiv.ofFiberEquiv_map e]

lemma exists_gate_of_law (hr:Local r) (hs:Local s)
    (law:∀ a,prob (fun w => r w=a)=prob (fun w => s w=a)):
    ∃ g: Gate,∀ w,r (g w)=s w := by
  obtain ⟨B,hB⟩:= hr
  obtain ⟨C,hC⟩:= hs
  obtain ⟨g,_,h⟩:= gate_on_of_law (B:=B ∪ C) (fun a => (law a).symm)
    (fun _ _ e => hB (fun i hi => e i (Finset.mem_union_left C hi)))
    (fun _ _ e => hC (fun i hi => e i (Finset.mem_union_right B hi)))
  exact ⟨g,h⟩

lemma balanced_gate_on {B:Finset ℕ} (hr:Balanced r) (hs:Balanced s)
    (dr:DependsOn r B) (ds:DependsOn s B):
    ∃ g: Gate,Based g B ∧ ∀ w,r (g w)=s w:=
  gate_on_of_law (fun a => (hs.prob_eq a).trans (hr.prob_eq a).symm) dr ds

lemma balanced_exists_gate (hr:Balanced r) (hs:Balanced s):
    ∃ g: Gate,∀ w,r (g w)=s w := by
  obtain ⟨B,hB⟩:= hr.isLocal
  obtain ⟨C,hC⟩:= hs.isLocal
  obtain ⟨g,_,h⟩:= balanced_gate_on (B:=B ∪ C) hr hs
    (fun _ _ e => hB (fun i hi => e i (Finset.mem_union_left C hi)))
    (fun _ _ e => hC (fun i hi => e i (Finset.mem_union_right B hi)))
  exact ⟨g,h⟩

lemma balanced_card_pos (hr:Balanced r): 0<Nat.card α:=
  Nat.card_pos_iff.mpr ⟨⟨r default⟩,hr.finite⟩

lemma balanced_dvd {B:Finset ℕ} (hr:Balanced r) (d:DependsOn r B):
    Nat.card α ∣ 2 ^ B.card := by
  have h:= (prob_raw d (r default)).symm.trans (hr.prob_eq _)
  rw [frac,div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    eq_comm,inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (balanced_card_pos hr).ne')] at h
  refine ⟨Nat.card {x:B → Bool // r (truncBits x)=r default},?_⟩
  have hB: Nat.card (B → Bool)=2 ^ B.card:= (Reg.raw B).card_eq
  rw [hB] at h
  exact_mod_cast h

lemma reading_spec (hr:Balanced r):
    ∃ g S,Presents r g S ∧ reading r=⟨g,ones S⟩ ∧
      ∀ I,DependsOn r I → (reading r).On I := by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩:= e.choose_spec.choose_spec
    exact ⟨_,_,hp,rfl,ho⟩
  next e =>
    exfalso
    obtain ⟨B,hB,hmin⟩:= exists_min_bits (P:=DependsOn r) hr.isLocal (fun _ _ => dep_inter)
    obtain ⟨n,hn,he⟩:= (Nat.dvd_prime_pow Nat.prime_two).mp (balanced_dvd hr hB)
    obtain ⟨C,_,hc,rfl⟩:= Finset.exists_subsuperset_card_eq (Finset.empty_subset B) (by simp) hn
    obtain ⟨q,hq⟩:= Reg.exists_bits (α:=α) C he
    have sub: (q.bits: Set ℕ) ⊆ B:= Finset.coe_subset.mpr (hq.symm ▸ hc)
    obtain ⟨g,hg,p⟩:= balanced_gate_on hr (reg_balanced q) hB
      (fun _ _ h => q.dep fun i hi => h i (sub hi))
    refine e ⟨g,q.bits,fun x y => by rw [p,p,q.eq_iff],fun I hi => ?_⟩
    have supp: (ones q.bits).support=q.bits := by
      ext i
      simp [ones,Finsupp.finsetSum_apply,Finsupp.single_apply]
    exact ⟨hg.mono (hmin I hi),by rw [supp]; exact sub.trans (hmin I hi)⟩

lemma presents_card (hr:Balanced r) {g:Gate} {B:Finset ℕ} (hp:Presents r g B):
    Nat.card α=2 ^ B.card := by
  let f (x:B → Bool):= r (g (truncBits x))
  have hf: Bijective f := by
    constructor
    · intro x y e
      have h:= (hp _ _).mpr e
      exact funext fun i => by simpa only [truncBits,dite_eq_left i.prop] using h i i.prop
    · intro a
      have ha: ∃ w,r w=a := by
        by_contra! h
        have k:= hr.prob_eq a
        simp only [h,prob_false] at k
        exact (inv_pos.mpr (Nat.cast_pos.mpr (balanced_card_pos hr))).ne k
      obtain ⟨w,rfl⟩:= ha
      obtain ⟨x,rfl⟩:= g.perm.surjective w
      exact ⟨Reg.raw B x,(hp _ _).mp (fun i hi => dite_eq_left hi)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Reg.raw B).card_eq
end ShaAvActivationPrimer.Photon

open MeasureTheory ProbabilityTheory
open ShaAvActivationPrimer.Photon

namespace ShaAvImpossibleV1.Meter
variable [FlagTheory.{1}] {X:Type 1} [Flags X] (m:Meter X)
    {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma read_eq (hr:Balanced r) {g:Gate} {B:Finset ℕ} (p:Presents r g B):
    m.read r=m.act g (m.dial (ones B)) := by
  obtain ⟨k,T,q,e,-⟩:= reading_spec hr
  have a: m.act (g⁻¹*k) (m.dial (ones T))=m.dial (ones B) := by
    apply m.pos
    intro x y
    rw [q,p,← Gate.mul_apply,← Gate.mul_apply,mul_inv_cancel_left]
  rw [read,e,← a,act,← gateAct_mul',mul_inv_cancel_left]
  rfl

lemma act_read (g:Gate) (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y ↔ s (g x)=s (g y)):
    m.act g (m.read r)=m.read s := by
  obtain ⟨k,T,p,-⟩:= reading_spec hr
  have q: Presents s (g*k) T:= fun x y => (p x y).trans (h ..)
  rw [m.read_eq hr p,m.read_eq hs q]
  exact (gateAct_mul' ..).symm

lemma f_congr (u:Param) (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y ↔ s x=s y):
    m.f u r=m.f u s:=
  congrArg (dil _) ((gateAct_one' ..).symm.trans (m.act_read 1 hr hs h))

lemma act_f_eq (u:Param) (hr:Balanced r) (g:Gate):
    m.act g (m.f u r)=m.f u (fun w => r (g⁻¹ w)) := by
  rw [f,act,gateAct_dil_exact _ _ (by positivity)]
  apply congrArg (dil _)
  refine m.act_read g hr (balanced_gate hr g⁻¹) fun x y => ?_
  rw [← Gate.mul_apply,← Gate.mul_apply,inv_mul_cancel]
  rfl
end ShaAvImpossibleV1.Meter

namespace ShaAvActivationPrimer.Arch
lemma varianceBits_ones_ar (S:Finset ℕ):
    varianceBits (ones S)=S.card*Real.log 2 := by
  have hsupp: (ones S).support=S := by
    ext i
    simp [ones,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have hval: ∀ i ∈ S,(ones S) i=1 := by
    intro i hi
    simp [ones,Finsupp.finsetSum_apply,Finsupp.single_apply,hi]
  rw [varianceBits,hsupp,Finset.sum_congr rfl (fun i hi => by rw [hval i hi]),one_pow,
    Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm]

end ShaAvActivationPrimer.Arch

/- Dial identities from ShaPulseVerbatim.PV03Pair, specialized to the
   register used by the primer. -/
namespace ShaAvImpossibleV1.Meter
variable {X:Type 1} [Flags X] (m:Meter X)
private lemma varianceBits_eq' {S:Finset ℕ} {a:Vec} (h:a.support ⊆ S):
    varianceBits a=Real.log 2*∑ i ∈ S,(a i) ^ 2:=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

private lemma varianceBits_smul' (s:ℝ) (a:Vec):
    varianceBits (s • a)=s ^ 2*varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul,varianceBits]
  simp only [Finsupp.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact mul_left_comm ..

/-! ## Meter dial & disjoint chamber pairing -/

section MeterSec

private lemma size_dial_sq' (a:Vec):
    size (m.dial a) ^ 2=rate X*varianceBits a := by
  simpa only [sub_zero,m.dial_zero,size] using m.dial_dist_sq a 0

private lemma pair_dial' {S:Finset ℕ} {a b:Vec} (ha:a.support ⊆ S) (hb:b.support ⊆ S):
    AR.pair (m.dial a) (m.dial b) =
      rate X*Real.log 2*∑ i ∈ S,a i*b i := by
  rw [AR.pair,size_dial_sq' m,size_dial_sq' m,m.dial_dist_sq,
    varianceBits_eq' ha,varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply,sub_sq,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

private lemma pair_dial_add' (a b c:Vec):
    AR.pair (m.dial (a+b)) (m.dial c) =
      AR.pair (m.dial a) (m.dial c)+AR.pair (m.dial b) (m.dial c) := by
  let S:= a.support ∪ b.support ∪ c.support
  have hc: c.support ⊆ S:= Finset.subset_union_right
  rw [pair_dial' m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul,Finset.sum_add_distrib,mul_add]

private lemma pair_dial_smul' (s:ℝ) (a b:Vec):
    AR.pair (m.dial (s • a)) (m.dial b)=s*AR.pair (m.dial a) (m.dial b) := by
  rw [pair_dial' m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply,smul_eq_mul,mul_assoc s,← Finset.mul_sum]
  ring

lemma dial_add_ar (a b:Vec): m.dial (a+b)=cadd (m.dial a) (m.dial b) := by
  have left: AR.pair (m.dial a) (m.dial (a+b)) =
      size (m.dial a) ^ 2+AR.pair (m.dial a) (m.dial b) := by
    rw [AR.pair_comm,pair_dial_add' m,pair_self,AR.pair_comm]
  have right: AR.pair (m.dial b) (m.dial (a+b)) =
      AR.pair (m.dial a) (m.dial b)+size (m.dial b) ^ 2 := by
    rw [AR.pair_comm,pair_dial_add' m,pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)),pair_dial_add' m,left,right]
  exact le_of_eq (by ring)

lemma dial_smul_ar {s:ℝ} (hs:0 ≤ s) (a:Vec): m.dial (s • a)=dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq,pair_dil_right hs,pair_dial_smul' m,pair_self,size_dil hs,
    mul_pow,size_dial_sq' m,size_dial_sq' m,varianceBits_smul']
  ring
end MeterSec

lemma eval_smul [FlagTheory.{1}] (z:Chamber) {a:ℝ} (ha:0≤a):
    m.eval ⟨z.gate,a • z.vec⟩=dil a (m.eval z) := by
  change m.act z.gate (m.dial (a • z.vec))=_
  rw [m.dial_smul_ar ha,act,gateAct_dil']
  rfl

lemma Ch.dil_pos_ar [FlagTheory.{1}] {m:Meter X} {I} {x:X} (h:m.Ch I x)
    {a:ℝ} (ha:0≤a): m.Ch I (dil a x) := by
  obtain ⟨z,hz,rfl⟩:= h
  exact ⟨⟨z.gate,a • z.vec⟩,⟨hz.gate,(Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩,
    m.eval_smul z ha⟩
end ShaAvImpossibleV1.Meter

namespace ShaAvActivationPrimer.Photon
variable {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma balanced_card_pow (hr:Balanced r): ∃ n,Nat.card α=2 ^ n := by
  obtain ⟨_,h⟩:= hr.isLocal
  obtain ⟨n,-,e⟩:= (Nat.dvd_prime_pow Nat.prime_two).mp (balanced_dvd hr h)
  exact ⟨n,e⟩

lemma balanced_equiv (hr:Balanced r) (e:α ≃ β):
    Balanced (fun w => e (r w)) where
  isLocal:= local_map hr.isLocal e
  finite:= letI:= hr.finite; Finite.of_equiv α e
  prob_eq a := by
    simp_rw [← e.eq_symm_apply]
    rw [hr.prob_eq,Nat.card_congr e]

lemma balanced_snd (h:Balanced (fun w => (r w,s w))): Balanced s := by
  classical
  have: Finite (α × β):= h.finite
  have: Finite β:= Finite.of_injective (fun b => (r default,b))
    (fun _ _ e => (Prod.mk.inj e).2)
  refine balanced_of_prob_constant (local_map h.isLocal Prod.snd) fun a b => ?_
  obtain ⟨g,hg⟩:= balanced_exists_gate h
    (balanced_equiv h (Equiv.prodCongr (Equiv.refl α) (Equiv.swap b a)))
  refine prob_gate_congr g fun w => ?_
  have e: s (g w)=Equiv.swap b a (s w):= congrArg Prod.snd (hg w)
  rw [e,← Equiv.eq_symm_apply]
  simp

lemma balanced_fst (h:Balanced (fun w => (r w,s w))): Balanced r:=
  balanced_snd (r:=s) (s:=r) (balanced_equiv h (Equiv.prodComm α β))

lemma fiber_card {f:α → β} (hr:Balanced r)
    (h:Balanced (fun w => f (r w))) (b:β):
    Nat.card {a // f a=b} * Nat.card β=Nat.card α := by
  have k:= h.prob_eq b
  rw [balanced_prob_eq_frac hr (fun a => f a=b),frac,← one_div,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (balanced_card_pos hr).ne')
      (Nat.cast_ne_zero.mpr (balanced_card_pos h).ne'),one_mul] at k
  exact_mod_cast k

lemma eq_of_finer (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y → s x=s y):
    ∃ e: α ≃ β × Fin (Nat.card α/Nat.card β),∀ w,(e (r w)).1=s w := by
  have ne: Nonempty β:= ⟨s default⟩
  have:= hr.finite
  obtain ⟨f,rfl⟩:= (Function.factorsThrough_iff _).mp
    (show Function.FactorsThrough s r from fun x y => h x y)
  have card (b:β): Nat.card {a // f a=b} = Nat.card (Fin (Nat.card α/Nat.card β)) := by
    rw [Nat.card_fin,← fiber_card hr hs b,Nat.mul_div_cancel _ (balanced_card_pos hs)]
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => (Finite.card_eq.mp (card b)).some).trans
      (Equiv.sigmaEquivProd ..)),fun _ => rfl⟩
end ShaAvActivationPrimer.Photon

namespace ShaAvImpossibleV1.Meter
variable [FlagTheory.{1}] {X:Type 1} [Flags X] (m:Meter X) (u:Param)
    {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma ch_f (hr:Balanced r) {I} (d:DependsOn r I): m.Ch I (m.f u r) := by
  obtain ⟨_,_,_,_,h⟩:= reading_spec hr
  have hx: m.Ch I (m.read r):= ⟨reading r,h I d,rfl⟩
  exact hx.dil_pos_ar (by positivity)

lemma read_prod (h:Balanced (fun w => (r w,s w))):
    m.read (fun w => (r w,s w))=cadd (m.read r) (m.read s) := by
  have hr:= balanced_fst h
  have hs:= balanced_snd h
  obtain ⟨_,er⟩:= balanced_card_pow hr
  obtain ⟨_,es⟩:= balanced_card_pow hs
  obtain ⟨q,-⟩:= Reg.exists_disjoint er ∅
  obtain ⟨p,d⟩:= Reg.exists_disjoint es q.bits
  obtain ⟨g,hg⟩:= balanced_exists_gate h (reg_balanced (q.prod p d.symm))
  have pr: Presents r g q.bits := by
    have e (w): r (g w)=q w:= congrArg Prod.fst (hg w)
    intro x y; rw [e,e,q.eq_iff]
  have ps: Presents s g p.bits := by
    have e (w): s (g w)=p w:= congrArg Prod.snd (hg w)
    intro x y; rw [e,e,p.eq_iff]
  have pp: Presents (fun w => (r w,s w)) g (q.bits ∪ p.bits) := by
    intro x y
    change _ ↔ (r (g x),s (g x))=(r (g y),s (g y))
    rw [hg,hg,(q.prod p d.symm).eq_iff]
    rfl
  have e: ones (q.bits ∪ p.bits)=ones q.bits+ones p.bits:=
    Finset.sum_union d.symm
  rw [m.read_eq h pp,m.read_eq hr pr,m.read_eq hs ps,e,m.dial_add_ar,
    act,gateAct_cadd']

lemma f_prod (h:Balanced (fun w => (r w,s w))):
    m.f u (fun w => (r w,s w))=cadd (m.f u r) (m.f u s) := by
  rw [f,f,f,m.read_prod h,dil_cadd]

lemma act_f (g:Gate) (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y ↔ s (g x)=s (g y)):
    m.act g (m.f u r)=m.f u s := by
  rw [f,act,gateAct_dil']
  exact congrArg (dil _) (m.act_read g hr hs h)

lemma size_f_sq (hr:Balanced r):
    size (m.f u r) ^ 2=rate X*(Real.log (Nat.card α)/u.h) := by
  obtain ⟨g,B,p,_⟩:= reading_spec hr
  have e (z:X): size (m.act g z)=size z := by
    rw [size,act,← gateAct_zero' m.action g,(gateAct_isometry' m.action g).dist_eq]
    rfl
  have hu:= param_h_pos u
  rw [f,m.read_eq hr p,size_dil (by positivity),e,mul_pow,size,← m.dial_zero,
    m.dial_dist_sq,sub_zero,Arch.varianceBits_ones_ar,presents_card hr p,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,inv_pow,Real.sq_sqrt hu.le]
  ring

lemma dist_f_sq (hr:Balanced r) (hs:Balanced s) (h:∀ x y,r x=r y → s x=s y):
    dist (m.f u r) (m.f u s) ^ 2 =
      rate X*((Real.log (Nat.card α) - Real.log (Nat.card β))/u.h) := by
  obtain ⟨e,he⟩:= eq_of_finer hr hs h
  let t:= fun w => (e (r w)).2
  have et: (fun w => e (r w))=(fun w => (s w,t w)):= funext fun w => Prod.ext (he w) rfl
  have ht: Balanced (fun w => (s w,t w)):= et ▸ balanced_equiv hr e
  have er: m.f u r=m.f u (fun w => (s w,t w)) := by
    rw [← et]
    exact m.f_congr u hr (balanced_equiv hr e) (fun _ _ => e.injective.eq_iff.symm)
  have ht':= balanced_snd ht
  rw [er,m.f_prod u ht,dist_cadd_left,m.size_f_sq u ht']
  conv_rhs => rw [Nat.card_congr e,Nat.card_prod,
    Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (balanced_card_pos hs).ne')
      (Nat.cast_ne_zero.mpr (balanced_card_pos ht').ne'),add_sub_cancel_left]
end ShaAvImpossibleV1.Meter


/- Rare-event recoding for normalized readings, following Flags/Rare. -/
namespace ShaAvImpossibleV1.Local
variable {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma map (h:Local r) (f:α → β): Local (fun w => f (r w)):= local_map h f

lemma prod (h:Local r) (k:Local s): Local (fun w => (r w,s w)) := by
  obtain ⟨B,d⟩:= h
  obtain ⟨C,e⟩:= k
  exact ⟨B ∪ C,fun _ _ t => Prod.ext
    (d fun i hi => t i (Finset.mem_union_left _ hi))
    (e fun i hi => t i (Finset.mem_union_right _ hi))⟩

theorem pi [Finite α] {γ:α → Type*} {f:∀ i,TapeBits → γ i} (h:∀ i,Local (f i)):
    Local (fun x i => f i x) := by
  have:= Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I,fun _ _ e => funext fun i =>
    hI i fun j hj => e j (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩)⟩

end ShaAvImpossibleV1.Local

namespace ShaAvArenaV2.Reg
variable {α β:Type*} (z:Reg α)

lemma balanced: Balanced z.apply:= reg_balanced z
lemma isLocal: Local z.apply:= ⟨z.bits,z.dep⟩
lemma surjective: Function.Surjective z.apply:= fun x => ⟨_,z.put_apply default x⟩
lemma gate_on (g:Equiv.Perm α): Based (z.gate g) z.bits:= z.based g
lemma gate_apply (g:Equiv.Perm α) (w:TapeBits): z (z.gate g w)=g (z w):=
  z.put_apply ..
lemma prod_bits (y:Reg β) (d:Disjoint z.bits y.bits):
    (z.prod y d).bits=z.bits ∪ y.bits:= rfl
lemma factor {r:TapeBits → β} (h:DependsOn r z.bits):
    ∃ f: α → β,r=fun w => f (z w):=
  ⟨fun x => r (z.put default x),funext fun w =>
    h (z.eq_iff.mp (z.put_apply default (z w)).symm)⟩

lemma presents {r:TapeBits → α} {g:Gate} (e:∀ w,r (g w)=z w):
    Presents r g z.bits:= fun x y => by rw [e,e,z.eq_iff]
end ShaAvArenaV2.Reg

namespace ShaAvImpossibleV1.Balanced
variable {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma card_pos (hr:Balanced r): 0<Nat.card α:= balanced_card_pos hr
lemma prob_eq_frac (hr:Balanced r) (p:α → Prop):
    prob (fun w => p (r w))=frac p:= balanced_prob_eq_frac hr p
lemma exists_gate (hr:Balanced r) {u:TapeBits → α} (hu:Balanced u):
    ∃ g: Gate,∀ w,r (g w)=u w:= balanced_exists_gate hr hu
lemma exists_reg_fresh (hr:Balanced r) (B:Finset ℕ):
    ∃ z: Reg α,Disjoint z.bits B := by
  obtain ⟨_,h⟩:= balanced_card_pow hr
  exact Reg.exists_disjoint h B
lemma gate (hr:Balanced r) (g:Gate): Balanced (fun w => r (g w)):=
  balanced_gate hr g
lemma equiv (hr:Balanced r) (e:α ≃ β): Balanced (fun w => e (r w)):=
  balanced_equiv hr e
lemma fst {x:TapeBits → α × β} (h:Balanced x): Balanced (fun w => (x w).1):=
  balanced_fst (r:=fun w => (x w).1) (s:=fun w => (x w).2) h
lemma snd {x:TapeBits → α × β} (h:Balanced x): Balanced (fun w => (x w).2):=
  balanced_snd (r:=fun w => (x w).1) (s:=fun w => (x w).2) h
lemma prod {I J:Finset ℕ} (hr:Balanced r) (hs:Balanced s)
    (dr:DependsOn r I) (ds:DependsOn s J) (d:Disjoint (I:Set ℕ) J):
    Balanced (fun w => (r w,s w)):= balanced_prod hr hs dr ds d
lemma fiber_card {f:α → β} (hr:Balanced r)
    (h:Balanced (fun w => f (r w))) (b:β):
    Nat.card {a // f a=b} * Nat.card β=Nat.card α:= Photon.fiber_card hr h b

lemma map (hr:Balanced r) (f:α → β) (h:∀ b c,
    Nat.card {a // f a=b} = Nat.card {a // f a=c}): Balanced (fun w => f (r w)) := by
  have:= hr.finite
  have onto: Function.Surjective f := by
    intro b
    obtain ⟨e⟩:= Finite.card_eq.mp (h (f (r default)) b)
    exact ⟨_,(e ⟨_,rfl⟩).property⟩
  have:= Finite.of_surjective _ onto
  refine balanced_of_prob_constant (hr.isLocal.map f) fun b c => ?_
  rw [hr.prob_eq_frac (fun a => f a=b),hr.prob_eq_frac (fun a => f a=c),
    frac,frac,h b c]

end ShaAvImpossibleV1.Balanced

namespace ShaAvActivationPrimer.Photon

lemma prob_and_disjoint {p q:TapeBits → Prop} {I J:Finset ℕ} (_lp:Local p)
    (dp:DependsOn p I) (dq:DependsOn q J) (d:Disjoint (I:Set ℕ) J):
    prob (fun w => p w ∧ q w)=prob p*prob q := by
  classical
  obtain ⟨u,hu⟩:= (Reg.raw I).factor dp
  obtain ⟨v,hv⟩:= (Reg.raw J).factor dq
  rw [hu,hv]
  let z:= (Reg.raw I).prod (Reg.raw J) (Finset.disjoint_coe.mp d)
  have h:= z.balanced.prob_eq_frac (fun a => u a.1 ∧ v a.2)
  refine h.trans ?_
  rw [(Reg.raw I).balanced.prob_eq_frac u,(Reg.raw J).balanced.prob_eq_frac v]
  let E: {a:(I → Bool) × (J → Bool) // u a.1 ∧ v a.2} ≃
      {x:I → Bool // u x} × {y:J → Bool // v y}:=
    ⟨fun a => (⟨_,a.property.1⟩,⟨_,a.property.2⟩),
     fun a => ⟨(a.1.val,a.2.val),a.1.property,a.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [frac,frac,frac,Nat.card_congr E,Nat.card_prod,Nat.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

lemma exists_prob_between {p q r:TapeBits → Prop}
    (lp:Local p) (lq:Local q) (lr:Local r) (h:p≤q)
    (hp:prob p≤prob r) (hq:prob r≤prob q):
    ∃ c,Local c ∧ p≤c ∧ c≤q ∧ prob c=prob r := by
  classical
  obtain ⟨B,d⟩:= lp.prod (lq.prod lr)
  obtain ⟨u,e⟩:= (Reg.raw B).factor d
  let P x:= (u x).1
  let Q x:= (u x).2.1
  let R x:= (u x).2.2
  let s:= Reg.raw B
  have ep: p=fun w => P (s w):= congrArg (fun z w => (z w).1) e
  have eq: q=fun w => Q (s w):= congrArg (fun z w => (z w).2.1) e
  have er: r=fun w => R (s w):= congrArg (fun z w => (z w).2.2) e
  rw [ep,eq] at h ⊢
  rw [ep,er] at hp
  rw [eq,er] at hq
  rw [er]
  have inc: (Finset.univ.filter P) ⊆ Finset.univ.filter Q := by
    intro x
    obtain ⟨w,rfl⟩:= s.surjective x
    simpa using h w
  rw [s.balanced.prob_eq_frac,s.balanced.prob_eq_frac,frac_card,frac_card,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos),Nat.cast_le] at hp hq
  obtain ⟨C,hC1,hC2,card⟩:= Finset.exists_subsuperset_card_eq inc hp hq
  refine ⟨_,s.isLocal.map (· ∈ C),fun w hw => hC1 (by simpa),
    fun w hw => by simpa using hC2 hw,?_⟩
  rw [s.balanced.prob_eq_frac (· ∈ C),s.balanced.prob_eq_frac,frac_card,frac_card]
  simp [card]

end ShaAvActivationPrimer.Photon
namespace ShaAvImpossibleV1.Balanced
variable {r s r' s':TapeBits → Bool}

lemma prob_bit (hr:Balanced r) (i:Bool): prob (fun w => r w=i)=1/2 := by
  rw [hr.prob_eq,Nat.card_eq_fintype_card]
  simp

private lemma prob_off (hr:Balanced r) (hs:Balanced s) (i:Bool):
    prob (fun w => r w=i ∧ ¬ s w=i)=prob (fun w => r w ≠ s w)/2 := by
  have h:= prob_split (fun w => r w=i) (fun w => s w=i)
  have k:= prob_split (fun w => s w=i) (fun w => r w=i)
  rw [hr.prob_bit] at h
  rw [hs.prob_bit,prob_congr (fun _ => and_comm)] at k
  have e (w): r w ≠ s w ↔ (r w=i ∧ ¬ s w=i) ∨ (s w=i ∧ ¬ r w=i) := by
    cases i <;> cases r w <;> cases s w <;> decide
  rw [prob_congr e,prob_or (fun _ h1 h2 => h2.2 h1.1)]
  linarith

lemma prob_joint_bit (hr:Balanced r) (hs:Balanced s) (i j:Bool):
    prob (fun w => r w=i ∧ s w=j) =
    if i=j then 1/2 - prob (fun w => r w ≠ s w)/2
    else prob (fun w => r w ≠ s w)/2 := by
  split
  next h =>
    subst j
    rw [eq_sub_iff_add_eq,← prob_off hr hs i,prob_split,hr.prob_bit]
  next h =>
    rw [← prob_off hr hs i]
    refine prob_congr fun w => and_congr Iff.rfl ?_
    cases i <;> cases j <;> cases s w <;> simp_all

lemma exists_gate_bit (hr:Balanced r) (hs:Balanced s)
    (hr':Balanced r') (hs':Balanced s')
    (h:prob (fun w => r w ≠ s w)=prob (fun w => r' w ≠ s' w)):
    ∃ g: Gate,(∀ w,r (g w)=r' w) ∧ (∀ w,s (g w)=s' w) := by
  obtain ⟨g,hg⟩:= exists_gate_of_law (hr.isLocal.prod hs.isLocal)
    (hr'.isLocal.prod hs'.isLocal) (by
      rintro ⟨i,j⟩
      simp only [Prod.mk.injEq]
      rw [prob_joint_bit hr hs,prob_joint_bit hr' hs',h])
  exact ⟨g,fun w => congrArg Prod.fst (hg w),fun w => congrArg Prod.snd (hg w)⟩

private lemma off_to_prob {p:ℝ} (hr:Balanced r) (ls:Local s)
    (h:∀ i,prob (fun w => r w=i ∧ s w ≠ i)=p/2):
    Balanced s ∧ prob (fun w => r w ≠ s w)=p := by
  have eq (i:Bool): prob (fun w => s w=i)=1/2 := by
    have e (w): (s w=i ∧ ¬ r w=i) ↔ r w = !i ∧ s w ≠ !i := by
      cases i <;> cases r w <;> cases s w <;> decide
    rw [← prob_split _ (fun w => r w=i),prob_congr e,h,
      prob_congr (fun _ => and_comm),← h i,prob_split,hr.prob_bit]
  have k: Balanced s:= balanced_of_prob_constant ls fun i j => (eq i).trans (eq j).symm
  exact ⟨k,(div_left_inj' two_ne_zero).mp ((prob_off hr k false).symm.trans (h _))⟩

lemma exists_middle_bit (hr:Balanced r) (hs:Balanced s)
    {q:TapeBits → Prop} (lq:Local q) (hq:prob q≤1/2)
    (h:prob (fun w => r w ≠ s w)≤2*prob q):
    ∃ t,Balanced t ∧ prob (fun w => r w ≠ t w)=prob q ∧
      prob (fun w => s w ≠ t w)=prob q := by
  classical
  have carve (i:Bool):=
    exists_prob_between ((hr.isLocal.prod hs.isLocal).map (fun z => z.1=i ∧ ¬ z.2=i))
      (hr.isLocal.map (· = i)) lq (fun _ => And.left)
      (by rw [prob_off hr hs]; linarith)
      (by rwa [hr.prob_bit])
  choose f lf lo hi pr using carve
  let c w:= f (r w) w
  have lc: Local c:= (hr.isLocal.prod (Local.pi lf)).map (fun z => z.2 z.1)
  have es (w) (hw:¬ c w): r w=s w:=
    Eq.symm (by_contra fun h => hw (lo (r w) w ⟨rfl,h⟩))
  have out (i:Bool): prob (fun w => r w=i ∧ ¬ c w)=1/2 - prob q := by
    have e (w): (r w=i ∧ c w) ↔ f i w:=
      ⟨by rintro ⟨rfl,hw⟩; exact hw,fun h => ⟨hi i w h,by simpa [c,hi i w h]⟩⟩
    rw [eq_sub_iff_add_eq,add_comm,← pr i,← prob_congr e,prob_split,hr.prob_bit]
  obtain ⟨B,d⟩:= (hr.isLocal.prod hs.isLocal).prod lc
  have dr: DependsOn r B:= d.map (fun z => z.1.1)
  have ds: DependsOn s B:= d.map (fun z => z.1.2)
  have dc: DependsOn c B:= d.map Prod.snd
  obtain ⟨u,du⟩:= hr.exists_reg_fresh B
  let t w:= if c w then u w else r w
  have lt: Local t:= (lc.prod (u.isLocal.prod hr.isLocal)).map
    (fun z => if z.1 then z.2.1 else z.2.2)
  have step (a:TapeBits → Bool) (ha:Balanced a) (da:DependsOn a B)
      (ea:∀ w,¬ c w → r w=a w):
      Balanced t ∧ prob (fun w => a w ≠ t w)=prob q := by
    refine off_to_prob ha lt fun i => ?_
    have e (w): (a w=i ∧ t w ≠ i) ↔ (u w ≠ i ∧ (a w=i ∧ c w)) := by
      by_cases hc: c w
      · simp [t,hc,and_comm]
      · simp [t,hc,ea w hc]
    rw [prob_congr e,prob_and_disjoint (u.isLocal.map (· ≠ i)) (u.dep.map (· ≠ i))
      ((da.prod dc).map (fun z => z.1=i ∧ z.2)) (Finset.disjoint_coe.mpr du),
      prob_not,u.balanced.prob_bit]
    have e' (w): (a w=i ∧ ¬ c w) ↔ (r w=i ∧ ¬ c w) := by
      by_cases hc: c w
      · simp [hc]
      · rw [ea w hc]
    have hh:= prob_split (fun w => a w=i) c
    rw [ha.prob_bit,prob_congr e',out] at hh
    linarith
  obtain ⟨ht,prt⟩:= step r hr dr (fun _ _ => rfl)
  exact ⟨t,ht,prt,(step s hs ds es).2⟩

end ShaAvImpossibleV1.Balanced

namespace ShaAvActivationPrimer.Rare

private lemma pow_est {n m:ℕ} (h:2*n ≤ m):
    (m+1) ^ n≤2*m ^ n := by
  have h': (2:ℝ)*n ≤ m := by exact_mod_cast h
  have p: 0<(m:ℝ)+1 := by positivity
  have e: 1+(-1)/((m:ℝ)+1)=m/((m:ℝ)+1) := by field_simp; ring
  have k: (1:ℝ)/2≤(1+(-1)/((m:ℝ)+1)) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ p).mpr (by linarith)) n)
    field_simp
    linarith
  rw [e,div_pow,div_le_div_iff₀ (by norm_num) (pow_pos p _),one_mul,mul_comm] at k
  exact_mod_cast k

variable {n:ℕ} {A:Type*}

private lemma embed [Finite A] (h:2*n≤Nat.card A):
    Nonempty ({x:Fin n → Option A // ¬ ∀ i,x i ≠ none} ↪ (Fin n → A)) := by
  classical
  let:= Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl,Nat.sub_le_iff_le_add]
  calc
    _≤Fintype.card (Fin n → A)+Fintype.card (Fin n → A) := by
      rw [← two_mul,Fintype.card_fun,Fintype.card_fun,
        Fintype.card_option,Fintype.card_fin]
      exact pow_est h
    _≤_ := by
      refine Nat.add_le_add_left (Fintype.card_le_of_injective
        (fun x => ⟨fun i => some (x i),fun _ => Option.some_ne_none _⟩) ?_) _
      intro x y e
      exact funext fun i => Option.some.inj (congrFun (congrArg Subtype.val e) i)

/-- Pack a difference signal D on a square, occurring only at doubly
marked letters, so that on the nonzero locus it becomes both row-readable
and column-readable after permutation. -/
lemma packing [Finite A] (a:A) (h:2*n≤Nat.card A)
    (D:((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd:∀ x i,D x i=true → x.1 i=a ∧ x.2 i=a):
    ∃ p: Equiv.Perm ((Fin n → A) × (Fin n → A)),
    ∃ g: (Fin n → A) → Fin n → Bool,
      ∀ x,D x ≠ (fun _ => false) → g (p x).1=D x ∧ g (p x).2=D x := by
  obtain ⟨e⟩:= embed h
  let S:= {x // D x ≠ fun _ => false}
  let T:= {x:Fin n → Option A // ¬ ∀ i,x i ≠ none}
  let c (x:S) (r:Fin n → A): T:=
    ⟨fun i => if D x.val i then none else some (r i),
      fun k => x.property (funext fun i => by simpa using k i)⟩
  let f (x:S):= (e (c x x.val.1),e (c x x.val.2))
  let b (t:T) (i):= (t.val i).getD a
  have inv (x:S) (r) (hr:∀ i,D x.val i=true → r i=a): b (c x r)=r := by
    funext i
    cases hi: D x.val i with
    | true => simp [b,c,hi,hr i hi]
    | false => simp [b,c,hi]
  have hf: Function.Injective f := by
    intro x y xy
    have h1 (x:S):= inv x x.val.1 (fun _ hi => (hd _ _ hi).1)
    have h2 (x:S):= inv x x.val.2 (fun _ hi => (hd _ _ hi).2)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 x,← h1 y]
      exact congrArg b (e.injective (congrArg Prod.fst xy))
    · rw [← h2 x,← h2 y]
      exact congrArg b (e.injective (congrArg Prod.snd xy))
  obtain ⟨p,hp⟩:= Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  let g:= Function.extend e (fun (t:T) i => (t.val i).isNone) (fun _ _ => false)
  have hg (x:S) (r): g (e (c x r))=D x.val := by
    unfold g
    rw [ e.injective.extend_apply]
    funext i
    cases hi: D x.val i <;> simp [c,hi]
  refine ⟨p,g,fun x hx => ?_⟩
  rw [show p x=f ⟨x,hx⟩ from hp ⟨x,hx⟩]
  exact ⟨hg ⟨x,hx⟩ _,hg ⟨x,hx⟩ _⟩
end ShaAvActivationPrimer.Rare

namespace ShaAvImpossibleV1.Meter
variable [FlagTheory.{1}] {X:Type 1} [Flags X] (m:Meter X)
    {α β:Type*} {r:TapeBits → α} {s:TapeBits → β}

lemma ch_read (hr:Balanced r) {I} (h:DependsOn r I): m.Ch I (m.read r) := by
  obtain ⟨_,_,_,_,h'⟩:= reading_spec hr
  exact ⟨_,h' _ h,rfl⟩

lemma read_equiv (hr:Balanced r) (e:α ≃ β):
    m.read (fun w => e (r w))=m.read r:=
  ((gateAct_one' ..).symm.trans (m.act_read 1 hr (hr.equiv e)
    (fun _ _ => e.injective.eq_iff.symm))).symm

lemma size_read_sq (hr:Balanced r):
    size (m.read r) ^ 2=rate X*Real.log (Nat.card α) := by
  obtain ⟨g,B,p,_⟩:= reading_spec hr
  have e (z:X): size (m.act g z)=size z := by
    rw [size,act,← gateAct_zero' m.action g,(gateAct_isometry' m.action g).dist_eq]
    rfl
  rw [m.read_eq hr p,e,size,← m.dial_zero,m.dial_dist_sq,sub_zero,
    Arch.varianceBits_ones_ar,presents_card hr p,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

lemma read_subsingleton [Subsingleton α] (r:TapeBits → α): m.read r=0 := by
  have: Unique α:= { default:= r default,uniq:= fun _ => Subsingleton.elim .. }
  have hr: Balanced r := by
    apply balanced_of_prob_constant
    · exact ⟨∅,fun _ _ _ => Subsingleton.elim ..⟩
    · intro a b; rw [Subsingleton.elim a b]
  apply size_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [m.size_read_sq hr,Nat.card_unique,Nat.cast_one,Real.log_one,mul_zero]

lemma dist_read_sq (hr:Balanced r) (hs:Balanced s) (h:∀ x y,r x=r y → s x=s y):
    dist (m.read r) (m.read s) ^ 2 =
      rate X*(Real.log (Nat.card α) - Real.log (Nat.card β)) := by
  obtain ⟨e,he⟩:= eq_of_finer hr hs h
  let t:= fun w => (e (r w)).2
  have et: (fun w => e (r w))=(fun w => (s w,t w)):= funext fun w => Prod.ext (he w) rfl
  have ht: Balanced (fun w => (s w,t w)):= et ▸ balanced_equiv hr e
  have ht':= balanced_snd ht
  rw [← m.read_equiv hr e,et,m.read_prod ht,dist_cadd_left,m.size_read_sq ht']
  conv_rhs => rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (balanced_card_pos hs).ne')
      (Nat.cast_ne_zero.mpr (balanced_card_pos ht').ne'),add_sub_cancel_left]

lemma Tensor.dist_sq_ar {m:Meter X} (ht:m.Tensor) {I J:Set ℕ} (d:Disjoint I J)
    {x x' y y':X} (hx:m.Ch I x) (hx':m.Ch I x') (hy:m.Ch J y) (hy':m.Ch J y'):
    dist (cadd x y) (cadd x' y') ^ 2=dist x x' ^ 2+dist y y' ^ 2 := by
  obtain ⟨_,hx,rfl⟩:= hx
  obtain ⟨_,hx',rfl⟩:= hx'
  obtain ⟨_,hy,rfl⟩:= hy
  obtain ⟨_,hy',rfl⟩:= hy'
  exact ht d hx hx' hy hy'
end ShaAvImpossibleV1.Meter

namespace ShaAvActivationPrimer.Rare
section

lemma ones_union {A B:Finset ℕ} (d:Disjoint A B):
    ones (A ∪ B)=ones A+ones B:= Finset.sum_union d

variable [FlagTheory.{1}] {X:Type 1} [Flags X] (m:Meter X)
variable {P R C:Type*} {x y:TapeBits → P} {r:TapeBits → R} {c:TapeBits → C}

private lemma recoded (q:Reg P) (g:Gate) (e:∀ w,x (g w)=q w):
    m.read x=gateAct m.action g (m.dial (ones q.bits)) := by
  have e': x=fun w => q (g⁻¹ w):= funext fun w => by rw [← e,← Gate.mul_apply,mul_inv_cancel]; rfl
  exact m.read_eq (e'.symm ▸ q.balanced.gate g⁻¹) (q.presents e)

/-- Recover from two enriched readings. -/
lemma dist_payload (h:Balanced (fun w => (x w,r w,c w)))
    (p:Equiv.Perm (P × R × C))
    (ep:∀ w,(y w,r w,c w)=p (x w,r w,c w)):
    dist (m.read x) (m.read y) ≤
      dist (m.read (fun w => (x w,r w))) (m.read (fun w => (y w,r w))) +
      dist (m.read (fun w => (x w,c w))) (m.read (fun w => (y w,c w))) := by
  obtain ⟨b,-⟩:= h.snd.fst.exists_reg_fresh ∅
  obtain ⟨d,hdb⟩:= h.snd.snd.exists_reg_fresh b.bits
  obtain ⟨a,ha⟩:= h.fst.exists_reg_fresh (b.bits ∪ d.bits)
  obtain ⟨hb,hd⟩:= Finset.disjoint_union_right.mp ha
  let q:= a.prod (b.prod d hdb.symm) ha
  let z:= m.dial (-ones q.bits)
  have recover (v:TapeBits → P) (g:Gate)
      (e:∀ w,(v (g w),r (g w),c (g w))=q w):
      m.read v=cadd
        (cadd (m.read (fun w => (v w,r w))) (m.read (fun w => (v w,c w))))
        (gateAct m.action g z) := by
    rw [recoded m a g (fun w => congrArg Prod.fst (e w)),
      recoded m (a.prod b hb) g (fun w => congrArg (fun t => (t.1,t.2.1)) (e w)),
      recoded m (a.prod d hd) g (fun w => congrArg (fun t => (t.1,t.2.2)) (e w)),
      ← gateAct_cadd',← gateAct_cadd']
    have hq: q.bits=a.bits ∪ (b.bits ∪ d.bits):= rfl
    simp only [z,hq,← m.dial_add_ar,Reg.prod_bits,ones_union hb,ones_union hd,
      ones_union ha,ones_union hdb.symm]
    apply congrArg
    apply congrArg
    abel
  obtain ⟨g,hg⟩:= h.exists_gate q.balanced
  let k:= q.gate p.symm
  have hy (w): (y ((g*k) w),r ((g*k) w),c ((g*k) w))=q w := by
    rw [ep,Gate.mul_apply,hg (k w)]
    simp [k,Reg.gate_apply]
  have hz: gateAct m.action k z=z := by
    apply m.neg
    intro x y
    unfold Agree
    refine forall₂_congr fun i hi => ?_
    rw [(q.gate_on _).out _ hi,(q.gate_on _).out _ hi]
  rw [recover _ _ hg,recover _ _ hy,gateAct_mul',hz]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self,add_zero]
  exact dist_cadd_le ..

lemma dist_involution (hx:Balanced x) (hy:Balanced y)
    (f:P → P) (i:Function.Involutive f) (n:∀ a,a ≠ f a)
    (h:∀ w,y w=x w ∨ y w=f (x w)):
    dist (m.read x) (m.read y)≤2 * √(rate X) := by
  let q a:= ({a,f a}: Set P)
  let p a: Set.range q:= ⟨q a,a,rfl⟩
  have fp a: p (f a)=p a := by simp [p,q,i a,Set.pair_comm]
  have card (s:Set.range q): Nat.card {a // p a=s} = 2 := by
    obtain ⟨_,b,rfl⟩:= s
    have e: {a | p a=p b} = {b,f b} := by
      ext a
      constructor
      · intro (eq:p a=p b)
        show a ∈ (p b).val
        rw [← eq]
        exact Or.inl rfl
      · rintro (rfl|rfl)
        · exact Eq.refl _
        · exact fp b
    change Nat.card ↥{a | p a=p b} = 2
    rw [e]
    simp [n]
  have est {z} (hz:Balanced z):
      dist (m.read z) (m.read (fun w => p (z w))) ≤ √(rate X) := by
    have hp:= hz.map p (by simp [card])
    apply Real.le_sqrt_of_sq_le
    rw [m.dist_read_sq hz hp (fun _ _ => congrArg p),
      ← hz.fiber_card hp (p (z default)),card,Nat.cast_mul,Nat.cast_ofNat,
      Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hp.card_pos.ne'),add_sub_cancel_right]
    exact mul_le_of_le_one_right rate_nonneg
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  rw [two_mul]
  refine (dist_triangle ..).trans (add_le_add (est hx) ?_)
  have e: (fun w => p (x w))=(fun w => p (y w)) := by
    funext w
    rcases h w with e|e <;> simp [e,fp]
  rw [dist_comm,e]
  exact est hy

end

section
variable [FlagTheory.{1}] {X:Type 1} [Flags X] {m:Meter X}

private lemma uniform_singleton {α:Type*} [Subsingleton α] (f:TapeBits → α): Balanced f := by
  apply balanced_of_prob_constant
  · exact ⟨∅,fun _ _ _ => Subsingleton.elim ..⟩
  · intro a b; rw [Subsingleton.elim a b]

private lemma recode_pair {A B:Type*} {z:TapeBits → A} (hz:Balanced z)
    (f g:A → B) (hf:Balanced (fun w => f (z w))) (hg:Balanced (fun w => g (z w)))
    (m:Meter X) (a:Reg A):
    Balanced (fun w => f (a w)) ∧ Balanced (fun w => g (a w)) ∧
    dist (m.read (fun w => f (a w))) (m.read (fun w => g (a w))) =
      dist (m.read (fun w => f (z w))) (m.read (fun w => g (z w))) := by
  obtain ⟨k,hk⟩:= a.balanced.exists_gate hz
  have e (w): a w=z (k⁻¹ w) := by rw [← hk,← Gate.mul_apply,mul_inv_cancel]; rfl
  have fa: Balanced (fun w => f (a w)) := by simp_rw [e]; exact hf.gate _
  have ga: Balanced (fun w => g (a w)) := by simp_rw [e]; exact hg.gate _
  refine ⟨fa,ga,?_⟩
  rw [← m.act_read k hf fa (by simp [hk]),← m.act_read k hg ga (by simp [hk])]
  exact (gateAct_isometry' m.action k).dist_eq ..

lemma amplify (ht:m.Tensor) {A B:Type*} {z:TapeBits → A} (hz:Balanced z)
    (f g:A → B) (hf:Balanced (fun w => f (z w))) (hg:Balanced (fun w => g (z w)))
    (n:ℕ):
    ∃ v: TapeBits → Fin n → A,Balanced v ∧
      Balanced (fun w i => f (v w i)) ∧ Balanced (fun w i => g (v w i)) ∧
      dist (m.read (fun w i => f (v w i))) (m.read (fun w i => g (v w i))) ^ 2 =
        n*dist (m.read (fun w => f (z w))) (m.read (fun w => g (z w))) ^ 2 := by
  induction n with
  | zero =>
      refine ⟨fun _ => Fin.elim0,uniform_singleton _,uniform_singleton _,
        uniform_singleton _,?_⟩
      simp [m.read_subsingleton]
  | succ n ih =>
      obtain ⟨v,hv,hfv,hgv,e⟩:= ih
      obtain ⟨a,_⟩:= hz.exists_reg_fresh ∅
      obtain ⟨b,d⟩:= hv.exists_reg_fresh a.bits
      have dis:= Finset.disjoint_coe.mpr d.symm
      let F (t:Fin n → A) i:= f (t i)
      let G (t:Fin n → A) i:= g (t i)
      obtain ⟨hfa,hga,da⟩:= recode_pair hz f g hf hg m a
      obtain ⟨hfb,hgb,db⟩:= recode_pair hv F G hfv hgv m b
      let p w: Fin (n+1) → A:= Fin.cons (a w) (b w)
      let k:= Fin.consEquiv (fun _:Fin (n+1) => B)
      have ek (u:A → B):
          (fun w i => u (p w i)) =
          (fun w => k (u (a w),fun i => u (b w i))) := by
        funext w i
        cases i using Fin.cases <;> simp [p,k]
      refine ⟨p,((a.prod b d.symm).balanced.equiv (Fin.consEquiv (fun _ => A))),?_⟩
      have fp:= hfa.prod hfb (a.dep.map f) (b.dep.map F) dis
      have gp:= hga.prod hgb (a.dep.map g) (b.dep.map G) dis
      rw [ek,ek g]
      refine ⟨fp.equiv k,gp.equiv k,?_⟩
      rw [m.read_equiv fp,m.read_equiv gp,m.read_prod fp,m.read_prod gp,
        ht.dist_sq_ar dis (m.ch_read hfa (a.dep.map f)) (m.ch_read hga (a.dep.map g))
          (m.ch_read hfb (b.dep.map F)) (m.ch_read hgb (b.dep.map G)),da,db,e,Nat.cast_succ]
      ring

private def flip (d:Bool): Equiv.Perm Bool where
  toFun x:= x ^^ d
  invFun x:= x ^^ d
  left_inv x := by cases x <;> cases d <;> decide
  right_inv x := by cases x <;> cases d <;> decide

variable {n:ℕ}

private def xor (d:Fin n → Bool): Equiv.Perm (Fin n → Bool):=
  Equiv.piCongrRight (fun i => flip (d i))

private lemma row {A:Type*} {r:TapeBits → A} {x y:TapeBits → Fin n → Bool}
    (m:Meter X) (hn:0<n)
    (hx:Balanced (fun w => (x w,r w))) (hy:Balanced (fun w => (y w,r w)))
    (g:A → Fin n → Bool)
    (h:∀ w,y w=x w ∨ y w=xor (g (r w)) (x w)):
    dist (m.read (fun w => (x w,r w))) (m.read (fun w => (y w,r w))) ≤
      2 * √(rate X) := by
  classical
  let d a:= if g a=fun _ => false then fun _ => true else g a
  have hd (a): d a ≠ fun _ => false := by
    unfold d
    split
    · intro e
      simpa using congrFun e ⟨0,hn⟩
    · assumption
  refine dist_involution m hx hy (fun t => (xor (d t.2) t.1,t.2)) ?_ ?_ ?_
  · rintro ⟨v,a⟩
    exact Prod.ext ((xor (d a)).symm_apply_apply v) rfl
  · rintro ⟨v,a⟩ e
    refine hd a (funext fun i => ?_)
    have l: v i=(v i ^^ d a i):= congrFun (congrArg Prod.fst e) i
    cases hv: v i <;> simpa [hv] using l.symm
  · intro w
    rcases h w with e|e
    · left; simp [e]
    by_cases k: g (r w)=fun _ => false
    · left
      rw [e,k]
      exact Prod.ext (funext fun i => Bool.xor_false _) rfl
    · right; simpa [d,k]

variable {A:Type*}

private lemma block [Finite A] (m:Meter X)
    (a:A) (hn:0<n) (hn':2*n≤Nat.card A)
    {x y:TapeBits → Fin n → Bool} (rc:TapeBits → (Fin n → A) × (Fin n → A))
    (hx:Balanced (fun w => (x w,rc w)))
    (D:((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd:∀ z i,D z i=true → z.1 i=a ∧ z.2 i=a)
    (e:∀ w,y w=xor (D (rc w)) (x w)):
    dist (m.read x) (m.read y)≤4 * √(rate X) := by
  obtain ⟨p,g,hg⟩:= packing a hn' D hd
  let r w:= (p (rc w)).1
  let c w:= (p (rc w)).2
  have bx: Balanced (fun w => (x w,r w,c w)):=
    hx.equiv (Equiv.prodCongr (Equiv.refl _) p)
  let k:= Equiv.prodCongrLeft (fun z => xor (D (p.symm z)))
  have ek (w): (y w,r w,c w)=k (x w,r w,c w) := by
    refine Prod.ext ?_ rfl
    change y w=xor (D (p.symm (p (rc w)))) (x w)
    rw [p.symm_apply_apply,e]
  have fy: Balanced (fun w => (y w,r w,c w)):= (funext ek).symm ▸ bx.equiv k
  have eq (w): y w=x w ∨
      (y w=xor (g (r w)) (x w) ∧ y w=xor (g (c w)) (x w)) := by
    rw [e]
    by_cases h: D (rc w)=fun _ => false
    · left
      rw [h]
      exact funext fun _ => Bool.xor_false _
    · right
      simp [r,c,(hg _ h).1,(hg _ h).2]
  rw [show (4:ℝ)=2+2 by norm_num,add_mul]
  refine (dist_payload m bx k ek).trans (add_le_add ?_ ?_)
  · exact row m hn (bx.equiv (Equiv.prodAssoc ..).symm).fst
      (fy.equiv (Equiv.prodAssoc ..).symm).fst g fun w => (eq w).imp_right And.left
  · let swap:= Equiv.prodCongr (Equiv.refl (Fin n → Bool))
      (Equiv.prodComm (Fin n → A) (Fin n → A))
    exact row m hn ((bx.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst
      ((fy.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst g
      fun w => (eq w).imp_right And.right

lemma square_pair (ht:m.Tensor) (k:ℕ) (hn:0<n) (hn':2*n≤2 ^ k):
    ∃ x y: TapeBits → Bool,Balanced x ∧ Balanced y ∧
      prob (fun w => x w ≠ y w)=((2^k)^2)⁻¹ ∧
      n*dist (m.read x) (m.read y) ^ 2≤(4 * √(rate X)) ^ 2 := by
  let A:= Fin (2 ^ k)
  let a: A:= ⟨0,pow_pos (by decide) _⟩
  have ca: Nat.card A=2 ^ k:= Nat.card_fin _
  have card: Nat.card (Bool × A × A)=2 ^ (1+(k+k)) := by
    rw [Nat.card_prod,Nat.card_prod,ca,pow_add,pow_add,pow_one,
      Nat.card_eq_fintype_card,Fintype.card_bool]
  obtain ⟨z,-⟩:= Reg.exists_disjoint card ∅
  let d (t:A × A):= decide (t=(a,a))
  let g (t:Bool × A × A):= flip (d t.2) t.1
  have hy: Balanced (fun w => g (z w)):=
    (z.balanced.equiv (Equiv.prodCongrLeft fun t => flip (d t))).fst
  refine ⟨_,_,z.balanced.fst,hy,?_,?_⟩
  · have e (t:Bool × A × A): t.1 ≠ g t ↔ t.2=(a,a) := by
      rcases t with ⟨b,t⟩
      by_cases h: t=(a,a) <;> cases b <;> simp [g,d,h,flip]
    rw [prob_congr (fun w => e (z w)),z.balanced.snd.prob_eq,Nat.card_prod,ca]
    simp [sq]
  obtain ⟨v,hv,-,-,e⟩:= amplify ht z.balanced Prod.fst g z.balanced.fst hy n
  rw [← e]
  let rc (w):= (fun i => (v w i).2.1,fun i => (v w i).2.2)
  refine pow_le_pow_left₀ dist_nonneg (block m a hn (ca.symm ▸ hn') rc ?_
    (fun t i => d (t.1 i,t.2 i)) ?_ (fun _ => rfl)) _
  · exact (hv.equiv (Equiv.arrowProdEquivProdArrow ..)).equiv
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow ..))
  · simp [d]

end
end ShaAvActivationPrimer.Rare

namespace ShaAvActivationPrimer.Arch.Paint
section
section
section
section
open ShaAvJetsComplete
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField

lemma indexData {A:NSA.Obj.{0}} [HIdx A] {st:ShelfModel.Stage} {α:Sample → Type}
    (hAt:A.token=GermKit.g st α):
    ∃ (r:Reidx st) (fA:∀ k,Fintype (α (r k))) (dA:∀ k,DecidableEq (α (r k))),
      payload (inferInstance:HIdx A).idxFin=pay r.stage fA ∧
      payload (inferInstance:HIdx A).idxDec=pay r.stage dA := by
  have hF: (FintObj A).token=GermKit.g st (fun k => Fintype (α k)) := by
    rw [FintObj,obj₁,NSA.Obj.token_ofToken,hAt]; exact G.map_g ..
  have hD: (DecEqObj A).token=GermKit.g st (fun k => DecidableEq (α k)) := by
    rw [DecEqObj,obj₁,NSA.Obj.token_ofToken,hAt]; exact G.map_g ..
  obtain ⟨rf,f0,hf0⟩:= exists_pay ((tok_payload (inferInstance:HIdx A).idxFin).trans hF)
  obtain ⟨rd,d0,hd0⟩:= exists_pay ((tok_payload (inferInstance:HIdx A).idxDec).trans
    (hD.trans (g_reidx rf _).symm))
  exact ⟨rf.comp rd,fun k => f0 (rd k),d0,
    hf0.symm.trans (pay_reidx rd f0).symm,hd0.symm⟩


/-- A common representation of an internal matrix algebra. -/
structure Chart (A:NSA.Obj.{0}) [HIdx A] (j:ShelfModel.Stage) (α:Sample → Type)
    [fv:∀ k,Fintype (α k)] [dv:∀ k,DecidableEq (α k)]: Prop where
  tok: A.token=GermKit.g j α
  fin: payload (inferInstance:HIdx A).idxFin=pay j fv
  dec: payload (inferInstance:HIdx A).idxDec=pay j dv

namespace Chart
variable {A:NSA.Obj.{0}} [HIdx A] {j:ShelfModel.Stage} {α:Sample → Type}
    [fv:∀ k,Fintype (α k)] [dv:∀ k,DecidableEq (α k)] (c:Chart A j α)
    {K:Type} [Field K]

abbrev Family (α:Sample → Type) (K:Type):= ∀ k,Matrix (α k) (α k) K

def raw (x:Family α K): Op A K Gate:=
  have e: (HMatrix A A K).token=GermKit.g j (fun k => Matrix (α k) (α k) K) := by
    rw [HMatrix,obj₂,NSA.Obj.token_ofToken,c.tok]
    rfl
  Op.ofMatrix (fromPayload _ (pay j x) ((tok_pay ..).trans e.symm))

lemma raw_pay (x:Family α K):
    payload (c.raw x)=pay j (fun k => (x k).map (MonoidAlgebra.single (1:Gate))):=
  OpExt.ofMatrix_pay c.tok (payload_fromPayload ..)

lemma raw_pure (x:Family α K): (c.raw x).Pure:= OpAlg.pure_ofMatrix _

lemma raw_ext {x y:Family α K} (h:∀ᶠ k in base j,x k=y k): c.raw x=c.raw y:=
  OpAlg.op_eq_of_pay (c.raw_pay x) (c.raw_pay y) (h.mono fun _ e => by rw [e])

def ringMap (K:Type) [Field K]: Family α K →+* Op A K Gate where
  toFun:= c.raw
  map_one' := by
    refine OpAlg.op_eq_of_pay (c.raw_pay _) (OpExt.one_pay c.tok c.dec) ?_
    exact Eventually.of_forall fun k =>
      Matrix.map_one (f:= (MonoidAlgebra.singleOneRingHom: K →+* MonoidAlgebra K Gate))
        (map_zero _) (map_one _)
  map_mul' x y := by
    refine OpAlg.op_eq_of_pay (c.raw_pay _) (OpExt.mul_pay c.tok c.fin c.dec
      (c.raw_pay x) (c.raw_pay y)) ?_
    exact Eventually.of_forall fun k =>
      Matrix.map_mul (f:= (MonoidAlgebra.singleOneRingHom: K →+* MonoidAlgebra K Gate))
  map_zero' := by
    refine OpAlg.op_eq_of_pay (c.raw_pay _) (OpExt.zero_pay c.tok) ?_
    exact Eventually.of_forall fun k => by ext; simp
  map_add' x y := by
    refine OpAlg.op_eq_of_pay (c.raw_pay _) (OpExt.add_pay c.tok (c.raw_pay x) (c.raw_pay y)) ?_
    exact Eventually.of_forall fun k => by ext; simp

lemma scalar (x:Sample → K):
    c.ringMap K (fun k => Matrix.diagonal (fun _ => x k)) =
      Op.scalar (germ j x) := by
  have hx: germEquiv K (germ j x)=GermKit.g j x := by simp [germ]
  refine OpAlg.op_eq_of_pay (c.raw_pay _) (OpExt.scalar_pay c.tok c.dec hx) ?_
  exact Eventually.of_forall fun k => by
    ext i l
    by_cases e: i=l <;> simp [Matrix.diagonal_apply,e]

lemma raw_integral {x:Family α K} (hi:∀ᶠ k in base j,∀ i l,IsIntegral ℤ (x k i l)):
    (c.ringMap K x).Integral := by
  apply (OpExt.integral_iff_pay c.tok (c.raw_pay x)).mpr
  refine hi.mono fun k hk i l g₀ => ?_
  rw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split_ifs <;> [exact hk i l; exact isIntegral_zero]

lemma raw_bdd [NumberField K] {x:Family α K} {z:Sample → ℝ}
    (hb:∀ᶠ k in base j,∀ i l (v:InfinitePlace K),
      ‖v.embedding (x k i l)‖≤Real.exp (z k)):
    OpAlg.Bdd (c.ringMap K x) (germ j z) := by
  apply (OpAlg.bdd_iff_pay c.tok (c.raw_pay x) rfl).mpr
  refine hb.mono fun k hk i l g₀ v => ?_
  rw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split_ifs
  · simpa [InfinitePlace.norm_embedding_eq] using hk i l (InfinitePlace.mk v)
  · simp [Real.exp_nonneg]

lemma raw_rank {x:Family α K} {ε:ℝ}
    (h:∀ᶠ k in base j,Nonempty (α k) ∧
      ((x k).rank: ℝ)≤ε*Fintype.card (α k)):
    (c.ringMap K x).rank≤ε := by
  have hr: (c.raw x).rawRank=germ j (fun k => (x k).rank) := by
    rw [OpExt.rawRank_eq_pay c.tok c.fin (c.raw_pay x)]
    refine germ_eq_iff.mpr (Eventually.of_forall fun k => ?_)
    have eq: ((x k).map (MonoidAlgebra.single (1:Gate))).map (fun a => a.coeff 1)=x k := by
      ext i l
      simp
    rw [eq]
  have hc: hcard A=germ j (fun k => Fintype.card (α k)) := by
    unfold hcard
    rw [c.tok]
    change germ j (fun k => Nat.card (α k))=_
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => Nat.card_eq_fintype_card)
  apply (HasSt.le (OpAlg.rank_hasSt (c.raw x)) (HasSt.of_std ε)).mpr
  have almost {a b:Hy ℝ} (h:a≤b): AlmostLE 2 a b := by
    intro ⟨m,hm⟩
    rw [max_eq_right (sub_nonpos.mpr h),abs_zero,mul_zero,abs_one] at hm
    norm_num at hm
  apply almost
  rw [hr,hc,hnatToReal,hnatToReal,hyMap_germ,hyMap_germ,germ_div,← germ_const j ε]
  refine germ_le_iff.mpr (h.mono fun k hk => ?_)
  have:= hk.1
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hk.2

lemma raw_unit {x:Family α K} (h:∀ᶠ k in base j,IsUnit (x k)):
    IsUnit (c.ringMap K x) := by
  let y: Family α K:= fun k => Ring.inverse (x k)
  refine ⟨⟨_,c.ringMap K y,?_,?_⟩,rfl⟩
  · rw [← map_mul,← map_one (c.ringMap K)]
    exact c.raw_ext (h.mono fun k hk => Ring.mul_inverse_cancel _ hk)
  · rw [← map_mul,← map_one (c.ringMap K)]
    exact c.raw_ext (h.mono fun k hk => Ring.inverse_mul_cancel _ hk)

variable {D:Script} (p:HP D.S A)

def lift: Family α D.K →+* D.R:= (OpAlg.inflateHom p).comp (c.ringMap D.K)

lemma lift_pure (x:Family α D.K): (c.lift (D:=D) p x).Pure:=
  (OpAlg.inflate_pure p _).mpr (c.raw_pure _)

lemma lift_scalar (x:Sample → D.K):
    c.lift (D:=D) p (fun k => Matrix.diagonal (fun _ => x k)) =
      Op.scalar (germ j x) := by
  change Op.inflate p (c.ringMap D.K _)=_
  rw [c.scalar,OpAlg.inflate_scalar]

lemma lift_good {x:Family α D.K} {z:Sample → ℝ} {a:ℝ}
    (ha:0≤a) (hz:0≤germ j z) (hs:HasSt (germ j z/hnatToReal D.n) a)
    (hi:∀ᶠ k in base j,∀ i l,IsIntegral ℤ (x k i l))
    (hb:∀ᶠ k in base j,∀ i l (v:InfinitePlace D.K),
      ‖v.embedding (x k i l)‖≤Real.exp (z k)):
    (c.lift (D:=D) p x).Good D.n ∧ (c.lift (D:=D) p x).cost D.n≤a := by
  refine OpAlg.Bdd.good ((OpAlg.bdd_logHouse _).mono ?_)
    (OpAlg.finiteSupport_of_pure (c.lift_pure p x))
    ((OpAlg.inflate_integral p _).mpr (c.raw_integral hi)) hs ha
  exact (OpAlg.logHouse_inflate p _).trans_le ((c.raw_bdd hb).logHouse_le hz)
end Chart
end

section
open NumberField Classical Real

variable {I K:Type} [Fintype I] [Field K] [NumberField K]

private lemma redistribute {M:Matrix I I ℂ} {h:ℝ} (hp:0≤h)
    (hd:(Nat.card I: ℝ)≤exp h) (hm:∀ i j,‖M i j‖≤exp h)
    (s:Finset I) (hr:M.rank ≤ s.card):
    ∃ U V: Matrix I I ℂ,(∀ i j,‖U i j‖≤(exp h)^3) ∧
      (∀ i j,‖V i j‖≤(exp h)^3) ∧ (∀ i j,i ∉ s → V i j=0) ∧ M=U*V := by
  obtain ⟨a,b,t,ha,hb,hz,ht,rfl⟩:=
    OAI.NumberTheory.RankCircuits.Glaze.compress hp hd M hm
  obtain ⟨s',hs,he⟩:= Finset.le_card_iff_exists_subset_card.mp (ht.trans_le hr)
  obtain ⟨e,he⟩:= Equiv.Perm.exists_map_finset_eq t s' he.symm
  have eq: exp (h+h+h)=(exp h)^3 := by rw [exp_add,exp_add]; ring
  refine ⟨a.submatrix id e.symm,b.submatrix e.symm id,fun i j => (ha.entry ..).trans_eq eq,
    fun i j => (hb.entry ..).trans_eq eq,?_,?_⟩
  · intro i j hi
    apply hz
    intro hh
    apply hi
    exact hs (by rw [← he]; exact Finset.mem_map.mpr ⟨e.symm i,hh,e.apply_symm_apply i⟩)
  · ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ (fun k => by simp)

private lemma uniform_factors {h ε:ℝ} (hp:0≤h)
    (hd:(Nat.card I: ℝ)≤exp h) (M:InfinitePlace K → Matrix I I ℂ)
    (hm:∀ v i j,‖M v i j‖≤exp h) (hr:∀ v,((M v).rank: ℝ)≤ε*Fintype.card I):
    ∃ (s:Finset I) (U V:InfinitePlace K → Matrix I I ℂ),
      (s.card: ℝ)≤ε*Fintype.card I ∧
      (∀ v i j,‖U v i j‖≤(exp h)^3) ∧ (∀ v i j,‖V v i j‖≤(exp h)^3) ∧
      (∀ v i j,i ∉ s → V v i j=0) ∧ ∀ v,M v=U v*V v := by
  obtain ⟨v,hv⟩:= Finite.exists_max fun v => (M v).rank
  obtain ⟨s,_,e⟩:= Finset.le_card_iff_exists_subset_card.mp
    ((M v).rank_le_card_width.trans_eq Finset.card_univ.symm)
  choose U V hu hv' hz he using fun w => redistribute hp hd (hm w) s ((hv w).trans_eq e.symm)
  exact ⟨s,U,V,e.symm ▸ hr v,hu,hv',hz,he⟩

def Entry (z:ℝ) (x:Matrix I I K): Prop:=
  ∀ i j,IsIntegral ℤ (x i j) ∧ ∀ v: InfinitePlace K,‖v.embedding (x i j)‖≤z

def Rounded (H:ℝ) (x:Matrix I I K) (M:InfinitePlace K → Matrix I I ℂ): Prop:=
  ∀ i j,IsIntegral ℤ (x i j) ∧ ∀ v,‖M v i j - v.embedding (x i j)‖≤H

lemma round_matrix {H:ℝ} (hH:0≤H)
    (hc:∀ z: InfinitePlace K → ℂ,∃ a: K,IsIntegral ℤ a ∧
      ∀ v,‖z v - v.embedding a‖≤H)
    (M:InfinitePlace K → Matrix I I ℂ):
    ∃ x: Matrix I I K,Rounded H x M ∧ (∀ i j,(∀ v,M v i j=0) → x i j=0) := by
  have h (i j): ∃ a: K,(IsIntegral ℤ a ∧ ∀ v,‖M v i j - v.embedding a‖≤H) ∧
      ((∀ v,M v i j=0) → a=0) := by
    by_cases hz: ∀ v,M v i j=0
    · exact ⟨0,⟨isIntegral_zero,fun v => by simpa [hz]⟩,fun _ => rfl⟩
    · obtain ⟨a,ha⟩:= hc (fun v => M v i j)
      exact ⟨a,ha,fun hh => (hz hh).elim⟩
  choose x hx he using h
  exact ⟨Matrix.of x,hx,he⟩

private lemma round_bound {H P:ℝ} (hh:2≤H) (hp:1≤P) {x:Matrix I I K}
    {M:InfinitePlace K → Matrix I I ℂ} (hx:Rounded H x M)
    (hm:∀ v i j,‖M v i j‖≤P*H^3): Entry (P*H^4) x := by
  have h0: 0≤H := by linarith
  have hp': 0≤P := by linarith
  refine fun i j => ⟨(hx i j).1,fun v => ?_⟩
  have hk: H≤P*H^3:=
    (le_self_pow₀ (by linarith) (by decide:(3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hp)
  calc
    _≤‖M v i j‖+‖M v i j - v.embedding (x i j)‖ := by
      simpa using norm_sub_le (M v i j) (M v i j - v.embedding (x i j))
    _≤P*H^3+P*H^3:= add_le_add (hm ..) (((hx i j).2 v).trans hk)
    _≤P*H^4 := by nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤P*H^3 by positivity)]

end
end

section
open NumberField Classical Real

variable {I K:Type} [Fintype I] [Field K] [NumberField K]

private lemma product_error {H P:ℝ} (hh:2≤H) (hp:1≤P)
    (hd:(Fintype.card I:ℝ)≤H)
    {q r:ℂ} (hq:‖q‖=P) {u v y z:I → ℂ}
    (hr:‖q*(∑ i,u i*v i) - r‖≤H)
    (hu:∀ i,‖q*u i - y i‖≤H) (hv:∀ i,‖q*v i - z i‖≤H)
    (hy:∀ i,‖y i‖≤P*H^4) (hV:∀ i,‖v i‖≤H^3):
    ‖q*r - ∑ i,y i*z i‖≤P*H^8 := by
  have h0: 0≤H := by linarith
  have hp': 0≤P := by linarith
  have h1: 1≤H := by linarith
  have step (i): ‖q*(q*(u i*v i)) - y i*z i‖≤P*H^6 := by
    have e: q*(q*(u i*v i)) - y i*z i =
        (q*u i - y i)*(q*v i)+y i*(q*v i - z i) := by ring
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_mul,hq]
    calc
      _≤H*(P*H^4)+P*H^4*H := by
        have:= hu i
        have:= hv i
        have:= hy i
        have: ‖v i‖≤H^4:= (hV i).trans (pow_le_pow_right₀ h1 (by decide))
        gcongr
      _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤P*H^5 by positivity)]
  calc
    _≤‖q*r - q*(q*(∑ i,u i*v i))‖ +
        ‖q*(q*(∑ i,u i*v i)) - ∑ i,y i*z i‖:= norm_sub_le_norm_sub_add_norm_sub ..
    _≤P*H+Fintype.card I*(P*H^6) := by
      rw [← mul_sub,norm_mul,hq,norm_sub_rev r]
      refine add_le_add (mul_le_mul_of_nonneg_left hr hp') ?_
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine (norm_sum_le ..).trans ?_
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
    _≤P*H^7+H*(P*H^6) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by decide)) hp')
        (mul_le_mul_of_nonneg_right hd (by positivity))
    _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤P*H^7 by positivity)]

def diag (q:K): Matrix I I K:= Matrix.diagonal (fun _ => q)

def project (s:Finset I): Matrix I I K:=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

lemma project_mul (s:Finset I) (A:Matrix I I K) (i j:I):
    (project (K:=K) s*A) i j=if i ∈ s then A i j else 0 := by
  rw [project,Matrix.diagonal_mul]
  split <;> simp

lemma mul_project (s:Finset I) (A:Matrix I I K) (i j:I):
    (A*project (K:=K) s) i j=if j ∈ s then A i j else 0 := by
  rw [project,Matrix.mul_diagonal]
  split <;> simp

lemma project_rank (s:Finset I): (project (K:=K) s).rank=s.card := by
  rw [project,Matrix.rank_diagonal]
  simp

lemma project_entry (s:Finset I): Entry 1 (project (K:=K) s) := by
  intro i j
  simp only [project,Matrix.diagonal_apply]
  split_ifs <;> simp [isIntegral_zero,isIntegral_one]

structure Splinter (A:Matrix I I K) (R:InfinitePlace K → I → I → Prop)
    (q:K) (P H ε:ℝ) where
  E: Matrix I I K
  Y: Matrix I I K
  Z: Matrix I I K
  s: Finset I
  rank: (s.card: ℝ)≤ε*Fintype.card I
  support: project s*Z=Z
  main: Entry (P*H^8) E
  off: ∀ v i j,¬ R v i j → ‖v.embedding (E i j)‖≤H^2
  left: Entry (P*H^8) Y
  right: Entry (P*H^8) Z
  rest: Entry (P*H^8) (diag q*(A-E) - Y*Z)

lemma splinter {P h ε:ℝ} (hh:2≤exp h) (hp:1≤P)
    (hd:(Fintype.card I: ℝ)≤exp h) {q:K} (hi:IsIntegral ℤ q)
    (hq:∀ v: InfinitePlace K,‖v.embedding q‖=P)
    (hc:∀ z: InfinitePlace K → ℂ,∃ a: K,IsIntegral ℤ a ∧
      ∀ v,‖z v - v.embedding a‖≤exp h)
    {A:Matrix I I K} (ha:Entry P A)
    (R:InfinitePlace K → I → I → Prop)
    (hl:∀ v,∃ M: Matrix I I ℂ,(M.rank:ℝ)≤ε*Fintype.card I ∧
      ∀ i j,‖(if R v i j then 0 else v.embedding (A i j)) - v.embedding q*M i j‖≤1):
    Nonempty (Splinter A R q P (exp h) ε) := by
  let H:= exp h
  have h0: 0≤H:= exp_nonneg _
  have hp': 0<P := by linarith
  have h1: 1≤H := by dsimp [H]; linarith
  have hh': 2≤H:= hh
  choose M hr he using hl
  have hm (v) (i j:I): ‖M v i j‖≤H := by
    apply le_of_mul_le_mul_left _ hp'
    rw [← hq v,← norm_mul,hq v]
    let z:= if R v i j then (0:ℂ) else v.embedding (A i j)
    have hz: ‖z‖≤P := by unfold z; split <;> [simpa using hp'.le; exact (ha i j).2 v]
    calc
      _≤‖z‖+‖z - v.embedding q*M v i j‖ := by simpa using norm_sub_le z (z - v.embedding q*M v i j)
      _≤P+1:= add_le_add hz (he v i j)
      _≤P*H := by nlinarith
  obtain ⟨s,U,V,hs,hU,hV,hz,e⟩:= uniform_factors (one_le_exp_iff.mp h1)
    (by simpa [Nat.card_eq_fintype_card] using hd) M hm hr
  let scale (N:InfinitePlace K → Matrix I I ℂ) (v:InfinitePlace K):= v.embedding q • N v
  obtain ⟨B,hB,_⟩:= round_matrix h0 hc (scale M)
  obtain ⟨Y,hY,_⟩:= round_matrix h0 hc (scale U)
  obtain ⟨Z,hZ,hZ0⟩:= round_matrix h0 hc (scale V)
  have bound {N:InfinitePlace K → Matrix I I ℂ} {X:Matrix I I K}
      (hX:Rounded H X (scale N)) (hn:∀ v i j,‖N v i j‖≤H^3): Entry (P*H^4) X := by
    refine round_bound hh' hp hX fun v i j => ?_
    change ‖v.embedding q*N v i j‖≤_
    rw [norm_mul,hq]
    exact mul_le_mul_of_nonneg_left (hn ..) hp'.le
  have hb:= bound hB (fun v i j => (hm v i j).trans (le_self_pow₀ h1 (by decide)))
  have hy:= bound hY hU
  have hl': P*H^4≤P*H^8 := by gcongr <;> norm_num
  have enlarge {X:Matrix I I K} (hx:Entry (P*H^4) X): Entry (P*H^8) X:=
    fun i j => ⟨(hx i j).1,fun v => ((hx i j).2 v).trans hl'⟩
  refine ⟨⟨A-B,Y,Z,s,hs,?_,?_,?_,enlarge hy,enlarge (bound hZ hV),?_⟩⟩
  · ext i j
    rw [project_mul]
    split
    · rfl
    · rename_i hi'
      exact (hZ0 i j fun v => by simp [scale,hz v i j hi']).symm
  · refine fun i j => ⟨(ha i j).1.sub (hb i j).1,fun v => ?_⟩
    rw [Matrix.sub_apply,map_sub]
    refine (norm_sub_le ..).trans ((add_le_add ((ha i j).2 v) ((hb i j).2 v)).trans ?_)
    have h4: 1≤H^4:= one_le_pow₀ h1
    calc
      _≤P*H^4+P*H^4 := by gcongr; exact le_mul_of_one_le_right hp'.le h4
      _≤P*H^5 := by nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0≤P*H^4 by positivity)]
      _≤_:= mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) hp'.le
  · intro v i j hn
    have ha':= he v i j
    rw [if_neg hn] at ha'
    rw [Matrix.sub_apply,map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v.embedding q*M v i j) _).trans
      ((add_le_add ha' ((hB i j).2 v)).trans ?_)
    change 1+H≤H^2
    nlinarith
  · rw [sub_sub_cancel]
    intro i j
    rw [Matrix.sub_apply,diag,Matrix.diagonal_mul,Matrix.mul_apply]
    refine ⟨(hi.mul (hb i j).1).sub (IsIntegral.sum _ fun k _ =>
      (hy i k).1.mul (hZ k j).1),fun v => ?_⟩
    rw [map_sub,map_mul,map_sum]
    simp_rw [map_mul]
    have eq:= (hB i j).2 v
    change ‖v.embedding q*M v i j - _‖≤H at eq
    rw [e,Matrix.mul_apply] at eq
    exact product_error hh' hp hd (hq v) eq (fun k => (hY i k).2 v)
      (fun k => (hZ k j).2 v) (fun k => (hy i k).2 v) (fun k => hV v k j)

end
end

section
open ShaAvJetsComplete
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField

namespace Chart
variable {A:NSA.Obj.{0}} [HIdx A] {j:ShelfModel.Stage} {α:Sample → Type}
    [fv:∀ k,Fintype (α k)] [dv:∀ k,DecidableEq (α k)] (c:Chart A j α)
    {D:Script} (p:HP D.S A)

lemma lift_ext {x y:Family α D.K} (h:∀ᶠ k in base j,x k=y k):
    c.lift (D:=D) p x=c.lift (D:=D) p y:=
  congrArg (Op.inflate p) (c.raw_ext h)

lemma lift_rank {x:Family α D.K} {ε:ℝ} (h:∀ᶠ k in base j,Nonempty (α k) ∧
      ((x k).rank: ℝ)≤ε*Fintype.card (α k)):
    (c.lift (D:=D) p x).rank≤ε := by
  haveI: Nonempty A:= (inferInstance:Nonempty D.S).map (fun i => hpGet p i)
  exact (OpAlg.rank_inflate p _).trans_le (c.raw_rank h)

lemma lift_unit {x:Family α D.K} (h:∀ᶠ k in base j,IsUnit (x k)):
    IsUnit (c.lift (D:=D) p x):= OpAlg.inflate_isUnit p (c.raw_unit h)

lemma lift_entry {x:Family α D.K} {z:Sample → ℝ} {a:ℝ}
    (ha:0≤a) (hz:∀ᶠ k in base j,0≤z k) (hs:HasSt (germ j z/hnatToReal D.n) a)
    (hb:∀ᶠ k in base j,Entry (Real.exp (z k)) (x k)):
    (c.lift (D:=D) p x).Good D.n ∧ (c.lift (D:=D) p x).cost D.n≤a:=
  c.lift_good p ha ((germ_const j 0).symm.trans_le (germ_le_iff.mpr hz)) hs
    (hb.mono fun _ hk i l => (hk i l).1) (hb.mono fun _ hk i l => (hk i l).2)

lemma card_small (D:Script) (p:HP D.S A):
    Much 2 (hlog (hnatToReal (hcard A))) (hnatToReal D.n) := by
  obtain ⟨r,α₀,β,fS,dS,fA,dA,xv,mv,hS,hA,hfS,hdS,hfA,hdA,hX,hM⟩:=
    OpAlg.inflate_repr p (0:Op A D.K Gate)
  have hne: ∀ᶠ k in base r,Nonempty (α₀ k) := by
    obtain ⟨s⟩:= (inferInstance:Nonempty D.S)
    obtain ⟨q,sv,_⟩:= exists_pay ((tok_payload s).trans hS)
    rw [← eventually_reidx_iff q (fun k => Nonempty (α₀ k))]
    exact Eventually.of_forall fun k => ⟨sv k⟩
  apply Much.of_le_pow (Fits.small (S:=D.S) (n:=D.n)) (k:=0)
  have eA: hcard A=germ r (fun k => Nat.card (β k)) := by unfold hcard; rw [hA]; rfl
  have eS: hcard D.S=germ r (fun k => Nat.card (α₀ k)) := by unfold hcard; rw [hS]; rfl
  rw [pow_zero,one_mul,eA,eS,hnatToReal,hnatToReal,hyMap_germ,hyMap_germ,hlog,hlog,
    hyMap_germ,hyMap_germ]
  have hpos: 0≤germ r (fun k => Real.log (Nat.card (β k): ℝ)) := by
    rw [show (0:Hy ℝ)=germ r (fun _ => (0:ℝ)) from (germ_const r 0).symm]
    refine germ_le_iff.mpr (hne.mono fun k hk => ?_)
    letI:= fA k
    have:= hk.map (xv k).get
    exact Real.log_nonneg (by exact_mod_cast Nat.card_pos (α:=β k))
  rw [abs_of_nonneg hpos]
  refine le_trans ?_ (le_abs_self _)
  refine germ_le_iff.mpr (hne.mono fun k hk => ?_)
  letI:= fS k
  letI:= fA k
  have:= hk.map (xv k).get
  exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective (xv k).get
      (fun y => ⟨(xv k).put hk.some y,(xv k).get_put _ _⟩)))

include c in
lemma log_card: hlog (hnatToReal (hcard A)) =
    germ j (fun k => Real.log (Fintype.card (α k): ℝ)) := by
  have e: hcard A=germ j (fun k => Fintype.card (α k)) := by
    unfold hcard
    rw [c.tok]
    change germ j (fun k => Nat.card (α k))=_
    exact germ_eq_iff.mpr (Eventually.of_forall fun k => Nat.card_eq_fintype_card)
  rw [e,hnatToReal,hyMap_germ,hlog,hyMap_germ]
end Chart

open JetsW3
variable {u:ParamV} {d:ℕ} [NeZero d] {j:Hy ℕ}

def coordIdx (u:ParamV) (d:ℕ) [NeZero d] (j:Hy ℕ): HIdx (HCoordV u d j):=
  hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim+1)) j)) (hidxHFin j))

local instance coordIdx': HIdx (HCoordV u d j):= coordIdx u d j

lemma coord_tok (u:ParamV) (d:ℕ) {st:ShelfModel.Stage} {jv:Sample → ℕ} (hj:j=germ st jv):
    (HCoordV u d j).token=GermKit.g st (fun k => CoordV u d (jv k)) := by
  have hjg: GermKit.g st jv=germEquiv ℕ j := by
    rw [hj]; exact ((germEquiv ℕ).apply_symm_apply _).symm
  rw [HCoordV,HPadV,ProdObj,ProdObj,obj₂,obj₂,NSA.Obj.token_ofToken,NSA.Obj.token_ofToken,
    HFin,HFin,NSA.Obj.token_ofToken,NSA.Obj.token_ofToken,fixed_tok_g' (pGrid u d) st]
  have hpow:= germEquiv_hyMap_g' (fun m:ℕ => m ^ (u.dim+1)) hjg
  change G.map₂ Prod _ (G.map₂ Prod
    (G.map Fin (germEquiv ℕ (hyMap (fun m => m ^ (u.dim+1)) j)))
    (G.map Fin (germEquiv ℕ j)))=_
  rw [hpow,← hjg]; rfl

lemma pay_nat {st st':ShelfModel.Stage} {jv jv':Sample → ℕ}
    (e:germ st jv=germ st' jv') {β:ℕ → Type} (f:∀ a,β a):
    pay st (fun k => f (jv k))=pay st' (fun k => f (jv' k)) := by
  let r:= Reidx.grow (ShelfModel.Stage.le_joint_left st st')
  let r':= Reidx.grow (ShelfModel.Stage.le_joint_right st st')
  have h:= germ_eq_iff.mp ((germ_reidx r jv).trans (e.trans (germ_reidx r' jv').symm))
  rw [← pay_reidx r,← pay_reidx r']
  exact geq.mpr (h.mono fun k hk => by dsimp only; rw [hk])

variable {st:ShelfModel.Stage} {jv:Sample → ℕ}
    {K:Amb} [NumberField K] [IsGalois ℚ K] {B:ArenaV u K}

lemma tor_raw (J:ArchKitV B) (x:pΓ u) (hj:j=germ st jv)
    (c:Chart (HCoordV u d j) st (fun k => CoordV u d (jv k))):
    J.torOp d j x=c.ringMap K (fun k => J.tor d (jv k) x) := by
  let sj:= g_surj ℕ (germEquiv ℕ j)
  let σ:= sj.choose
  let f:= sj.choose_spec.choose
  have hj': j=germ σ f:=
    (germEquiv ℕ).injective (sj.choose_spec.choose_spec.symm.trans (by simp [germ,σ,f]))
  let A:= HCoordV u d j
  have he: (HMatrix A A K).token =
      GermKit.g σ (fun k => Matrix (CoordV u d (f k)) (CoordV u d (f k)) K) := by
    rw [HMatrix,obj₂,NSA.Obj.token_ofToken,coord_tok u d hj']; rfl
  have h: payload (fromPayload (HMatrix A A K) (pay σ (fun k => J.tor d (f k) x))
      ((tok_pay ..).trans he.symm))=pay σ (fun k => J.tor d (f k) x):= payload_fromPayload ..
  have e:= h.trans (pay_nat (hj'.symm.trans hj)
    (β:=fun l => Matrix (CoordV u d l) (CoordV u d l) K) (fun l => J.tor d l x))
  exact OpAlg.op_eq_of_pay (OpExt.ofMatrix_pay c.tok e) (c.raw_pay _) (Eventually.of_forall fun _ => rfl)

lemma twist_pay (K:Amb) (g:pGrid u d → Gate)
    (hj:j=germ st jv) (c:Chart (HCoordV u d j) st (fun k => CoordV u d (jv k))):
    payload (twistV (K:=K) u d j g)=pay st
      (fun k => Matrix.diagonal (fun i:CoordV u d (jv k) => MonoidAlgebra.single (g i.1) (1:K))) := by
  let sj:= g_surj ℕ (germEquiv ℕ j)
  let σ:= sj.choose
  let f:= sj.choose_spec.choose
  have hj': j=germ σ f:=
    (germEquiv ℕ).injective (sj.choose_spec.choose_spec.symm.trans (by simp [germ,σ,f]))
  have he: (Arr (HCoordV u d j) (fixed Gate)).token =
      GermKit.g σ (fun k => CoordV u d (f k) → Gate) := by
    rw [Arr,obj₂,NSA.Obj.token_ofToken,coord_tok u d hj',fixed_tok_g' Gate σ]; rfl
  have h: payload (fromPayload (Arr (HCoordV u d j) (fixed Gate))
      (pay σ (fun k (i:CoordV u d (f k)) => g i.1)) ((tok_pay ..).trans he.symm)) =
      pay σ (fun k (i:CoordV u d (f k)) => g i.1):= payload_fromPayload ..
  exact OpExt.control_pay c.tok c.dec (h.trans (pay_nat (hj'.symm.trans hj)
    (β:=fun l => CoordV u d l → Gate) (fun _ i => g i.1)))

end
end

section
open ShaAvJetsComplete
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField Real

lemma standard_choice {j:ShelfModel.Stage} {β:Type} [Finite β] {P:Sample → β → Prop}
    (h:∀ᶠ k in base j,∃ b,P k b): ∃ b,∀ᶠ k in base j,P k b := by
  by_contra hn
  push Not at hn
  have en (b:β): ∀ᶠ k in base j,¬ P k b:= hn b
  obtain ⟨k,⟨b,hb⟩,hnk⟩:= (h.and (eventually_all.mpr en)).exists
  exact hnk b hb

lemma scale_off {I:Type} [Fintype I] {ε τ:ℝ} {q z:ℂ} (hq:q ≠ 0) (hz:‖z‖≤exp τ)
    (f:I → I → ℂ) (R:I → I → Prop) (g:I → I → ℂ)
    (hg:∀ i l,g i l=z*f i l)
    {M:Matrix I I ℂ} (hm:(M.rank:ℝ)≤ε*Fintype.card I)
    (he:∀ i l,‖(if R i l then 0 else f i l) - M i l‖≤exp (-τ)):
    ∃ N: Matrix I I ℂ,(N.rank:ℝ)≤ε*Fintype.card I ∧
      ∀ i l,‖(if R i l then 0 else g i l) - q*N i l‖≤1 := by
  refine ⟨Matrix.diagonal (fun _ => z/q)*M,
    (Nat.cast_le.mpr (Matrix.rank_mul_le_right ..)).trans hm,fun i l => ?_⟩
  have e: (if R i l then 0 else g i l) -
      q*((z/q)*M i l)=z*((if R i l then 0 else f i l) - M i l) := by
    rw [hg]
    split <;> field_simp <;> ring
  rw [Matrix.diagonal_mul,e,norm_mul]
  exact (mul_le_mul hz (he i l) (norm_nonneg _) (exp_nonneg _)).trans_eq
    (by rw [← exp_add,add_neg_cancel,exp_zero])

lemma scale_entry {I K:Type} [Fintype I] [Field K] [NumberField K] {V:K}
    {x y z:ℝ} {M:Matrix I I K} (hi:IsIntegral ℤ V)
    (hv:∀ v: InfinitePlace K,‖v.embedding V‖=exp z)
    (h:z+x≤y) (hm:Entry (exp x) M): Entry (exp y) (diag V*M) := by
  intro i l
  rw [diag,Matrix.diagonal_mul]
  refine ⟨hi.mul (hm i l).1,fun v => ?_⟩
  rw [map_mul,norm_mul,hv]
  exact (mul_le_mul_of_nonneg_left ((hm i l).2 v) (exp_nonneg z)).trans
    (by rw [← exp_add]; exact exp_le_exp.mpr h)

lemma full_unit {I K:Type} [Fintype I] [DecidableEq I] [Field K]
    {M:Matrix I I K} (h:M.rank=Fintype.card I): IsUnit M:=
  Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr h)

variable {D:Script} {j:ShelfModel.Stage} {nv:Sample → ℕ}
    (hn:D.n=germ j nv)

include hn in
lemma has_ratio (a:ℝ):
    HasSt (germ j (fun k => (nv k:ℝ)*a)/hnatToReal D.n) a := by
  have e: hnatToReal D.n=germ j (fun k => (nv k:ℝ)) := by rw [hn,hnatToReal,hyMap_germ]
  rw [← germ_mul,germ_const,← e,mul_comm,mul_div_cancel_right₀ _
    (cast_pos (Fits.large (S:=D.S) (n:=D.n))).ne']
  exact HasSt.of_std a

lemma ratio_lt {x y:Sample → ℝ} {a b:ℝ}
    (hx:HasSt (germ j x/hnatToReal D.n) a)
    (hy:HasSt (germ j y/hnatToReal D.n) b) (h:a<b):
    ∀ᶠ k in base j,x k<y k:=
  germ_lt_iff.mp ((div_lt_div_iff_of_pos_right (cast_pos (Fits.large (S:=D.S) (n:=D.n)))).mp
    (Conjectures.Bsd.FsRebuildFixed.OpExt.hasSt_strict_lt hx hy h))

include hn in
lemma dyadic_large {a:ℝ} (ha:0<a):
    ∀ᶠ k in base j,1≤(nv k:ℝ)*a ∧
      (nv k:ℝ)*a≤upDy ((nv k:ℝ)*a) ∧
      (upDy ((nv k:ℝ)*a):ℝ)≤2*((nv k:ℝ)*a) := by
  have hs: HasSt (germ j (fun _ => (1:ℝ))/hnatToReal D.n) 0 := by
    rw [germ_const,std_one]
    change Much 2 (1/hnatToReal D.n - std 0) 1
    rw [std_zero,sub_zero]
    intro ⟨m,hm⟩
    have hp:= cast_pos (Fits.large (S:=D.S) (n:=D.n))
    apply Fits.large (S:=D.S) (n:=D.n)
    refine ⟨m,?_⟩
    rw [abs_div,abs_one,abs_of_pos hp,mul_one_div] at hm
    simpa only [abs_of_pos hp,abs_one,mul_one,one_mul] using (le_div_iff₀ hp).mp hm
  filter_upwards [ratio_lt (D:=D) hs (has_ratio hn a) ha] with k hk
  refine ⟨hk.le,?_⟩
  simpa [upDy,max_eq_right hk.le] using (upDySpec ((nv k:ℝ)*a)).property.2

include hn in
lemma tor_eventually {u:ParamV} {d:ℕ} [NeZero d] {K:Amb} [NumberField K]
    [IsGalois ℚ K] {B:ArenaV u K} (J:ArchKitV B) {a:ℝ} (ha:0<a)
    (hd:d ∣ u.D) (hlt:d<u.D) (x:pΓ u):
    ∀ᶠ k in base j,TorGoodV B d (upDy ((nv k:ℝ)*a)) x (J.tor d (upDy ((nv k:ℝ)*a)) x) := by
  have h:= JetsW3.upDy_sized (S:=D.S) (n:=D.n) ha
  obtain ⟨r,f,hf,he⟩:= h.dyadic_atTop (P:=fun l => TorGoodV B d l x (J.tor d l x))
    ((J.tor_good d hd hlt).mono fun _ h' e => h' e x)
  let q:= Reidx.grow (ShelfModel.Stage.le_joint_left j r)
  let q':= Reidx.grow (ShelfModel.Stage.le_joint_right j r)
  have e: dyLen D.n a=germ j (fun k => upDy ((nv k:ℝ)*a)) := by rw [hn,dyLen,hyMap_germ]
  have h':= germ_eq_iff.mp ((germ_reidx q (fun k => upDy ((nv k:ℝ)*a))).trans
    (e.symm.trans (hf.trans (germ_reidx q' f).symm)))
  rw [← eventually_reidx_iff q]
  exact (h'.and ((eventually_reidx_iff q' _).mpr he)).mono fun k hk => by rw [hk.1]; exact hk.2

end
end ShaAvActivationPrimer.Arch.Paint

/- Rank lattice facts via ShaActivationUpper.AU01LowerInterfaceAndExtract,
   copyright 2026 Contributors. -/
namespace ShaAvActivationPrimer
open Stage Stage.Obj
variable {L α:Type*} [RankLat L]
lemma len_sum (s:Finset α) (x:α → L):
    len (s.sup x)≤∑ i ∈ s,len (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [len_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← len_val]
    exact le_add_of_nonneg_left (len_nonneg _)

/-- Directness defect. -/
def redundancy (s:Finset α) (x:α → L):=
  (∑ i ∈ s,len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s:Finset α) (x:α → L): 0≤redundancy s x:=
  sub_nonneg.mpr (len_sum ..)

lemma len_sum_eq (s:Finset α) (x:α → L):
    len (s.sup x)=(∑ i ∈ s,len (x i)) - redundancy s x:=
  (sub_sub_cancel _ _).symm


variable {s t:Finset α}
lemma redundancy_union [DecidableEq α] (h:Disjoint s t) (x:α → L):
    redundancy (s ∪ t) x=redundancy s x+redundancy t x+len (s.sup x ⊓ t.sup x) := by
  unfold redundancy
  rw [Finset.sum_union h,Finset.sup_union]
  linarith [len_val (s.sup x) (t.sup x)]
end ShaAvActivationPrimer
end Conjectures.Bsd
