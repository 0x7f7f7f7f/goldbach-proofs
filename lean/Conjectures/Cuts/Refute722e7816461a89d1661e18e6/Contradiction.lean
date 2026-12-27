import Mathlib
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.C07JointV5
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C07PhaseV
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det
import Conjectures.Cuts.Refute722e7816461a89d1661e18e6.Coordinates
import Conjectures.Cuts.Refute722e7816461a89d1661e18e6.Tests

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM definitions from the frozen BSD spine and its verified dependencies. -/

/-! Split objects and vertical ranks for the successful V5 knit. -/

noncomputable section
namespace Conjectures.Bsd.Front709.Slice

open SeedC03 SeedC03.Sheet SeedC04
open SeedC03.HeckeWeil.AR
open RadcomC06Faithful RadcomMegaC07C08
open SpineP677.ProdActV5

section Knit

variable {T : SeedEcTower.Tower} {C : Sheet}

/-- Either branch in the definition of fill agrees with F on its domain. -/
theorem up_obj (F : TowerUnified.Pen T C) {u : SeedEcTower.HMat ℕ} (hu : u ∈ F.dom) :
    (up F).obj u = F.obj u := by
  classical
  change (if h : ∃ G, Fills G F then h.choose else F).obj u = F.obj u
  split_ifs with h
  · exact h.choose_spec.toEqOn.obj hu
  · rfl

variable {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]

/-- Exactly the existential for the epsilon used by boxAct. -/
def KnitOK (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) : Prop :=
  ∃ K : TowerUnified.Pen T (R W P),
    K.supp = F.supp ∪ G.supp ∧ K.dom = PenExt.boxDom F.dom G.dom ∧ K.Act ∧
    Slices K F.dom G.dom (fun c => actR F (G.obj c)) (fun u => actL G (F.obj u))

theorem prodAct_obj {F : TowerUnified.Pen T (R W P)} {G : TowerUnified.Pen T (cohN W)}
    (hk : KnitOK F G) {u c : SeedEcTower.HMat ℕ} (hu : u ∈ F.dom) (hc : c ∈ G.dom) :
    (prodAct F G).obj (u + c) = CohExt.rActOb W P (F.obj u) (G.obj c) := by
  have hmem : u + c ∈ (boxAct F G).dom := ⟨u, hu, c, hc, rfl⟩
  refine (up_obj (boxAct F G) hmem).trans ?_
  letI : Nonempty (TowerUnified.Pen T (R W P)) := ⟨F⟩
  unfold KnitOK at hk
  exact (Classical.epsilon_spec hk).2.2.2.obj_left hu hc

end Knit

section Tensor

theorem eta_mul (W : Coh) [W.Strict] (X Y : W.C.Ob) :
    W.η.ob (X * Y) = W.η.ob X * W.η.ob Y := by
  have hs : Arr.On (W.η.split X Y) (W.η.ob (X * Y))
      (W.η.ob X * W.η.ob Y) := W.η.splits.split_on X Y
  rw [Sheet.Map.StrictMul.split_id (F := W.η) X Y
    (Sheet.Map.Total.all (F := W.η) X) (Sheet.Map.Total.all (F := W.η) Y)] at hs
  exact hs.src.symm

theorem tensor_rk {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  change len (X * Y).full = len X.full * len Y.full
  rw [Rectangle.full_mul]
  exact ProductLength.len_mul le_rfl le_rfl

variable (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]

/-- The same length used in wallIsRatFixed. -/
abbrev rRank (X : (R W P).Ob) : ℝ :=
  @Ob.rk (R W P) (rpack W P).length X

theorem rf_isRF (X : (R W P).Ob) : (rf W X).IsRF P :=
  ((rack W P).range (rf W X)).mp ⟨X, rfl⟩

/-- Witness the simultaneous vertex condition defining rActOb. -/
theorem rActOb_obj (X : (R W P).Ob) (Y : (cohN W).Ob) (i : SlotV) :
    (rf W (CohExt.rActOb W P X Y)).obj i = (rf W X).obj i * Y.1 := by
  have hr : ((rf W X).right Y.1).IsRF P :=
    RRegular.right (W := W) (P := P) (rf_isRF W P X) Y.2
  obtain ⟨Z, hZ⟩ := ((rack W P).range ((rf W X).right Y.1)).mpr hr
  have hex : ∃ U : (R W P).Ob, ∀ j : SlotV, (rf W U).obj j = (rf W X).obj j * Y.1 :=
    ⟨Z, fun j => congrArg (fun L : W.C.RF => L.obj j) hZ⟩
  exact Classical.epsilon_spec hex i

theorem rf_slot_rk (X : (R W P).Ob) (B : Box) (w : ℝ) :
    W.r ((rf W X).S B w) = rRank W P X * B.mass :=
  ((rf_isRF W P X).rank_S B w).trans
    (congrArg (fun a : ℝ => a * B.mass) ((rpack W P).rho X).symm)

theorem tensor_slot_rk (X : (R W P).Ob) (Y : W.C.Ob) (B : Box) (w : ℝ) :
    (W.η.ob ((rf W X).S B w) * W.η.ob Y).rk = rRank W P X * B.mass * W.r Y := by
  rw [tensor_rk]
  exact congrArg (fun a : ℝ => a * W.r Y) (rf_slot_rk W P X B w)

end Tensor

section Joint

variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {v : VMark T h W P} {z ys : Finset ℕ} {u c : SeedEcTower.HMat ℕ}

abbrev Success (v : VMark T h W P) (z : Finset ℕ) : Prop :=
  KnitOK v.V (CohExt.nmarker W T z)

theorem joint_obj (hk : Success v z) (hu : u ∈ v.V.dom)
    (hc : c ∈ (CohExt.nmarker W T z).dom) :
    (jointV5 v z).obj (u + c) =
      CohExt.rActOb W P (v.V.obj u) ((CohExt.nmarker W T z).obj c) :=
  prodAct_obj hk hu hc

/-- The horizontal factor is the actual neutral marker, including its zero branch. -/
theorem slot_obj (hk : Success v z) (hu : u ∈ v.V.dom)
    (hc : c ∈ (CohExt.nmarker W T z).dom) (B : Box) (w : ℝ) :
    ((slotV5 v z B w).push W.η).obj (u + c) =
      W.η.ob ((rf W (v.V.obj u)).S B w) * W.η.ob ((CohExt.nmarker W T z).obj c).1 := by
  change W.η.ob ((rf W ((jointV5 v z).obj (u + c))).obj (.slot B w)) = _
  rw [joint_obj hk hu hc, rActOb_obj, eta_mul]

theorem slot_rk (hk : Success v z) (hu : u ∈ v.V.dom)
    (hc : c ∈ (CohExt.nmarker W T z).dom) (B : Box) (w : ℝ) :
    (((slotV5 v z B w).push W.η).obj (u + c)).rk =
      rRank W P (v.V.obj u) * B.mass * W.r ((CohExt.nmarker W T z).obj c).1 :=
  (congrArg (fun X : W.G.Ob => X.rk) (slot_obj hk hu hc B w)).trans
    (tensor_slot_rk W P (v.V.obj u) ((CohExt.nmarker W T z).obj c).1 B w)

open scoped Classical in
theorem nmarker_obj (W : Coh) [Coords W] (T : SeedEcTower.Tower) [T.CoreBridge]
    (z : Finset ℕ) (c : SeedEcTower.HMat ℕ) :
    (CohExt.nmarker W T z).obj c =
      if hn : W.Neutral (CohExt.horiz W T.E c) then ⟨CohExt.horiz W T.E c, hn⟩ else 0 :=
  rfl

theorem nmarker_val (hn : W.Neutral (CohExt.horiz W T.E c)) (z : Finset ℕ) :
    ((CohExt.nmarker W T z).obj c).1 = CohExt.horiz W T.E c := by
  classical
  erw [nmarker_obj, dif_pos hn]

theorem nmarker_r_zero (hn : ¬ W.Neutral (CohExt.horiz W T.E c)) (z : Finset ℕ) :
    W.r ((CohExt.nmarker W T z).obj c).1 = 0 := by
  classical
  erw [nmarker_obj, dif_neg hn]
  change (W.η.ob 0).rk = 0
  rw [Sheet.Map.StrictAdd.zero (F := W.η), Ob.rk_zero]

theorem slot_rk_of_not_neutral (hk : Success v z) (hu : u ∈ v.V.dom)
    (hc : c ∈ (CohExt.nmarker W T z).dom) (hn : ¬ W.Neutral (CohExt.horiz W T.E c))
    (B : Box) (w : ℝ) :
    (((slotV5 v z B w).push W.η).obj (u + c)).rk = 0 := by
  rw [slot_rk hk hu hc, nmarker_r_zero hn, mul_zero]

/-- For a positive diagonal vertical width, rewrite the vertical factor as the
packet fibre. The horizontal identification uses neutrality explicitly. -/
theorem slot_obj_of_dp (hk : Success v z) (hv : v.Actions ys) (hu : hmatDP u ys)
    (hc : c ∈ (CohExt.nmarker W T z).dom) (hn : W.Neutral (CohExt.horiz W T.E c))
    (B : Box) (w : ℝ) :
    ((slotV5 v z B w).push W.η).obj (u + c) =
      PacketRFExt.gS v.q ((TowerUnified.HMatEquiv ℕ).symm u) B w *
        W.η.ob (CohExt.horiz W T.E c) := by
  have hmem : u ∈ v.V.dom := by
    rw [hv.pd_dom]
    exact ⟨hu.1, hu.2.1⟩
  rw [slot_obj hk hmem hc, hv.obj hu, nmarker_val hn] <;> rfl

end Joint

section Differences

variable {T : SeedEcTower.Tower} {C : Sheet}

/-- The column has source F(u) and target F(u+d) plus F(u+d).
The target of the row is F(u+d+d), even without a membership proof there. -/
theorem pen_rk_step [C.Length] (F : TowerUnified.Pen T C) {u d : SeedEcTower.HMat ℕ}
    {s t : T.A}
    (he : (F.col u d s t).Mono ∧ Sheet.Exact (F.col u d s t) (F.row u d s t) ∧
      (F.row u d s t).Epi) :
    2 * (F.obj (u + d)).rk = (F.obj u).rk + (F.obj (u + d + d)).rk := by
  have se : Sheet.ShortExact (F.col u d s t) (F.row u d s t) :=
    { toExact := he.2.1, mono := he.1, epi := he.2.2 }
  have hr := se.rk_eq
  change ((F.map u (u + d) s).tgt.plus (F.map u (u + d) t).tgt).rk =
    (F.map u (u + d) s).src.rk + (F.map (u + d) (u + d + d) t).tgt.rk at hr
  simpa only [TowerUnified.Pen.src_map, TowerUnified.Pen.tgt_map, Ob.rk_plus, two_mul] using hr

/-- Precisely the pd field of VMark.Actions, with the pen left arbitrary. -/
abbrev HasPD (F : TowerUnified.Pen T C) : Prop :=
  ∀ ⦃u d : SeedEcTower.HMat ℕ⦄ ⦃s t : T.A⦄,
    u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t →
    (F.col u d s t).Mono ∧ Sheet.Exact (F.col u d s t) (F.row u d s t) ∧
    (F.row u d s t).Epi

private theorem second_of_step {a b c : ℝ} (h : 2 * b = a + c) :
    c - 2 * b + a = 0 := by
  linarith only [h]

private theorem four_of_steps {a b c e : ℝ}
    (h₀ : 2 * b = a + c) (h₁ : 2 * c = b + e) :
    c = 2 * b - a ∧ e = 3 * b - 2 * a := by
  constructor <;> linarith only [h₀, h₁]

variable [T.Laws] {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]
    {F : TowerUnified.Pen T (R W P)}

/-- One use of pd suffices. This version only takes the pd field, and has no
bridge, coordinates, marker, or knit hypotheses. -/
theorem pd_rk_step (pd : HasPD F)
    {u d : SeedEcTower.HMat ℕ} (hu : u ∈ F.dom) (hon : d.On F.supp) (hs : d.Step) :
    2 * rRank W P (F.obj (u + d)) =
      rRank W P (F.obj u) + rRank W P (F.obj (u + d + d)) := by
  letI : (R W P).Length := (rpack W P).length
  obtain ⟨s, t, hp⟩ := SeedEcTower.Tower.Laws.exists_pencil (T := T) hs
  exact pen_rk_step F (u := u) (d := d) (s := s) (t := t) (pd hu hon hs hp)

theorem pd_second_diff (pd : HasPD F) {u d : SeedEcTower.HMat ℕ}
    (hu : u ∈ F.dom) (hon : d.On F.supp) (hs : d.Step) :
    rRank W P (F.obj (u + d + d)) - 2 * rRank W P (F.obj (u + d)) +
      rRank W P (F.obj u) = 0 :=
  second_of_step (pd_rk_step pd hu hon hs)

theorem pd_rk_four (pd : HasPD F) {u d : SeedEcTower.HMat ℕ}
    (hu : u ∈ F.dom) (hu' : u + d ∈ F.dom) (hon : d.On F.supp) (hs : d.Step) :
    rRank W P (F.obj (u + d + d)) =
      2 * rRank W P (F.obj (u + d)) - rRank W P (F.obj u) ∧
    rRank W P (F.obj (u + d + d + d)) =
      3 * rRank W P (F.obj (u + d)) - 2 * rRank W P (F.obj u) :=
  four_of_steps (pd_rk_step pd hu hon hs) (pd_rk_step pd hu' hon hs)

end Differences

section Vertical

variable {T : SeedEcTower.Tower} [T.Laws] [T.CoreBridge] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {v : VMark T h W P} {ys : Finset ℕ} {u d : SeedEcTower.HMat ℕ}

theorem vertical_rk_step (hv : v.Actions ys) (hu : u ∈ v.V.dom)
    (hon : d.On v.V.supp) (hs : d.Step) :
    2 * rRank W P (v.V.obj (u + d)) =
      rRank W P (v.V.obj u) + rRank W P (v.V.obj (u + d + d)) :=
  pd_rk_step (F := v.V) hv.pd hu hon hs

/-- The two applications are based at u and u+d. -/
theorem vertical_rk_four (hv : v.Actions ys) (hu : u ∈ v.V.dom)
    (hu' : u + d ∈ v.V.dom) (hon : d.On v.V.supp) (hs : d.Step) :
    rRank W P (v.V.obj (u + d + d)) =
      2 * rRank W P (v.V.obj (u + d)) - rRank W P (v.V.obj u) ∧
    rRank W P (v.V.obj (u + d + d + d)) =
      3 * rRank W P (v.V.obj (u + d)) - 2 * rRank W P (v.V.obj u) :=
  pd_rk_four (F := v.V) hv.pd hu hu' hon hs

end Vertical

end Conjectures.Bsd.Front709.Slice
end

noncomputable section
namespace Conjectures.Bsd.Front709.Separation

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677.ProdActV5
open SeedC03 (Coh Sheet)
open SeedC03.Sheet
open SeedC04 (GoodSet Box)
open SeedC07 (QGroup Z)
open RadcomC06Faithful (R RRegular)
open Labels

def blank (T : Tower) (C : Sheet) : Pen T C :=
  letI : Nonempty (Pen T C) :=
    ⟨{ supp := ∅, dom := ∅, obj := fun _ => 0,
       map := fun _ _ _ => (0 : C.Ob).zero 0, map_on := fun _ _ _ => ⟨rfl, rfl⟩ }⟩
  Classical.epsilon (fun _ : Pen T C => False)

def basePen (T : Tower) (C : Sheet) (S U : Finset ℕ)
    (D E : Set (HMat ℕ)) : Pen T C :=
  { blank T C with supp := S ∪ U, dom := PenExt.boxDom D E }

def baseJoint (T : Tower) (C : Sheet) (ys z : Finset ℕ) : Pen T C :=
  up (basePen T C ys z (PenExt.pdDom ys) (PenExt.pdDom z))

section
variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]

theorem box_failure {F : Pen T (R W P)} {G : Pen T (cohN W)}
    (h : ¬ Slice.KnitOK F G) :
    boxAct F G = basePen T (R W P) F.supp G.supp F.dom G.dom := by
  letI : Nonempty (Pen T (R W P)) := ⟨F⟩
  let p := fun K : Pen T (R W P) =>
    K.supp = F.supp ∪ G.supp ∧ K.dom = PenExt.boxDom F.dom G.dom ∧ K.Act ∧
      Slices K F.dom G.dom (fun c => actR F (G.obj c)) (fun u => actL G (F.obj u))
  have e : p = fun _ => False := by
    funext K
    exact propext ⟨fun hK => h ⟨K, hK⟩, False.elim⟩
  exact congrArg (fun q : Pen T (R W P) → Prop =>
    { Classical.epsilon q with supp := F.supp ∪ G.supp, dom := PenExt.boxDom F.dom G.dom }) e

end

def fixedSlot (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
    (ys z : Finset ℕ) (B : Box) (w : ℝ) (D : HMat ℕ) : W.G.Ob :=
  W.η.ob ((CohExt.rVertexStrict W P (.slot B w)).ob ((baseJoint T (R W P) ys z).obj D))

def fixedHoriz (W : Coh) [W.Core] (z : Finset ℕ) (D : HMat ℕ) : W.G.Ob :=
  W.η.ob (defaultNorm W (diagOn z D.diagonal)).tgt

def Avoids (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
    (ys z : Finset ℕ) (B : Box) (w a : ℝ) : Prop :=
  ∀ D : HMat ℕ, D.Width (ys ∪ z) →
    a ∉ L W (fixedSlot T W P ys z B w D) ∧ a ∉ L W (fixedHoriz W z D)

theorem exists_avoids (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [RRegular W P]
    (ys z : Finset ℕ) (B : Box) (w : ℝ)
    (h : ∀ i ∈ ys ∪ z, color i = .E) : ∃ a : ℝ, Avoids T W P ys z B w a :=
  fresh_two (W := W) h (fixedSlot T W P ys z B w) (fixedHoriz W z)

section
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W] {P : GoodSet}
  [RRegular W P] {G : QGroup} {ys z : Finset ℕ} {a w : ℝ} {B : Box}

theorem joint_failure {v : PhaseV T W P G}
    (hv : v.Actions ys)
    (hk : ¬ Slice.KnitOK v.V (CohExt.nmarker W T z)) :
    jointV5 v.toVMark z = baseJoint T (R W P) ys z := by
  change up (boxAct v.V (CohExt.nmarker W T z)) = _
  rw [box_failure hk, hv.pd_supp, hv.pd_dom]
  rfl

theorem slot_failure {v : PhaseV T W P G}
    (hv : v.Actions ys)
    (hk : ¬ Slice.KnitOK v.V (CohExt.nmarker W T z)) (D : HMat ℕ) :
    ((slotV5 v.toVMark z B w).push W.η).obj D = fixedSlot T W P ys z B w D := by
  change W.η.ob ((CohExt.rVertexStrict W P (.slot B w)).ob ((jointV5 v.toVMark z).obj D)) = _
  rw [joint_failure hv hk]
  rfl

theorem mask_source (v : PhaseV T W P G) (m : Set (Z G)) (D : HMat ℕ) :
    (v.mask z B w m D).src =
      PacketRFExt.gS v.q ((TowerUnified.HMatEquiv ℕ).symm (diagOn v.y D.diagonal)) B w *
        W.η.ob (CohExt.horiz W T.E (diagOn z D.diagonal)) := by
  rw [PhaseV.mask, splitDP, Tensor.src_mul, (v.proj_on _ _ _ _).src]
  rfl

theorem mask_clip {v : PhaseV T W P G} (hv : v.Actions ys)
    (hk : ¬ Slice.KnitOK v.V (CohExt.nmarker W T z))
    (avoid : Avoids T W P ys z B w a) (D : HMat ℕ) (hd : D.Width (ys ∪ z))
    (hh : Has W a (W.η.ob (CohExt.horiz W T.E (diagOn z D.diagonal))))
    (m : Set (Z G)) (U : W.G.Cut) :
    let X := ((slotV5 v.toVMark z B w).push W.η).obj D
    (U ⊔ v.maskKer z B w m D) ⊓ X.full = U ⊓ X.full := by
  let X := ((slotV5 v.toVMark z B w).push W.η).obj D
  have freshX : a ∉ L W X := by
    unfold X
    rw [slot_failure hv hk]
    exact (avoid D hd).1
  have hs : Has W a (v.mask z B w m D).src := by
    rw [mask_source]
    exact hh.left _
  rcases hs.separate freshX with h | h
  · have le : v.maskKer z B w m D ≤ (v.mask z B w m D).src.full :=
      fun _ h => h.1
    rw [h, full_zero] at le
    rw [bot_unique le, sup_bot_eq]
  · exact Cuts.clipped_kernel U _ h

theorem cal_independent {v : PhaseV T W P G} {j : ℕ}
    (hv : v.Actions ys)
    (hk : ¬ Slice.KnitOK v.V (CohExt.nmarker W T {j}))
    (avoid : Avoids T W P ys {j} B w a)
    (hh : ∀ D : HMat ℕ, D ∈ PenExt.pdDom (ys ∪ {j}) →
      Has W a (W.η.ob (CohExt.horiz W T.E (diagOn {j} D.diagonal))))
    (i : ℕ) (e l : ℝ) (Y : Tests T (cohN W)) (A : HMat ℕ)
    (hpd : ∀ D : HMat ℕ,
       D ∈ (Cones.Event.coneConst {i} e l).tail (ys ∪ {j}) B
         (Cones.Pairing.one (Λ := RadcomC06Faithful.curveDyadic T.E) i j) →
       D ∈ PenExt.pdDom (ys ∪ {j}))
    (m n : Set (Z G)) :
    calGramV5 v Y B w i j e l m A = calGramV5 v Y B w i j e l n A := by
  unfold calGramV5 calQV5 eventQOnV5
  apply Cuts.gram_quot
  intro D hd
  have hd' : D ∈ PenExt.pdDom (ys ∪ {j}) := by
    apply hpd
    rw [← hv.pd_supp]
    exact hd
  exact (mask_clip hv hk avoid D hd'.1 (hh D hd') m _).trans
    (mask_clip hv hk avoid D hd'.1 (hh D hd') n _).symm

end
end Conjectures.Bsd.Front709.Separation
end

noncomputable section
namespace Conjectures.Bsd.Front709.ConesProof

open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04
open RadcomMegaC07C08 RadcomMegaC07C08.Cones
open scoped BigOperators

variable {Λ : Type*} {C : Sheet}

section Tensor

variable [C.Tensor] [C.Rectangle]

private theorem mul_right_mono (R : C.Cut) {U V : C.Cut} (h : U ≤ V) :
    U * R ≤ V * R := by
  apply sup_eq_right.mp
  rw [← Rectangle.sup_mul, sup_eq_right.mpr h]

variable [C.Length] [C.Ranked] [C.ProductLength]

/-- Inside a single object the length valuation upgrades the inclusion to equality. -/
theorem inf_mul_full {X : C.Ob} (Z : C.Ob) {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Z.full = U * Z.full ⊓ V * Z.full := by
  refine eq_of_len_eq
    (le_inf (mul_right_mono _ inf_le_left) (mul_right_mono _ inf_le_right)) ?_
  have hz : Z.full ≤ Z.full := le_rfl
  have hm : U ⊓ V ≤ X.full := inf_le_left.trans hu
  have hp := len_val (U * Z.full) (V * Z.full)
  rw [← Rectangle.sup_mul, ProductLength.len_mul (sup_le hu hv) hz,
    ProductLength.len_mul hu hz, ProductLength.len_mul hv hz] at hp
  have hv' := congrArg (fun t : ℝ => t * len Z.full) (len_val U V)
  simp only [add_mul] at hv'
  rw [ProductLength.len_mul hm hz]
  exact add_right_cancel (hv'.trans hp.symm)

private theorem fmeet_bound {X Z : C.Ob} {D : C.Cut} (s : Finset Λ) (f : Λ → C.Cut)
    (hf : ∀ g, f g ≤ X.full) (hD : D ≤ X.full * Z.full)
    (h : ∀ g, D ≤ f g * Z.full) :
    fmeet X.full s f ≤ X.full ∧ D ≤ fmeet X.full s f * Z.full := by
  classical
  unfold fmeet
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.fold_empty]
    exact ⟨le_rfl, hD⟩
  | insert g s hg ih =>
    rw [Finset.fold_insert hg]
    refine ⟨inf_le_left.trans (hf g), ?_⟩
    rw [inf_mul_full Z (hf g) ih.1]
    exact le_inf (h g) ih.2

end Tensor

/-- The second family of the complementary pair is empty, so its meet is the host. -/
private theorem small_packet [Infinite Λ] {X : C.Ob} {P : Λ → ℝ → C.Cut} {d e : ℝ}
    (B : Box) (fan : IsFan ⊥ X.full d P) (he : 0 < e) :
    ∃ u : ℝ, 0 ≤ u ∧ Real.exp B.band.hi * u ≤ e / 2 ∧
      ∃ s : Finset Λ, fmeet X.full s (fun g => P g u) = ⊥ := by
  have he2 : 0 < e / 2 := half_pos he
  obtain ⟨N, hn⟩ := exists_nat_gt (Real.exp B.band.hi * d / (e / 2))
  have hn0 : (0 : ℝ) < N :=
    lt_trans (div_pos (mul_pos (Real.exp_pos _) fan.pos) he2) hn
  let u : ℝ := d / N
  have hu : 0 ≤ u := (div_pos fan.pos hn0).le
  have hprice : Real.exp B.band.hi * u ≤ e / 2 := by
    unfold u
    rw [← mul_div_assoc, div_le_iff₀ hn0, mul_comm (e / 2)]
    exact ((div_lt_iff₀ he2).mp hn).le
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Λ N
  refine ⟨u, hu, hprice, s, ?_⟩
  have hsum : (∑ _g ∈ s, u) = d := by
    rw [Finset.sum_const, nsmul_eq_mul, hs]
    exact mul_div_cancel₀ d hn0.ne'
  have pair : FanPair X.full d P (fmeet X.full s (fun g => P g u)) X.full := by
    refine ⟨s, ∅, fun _ => u, fun _ => 0, by simp, fun _ _ => hu,
      fun _ _ => le_rfl, ?_, rfl, rfl⟩
    rw [Finset.sum_empty, add_zero]
    exact hsum
  have hc := fan.compl pair
  exact (inf_of_le_left (sup_eq_right.mp hc.sup)).symm.trans hc.inf

private def whole (B : Box) (g : Λ) (u : ℝ) : Grant Λ :=
  ⟨B, fun _ => g, fun _ => u, fun _ => 0⟩

private theorem whole_allowed {B : Box} {u e l : ℝ} (g : Λ)
    (hu : 0 ≤ u) (hp : Real.exp B.band.hi * u ≤ e / 2)
    (hl : 0 ≤ l) (hh : B.h * l ≤ e / 2) :
    (whole B g u).Valid B {4} ∧ (Test.const {4} e l).Allows (whole B g u) := by
  refine ⟨⟨le_rfl, fun _ _ => hu, fun _ _ => le_rfl⟩, ?_⟩
  intro x hx
  have ht : x.1 ≤ B.band.hi := hx.1.2
  have hy : x.2 ≤ B.h := hx.2.2
  change (∑ _i ∈ ({4} : Finset ℕ), (Real.exp x.1 * u + 0)) ≤ e - l * x.2
  rw [Finset.sum_singleton, add_zero, le_sub_iff_add_le, mul_comm l x.2]
  have hy' := (mul_le_mul_of_nonneg_right hy hl).trans hh
  have ht' := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hu).trans hp
  exact (add_le_add ht' hy').trans_eq (add_halves e)

/-- On a raw sheet, sInf picks an IsGLB by epsilon. The explicit witness below
    suffices even without completeness of the sheet. -/
private theorem span_bot (n : Net Λ C.Cut) (p : Pairing Λ) (s : Finset ℕ)
    (ok : Grant Λ → Prop)
    (h : ∀ D : C.Cut, D ≤ n.hi → (∀ r, ok r → D ≤ n.rect p s r) → D ≤ ⊥) :
    n.span p s ok = ⊥ := by
  let S : Set C.Cut := insert n.hi (n.rect p s '' {r | ok r})
  have hb : IsGLB S ⊥ := by
    refine ⟨fun _ _ => bot_le, ?_⟩
    intro D hD
    apply h D (hD (Set.mem_insert _ _))
    intro r hr
    exact hD (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩)
  have hs : IsGLB S (sInf S) :=
    Classical.epsilon_spec (show ∃ U, IsGLB S U from ⟨⊥, hb⟩)
  exact le_antisymm (hb.2 hs.1) bot_le

variable {W : Coh} [Infinite Λ] {B : Box} {X Z : W.G.Ob}
    {P : Λ → ℝ → W.G.Cut} {d e l : ℝ}

/-- Only the whole box and the horizontal depth zero are tested. -/
theorem event_eq_bot_of_clipped (n : Net Λ W.G.Cut)
    (hi : n.hi = X.full * Z.full) (box : n.box B = ⊥)
    (y : ∀ g u, n.y 4 g u = P g u * Z.full) (fan : IsFan ⊥ X.full d P)
    (clip : ∀ g (V : W.G.Cut), (V ⊔ n.z 0 g 0) ⊓ n.hi = V ⊓ n.hi)
    (he : 0 < e) (hl : 0 ≤ l) (hh : B.h * l ≤ e / 2) :
    n.event B (Pairing.one 4 0) (Event.coneConst {4} e l) = ⊥ := by
  change n.cone B (Pairing.one 4 0) (Test.const {4} e l) = ⊥
  refine span_bot n (Pairing.one 4 0) {4}
    (fun r => r.Valid B {4} ∧ (Test.const {4} e l).Allows r) ?_
  intro D hD hr
  obtain ⟨u, hu, hp, s, hs⟩ :=
    small_packet (C := W.G) (X := X) (P := P) B fan he
  have bound (g : Λ) : D ≤ P g u * Z.full := by
    have h := hr (whole B g u) (whole_allowed g hu hp hl hh)
    rw [Net.rect, fjoin, Finset.fold_singleton] at h
    change D ≤ (n.y 4 g u ⊔ n.z 0 g 0) ⊔ n.box B at h
    rw [box, sup_bot_eq, y] at h
    exact (le_inf h hD).trans ((clip g (P g u * Z.full)).le.trans inf_le_left)
  have h := (fmeet_bound (C := W.G) (X := X) (Z := Z) s (fun g => P g u)
    (fun g => (fan.mem g u).2) (hD.trans_eq hi) bound).2
  rw [hs, Rectangle.bot_mul] at h
  exact h

/-- For a full host, projection distributes over joins. Thus disjointness of
    each horizontal cut from the host suffices for the clipping hypothesis. -/
theorem event_eq_bot_of_inf (n : Net Λ W.G.Cut)
    (hi : n.hi = X.full * Z.full) (box : n.box B = ⊥)
    (y : ∀ g u, n.y 4 g u = P g u * Z.full) (fan : IsFan ⊥ X.full d P)
    (hz : ∀ g, n.z 0 g 0 ⊓ n.hi = ⊥)
    (he : 0 < e) (hl : 0 ≤ l) (hh : B.h * l ≤ e / 2) :
    n.event B (Pairing.one 4 0) (Event.coneConst {4} e l) = ⊥ := by
  refine event_eq_bot_of_clipped (W := W) n hi box y fan ?_ he hl hh
  intro g V
  have h := hz g
  rw [hi, ← Rectangle.full_mul] at h ⊢
  rw [sup_inf_full_distrib', h, sup_bot_eq]

/-- The supporting object may depend on the label. -/
theorem event_eq_bot_of_ne (n : Net Λ W.G.Cut)
    (hi : n.hi = X.full * Z.full) (box : n.box B = ⊥)
    (y : ∀ g u, n.y 4 g u = P g u * Z.full) (fan : IsFan ⊥ X.full d P)
    (hz : ∀ g, ∃ M : W.G.Ob, n.z 0 g 0 ≤ M.full ∧ M ≠ X * Z)
    (he : 0 < e) (hl : 0 ≤ l) (hh : B.h * l ≤ e / 2) :
    n.event B (Pairing.one 4 0) (Event.coneConst {4} e l) = ⊥ := by
  refine event_eq_bot_of_inf (W := W) n hi box y fan ?_ he hl hh
  intro g
  obtain ⟨_, hm, hne⟩ := hz g
  rw [hi, ← Rectangle.full_mul]
  exact inf_full_ne' hm hne

end Conjectures.Bsd.Front709.ConesProof
end

noncomputable section
namespace Conjectures.Bsd.Front709.Separation

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677 SpineP677.ProdActV5
open SeedC03 (Coh Sheet)
open SeedC03.Sheet
open SeedC04 (GoodSet Box)
open SeedC07 (QGroup Z)
open RadcomC06Faithful (RRegular curveDyadic rack)
open Labels

section
variable {C : Sheet} [C.Tensor] [C.Rectangle]

theorem mulcutL (R : C.Cut) {U V : C.Cut} (h : U ≤ V) : U * R ≤ V * R := by
  apply sup_eq_right.mp
  rw [← Rectangle.sup_mul, sup_eq_right.mpr h]

theorem mulcutR (R : C.Cut) {U V : C.Cut} (h : U ≤ V) : R * U ≤ R * V := by
  apply sup_eq_right.mp
  rw [← Rectangle.mul_sup, sup_eq_right.mpr h]

end

section
variable {W : Coh} [Coords W] {E : Curve} {a : ℝ}

theorem jet_support (t c : ℝ) (P : RadcomC06Faithful.curvePoint E) (b : ℝ) :
    CohExt.jet W E t c P b ≤ (W.η.ob (CohExt.unary W t c)).full := by
  let X := (lit W).obj (Mold.unary c)
  have ht : (W.η.arr (X.enter t)).tgt = W.η.ob (CohExt.unary W t c) := by
    rw [W.η.tgt_arr]
    exact congrArg W.η.ob (Tag.enter_on X t).tgt
  rw [← ht]
  exact Arr.map_le_full _ _

theorem hdy_support (D : HMat ℕ) (g : curveDyadic E) :
    CohExt.hdy W E .E D 0 g 0 ≤
      (W.η.ob (CohExt.unary W 0 (D.diagonal 0)) *
      W.η.ob (CohExt.horiz W E (D - D.diagonal 0 • HMat.diagId {0}))).full := by
  rw [Rectangle.full_mul]
  exact mulcutL _ (jet_support _ _ g.val 0)

theorem hdy_clip (ha : MarkedAtoms W a)
    (D : HMat ℕ) (hz : a ∉ L W (W.η.ob (CohExt.horiz W E D)))
    (X : W.G.Ob) (g : curveDyadic E) (V : W.G.Cut) :
    let M := W.η.ob (CohExt.horiz W E D)
    (V ⊔ X.full * CohExt.hdy W E .E D 0 g 0) ⊓ (X * M).full = V ⊓ (X * M).full := by
  let Y := W.η.ob (CohExt.unary W 0 (D.diagonal 0)) *
    W.η.ob (CohExt.horiz W E (D - D.diagonal 0 • HMat.diagId {0}))
  have hy : Has W a Y := (unary_has ha 0 (D.diagonal 0)).right _
  have hle : X.full * CohExt.hdy W E .E D 0 g 0 ≤ (X * Y).full := by
    rw [Rectangle.full_mul]
    exact mulcutR _ (hdy_support D g)
  rcases hy.separate_mul hz X with eq | ne
  · rw [eq, full_zero] at hle
    rw [bot_unique hle, sup_bot_eq]
  · exact Cuts.clipped V ne hle

end

theorem close_on {T : Tower} {C : Sheet} (F : Pen T C) (D : Set (HMat ℕ))
    {U V : HMat ℕ → C.Cut} (h : Set.EqOn U V D) :
    PenExt.closeCut F D U = PenExt.closeCut F D V := by
  funext u
  let test (X : HMat ℕ → C.Cut) (Y : C.Cut) := ∀ x, x ∈ Y ↔ x ∈ (F.obj u).full ∧
    ∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s x ∈ X v
  have e : test U = test V := by
    funext Y
    simp only [test]
    apply propext
    apply forall_congr'
    intro x
    apply iff_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro v
    apply forall_congr'
    intro hv
    rw [h hv]
  exact congrArg (fun p : C.Cut → Prop => Classical.epsilon p) e

theorem tail_same {Λ : Type*} (s : Finset ℕ) (B : Box) (p : Cones.Pairing Λ)
    (i : ℕ) (e l r : ℝ) :
    (Cones.Event.coneConst {i} e l).tail s B p =
      (Cones.Event.coneConst {i} e r).tail s B p := by
  have he : (Cones.Event.coneConst {i} e l).Legal B p =
      (Cones.Event.coneConst {i} e r).Legal B p := by
    funext D
    simp only [Cones.Event.Legal, Cones.Event.coneConst, PosExpr.vars,
      Set.mem_singleton_iff, forall_eq, Cones.Atom.Legal, Cones.Test.Legal,
      Cones.Test.const, Cones.Price.const]
  rw [Cones.Event.tail, Cones.Event.tail, he]

section
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W] {P : GoodSet}
  [RRegular W P] {G : QGroup} {ys : Finset ℕ} {a w K : ℝ} {B : Box}
  {v : PhaseV T W P G}

open Cones

theorem collapse_dp [Infinite (curveDyadic T.E)]
    (hf : PacketRFFullFixed v.q ys 1 K) (hi : 4 ∈ ys)
    (hc : ∀ i ∈ ys ∪ {0}, color i = .E)
    (ha : MarkedAtoms W a) (avoid : Avoids T W P ys {0} B w a)
    (bad : ¬ NormalOK W T.E)
    {e l : ℝ} (he : 0 < e) (hl : 0 ≤ l) (hh : B.h * l ≤ e / 2)
    (D : HMat ℕ) (hd : hmatDP D (ys ∪ {0})) :
    let A := diagOn ys D.diagonal
    let C := diagOn {0} D.diagonal
    ((v.toVMark.loom A C).net B w).event B (Pairing.one 4 0)
      (Event.coneConst {4} e l) = ⊥ := by
  let A := diagOn ys D.diagonal
  let C := diagOn {0} D.diagonal
  let A' := (HMatEquiv ℕ).symm A
  let X := PacketRFExt.gS v.q A' B w
  let Z₀ := W.η.ob (CohExt.horiz W T.E C)
  let n := (v.toVMark.loom A C).net B w
  have va : hmatDP A ys :=
    Geometry.restrict_dp hd Finset.subset_union_left hc
  have ok : (SeedC04.WallDom.rat ys).Valid A' :=
    Geometry.dp_valid va.1 (fun i h => hc i (Finset.mem_union_left _ h))
  have pos : hmatPosDefOn A' ys := by
    rw [hmatPosDefOn, Equiv.apply_symm_apply]
    exact va.2.1
  have fan := (hf.fam ok pos (show hmatDiag A' from va.2.2) B w).fan hi
  have fr : (PacketRFExt.rf v.q A').IsRF P :=
    ((rack W P).range _).mp ⟨v.q.X A', rfl⟩
  have hZ : a ∉ L W Z₀ := by
    change a ∉ L W (W.η.ob (CohExt.horiz W T.E C))
    rw [horiz_fail bad]
    exact (avoid D hd.1).2
  have nhi : n.hi = X.full * Z₀.full := by
    change (W.η.ob (PacketRFExt.S v.q A' B w * CohExt.horiz W T.E C)).full = _
    rw [Labels.eta_mul, Rectangle.full_mul]
  have box : n.box B = ⊥ := by
    change (W.η.arr ((PacketRFExt.rf v.q A').res B B w)).ker * Z₀.full = ⊥
    rw [fr.res_self, W.η.arr_id' _ (Map.Total.all _), Ob.ker_id, Rectangle.bot_mul]
  letI : Infinite (curveDyadic (Color.E.curve T.E)) :=
    inferInstanceAs (Infinite (curveDyadic T.E))
  refine ConesProof.event_eq_bot_of_clipped (W := W) n nhi box
    (fun _ _ => rfl) fan ?_ he hl hh
  intro g V
  rw [nhi, ← Rectangle.full_mul]
  exact hdy_clip ha C hZ X g V

theorem collapse_slope [Infinite (curveDyadic T.E)]
    (act : v.Actions ys) (hf : PacketRFFullFixed v.q ys 1 K) (hi : 4 ∈ ys)
    (hc : ∀ i ∈ ys ∪ {0}, color i = .E)
    (ha : MarkedAtoms W a) (avoid : Avoids T W P ys {0} B w a)
    (bad : ¬ NormalOK W T.E)
    {e l r : ℝ} (he : 0 < e) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hbl : B.h * l ≤ e / 2) (hbr : B.h * r ≤ e / 2)
    (m : Set (Z G)) :
    calQV5 v B w 4 0 e l m = calQV5 v B w 4 0 e r m := by
  let p : Pairing (curveDyadic (Color.E.curve T.E)) := Pairing.one 4 0
  have hy : v.y = ys := act.pd_supp
  have ke : eventKerV5 v.toVMark {0} B w p (Event.coneConst {4} e l) =
      eventKerV5 v.toVMark {0} B w p (Event.coneConst {4} e r) := by
    unfold eventKerV5 kerV5
    apply close_on
    rw [hy]
    intro D hd
    exact (collapse_dp hf hi hc ha avoid bad he hl hbl D hd).trans
      (collapse_dp hf hi hc ha avoid bad he hr hbr D hd).symm
  have ht := tail_same (v.y ∪ {0}) B p 4 e l r
  exact congrArg₂
    (fun (S : Set (HMat ℕ)) (k : HMat ℕ → W.G.Cut) =>
      PenExt.quot
        ((PenExt.restrictDom (slotV5 v.toVMark {0} B w) S).push W.η)
        (fun D => k D ⊔ v.maskKer {0} B w m D))
    ht ke

theorem collapse_masks {j : ℕ}
    (act : v.Actions ys)
    (hk : ¬ Slice.KnitOK v.V (CohExt.nmarker W T {j}))
    (ha : MarkedAtoms W a) (avoid : Avoids T W P ys {j} B w a)
    (hn : NormalOK W T.E) (hj : color j = .E)
    (i : ℕ) (e l : ℝ) (Y : Tests T (cohN W)) (A : HMat ℕ)
    (m n : Set (Z G)) :
    calGramV5 v Y B w i j e l m A = calGramV5 v Y B w i j e l n A := by
  refine cal_independent act hk avoid ?_ i e l Y A ?_ m n
  · intro D hd
    have h := Geometry.axis_dp hj hd (Finset.mem_union_right ys (Finset.mem_singleton_self j))
    exact horiz_has ha hn h.1 h.2.1 (Finset.singleton_nonempty _) (Geometry.width_whole h.1)
  · exact Geometry.tail_pd _ _ _ _

end
end Conjectures.Bsd.Front709.Separation
end

noncomputable section
namespace Conjectures.Bsd.Front709.MaskLength

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.SpineP677.ProdActV5

section SheetBounds

variable {D : Sheet} [D.Length]

/-- Truncation to the actual source keeps all of the kernel, even when
    the other cut does not lie under the source's full cut. -/
theorem rk_quot_sup_ker_le_len [D.Coker] (X : D.Ob) (U : D.Cut) (f : D.Arr)
    (hX : X = f.src) : (X.quot (U ⊔ f.ker)).rk ≤ len f := by
  subst X
  have hk : f.ker ≤ (U ⊔ f.ker) ⊓ f.src.full := le_inf le_sup_right f.ker_le_full
  calc
    (f.src.quot (U ⊔ f.ker)).rk =
        f.src.rk - len ((U ⊔ f.ker) ⊓ f.src.full) := by
      rw [← Ob.quot_inf f.src (U ⊔ f.ker)]
      exact Ob.rk_quot _ _ inf_le_right
    _ ≤ f.src.rk - len f.ker := sub_le_sub_left (len_mono hk) _
    _ = len f := sub_eq_iff_eq_add.mpr f.len_add_ker.symm

theorem rk_quot_le [D.Coker] (X : D.Ob) (U : D.Cut) : (X.quot U).rk ≤ X.rk := by
  have h := (X.epi_proj U).rk_le
  rw [Ob.tgt_proj, Ob.src_proj] at h
  exact h

/-- The right factor contributes exactly its rank. -/
theorem len_mul_id [D.Tensor] [D.Rectangle] [D.ProductLength] (f : D.Arr) (X : D.Ob) :
    len (f * X.id) = len f * X.rk := by
  have him : (f * X.id).im = f.im * X.id.im := by
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl] <;> rfl
  change len (f * X.id).im = len f.im * len X.full
  rw [him, Ob.im_id]
  exact ProductLength.len_mul f.im_le_full (le_rfl : X.full ≤ X.full)

end SheetBounds

section Calibration

variable {T : SeedEcTower.Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup}
  (v : PhaseV T W P G) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G))
  (A : SeedEcTower.HMat ℕ) {ys : Finset ℕ}

/-- Restricting to the event tail changes the domain only. -/
theorem calQV5_obj :
    (calQV5 v B w i j e l m).obj A =
      (((slotV5 v.toVMark {j} B w).push W.η).obj A).quot
        (eventKerV5 v.toVMark {j} B w (Cones.Pairing.one i j)
          (Cones.Event.coneConst {i} e l) A ⊔ (v.mask {j} B w m A).ker) := rfl

/-- No mask or phase hypothesis is needed to bound by the actual slot. -/
theorem rk_calQV5_le_slot :
    ((calQV5 v B w i j e l m).obj A).rk ≤
      (((slotV5 v.toVMark {j} B w).push W.η).obj A).rk := by
  rw [calQV5_obj]
  exact rk_quot_le _ _

theorem rk_calQV5_eq_zero_of_slot
    (hzero : (((slotV5 v.toVMark {j} B w).push W.η).obj A).rk = 0) :
    ((calQV5 v B w i j e l m).obj A).rk = 0 :=
  le_antisymm ((rk_calQV5_le_slot v B w i j e l m A).trans_eq hzero) (Ob.rk_nonneg _)

/-- This version accepts the equality with the source of the literal mask. -/
theorem rk_calQV5_le_mask
    (hsrc : ((slotV5 v.toVMark {j} B w).push W.η).obj A = (v.mask {j} B w m A).src) :
    ((calQV5 v B w i j e l m).obj A).rk ≤ len (v.mask {j} B w m A) := by
  rw [calQV5_obj]
  exact rk_quot_sup_ker_le_len _ _ _ hsrc

/-- Both split blocks are the ones used definitionally by PhaseV.mask. -/
theorem mask_src :
    (v.mask {j} B w m A).src =
      PacketRFExt.gS v.q ((TowerUnified.HMatEquiv ℕ).symm (diagOn v.y A.diagonal)) B w *
        W.η.ob (CohExt.horiz W T.E (diagOn {j} A.diagonal)) := by
  change (v.proj (diagOn v.y A.diagonal) B w m *
    (W.η.ob (CohExt.horiz W T.E (diagOn {j} A.diagonal))).id).src = _
  rw [Tensor.src_mul, (v.proj_on (diagOn v.y A.diagonal) B w m).src, Ob.src_id]

theorem len_mask (hM : v.Masks ys) (hy : hmatDP (diagOn v.y A.diagonal) ys)
    (hm : MeasurableSet m) :
    len (v.mask {j} B w m A) =
      (v.phase (diagOn v.y A.diagonal)).fam.ρ * v.intensity.m (B.profile.piece m) *
        W.r (CohExt.horiz W T.E (diagOn {j} A.diagonal)) := by
  have hp : len (v.proj (diagOn v.y A.diagonal) B w m) =
      (v.phase (diagOn v.y A.diagonal)).fam.ρ * v.intensity.m (B.profile.piece m) :=
    (hM.phase hy).toBase.len_proj B w hm
  exact (len_mul_id (v.proj (diagOn v.y A.diagonal) B w m)
    (W.η.ob (CohExt.horiz W T.E (diagOn {j} A.diagonal)))).trans
      (congrArg (fun r : ℝ => r * W.r (CohExt.horiz W T.E (diagOn {j} A.diagonal))) hp)

/-- The host equality is independent of the mask and of the cone parameters. -/
theorem rk_calQV5_le_mass (hM : v.Masks ys) (hy : hmatDP (diagOn v.y A.diagonal) ys)
    (hm : MeasurableSet m)
    (hhost : ((slotV5 v.toVMark {j} B w).push W.η).obj A =
      PacketRFExt.gS v.q ((TowerUnified.HMatEquiv ℕ).symm (diagOn v.y A.diagonal)) B w *
        W.η.ob (CohExt.horiz W T.E (diagOn {j} A.diagonal))) :
    ((calQV5 v B w i j e l m).obj A).rk ≤
      (v.phase (diagOn v.y A.diagonal)).fam.ρ * v.intensity.m (B.profile.piece m) *
        W.r (CohExt.horiz W T.E (diagOn {j} A.diagonal)) :=
  (rk_calQV5_le_mask v B w i j e l m A (hhost.trans (mask_src v B w j m A).symm)).trans_eq
    (len_mask v B w j m A hM hy hm)

end Calibration
end Conjectures.Bsd.Front709.MaskLength
end

noncomputable section
namespace Conjectures.Bsd.Front709.Main

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677 SpineP677.ProdActV5
open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedC07 (QGroup)
open RadcomC06Faithful (RRegular curveDyadic)
open Integral
open scoped Quaternion

theorem scale_id {s : Finset ℕ} {r : ℚ} (hr : 0 < r) :
    hmatDP ((r : ℝ) • HMat.diagId s) s := by
  have hd := Cal.diag_dp s
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Rat.cast_smul_eq_qsmul]
    exact HMat.Graded.rat_smul hd.1.allowed _
  · have rows := hd.1.on.1.smul (r : ℝ)
    refine ⟨rows, ?_⟩
    exact fun i j hn => hd.1.on.2 (i := i) (j := j) (fun hz =>
      hn (by rw [HMat.mat_smul, QMat.smul_apply, hz, smul_zero]))
  · intro x hx hn
    rw [HMat.smul_quad]
    exact mul_pos (by exact_mod_cast hr) (hd.2.1 hx hn)
  · intro i j ne
    rw [HMat.mat_smul, QMat.smul_apply, hd.2.2 i j ne, smul_zero]

theorem half_dp (s : Finset ℕ) : hmatDP ((1 / 2 : ℝ) • HMat.diagId s) s := by
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (scale_id (s := s) (r := 1 / 2) (by norm_num))

theorem one_add_dp (s : Finset ℕ) (r : ℕ) :
    hmatDP (((r : ℝ) + 1) • HMat.diagId s) s := by
  simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using
    (scale_id (s := s) (r := r + 1) (by positivity))

theorem diag_ge (s : Finset ℕ) :
    (1 / 2 : ℝ) • HMat.diagId s ≤ HMat.diagId s := by
  apply HMat.le_iff.mpr
  intro x
  rw [HMat.smul_quad]
  linarith only [HMat.quad_nonneg (Propagate.diag_nonneg s) x]

theorem legal_half {s : Finset ℕ} (hi : 4 ∈ s) (hj : 0 ∈ s) {Λ : Type*} :
    (Cones.Event.coneConst {4} e L).Legal B (Cones.Pairing.one (Λ := Λ) 4 0)
      ((1 / 2 : ℝ) • HMat.diagId s) := by
  intro z hz
  have hz' : z = Cones.Atom.cone (Cones.Test.const {4} e L) := Set.mem_singleton_iff.mp hz
  subst z
  intro i hm t ht
  have h : i = 4 := Finset.mem_singleton.mp hm
  subst i
  have ht0 : 0 ≤ t := ht.1
  have h1 : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht0
  have hd (k : ℕ) (hk : k ∈ s) :
      ((1 / 2 : ℝ) • HMat.diagId s).diagonal k = 1 / 2 := by
    simp [HMat.diagonal, QMat.diagId_apply, hk]
  change e < Cones.cap _ (((1 / 2 : ℝ) • HMat.diagId s).diagonal 0) t
  rw [hd 4 hi, hd 0 hj, Cones.cap, Cones.harm, e, lt_div_iff₀ (by positivity)]
  linarith

section
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W] {P : GoodSet}
  [RRegular W P] {G : QGroup} {v : PhaseV T W P G} {K : ℝ}

abbrev y₀ : Finset ℕ := Ray.ys
abbrev s₀ : Finset ℕ := y₀ ∪ {0}
abbrev A₀ := HMat.diagId s₀
abbrev C₀ := HMat.diagId ({0} : Finset ℕ)
abbrev F (v : PhaseV T W P G) (n : ℕ) :=
  calQV5 v B 0 4 0 e L (m G n)

theorem colors : ∀ i ∈ s₀, color i = .E := by
  simp only [s₀, y₀, Ray.ys, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rintro i ((rfl | rfl) | rfl) <;> decide +kernel

theorem sup_F (hv : v.Actions y₀) (n : ℕ) : (F v n).supp = s₀ :=
  congrArg (fun s : Finset ℕ => s ∪ {0}) hv.pd_supp

theorem dom_F (hv : v.Actions y₀) (n : ℕ) (D : HMat ℕ) (hw : D.Width s₀)
    (hle : (1 / 2 : ℝ) • A₀ ≤ D) : D ∈ (F v n).dom := by
  change D ∈ (Cones.Event.coneConst {4} e L).tail (v.V.supp ∪ {0}) B
    (Cones.Pairing.one (Λ := curveDyadic T.E) 4 0)
  rw [hv.pd_supp]
  exact ⟨hw, _, ⟨half_dp s₀, legal_half (by simp [y₀, Ray.ys]) (by simp)⟩, hle⟩

theorem wall_diag (hf : PacketRFFullFixed v.q y₀ 1 K) (r : ℕ) :
    Slice.rRank W P (v.q.X ((HMatEquiv ℕ).symm (((r : ℝ) + 1) • HMat.diagId y₀))) =
      ((r : ℝ) + 1) ^ 2 := by
  have h := hf.wall.2.2 (Geometry.dp_valid (one_add_dp y₀ r).1
    (fun i hi => colors i (Finset.mem_union_left _ hi)))
  exact h.trans (by rw [one_mul]; exact DiagRank.diagRank_4_12 _ (by positivity))

theorem wall_first (hf : PacketRFFullFixed v.q y₀ 1 K) (hv : v.Actions y₀) :
    Slice.rRank W P (v.V.obj (HMat.diagId y₀)) = 1 := by
  rw [hv.obj (Cal.diag_dp y₀)]
  simpa only [Nat.cast_zero, zero_add, one_smul, one_pow] using wall_diag hf 0

end
end Conjectures.Bsd.Front709.Main
end

noncomputable section
namespace Conjectures.Bsd.Front709.Main

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677 SpineP677.ProdActV5
open SeedC03 (Coh)
open SeedC03.Sheet
open SeedC04 (GoodSet)
open SeedC07 (QGroup)
open SeedC08 (Intensity)
open RadcomC06Faithful (RRegular curveDyadic)
open Integral Filter
open scoped Quaternion Topology

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W] {P : GoodSet}
  [RRegular W P] {G : QGroup} {v : PhaseV T W P G} {K : ℝ}

abbrev H (W : Coh) [Coords W] (T : Tower) := CohExt.horiz W T.E Ray.C
abbrev a (v : PhaseV T W P G) (r : ℕ) := Slice.rRank W P (v.V.obj (Ray.V r))
abbrev X (v : PhaseV T W P G) (r : ℕ) :=
  ((slotV5 v.toVMark {0} B 0).push W.η).obj (Ray.D r)

theorem along_dom (hv : v.Actions y₀) (r : ℕ) : Ray.V r ∈ v.V.dom := by
  rw [hv.pd_dom]
  exact Ray.V_pd r

theorem slot_axis : Ray.C ∈ (CohExt.nmarker W T {0}).dom := Ray.C_pd

theorem along_rank [T.Laws] (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K) :
    ∃ i j : ℕ, i ≠ j ∧ a v i ≠ ((i : ℝ) + 1) ^ 2 ∧ a v j ≠ ((j : ℝ) + 1) ^ 2 := by
  have h0 : a v 0 = 1 := by
    unfold a
    rw [Ray.V_zero]
    exact wall_first hf hv
  have h1 : Ray.V 0 + Ray.d ∈ v.V.dom := by
    rw [← Ray.V_succ]
    exact along_dom hv _
  have hon : Ray.d.On v.V.supp := by rw [hv.pd_supp]; exact Ray.d_on
  have h := Slice.vertical_rk_four hv (along_dom hv 0) h1 hon Ray.d_step
  rw [← Ray.V_succ, ← Ray.V_succ, ← Ray.V_succ] at h
  exact Compare.at_two (a v) h0 h.1 h.2

theorem slot_rank (hv : v.Actions y₀) (hk : Slice.Success v.toVMark {0})
    (hn : W.Neutral (H W T)) (r : ℕ) :
    (X v r).rk = a v r * B.mass * W.r (H W T) := by
  have eq := Slice.slot_rk hk (along_dom hv r) (slot_axis (T := T) (W := W)) B 0
  rw [Slice.nmarker_val hn] at eq
  exact eq

theorem mask_rank (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K)
    (r n : ℕ) :
    (v.mask {0} B 0 (m G n) (Ray.D r)).src.rk =
      ((r : ℝ) + 1) ^ 2 * B.mass * W.r (H W T) := by
  have hy : v.y = Ray.ys := hv.pd_supp
  rw [MaskLength.mask_src, hy, Ray.diagOn_ys, Ray.diagOn_zero]
  let D := ((r : ℝ) + 1) • HMat.diagId Ray.ys
  exact (Slice.tensor_slot_rk W P (v.q.X ((HMatEquiv ℕ).symm D)) (H W T) B 0).trans
    (congrArg (fun x : ℝ => x * B.mass * W.r (H W T)) (wall_diag (v := v) hf r))

theorem mismatch (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K)
    (hk : Slice.Success v.toVMark {0}) (hn : W.Neutral (H W T)) (hr : W.r (H W T) ≠ 0)
    {r : ℕ} (ha : a v r ≠ ((r : ℝ) + 1) ^ 2) (n : ℕ) :
    (F v n).obj (Ray.D r) = (F v 0).obj (Ray.D r) := by
  have hne (k : ℕ) : X v r ≠ (v.mask {0} B 0 (m G k) (Ray.D r)).src := by
    intro he
    have hi := congrArg (fun x : W.G.Ob => x.rk) he
    rw [slot_rank hv hk hn, mask_rank hv hf] at hi
    exact ha (mul_right_cancel₀ B_mass_pos.ne' (mul_right_cancel₀ hr hi))
  unfold F calQV5 eventQOnV5
  apply Cuts.quot_at
  exact (Cuts.clipped_kernel _ _ (hne n)).trans (Cuts.clipped_kernel _ _ (hne 0)).symm

theorem host_base (hv : v.Actions y₀) (hk : Slice.Success v.toVMark {0})
    (hn : W.Neutral (H W T)) :
    ((slotV5 v.toVMark {0} B 0).push W.η).obj Ray.A =
    PacketRFExt.gS v.q ((HMatEquiv ℕ).symm (diagOn v.y Ray.A.diagonal)) B 0 *
    W.η.ob (CohExt.horiz W T.E (diagOn {0} Ray.A.diagonal)) := by
  have h := Slice.slot_obj_of_dp hk hv (Cal.diag_dp y₀)
    (slot_axis (T := T) (W := W)) hn B 0
  have hy : v.y = Ray.ys := hv.pd_supp
  rw [hy, ← Ray.D_zero, Ray.diagOn_ys, Ray.diagOn_zero, Ray.D_zero, Ray.A_eq,
    Nat.cast_zero, zero_add, one_smul]
  exact h

theorem shrink (hv : v.Actions y₀) (hk : Slice.Success v.toVMark {0})
    (hn : W.Neutral (H W T)) (hm : v.Masks y₀) (hh : v.intensity = Intensity.haar G) :
    Tendsto (fun n => ((F v n).obj Ray.A).rk) atTop (𝓝 0) := by
  have hy : v.y = Ray.ys := hv.pd_supp
  have dp : hmatDP (diagOn v.y Ray.A.diagonal) y₀ := by
    rw [hy, ← Ray.D_zero, Ray.diagOn_ys]
    exact one_add_dp y₀ 0
  let c := (v.phase (diagOn v.y Ray.A.diagonal)).fam.ρ
  let b := W.r (CohExt.horiz W T.E (diagOn {0} Ray.A.diagonal))
  have hlim : Tendsto (fun n => c * v.intensity.m (B.profile.piece (m G n)) * b)
      atTop (𝓝 0) := by
    rw [hh]
    simpa only [mul_zero, zero_mul] using ((tendsto_mass G).const_mul c).mul_const b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => Ob.rk_nonneg _) (fun n => MaskLength.rk_calQV5_le_mass v B 0 4 0 e L
      (m G n) Ray.A hm dp (m_measurable G n) (host_base hv hk hn))

theorem dom_ray (hv : v.Actions y₀) (n r : ℕ) : Ray.D r ∈ (F v n).dom :=
  dom_F hv n _ (Ray.D_pd r).1 ((diag_ge s₀).trans (Ray.A_le_D r))

theorem dom_first (hv : v.Actions y₀) (n : ℕ) : Ray.A ∈ (F v n).dom :=
  dom_F hv n _ Ray.A_dp.1 (diag_ge s₀)

theorem eventual_zero [T.Laws] (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K)
    (hk : Slice.Success v.toVMark {0}) (hm : v.Masks y₀) (hh : v.intensity = Intensity.haar G)
    {t : Finset ℕ} {U : Pen T W.G} {p : ℕ → Eul.Poly (HMat ℕ)}
    (hp : ∀ᶠ n in atTop, Sample.Values s₀ t (F v n) U (p n)) :
    ∀ᶠ n in atTop, p n (Ray.A + HMat.diagId t) = 0 := by
  have degenerate (h : (X v 0).rk = 0) :
      ∀ᶠ n in atTop, p n (Ray.A + HMat.diagId t) = 0 := by
    unfold X at h
    rw [Ray.D_zero] at h
    filter_upwards [hp] with n hn
    have hz : ((F v n).obj Ray.A).rk = 0 :=
      MaskLength.rk_calQV5_eq_zero_of_slot v B 0 4 0 e L (m G n) Ray.A h
    rw [hn.split _ (dom_first hv n), hz, zero_mul]
  by_cases hn : W.Neutral (H W T)
  case neg =>
    exact degenerate (Slice.slot_rk_of_not_neutral hk (along_dom hv 0)
      (slot_axis (T := T) (W := W)) hn B 0)
  by_cases hr : W.r (H W T) = 0
  · apply degenerate
    rw [slot_rank hv hk hn, hr, mul_zero]
  let u := HMat.diagId t
  let z := (U.obj u).rk
  have ha : ∀ᶠ n in atTop, (p n).Along Ray.d :=
    hp.mono fun _ h => h.shell.along Ray.x_tint
  have hl : Tendsto (fun n => p n (Ray.A + u)) atTop (𝓝 0) := by
    have hl' := (shrink hv hk hn hm hh).mul_const z
    rw [zero_mul] at hl'
    refine hl'.congr' ?_
    filter_upwards [hp] with n h
    exact (h.split _ (dom_first hv n)).symm
  have stable (r : ℕ) (h : a v r ≠ ((r : ℝ) + 1) ^ 2) :
      ∀ᶠ n in atTop, p n (Ray.A + u + (r : ℝ) • Ray.d) =
        ((F v 0).obj (Ray.D r)).rk * z := by
    have eq : Ray.A + u + (r : ℝ) • Ray.d = Ray.D r + u := by
      rw [Ray.D_eq]
      abel
    filter_upwards [hp] with n fit
    rw [eq, fit.split _ (dom_ray hv n r), mismatch hv hf hk hn hr h n]
  obtain ⟨i, j, ne, hi, hj⟩ := along_rank hv hf
  exact Compare.vanish p Ray.d (Ray.A + u) ha hl ne (stable i hi) (stable j hj)

theorem impossible_success [T.Laws]
    (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K)
    (hk : Slice.Success v.toVMark {0})
    (hm : v.Masks y₀) (hh : v.intensity = Intensity.haar G)
    {Y : Tests T (cohN W)} (hy : TestsExt.Good Y)
    (hc : CalibrationV5 v Y y₀ 1) : False := by
  let g (n : ℕ) := (calGramV5 v Y B 0 4 0 e L (m G n) Ray.A 4 0).re
  have hg (n : ℕ) : g n = (raw G L n).re := congrArg (fun q : ℍ => q.re) (Cal.gram_L hc hh n)
  have hinj : Function.Injective g := by
    intro i j he
    exact raw_re_injective G ((hg i).symm.trans (he.trans (hg j)))
  have hw (n : ℕ) : Pen.Widths s₀ (F v n).dom := by
    constructor
    intro u h
    rw [← sup_F hv n]
    exact h.1
  have hs (n : ℕ) : (1 / 2 : ℝ) • A₀ ∈ (F v n).dom :=
    dom_F hv n _ (half_dp s₀).1 le_rfl
  let z := RealGram.edge s₀
  let U := (Y {z}).push (cohNuEta W)
  let p (n : ℕ) := RealGram.sample (F v n) U Ob.rk
  obtain ⟨hi, hj, hz, _, read, hp⟩ :=
    Sample.extract (i := 4) (j := 0) (cohNuEta W) hy.toValid (F v) (sup_F hv)
      colors hw hs hinj
  have zero := eventual_zero hv hf hk hm hh (t := {z.a, z.b}) (p := p) (U := U) hp
  have hz' : ∀ᶠ n in atTop, g n = 0 := by
    filter_upwards [hp, zero] with n fit h
    have h0 : p n (HMat.diagId (s₀ ∪ {z.a, z.b})) = 0 := by
      rw [hz.diag]
      exact h
    have h₁ := Propagate.br_mul_br_diag fit.shell h0 fit.nonneg hz.allE rfl
      hi hj hz.ha hz.hb hz.ne
    have h₂ := Propagate.br_mul_br_diag fit.shell h0 fit.nonneg hz.allE rfl
      hj hi hz.ha hz.hb hz.ne
    refine (read n).trans ?_
    change RealGram.read s₀ 4 0 A₀ (p n) = 0
    unfold RealGram.read
    dsimp only
    rw [h₁, h₂, mul_zero, add_zero, mul_zero]
  obtain ⟨n, hn⟩ := hz'.exists
  exact (raw_re_pos G n).ne' ((hg n).symm.trans hn)

end Conjectures.Bsd.Front709.Main
end

noncomputable section
namespace Conjectures.Bsd.Front709.Main

open SeedEcTower TowerUnified RadcomMegaC07C08 SpineP677 SpineP677.ProdActV5
open SeedC03 (Coh)
open SeedC04 (GoodSet)
open SeedC07 (QGroup)
open SeedC08 (Intensity)
open RadcomC06Faithful (RRegular curveDyadic)
open Integral Separation
open scoped Quaternion

theorem relabel_input {T : Tower} {W : Coh} [o : Coords W]
    {P : GoodSet} [reg : RRegular W P] {Y : Tests T (cohN W)} {K : ℝ}
    (input : C07InputFixed P Y K) :
    ∃ (b : ℝ) (c : Relit W b), Avoids T W P y₀ {0} B 0 b ∧
      @MarkedAtoms W c.coords b ∧ @C07InputFixed T W c.coords P reg Y K := by
  obtain ⟨b, hb⟩ := exists_avoids T W P y₀ {0} B 0 colors
  let c := RelitImpl.relit W b
  exact ⟨b, c, hb, marked_atoms c, MoveDB.moveInput c input⟩

theorem incompatible
    {T : Tower} [T.Laws] [T.CoreBridge] [Infinite (curveDyadic T.E)]
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P] {G : QGroup}
    {v : PhaseV T W P G} {K b : ℝ} {Y : Tests T (cohN W)}
    (ha : MarkedAtoms W b) (havoid : Avoids T W P y₀ {0} B 0 b)
    (hv : v.Actions y₀) (hf : PacketRFFullFixed v.q y₀ 1 K)
    (hm : v.Masks y₀) (hh : v.intensity = Intensity.haar G)
    (hy : TestsExt.Good Y) (hc : CalibrationV5 v Y y₀ 1) : False := by
  by_cases hk : Slice.KnitOK v.V (CohExt.nmarker W T {0})
  · exact impossible_success hv hf hk hm hh hy hc
  by_cases hn : NormalOK W T.E
  · have ec := collapse_masks hv hk ha havoid hn (by decide +kernel)
      4 e L Y Cal.A (m G 0) (m G 1)
    have eq := congrArg (fun M : HMat ℕ => M 4 0) ec
    rw [Cal.gram_L hc hh, Cal.gram_L hc hh] at eq
    exact Nat.zero_ne_one (raw_re_injective G (congrArg (fun q : ℍ => q.re) eq))
  · have hsmall : B.h * L ≤ e / 2 := by
      rw [B_h, mul_comm, L_h]
      linarith only [e_pos]
    have hbig : B.h * (2 * L) ≤ e / 2 := by rw [B_h, mul_comm, two_L_h]
    have eq := collapse_slope hv hf (by simp [y₀, Ray.ys]) colors ha havoid hn
      e_pos L_pos.le (mul_nonneg (by norm_num) L_pos.le) hsmall hbig (m G 0)
    have h4 : calGramV5 v Y B 0 4 0 e L (m G 0) Cal.A 4 0 =
        calGramV5 v Y B 0 4 0 e (2 * L) (m G 0) Cal.A 4 0 := by
      unfold calGramV5
      rw [eq]
    rw [Cal.gram_L hc hh, Cal.gram_two_mul_L hc hh] at h4
    exact raw_re_ne G (congrArg (fun q : ℍ => q.re) h4)

end Conjectures.Bsd.Front709.Main
end
