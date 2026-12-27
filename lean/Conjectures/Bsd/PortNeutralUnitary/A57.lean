import Conjectures.Bsd.PortNeutralUnitary.A56

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Carpet.Grid.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} (P : Carpet S) {A B C D : S.Obj}

def strip (x x' : P.Cut A) (y : P.Cut B) :=
  P.right x B ⊔ P.box x' y

lemma strip_mono {u v u' v' : P.Cut A} {y y' : P.Cut B}
    (hu : u ≤ u') (hv : v ≤ v') (hy : y ≤ y') :
    P.strip u v y ≤ P.strip u' v' y' :=
  sup_le_sup (P.monotone_right A B hu) (P.box_mono hv hy)

@[simp] lemma bot_strip (x : P.Cut A) (y : P.Cut B) : P.strip ⊥ x y = P.box x y := by
  simp [strip]

lemma top_strip (x : P.Cut A) (y : P.Cut B) :
    P.strip x ⊤ y = P.right x B ⊔ P.left A y := by rw [strip, top_box]

@[simp] lemma strip_bot (x x' : P.Cut A) (B) :
    P.strip x x' (⊥ : P.Cut B) = P.right x B := by simp [strip]

lemma strip_top {x x' : P.Cut A} (h : x ≤ x') (B) :
    P.strip x x' (⊤ : P.Cut B) = P.right x' B := by
  rw [strip, box_top, sup_of_le_right (P.monotone_right A B h)]

lemma strip_eq_inf {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    P.strip x x' y = (P.right x B ⊔ P.left A y) ⊓ P.right x' B := by
  rw [strip, box, inf_comm, sup_inf_assoc_of_le _ (P.monotone_right A B h)]

lemma strip_bounds {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    P.right x B ≤ P.strip x x' y ∧ P.strip x x' y ≤ P.right x' B :=
  ⟨le_sup_left, sup_le (P.monotone_right A B h) inf_le_left⟩

@[simp] lemma strip_self (x : P.Cut A) (y : P.Cut B) : P.strip x x y = P.right x B :=
  let h := P.strip_bounds (le_refl x) y
  h.2.antisymm h.1

lemma len_strip_raw {x x' : P.Cut A} (h : x ≤ x') (y : P.Cut B) :
    len (P.strip x x' y) = len x * P.rk B + len (P.box x' y) - len (P.box x y) := by
  have t := len_val (P.right x B) (P.box x' y)
  rw [inf_comm, box_inf_right, inf_of_le_right h, len_right] at t
  rw [strip, rk, ← t]
  abel

lemma len_strip {x x' : P.Cut A} (h : x ≤ x') {y : P.Cut B} (ho : P.Orth x y)
    (ho' : P.Orth x' y) :
    len (P.strip x x' y) = len x * P.rk B + (len x' - len x) * len y := by
  rw [P.len_strip_raw h, ho, ho', sub_mul, add_sub_assoc]

lemma len_strip_inf_right {x x' : P.Cut A} (h : x ≤ x') {y : P.Cut B}
    (ho : ∀ z : P.Cut A, P.Orth z y) (z : P.Cut A) :
    len (P.strip x x' y ⊓ P.right z B) =
      len (x ⊓ z) * P.rk B + (len (x' ⊓ z) - len (x ⊓ z)) * len y := by
  have sc : Scales (fun z : P.Cut A => P.box z y) (len y) :=
    .of_inf ho (fun _ _ => P.inf_box ..)
  have e : P.strip x x' y ⊔ P.right z B = P.strip (x ⊔ z) (x' ⊔ z) y := by
    rw [strip, strip, right_sup, sc.sup, sup_sup_sup_comm (P.right x B),
      sup_of_le_left (show P.box z y ≤ P.right z B from inf_le_left)]
  have t := len_val (P.strip x x' y) (P.right z B)
  rw [e, P.len_strip (sup_le_sup_right h z) (ho _) (ho _),
    P.len_strip h (ho _) (ho _), len_right] at t
  have inter (w : P.Cut A) : len (w ⊓ z) = len w + len z - len (w ⊔ z) := by
    rw [← len_val, add_sub_cancel_right]
  rw [inter, inter]
  linear_combination t

lemma map_whisker_strip {g : S.Hom B D} (h : S.IsIso g) (x x' : P.Cut A) (y) :
    P.map (S.whisker A g) (P.strip x x' y) = P.strip x x' (P.map g y) := by
  rw [strip, strip, P.map_sup, P.map_whisker_right h, P.map_whisker_box h]

lemma elbow_le {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    P.elbow x x' y y' ≤ P.box x' y' :=
  sup_le (P.box_mono h le_rfl) (P.box_mono le_rfl k)

lemma elbow_sup (x x' : P.Cut A) (y y' : P.Cut B) :
    P.right x B ⊔ P.elbow x x' y y' = P.strip x x' y := by
  rw [elbow, ← sup_assoc, sup_of_le_left (show P.box x y' ≤ P.right x B from inf_le_left)]
  rfl

lemma elbow_inf {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    P.right x B ⊓ P.elbow x x' y y' = P.box x y' := by
  apply le_antisymm
  · refine (inf_le_inf le_rfl (P.elbow_le h k)).trans ?_
    rw [inf_comm, box_inf_right, inf_of_le_right h]
  · exact le_inf inf_le_left le_sup_left

variable {P} in
lemma Pure.len_elbow (hp : P.Pure)
    {x x' : P.Cut A} {y y' : P.Cut B} (h : x ≤ x') (k : y ≤ y') :
    len (P.elbow x x' y y') = len x * len y' + len x' * len y - len x * len y := by
  have t := len_val (P.box x y') (P.box x' y)
  rw [box_inf_box, inf_of_le_left h, inf_of_le_right k, hp.len_box,
    hp.len_box, hp.len_box] at t
  rw [elbow, ← t]
  abel

lemma deg_sup_smaller {x y z : P.Cut A} (hx : P.Reg x) (hy : P.Reg y)
    (e : P.deg (x ⊔ y) = P.deg x + P.deg y - P.deg (x ⊓ y))
    (hz : P.Reg z) (hlt : z ≤ y) (hi : x ⊓ y ≤ z) :
    P.deg (x ⊔ z) = P.deg x + P.deg z - P.deg (x ⊓ y) := by
  have h₁ := P.supermod hx hz
  have meet : x ⊓ z = x ⊓ y :=
    le_antisymm (inf_le_inf le_rfl hlt) (le_inf inf_le_left hi)
  rw [meet] at h₁
  have h₂ := P.supermod (P.reg_sup hx hz) hy
  have modular : (x ⊔ z) ⊓ y = z := by
    rw [sup_comm, sup_inf_assoc_of_le _ hlt, sup_of_le_left hi]
  rw [modular, sup_assoc, sup_of_le_right hlt, e] at h₂
  linarith only [h₁, h₂]
namespace Grid
variable {P} (g : P.Grid)
include g

lemma reg_right {x : P.Cut A} (hx : P.Reg x) (B) : P.Reg (P.right x B) := by
  rw [← box_top]
  exact g.reg_box hx (P.reg_top _)

lemma reg_left {y : P.Cut B} (hy : P.Reg y) (A) : P.Reg (P.left A y) := by
  rw [← top_box]
  exact g.reg_box (P.reg_top _) hy

lemma deg_right {x : P.Cut A} (hx : P.Reg x) (B) :
    P.deg (P.right x B) = P.deg x * P.rk B + len x * P.total B := by
  rw [← box_top]
  exact g.deg_box hx (P.reg_top _)

lemma deg_left {y : P.Cut B} (hy : P.Reg y) (A) :
    P.deg (P.left A y) = P.total A * len y + P.rk A * P.deg y := by
  rw [← top_box]
  exact g.deg_box (P.reg_top _) hy

lemma total_mul (A B) :
    P.total (A * B) = P.total A * P.rk B + P.rk A * P.total B := by
  rw [total, ← P.right_top, g.deg_right (P.reg_top _)]

lemma total_one : P.total 1 = 0 := by
  have h := g.total_mul 1 1
  rw [mul_one, show P.rk 1 = 1 from P.rk_one, one_mul, mul_one, left_eq_add] at h
  exact h

lemma reg_strip {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (hy : P.Reg y) : P.Reg (P.strip x x' y) :=
  P.reg_sup (g.reg_right hx _) (g.reg_box hx' hy)

lemma deg_strip_raw {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) :
    P.deg (P.strip x x' y) =
      P.deg (P.right x B) + P.deg (P.box x' y) - P.deg (P.box x y) :=
  P.deg_sup_smaller (g.reg_right hx _) (g.reg_left hy _) (g.deg_cylinders hx hy)
    (g.reg_box hx' hy) inf_le_right (P.box_mono h le_rfl)

lemma deg_strip {x x' : P.Cut A} {y : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) :
    P.deg (P.strip x x' y) = P.deg x * P.rk B + len x * P.total B +
      (P.deg x' - P.deg x) * len y + (len x' - len x) * P.deg y := by
  rw [g.deg_strip_raw hx hx' h hy, g.deg_right hx, g.deg_box hx hy, g.deg_box hx' hy]
  unfold prediction
  ring

lemma reg_elbow {x x' : P.Cut A} {y y' : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (hy : P.Reg y) (hy' : P.Reg y') :
    P.Reg (P.elbow x x' y y') :=
  P.reg_sup (g.reg_box hx hy') (g.reg_box hx' hy)

lemma deg_elbow {x x' : P.Cut A} {y y' : P.Cut B} (hx : P.Reg x) (hx' : P.Reg x')
    (h : x ≤ x') (hy : P.Reg y) (hy' : P.Reg y') (k : y ≤ y') :
    P.deg (P.elbow x x' y y') =
      P.prediction x y' + P.prediction x' y - P.prediction x y := by
  have t := P.deg_sup_smaller (g.reg_box hx' hy) (g.reg_right hx B) (z := P.box x y')
  rw [sup_comm, ← strip, g.deg_strip_raw hx hx' h hy, box_inf_right, inf_of_le_right h] at t
  rw [elbow, sup_comm, t (by rw [add_comm]) (g.reg_box hx hy') inf_le_left (P.box_mono le_rfl k),
    g.deg_box hx hy', g.deg_box hx' hy, g.deg_box hx hy, add_comm]
end Grid
namespace Ready
variable {P} (h : P.Ready)
include h

lemma total_plus (A B) : P.total (S.plus A B) = P.total A + P.total B :=
  P.total_block (S.double A B) (h.split A B)

lemma deg_graph {f : S.Hom A B} (hf : P.Integral f) :
    P.deg (P.graph f) = P.total A :=
  le_antisymm (P.deg_graph_le (h.split A B) hf.reg) hf.le

lemma move_flip (A B) : P.Move (S.flip A B) 0 :=
  (h.flip A B).move (h.split ..) (S.flip_iso ..) (by rw [h.total_plus, h.total_plus, add_comm])

lemma move_plusAssoc (A B C) : P.Move (S.plusAssoc A B C) 0 :=
  (h.plusAssoc A B C).move (h.split ..) (S.plusAssoc_iso ..)
    (by simp only [h.total_plus, add_assoc])

lemma move_tailFlip (A B C) : P.Move (S.tailFlip A B C) 0 :=
  (h.tailFlip A B C).move (h.split ..) (S.tailFlip_iso ..)
    (by simp only [h.total_plus, add_comm (P.total B) (P.total C)])

lemma move_disLeft (A B C) : P.Move (S.disLeft A B C) 0 :=
  (h.disLeft A B C).move (h.split ..) (S.disLeft_iso ..)
    (by simp only [h.toGrid.total_mul, h.total_plus, P.rk_plusP]; ring)

lemma move_disRight (A B C) : P.Move (S.disRight A B C) 0 :=
  (h.disRight A B C).move (h.split ..) (S.disRight_iso ..)
    (by simp only [h.toGrid.total_mul, h.total_plus, P.rk_plusP]; ring)
end Ready

variable {P} in
lemma Move.inv {f : S.Hom A B} {k} (m : P.Move f k) (h : S.IsIso f) :
    P.Move h.inv k := by
  have reg (y) : P.Reg (P.map h.inv y) ↔ P.Reg y := by
    rw [← m.reg, P.map_map_inv]
  refine ⟨reg, ?_⟩
  intro x y hx hy
  have hl := m.lip ((reg x).mpr hx) ((reg y).mpr hy)
  rw [P.map_map_inv, P.map_map_inv, P.dist_map_iso h.inv_iso] at hl
  rw [← abs_neg, neg_sub', neg_sub, neg_sub]
  exact hl

lemma Input.ready {P : Carpet S} {N} (h : P.Input N) (hs : P.Standard) : P.Ready :=
  ⟨h.toPure, h.toGrid, hs, h.toSym.split, h.dense⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Make.Chart.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Render
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} {P : Carpet S} {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length]
variable (R : P.Render G) {A B C : S.Obj}

def shell : Shell G where
  F := Σ A, R.Link A
  Ok := fun _ => True
  η a := R.ob a.2
  plus a b := ⟨_,R.plus a.2 b.2⟩
  ok_plus _ _ := trivial
  eta_plus a b := R.ob_plus a.2 b.2

def shellBox : R.shell.Box R.shell R.shell where
  box a b := ⟨_,R.mul a.2 b.2⟩
  ok _ _ := trivial
  eta_box a b := R.ob_mul a.2 b.2

def frame (l : R.Link A) : R.shell.F := ⟨_,l⟩

lemma frame_ok (l : R.Link A) : R.shell.Ok (R.frame l) := trivial

lemma frame_eta (l : R.Link A) : R.shell.η (R.frame l) = R.ob l := rfl

lemma frame_plus (l : R.Link A) (m : R.Link B) :
    R.shell.plus (R.frame l) (R.frame m) = R.frame (R.plus l m) := rfl

lemma frame_box (l : R.Link A) (m : R.Link B) :
    R.shellBox.box (R.frame l) (R.frame m) = R.frame (R.mul l m) := rfl

lemma frame_cast {l : R.Link A} {m : R.Link B} {e : A = B} (h : R.castLink l e = m) :
    R.frame l = R.frame m := by
  subst B m; rfl

lemma exists_frame (a : R.shell.F) : ∃ A, ∃ l : R.Link A, R.frame l = a := ⟨_,a.2,rfl⟩

def chart : Chart R.shell ℝ where
  D a := {
    Reg := fun X => X ≤ (R.ob a.2).full ∧ P.Reg (R.back a.2 X)
    deg := fun X => P.deg (R.back a.2 X) }
section
variable (l : R.Link A)

lemma chart_reg (x) : R.chart.Reg (R.frame l) (R.cut l x) ↔ P.Reg x := by
  change (R.cut l x ≤ (R.ob l).full ∧ P.Reg (R.back l (R.cut l x))) ↔ _
  rw [and_iff_right (R.cut_le l x), back_cut]

lemma chart_deg (x) : R.chart.deg (R.frame l) (R.cut l x) = P.deg x := by
  change P.deg (R.back l (R.cut l x)) = _
  rw [back_cut]

lemma chart_d : R.chart.d (R.frame l) = P.total A := by
  rw [Chart.d, frame_eta, ← cut_top, chart_deg]

lemma of_reg {X} (h : R.chart.Reg (R.frame l) X) : ∃ x, P.Reg x ∧ R.cut l x = X :=
  ⟨_, h.2, R.cut_back l h.1⟩

private lemma law : (R.chart.D (R.frame l)).Law := by
  have cr (x) : (R.chart.D (R.frame l)).Reg (R.cut l x) ↔ P.Reg x := R.chart_reg l x
  have cd (x) : (R.chart.D (R.frame l)).deg (R.cut l x) = P.deg x := R.chart_deg l x
  constructor
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_sup, cr]
    exact P.reg_sup px py
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_inf, cr]
    exact P.reg_inf px py
  · rw [← R.cut_bot l, cr]; exact P.reg_bot A
  · rw [← R.cut_bot l, cd]; exact P.deg_bot A
  · intro _ _ hx hy
    obtain ⟨x,px,rfl⟩ := R.of_reg l hx
    obtain ⟨y,py,rfl⟩ := R.of_reg l hy
    rw [← cut_sup, ← cut_inf, cd, cd, cd, cd]
    exact P.supermod px py
end

lemma chart_closed [G.Ranked] : R.chart.Closed := by
  intro a _
  obtain ⟨A,l,rfl⟩ := R.exists_frame a
  refine ⟨R.law l, ?_, ?_, ⟨(R.ob l).full, fun _ h => h.1⟩⟩
  · simp only [chart, frame, and_assoc, Set.ofPred_and]
    exact (isClosed_le continuous_fst continuous_const).inter ((P.full A).closed.preimage
      (((R.lipschitz_back l).continuous.comp continuous_fst).prodMk continuous_snd))
  · obtain ⟨c,hc⟩ := (P.full A).bdd
    exact ⟨c,fun _ h => hc h.2⟩

lemma chart_match (l : R.Link A) (m : R.Link B) {f} (h : S.IsIso f) (mv : P.Move f 0) :
    R.chart.Match (R.frame l) (R.frame m) (R.arr l m f) where
  ok_src := R.frame_ok l
  ok_tgt := R.frame_ok m
  on := R.arr_on ..
  iso := R.arr_iso l m h
  iff hu := by
    obtain ⟨x,rfl⟩ := R.cut_surj l hu
    rw [← cut_map, chart_reg, chart_reg, mv.reg]
  eq hu := by
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    rw [← cut_map, chart_deg, chart_deg, mv.deg hx]

lemma frame_ind {motive : R.shell.F → Prop}
    (h : ∀ (A) (l : R.Link A), motive (R.frame l)) (a) : motive a := h _ a.2
variable (hp : P.Ready)
include hp

lemma chart_integral (l : R.Link A) (m : R.Link B) {f} (h : P.Integral f) :
    R.chart.Integral (R.frame l) (R.frame m) (R.arr l m f) where
  ok_src := R.frame_ok l
  ok_tgt := R.frame_ok m
  on := R.arr_on ..
  reg := by rw [frame_plus, ← cut_graph, chart_reg]; exact h.reg
  pole_eq := by rw [Chart.pole, chart_d, frame_plus, ← cut_graph, chart_deg, hp.deg_graph h, sub_self]

lemma chart_law : R.chart.Law where
  ok _ := trivial
  le h := h.1
  full {a} _ := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_eta, ← cut_top, chart_reg]
    exact P.reg_top A
  law {a} _ := R.law a.2
  reg_box_iff {a b _ _} _ _ hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,rfl⟩ := R.cut_surj l hu
    obtain ⟨y,rfl⟩ := R.cut_surj m hv
    rw [frame_plus, frame_eta, frame_eta, ← cut_plus, chart_reg, chart_reg, chart_reg]
    exact (hp.split A B).reg x y
  deg_box {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_plus, frame_eta, frame_eta, ← cut_plus, chart_deg, chart_deg, chart_deg]
    exact (hp.split A B).deg hx hy
  match_swap {a b} _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    simp only [frame_plus, frame_eta]
    rw [← arr_flip]
    exact R.chart_match _ _ (S.flip_iso ..) (hp.move_flip ..)
  match_assoc {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_eta]
    rw [← arr_plusAssoc]
    exact R.chart_match _ _ (S.plusAssoc_iso ..) (hp.move_plusAssoc ..)
  match_swap23 {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_eta]
    rw [← arr_tailFlip]
    exact R.chart_match _ _ (S.tailFlip_iso ..) (hp.move_tailFlip ..)
  integral_id {a} _ := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_eta, ← arr_id]
    exact R.chart_integral hp _ _ (hp.id A)

lemma chart_monoidal : R.chart.Monoidal R.shellBox (R.frame R.one) where
  reg_mul {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_box, ← cut_box, chart_reg]
    exact hp.reg_box hx hy
  deg_mul {a b _ _} hu hv := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    rw [frame_box, ← cut_box, chart_deg, chart_deg, chart_deg, len_cut, len_cut]
    exact hp.deg_box hx hy
  strips {a b _ _ _ _} hu hu' i hv hv' j := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    obtain ⟨x,hx,rfl⟩ := R.of_reg l hu
    obtain ⟨x',hx',rfl⟩ := R.of_reg l hu'
    obtain ⟨y,hy,rfl⟩ := R.of_reg m hv
    obtain ⟨y',hy',rfl⟩ := R.of_reg m hv'
    rw [cut_le_cut] at i j
    rw [← cut_elbow]
    simp only [frame_box, ← cut_box, chart_deg]
    rw [hp.deg_elbow hx hx' i hy hy' j, hp.deg_box hx hy, hp.deg_box hx hy', hp.deg_box hx' hy]
    abel
  plusMul {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_box, frame_eta]
    rw [← arr_disRight_inv]
    exact R.chart_match _ _ (S.disRight_iso ..).inv_iso ((hp.move_disRight ..).inv _)
  mulPlus {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_plus, frame_box, frame_eta]
    rw [← arr_disLeft_inv]
    exact R.chart_match _ _ (S.disLeft_iso ..).inv_iso ((hp.move_disLeft ..).inv _)
  ok := R.frame_ok _
  eta := R.ob_one
  left {a} h := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_box, R.frame_cast (R.cast_one_mul l)]
    exact (R.chart_law hp).isom_id h
  right {a} h := by
    induction a using R.frame_ind with | _ A l =>
    rw [frame_box, R.frame_cast (R.cast_mul_one l)]
    exact (R.chart_law hp).isom_id h
  swap {a b} _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    rw [frame_box, frame_box, frame_eta, frame_eta, ← arr_braid]
    refine (R.chart_integral hp _ _ (hp.braid A B)).isom (R.chart_law hp)
      (R.arr_iso _ _ (S.braid_iso ..)) (le_of_eq ?_)
    rw [chart_d, chart_d, hp.total_mul, hp.total_mul]
    ring
  assoc {a b c} _ _ _ := by
    induction a using R.frame_ind with | _ A l =>
    induction b using R.frame_ind with | _ B m =>
    induction c using R.frame_ind with | _ C n =>
    simp only [frame_box, frame_eta, ← ob_mul]
    rw [← R.frame_cast (R.cast_mul_assoc l m n)]
    exact (R.chart_law hp).isom_id (R.frame_ok _)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Render
end
end
end

-- C03.Carpet.Make.Generic.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet Sheet.Map Sheet.Arr Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} {P : Carpet S} {C D G : Sheet}
namespace Render

private theorem spans_comp (j : C.Map D) [j.Spans]
    (k : D.Map G) [k.Total] [k.PP] [k.EssSurj] : (k.comp j).Spans where
  presents X := by
    obtain ⟨l,rfl⟩ := EssSurj.ess_surj (F := k) X
    obtain ⟨Z,hz,A,i,p,ion,im,pon,pe⟩ := j.presents l.src
    exact ⟨Z, ⟨hz,by exact dom_all k (j.ob Z)⟩, k.ob A, k.arr i, (Sheet.Arr.comp l.iso (k.arr p)),
      by exact on_iff.mpr ⟨Eq.trans (k.src_arr i) (congrArg (fun x => k.5 x) (on_iff.mp ion).left), Eq.trans (Eq.trans (k.tgt_arr i) (congrArg (fun x => k.5 x) (on_iff.mp ion).right)) (Eq.symm (comp_ob k j Z))⟩, by exact mono_arr k im (dom_all k i.src) (dom_all k i.tgt), by exact on_iff.mpr ⟨Eq.trans (src_comp l.iso (k.arr p)) (Eq.trans (k.src_arr p) (congrArg (fun x => k.5 x) (on_iff.mp pon).left)), Eq.trans (tgt_comp l.iso (k.arr p)) (Link.tgt_iso l)⟩, by exact Epi.comp (Iso.epi l.isIso) (epi_arr k pe (dom_all k p.src) (dom_all k p.tgt)) (Eq.trans (Eq.trans (k.tgt_arr p) (congrArg (fun x => k.5 x) (on_iff.mp pon).right)) (Eq.symm (Link.src_iso l)))⟩

private theorem cell_of_span [G.Ab] {X Y Z : G.Ob} {i p : G.Arr}
    (ion : (Sheet.Arr.On i Z X)) (im : i.Mono) (pon : (Sheet.Arr.On p Z Y)) (pe : p.Epi) :
    ∃ lo hi f, lo ≤ hi ∧ hi ≤ X.full ∧ ((Sheet.Arr.On f (X.cell lo hi) Y)) ∧ f.Iso := by
  let j := X.incl i.im
  let q := (Sheet.Arr.comp p (j.into i))
  have je : (j.into i).Iso := by
    apply iso_into (by exact mono_incl X i.im) (by exact im) (by exact Eq.trans (tgt_incl X i.im) (Eq.symm (on_iff.mp ion).right))
    exact im_incl (by exact le_trans (im_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp ion).right) (le_refl X.full)))
  have qe : q.Epi := by exact Epi.comp pe (Iso.epi je) (Eq.trans (Eq.trans (tgt_into j i) (on_iff.mp ion).left) (Eq.symm (on_iff.mp pon).left))
  let lo := j.map q.ker
  have le : lo ≤ i.im := X.incl_map_le ..
  have ke : (X.cls lo i.im).ker = q.ker := by
    rw [ker_cls]
    exact Mono.comap_map (f := j) (by exact mono_incl X i.im) (by exact le_trans (ker_le_full q) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ j.src.full) (Eq.trans (src_comp p (j.into i)) (Eq.trans (src_into j i) (src_incl X i.im)))) (congrArg (fun x => (X.sub i.im).full ≤ x.full) (src_incl X i.im))) (le_refl (X.sub i.im).full)))
  exact ⟨lo, i.im, q.outOf (X.cls lo i.im), le, by exact le_trans (im_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ X.full) (on_iff.mp ion).right) (le_refl X.full)), by exact on_iff.mpr ⟨Eq.trans (src_outOf q (X.cls lo i.im)) (tgt_cls X lo i.im), Eq.trans (tgt_outOf q (X.cls lo i.im)) (Eq.trans (tgt_comp p (j.into i)) (on_iff.mp pon).right)⟩,
    iso_outOf (by exact qe) (by exact epi_cls X lo i.im) (by exact Eq.trans (Eq.trans (src_comp p (j.into i)) (Eq.trans (src_into j i) (src_incl X i.im))) (Eq.symm (src_cls X lo i.im))) ke.symm⟩

private theorem transport_id (F : P.toSeed.Display C) {A B} (e : A = B) :
    F.arr (S.transport e) = (F.obj A).id := by
  subst B; exact F.arr_id A

private theorem via
    [C.Tensor] [C.Rectangle] [C.PureRects] [C.Length]
    [G.Ab] [G.Tensor] [G.Rectangle] [G.Length]
    (F : P.toSeed.Display C) (sim : F.Simulation)
    (z : F.obj S.zero = 0) (t : P.Realizes F) (r : P.PreservesLen F)
    (j : C.Map G) [j.Total] [j.PP] [j.Sym] [j.Rect] [j.Embeds]
    [j.LengthPreserving] [j.Spans] :
    ∃ R : P.Render G, R.Generated := by
  let L (A) := {l : j.Link // F.obj A = l.src}
  have on {A B} (l : L A) (m : L B) (f : S.Hom A B) :
      (Sheet.Arr.On (F.arr f) l.val.src m.val.src) := by
    rw [← l.property, ← m.property]; exact F.arr_on f
  have le {A} (x : P.Cut A) : F.cut x ≤ (F.obj A).full := by
    rw [← F.cut_top, sim.cut_le]; exact le_top
  have le' {A} (l : L A) (x : P.Cut A) : F.cut x ≤ l.val.src.full := by
    rw [← l.property]; exact le x
  let R : P.Render G := {
    Link := L
    ob := fun l => l.val.tgt
    arr := fun l m f => l.val.arr m.val (F.arr f)
    cut := fun l x => l.val.cut (F.cut x)
    pick := fun A => ⟨j.link (F.obj A), by exact Eq.symm (src_link j (dom_all j (F.obj A)))⟩
    zero := ⟨0,z⟩
    one := ⟨1,t.obj_one⟩
    plus := fun l m => ⟨(Sheet.HasPlus.plus l.val m.val), by
      rw [sim.obj_plus,Link.src_plusP, ← l.property, ← m.property]⟩
    mul := fun l m => ⟨l.val * m.val, by
      rw [t.obj_mul,Link.src_mul, ← l.property, ← m.property]⟩
    ob_zero := rfl
    ob_one := rfl
    ob_plus := fun _ _ => rfl
    ob_mul := fun _ _ => rfl
    ext_link := fun {A} {l m} h => by
      rw [F.arr_id, Link.arr_id_cmp _ _ l.property] at h
      exact Subtype.ext (Link.eq_of_cmp (l.property.symm.trans m.property) h)
    lift_iso := fun {A} l g i s => by
      rw [F.arr_id]
      have h : (F.obj A).id.src = l.val.src := l.property
      exact ⟨⟨l.val.step (F.obj A).id g, by rw [Link.src_step _ h s (by exact iso_id (F.obj A)) i]; exact Eq.symm (tgt_id (F.obj A))⟩,
        Link.arr_step _ h s (by exact iso_id (F.obj A)) i⟩
    arr_on := fun _ _ _ => Link.arr_on ..
    arr_id := fun l => by rw [F.arr_id, Link.arr_id_of _ l.property]
    arr_comp := fun m l n g f => by
      rw [F.arr_comp, Link.arr_comp _ _ _ (on l m f) (on m n g)]
    arr_add := fun l m f g => by
      rw [F.arr_add, Link.arr_add _ _ (on l m f) (on l m g)]
    arr_inl := fun l m => by rw [sim.arr_inl]; exact Link.arr_inl_of _ _ l.property m.property
    arr_inr := fun l m => by rw [sim.arr_inr]; exact Link.arr_inr_of _ _ l.property m.property
    arr_tensor := fun l m n p f g => by
      rw [t.arr_tensor]
      exact Link.arr_mul _ _ _ _ (on l n f) (on m p g)
    arr_braid := fun l m => by rw [t.arr_braid]; exact Link.arr_swap_of _ _ l.property m.property
    coherence_one_mul := fun l => by
      dsimp only
      rw [transport_id, one_mul, one_mul, Link.arr_id_of _ l.property]
    coherence_mul_one := fun l => by
      dsimp only
      rw [transport_id, mul_one, mul_one, Link.arr_id_of _ l.property]
    coherence_mul_assoc := fun l m n => by
      dsimp only
      rw [transport_id, ← mul_assoc, t.obj_mul, t.obj_mul, ← Link.tgt_mul, ← Link.tgt_mul]
      apply Link.arr_id_of
      rw [Link.src_mul, Link.src_mul, ← l.property, ← m.property, ← n.property]
    cut_top := fun l => by rw [F.cut_top, Link.cut_full_of _ l.property]
    cut_le_cut := fun l x y => by rw [Link.cut_le_cut _ (le' l x), sim.cut_le]
    cut_surj := fun l _ h => by
      obtain ⟨U,hu,rfl⟩ := l.val.cut_surj h
      rw [← l.property] at hu
      obtain ⟨x,rfl⟩ := sim.cut_surj hu
      exact ⟨x,rfl⟩
    len_cut := fun l x => by rw [Link.len_cut _ (le' l x), r]
    cut_map := fun l m f x => by rw [F.cut_map, Link.cut_map _ _ _ (on l m f)]
    cut_box := fun l m x y => by
      rw [box, F.cut_inf, left, F.cut_map, t.arr_braid, t.cut_right, t.cut_right,
        map_swap_mul (le y) le_rfl, Cut.exchange (le x) (le y)]
      exact Link.cut_mul _ _ (le' l x) (le' m y) }
  refine ⟨R, fun X => ?_⟩
  obtain ⟨Z,hz,U,i,p,ion,im,pon,pe⟩ := j.presents X
  obtain ⟨A,rfl⟩ := sim.obj_bij.2 Z
  refine ⟨A,R.pick A,?_⟩
  have h : R.ob (R.pick A) = j.ob (F.obj A) := j.tgt_link hz
  rw [h]
  exact cell_of_span ion im pon pe

theorem exists_render [SimulationTheory] [AbelTheory] [FreeReplacement] (hp : P.Pure) :
    ∃ (G : Sheet) (_ : G.Ab) (_ : G.Tensor) (_ : G.Biexact)
      (_ : G.Rectangle) (_ : G.Tag) (_ : G.StrictZero) (_ : G.FreeShape)
      (_ : G.Length) (_ : G.Complete) (_ : G.ProductLength)
      (R : P.Render G), R.Generated := by
  obtain ⟨C,_,_,_,F,h,_,_,sim,z,t,r⟩ := SimulationTheory.simulation P hp
  obtain ⟨D,_,_,_,_,j,_,_,_,_,_,-,-,_,-,-,bi⟩ := AbelTheory.tensor C
  have := bi h
  obtain ⟨G,gab,gt,tag,gz,gf,k,_,_,_,_⟩ := FreeReplacement.exists_free D
  let gr := k.liftRectangle
  have : k.Rect := k.liftRect
  have gb := k.reflect_biexact
  have := spans_comp j k.quasi
  obtain ⟨gl,_⟩ := AbelTheory.length (k.quasi.comp j)
  exact ⟨G,gab,gt,gb,gr,tag,gz,gf,gl,
    AbelTheory.complete (k.quasi.comp j),
    AbelTheory.product_length (k.quasi.comp j),
    via F sim z t r (k.quasi.comp j)⟩
end Render
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Make.Envelope.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet
variable {S : Studio} {P : Carpet S} {W : Coh}
namespace Render

private theorem int_iff [W.Strict] {A B} (a : W.Bundle A) (b : W.Bundle B)
    {f : W.G.Arr} (hf : (Sheet.Arr.On f (W.η.ob A) (W.η.ob B))) :
    W.Integral A B f ↔
      W.Reg ((Sheet.HasPlus.plus A B)) f.graph ∧ W.d A ≤ W.deg ((Sheet.HasPlus.plus A B)) f.graph :=
  ⟨fun i => ⟨i.rational.graph, sub_nonpos.mp i.pole_zero.le⟩,
   fun ⟨r,k⟩ => (show W.Rational A B f from ⟨a,b,hf,r⟩).pole_le_iff.mp (sub_nonpos.mpr k)⟩

theorem via_envelope [W.Strict] (R : P.Render W.G) (g : R.Generated)
    (r : Envelope.Realization W R.chart R.shellBox (R.frame R.one))
    (sp : r.Spans) :
    ∃ E : P.Realization W, E.Generated ∧ E.Spans := by
  let bun {A} (l : R.Link A) := r.send (R.frame l)
  have bundle {A} (l : R.Link A) : W.Bundle (bun l) := r.bundle (R.frame_ok l)
  have eta {A} (l : R.Link A) : W.η.ob (bun l) = R.ob l := r.eta (R.frame_ok l)
  have plus {A B} (l : R.Link A) (m : R.Link B) : bun (R.plus l m) = (Sheet.HasPlus.plus (bun l) (bun m)) :=
    r.plus (R.frame_ok l) (R.frame_ok m)
  have reg {A} (l : R.Link A) (x) : W.Reg (bun l) (R.cut l x) ↔ P.Reg x :=
    (r.reg (R.frame_ok l)).trans (R.chart_reg l x)
  have deg {A} (l : R.Link A) {x} (hx : P.Reg x) :
      W.deg (bun l) (R.cut l x) = P.deg x :=
    (r.deg ((R.chart_reg l x).mpr hx)).trans (R.chart_deg l x)
  have d {A} (l : R.Link A) : W.d (bun l) = P.total A := by
    rw [← W.deg_full, eta, ← cut_top, deg l (P.reg_top A)]
  let E : P.Realization W := {
    toRender := R
    bun := bun
    bundle := bundle
    eta := eta
    bun_zero := (bundle _).eq_zero (W.tor_iff_zero.mpr ((eta R.zero).trans R.ob_zero))
    bun_one := r.unit
    bun_plus := plus
    bun_mul := fun l m => r.box (R.frame_ok l) (R.frame_ok m)
    d := d
    reg := reg
    deg := deg
    integral := fun l m f => by
      rw [int_iff (bundle l) (bundle m) (by rw [eta, eta]; exact R.arr_on ..),
          ← plus, ← cut_graph, reg, d]
      exact ⟨fun ⟨h,k⟩ => ⟨h,k.trans_eq (deg _ h)⟩,
        fun h => ⟨h.reg,h.le.trans_eq (deg _ h.reg).symm⟩⟩ }
  refine ⟨E,g,fun _ b => ?_⟩
  obtain ⟨a,_,t⟩ := sp b
  exact ⟨_,a.2,t⟩
end Render
namespace Realization

theorem trimmed (R : P.Realization W) (g : R.Generated) : W.Trimmed where
  interval X := by
    obtain ⟨A,l,u,v,f,h,k,on,i⟩ := g X
    refine ⟨R.bun l,u,v,f, ⟨R.bundle l, ?_⟩, h, ?_, i⟩ <;> rwa [R.eta]

theorem via_envelope [SimulationTheory] [AbelTheory] [FreeReplacement]
    [Envelope.Available] (hp : P.Ready) :
    ∃ (W : Coh) (_ : W.Strict), W.Metric ∧ W.G.FreeShape ∧
      ∃ R : P.Realization W, R.Generated ∧ R.Spans := by
  obtain ⟨G,_,_,_,_,_,_,free,_,complete,_,R,g⟩ := Render.exists_render hp.toPure
  obtain ⟨O,strict,metric,r,sp⟩ :=
    Envelope.Available.realize (R.chart_law hp) (R.chart_monoidal hp)
  exact ⟨O.coh, strict, metric complete R.chart_closed, free,
    Render.via_envelope (W := O.coh) R g r sp⟩
end Realization
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Coh.Visible.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Coh.Visible
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {W : Coh} {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Reg.visible (h : W.Reg A X) : W.Visible A X :=
  ⟨h.toHost, subset_closure h⟩

theorem Bundle.visible_bot (a : W.Bundle A) : W.Visible A ⊥ :=
  a.reg_bot.visible

theorem Bundle.visible_full (a : W.Bundle A) :
    W.Visible A (W.η.ob A).full :=
  a.reg_full.visible

theorem visible_iff :
    W.Visible A X ↔ X ∈ closure {Y | W.Reg A Y} := by
  refine ⟨Visible.mem_closure, fun h => ⟨⟨?_,?_⟩, h⟩⟩
  · obtain ⟨_, hy⟩ := Set.nonempty_of_mem h |>.of_closure
    exact (show W.Reg A _ from hy).bundle
  · exact (isClosed_Iic.closure_subset_iff.mpr (show {Y | W.Reg A Y} ⊆ Set.Iic (W.η.ob A).full from fun ⦃x⦄ (hy : W.Reg A x) => hy.le)) h

theorem closure_reg (W : Coh) (A) :
    closure {Y | W.Reg A Y} = {Y | W.Visible A Y} :=
  Set.ext (fun _ => visible_iff.symm)

theorem isClosed_visible (W : Coh) (A) :
    IsClosed {Y | W.Visible A Y} :=
  W.closure_reg A ▸ isClosed_closure

theorem Host.visible [W.Dense] (h : W.Host A X) : W.Visible A X := Dense.visible h

theorem dense_iff (W : Coh) :
    W.Dense ↔ ∀ ⦃A⦄, W.Bundle A →
      closure {Y | W.Reg A Y} = Set.Iic (W.η.ob A).full := by
  constructor
  · intro _ A a
    rw [W.closure_reg]
    exact Set.ext (fun _ => ⟨fun v => (Visible.toHost v).le, fun l => Host.visible ⟨a,l⟩⟩)
  · intro h
    constructor
    intro A X x
    rw [visible_iff,h x.bundle]
    exact x.le
namespace Visible

theorem induction {P : W.G.Cut → Prop} (h : W.Visible A X)
    (c : IsClosed {Y | P Y}) (b : ∀ Y, W.Reg A Y → P Y) : P X :=
  c.closure_subset_iff.mpr (fun _ hy => b _ hy) h.mem_closure

theorem approx (h : W.Visible A X) :
    ∃ v : ℕ → W.G.Cut, (∀ n, W.Reg A (v n)) ∧ Tendsto v atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.mp h.mem_closure

theorem exists_dist_lt (h : W.Visible A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, W.Reg A Y ∧ dist X Y < ε :=
  Metric.mem_closure_iff.mp h.mem_closure ε hε

theorem unary {F : W.G.Cut → W.G.Cut} (h : W.Visible A X) (c : Continuous F)
    (r : ∀ ⦃U⦄, W.Reg A U → W.Reg B (F U)) : W.Visible B (F X) :=
  h.induction ((W.isClosed_visible B).preimage c) (fun _ u => (r u).visible)

theorem binary {F : W.G.Cut → W.G.Cut → W.G.Cut}
    (h : W.Visible A X) (k : W.Visible B Y) (c : Continuous (Function.uncurry F))
    (r : ∀ ⦃U V⦄, W.Reg A U → W.Reg B V → W.Reg C (F U V)) :
    W.Visible C (F X Y) := by
  obtain ⟨u,hu,tu⟩ := h.approx
  obtain ⟨v,hv,tv⟩ := k.approx
  exact visible_iff.mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => F (u n) (v n), fun n => r (hu n) (hv n),
     (c.tendsto (X,Y)).comp (tu.prodMk_nhds tv)⟩)

theorem sup (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊔ Y) :=
  h.binary k (continuous_fst.sup continuous_snd) (fun _ _ => Reg.sup)

theorem inf (h : W.Visible A X) (k : W.Visible A Y) : W.Visible A (X ⊓ Y) :=
  h.binary k (continuous_fst.inf continuous_snd) (fun _ _ => Reg.inf)
variable [W.Strict]

theorem mul (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible (A * B) (X * Y) :=
  h.binary k continuous_mul (fun _ _ => Reg.mul)
end Visible
section
variable [W.Strict] {f : W.G.Arr}

theorem Rational.visible_map (h : W.Rational A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) :=
  x.unary f.continuous_map (fun _ => h.reg_map)

theorem Rational.visible_comap (h : W.Rational A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) :=
  y.unary f.continuous_comap (fun _ => h.reg_comap)

theorem Integral.visible_map (h : W.Integral A B f) (x : W.Visible A X) :
    W.Visible B (f.map X) := h.rational.visible_map x

theorem Integral.visible_comap (h : W.Integral A B f) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := h.rational.visible_comap y

theorem Visible.box (h : W.Visible A X) (k : W.Visible B Y) :
    W.Visible ((Sheet.HasPlus.plus A B)) ((W.η.ob A).box (W.η.ob B) X Y) :=
  ((W.integral_inl h.bundle k.bundle).visible_map h).sup
    ((W.integral_inr h.bundle k.bundle).visible_map k)

theorem visible_map (on : (Sheet.Arr.On f (W.η.ob A) (W.η.ob B)))
    (g : W.Visible ((Sheet.HasPlus.plus A B)) f.graph) (x : W.Visible A X) :
    W.Visible B (f.map X) := by
  have b : W.Bundle B := (W.bundle_plus.mp g.bundle).2
  rw [f.map_via_graph,on.src,on.tgt]
  exact (W.integral_snd x.bundle b).visible_map
    (g.inf ((W.integral_fst x.bundle b).visible_comap x))

theorem visible_comap (on : (Sheet.Arr.On f (W.η.ob A) (W.η.ob B)))
    (g : W.Visible ((Sheet.HasPlus.plus A B)) f.graph) (y : W.Visible B Y) :
    W.Visible A (f.comap Y) := by
  have a := (W.bundle_plus.mp g.bundle).1
  rw [f.comap_via_graph,on.src,on.tgt]
  exact (W.integral_fst a y.bundle).visible_map
    (g.inf ((W.integral_snd a y.bundle).visible_comap y))
end
variable (W) [W.Metric]

theorem isClosed_deg (A) :
    IsClosed {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
  by_cases a : W.Bundle A
  · exact Metric.closed a
  have : ∀ X, ¬ W.Reg A X := fun _ h => a h.bundle
  simp [this]

theorem isClosed_deg_ge (A) (r) :
    IsClosed {X | W.Reg A X ∧ r ≤ W.deg A X} :=
  (W.isClosed_deg A).preimage (continuous_id.prodMk continuous_const)

theorem reg_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → W.G.Cut} (t : Tendsto u l (𝓝 X))
    (r : ℝ) (h : ∀ᶠ i in l, W.Reg A (u i) ∧ r ≤ W.deg A (u i)) :
    W.Reg A X ∧ r ≤ W.deg A X :=
  (W.isClosed_deg_ge A r).mem_of_tendsto t h

theorem isClosed_pole (A B) :
    IsClosed {p : W.G.Arr × ℝ | W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2} := by
  have c := ((Arr.isClosed_on (W.η.ob A) (W.η.ob B)).preimage continuous_fst).inter
    ((W.isClosed_deg ((Sheet.HasPlus.plus A B))).preimage ((Arr.continuous_graph.comp continuous_fst).prodMk
      ((continuous_const (y := W.d A)).sub continuous_snd)))
  refine Eq.mp (congrArg IsClosed (Set.ext (fun p => ?_))) c
  change (((Sheet.Arr.On _ _ _)) ∧ W.Reg _ p.1.graph ∧ W.d A - p.2 ≤ _) ↔
    (W.Rational A B p.1 ∧ W.pole A B p.1 ≤ p.2)
  rw [pole, sub_le_comm]
  exact ⟨fun ⟨on,g,le⟩ => ⟨⟨g.left,g.right,on,g⟩,le⟩,fun ⟨h,le⟩ => ⟨h.on,h.graph,le⟩⟩

theorem isClosed_pole_le (A B) (r) :
    IsClosed {f | W.Rational A B f ∧ W.pole A B f ≤ r} :=
  (W.isClosed_pole A B).preimage (continuous_id.prodMk continuous_const)

theorem isClosed_integral [W.Strict] (A B) : IsClosed {f | W.Integral A B f} := by
  refine Eq.mp (congrArg IsClosed (Set.ext (fun _ => ?_))) (W.isClosed_pole_le A B 0)
  change (W.Rational A B _ ∧ _) ↔ W.Integral A B _
  exact ⟨fun ⟨h,le⟩ => h.pole_le_iff.mp le,fun i => ⟨i.rational,i.pole_zero.le⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Carpet.Make.Slice.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Realization
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S : Studio} {P : Carpet S} {W : Coh} {A : S.Obj} {s : W.C.Slice}
variable (R : P.Realization W)

theorem exists_regular (l : R.Link A) {X} (hx : W.Reg (R.bun l) X) :
    ∃ x, P.Reg x ∧ R.cut l x = X := by
  obtain ⟨x,rfl⟩ := R.cut_surj l ((R.eta l) ▸ hx.le)
  exact ⟨x,(R.reg ..).mp hx,rfl⟩

theorem exists_slice (sp : R.Spans) {B} (b : W.Bundle B) :
    ∃ A, ∃ l : R.Link A, ∃ s : W.C.Slice, W.Sat s ∧ s.host = R.bun l ∧ s.obj = B := by
  obtain ⟨A,l,K,i,p,-,ion,im,h,pon,pe⟩ := sp b
  exact ⟨A,l,⟨R.bun l,K,B,i,p⟩, ⟨⟨ion,pon,im,pe⟩, R.bundle l, b, h⟩, rfl, rfl⟩

theorem dense (sp : R.Spans) (hp : P.Ready) : W.Dense where
  visible {B X} h := by
    obtain ⟨A,l,s,v,e,rfl⟩ := R.exists_slice sp h.bundle
    rw [← v.eta.push_pull h.le]
    have t : (W.η.slice s).pull X ≤ (W.η.ob s.host).full := v.eta.pull_le X
    rw [e, R.eta] at t
    obtain ⟨x,hx⟩ := R.cut_surj l t
    rw [← hx]
    apply Coh.visible_iff.mpr
    have m : Set.MapsTo ((W.η.slice s).push ∘ R.cut l)
        {x | P.Reg x} {Y | W.Reg s.obj Y} := by
      intro y hy
      apply v.reg_push
      rw [e, R.reg]
      exact hy
    exact m.closure ((W.η.slice s).continuous_push.comp (R.isometry_cut l).continuous)
      (hp.dense A x)

theorem bounds (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l) :
    ∃ x y, P.Reg x ∧ P.Reg y ∧ x ≤ y ∧
      R.cut l x = (W.η.slice s).lo ∧ R.cut l y = (W.η.slice s).hi := by
  obtain ⟨x,hx,h⟩ := R.exists_regular l (e ▸ v.reg_lo)
  obtain ⟨y,hy,k⟩ := R.exists_regular l (e ▸ v.reg_hi)
  exact ⟨x,y,hx,hy, by rw [← R.cut_le_cut l, h, k]; exact (W.η.slice s).lo_le_hi, h,k⟩

theorem H_of_slice (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l)
    {x y} (lo : R.cut l x = (W.η.slice s).lo) (hi : R.cut l y = (W.η.slice s).hi) :
    (W.D s.obj).H = ((P.D A).interval x y).H := by
  have hx : P.Reg x := by
    rw [← R.reg l x, lo, ← e]
    exact v.reg_lo
  funext t
  have match_score (z : Set.Icc x y) (hz : P.Reg z.1) :
      W.Reg s.obj ((W.η.slice s).push (R.cut l z)) ∧
      (W.D s.obj).score t ((W.η.slice s).push (R.cut l z)) =
        ((P.D A).interval x y).score t z := by
    have r : W.Reg s.host (R.cut l z) := by rwa [e, R.reg]
    have a : (W.η.slice s).lo ≤ R.cut l z := by
      rw [← lo, R.cut_le_cut]; exact z.2.1
    have b : R.cut l z ≤ (W.η.slice s).hi := by
      rw [← hi, R.cut_le_cut]; exact z.2.2
    refine ⟨v.reg_push r, ?_⟩
    change W.deg s.obj _ - _ = _
    rw [v.deg_push r a b, v.eta.len_push b, gap_eq, inf_eq_right.mpr a, ← lo,
      R.len_cut, R.len_cut, e, R.deg l hz, R.deg l hx]
    rfl
  unfold Deg.H
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨X,h,rfl⟩
    change W.Reg s.obj X at h
    obtain ⟨z,hz,k⟩ := R.exists_regular l (e ▸ v.reg_pull h)
    have a : x ≤ z := by
      rw [← R.cut_le_cut l, lo, k]; exact Slice.lo_le_pull ..
    have b : z ≤ y := by
      rw [← R.cut_le_cut l, hi, k]; exact Slice.pull_le_hi ..
    refine ⟨⟨z,a,b⟩, hz, ?_⟩
    rw [← (match_score ⟨z,a,b⟩ hz).2]
    change (W.D s.obj).score t ((W.η.slice s).push (R.cut l z)) = _
    rw [k, v.eta.push_pull h.le]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_, (match_score z hz).1, (match_score z hz).2⟩

theorem slope_of_slice (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l)
    {x y} (lo : R.cut l x = (W.η.slice s).lo) (hi : R.cut l y = (W.η.slice s).hi) :
    W.slope s.obj = P.slopes x y := by
  unfold Coh.slope slopes Deg.slope
  rw [R.H_of_slice l v e lo hi]

theorem upper [W.Strict] (sp : R.Spans) (hu : P.Upper) {X Y}
    (hx : W.Bundle X) (hy : W.Bundle Y) :
    (W.slope (X * Y)).CallLE (W.slope X * W.slope Y) := by
  obtain ⟨A,l,s,v,e,rfl⟩ := R.exists_slice sp hx
  obtain ⟨B,m,t,w,f,rfl⟩ := R.exists_slice sp hy
  obtain ⟨x,x',rx,rx',a,lo,hi⟩ := R.bounds l v e
  obtain ⟨y,y',ry,ry',b,lo',hi'⟩ := R.bounds m w f
  have p : R.cut (R.mul l m) (P.elbow x x' y y') = (W.η.slice (s*t)).lo := by
    rw [R.cut_elbow, lo, lo', hi, hi', v.eta_mul w, v.eta.lo_mul w.eta]
  have q : R.cut (R.mul l m) (P.box x' y') = (W.η.slice (s*t)).hi := by
    rw [R.cut_box, hi, hi', v.eta_mul w, Slice.hi_mul]
  have g : (s*t).host = R.bun (R.mul l m) := by rw [Slice.host_mul, e, f, R.bun_mul]
  rw [R.slope_of_slice l v e lo hi, R.slope_of_slice m w f lo' hi', ← Slice.obj_mul,
    R.slope_of_slice _ (v.mul w) g p q]
  exact hu.convol rx rx' a ry ry' b
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet.Realization
end
end
end

-- C03.Slope.Bins.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Deg
open Finset Conjectures.Bsd.SeedC03.Deg.FullOn
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Finset
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Finset
variable {L : Type*} [ValLat L] [OrderBot L]

def Break (D : Deg L ℝ) (u x : L) : Prop :=
  x = ⊥ ∨ x = u ∨ ∃ t, D.Opt t x
variable {D : Deg L ℝ} {u : L}
namespace FullOn

lemma break_reg [TopologicalSpace L] (h : D.FullOn u) {x : L}
    (hx : D.Break u x) : D.Reg x := by
  rcases hx with rfl | rfl | ⟨_,o⟩
  · exact h.bot
  · exact h.top
  · exact o.1
variable [LenZero L]
section
variable [PseudoMetricSpace L] [DistRank L]
variable (h : D.FullOn u)
include h

lemma add_of_break {a b c : L} (ha : D.Reg a) (hb : D.Break u b) (hc : D.Reg c)
    (ab : a ≤ b) (bc : b ≤ c) :
    D.seg a c = D.seg a b + D.seg b c := by
  rcases hb with rfl | eq | ⟨_,o⟩
  · obtain rfl := le_bot_iff.mp ab
    rw [h.seg_self ha, zero_add]
  · subst b
    obtain rfl := bc.antisymm (h.le hc)
    rw [h.seg_self hc, add_zero]
  · exact (h.segment ha o.1 ab).add_of_opt (h.segment o.1 hc bc) o

lemma sum_seg {x : ℕ → L} {n : ℕ}
    (xm : Monotone x) (x₀ : x 0 = ⊥) (xn : x n = u) (hx : ∀ i, D.Break u (x i)) :
    ∑ i ∈ range n, D.seg (x i) (x (i+1)) = D.slope := by
  rw [← h.seg]
  conv_rhs => rw [← xn]
  clear xn
  induction n with
  | zero => rw [sum_range_zero, x₀, h.seg_self h.bot]
  | succ n ih =>
    rw [sum_range_succ, ih]
    exact (h.add_of_break h.bot (hx n) (h.break_reg (hx _))
      bot_le (xm (Nat.le_succ _))).symm
end
end FullOn

def bin (D : Deg L ℝ) (u : L) (n : ℕ) (s : ℕ → ℝ) : ℕ → L
  | 0 => ⊥
  | i+1 => if i ≤ n then D.hi (s i) else u

@[simp] lemma bin_zero (n) (s) : D.bin u n s 0 = ⊥ := rfl

@[simp] lemma bin_end (n) (s) : D.bin u n s (n+2) = u := by simp [bin]
variable [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]
namespace FullOn
variable (h : D.FullOn u)
include h

lemma break_bin (n) (s) (i) : D.Break u (D.bin u n s i) := by
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    rw [bin]; split
    · exact .inr (.inr ⟨_,h.hi_opt _⟩)
    · exact .inr (.inl rfl)

lemma mono_bin (n) {s} (sm : Antitone s) : Monotone (D.bin u n s) := by
  rintro (_|i) j le
  · exact bot_le
  cases j with
  | zero => omega
  | succ j =>
    conv_rhs => rw [bin]
    split
    · rw [bin, ite_eq_left (by omega)]
      exact h.antitone_hi (sm (by omega))
    · exact h.le (h.break_reg (h.break_bin ..))

lemma dev_bin {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {s} (sm : Antitone s)
    (sd : ∀ i < n, s i - s (i+1) ≤ δ) :
    ∑ i ∈ range (n+2), (D.seg (D.bin u n s i) (D.bin u n s (i+1))).dev (s (min i n)) ≤
      D.slope.mass * δ + D.slope.call (s 0) + D.slope.put (s n) := by
  have m := h.mono_bin n sm
  let x := D.bin u n s
  have opt (i) (hi : i ≤ n) : D.Opt (s i) (x (i+1)) := by
    rw [show x (i+1) = D.hi (s i) by simp [x, bin, hi]]
    exact h.hi_opt _
  rw [← h.sum_seg m (bin_zero ..) (bin_end ..) (h.break_bin n s), SLaw.mass_sum,
    sum_mul, SLaw.call_sum, SLaw.put_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  replace hi := mem_range.mp hi
  have reg (i) : D.Reg (x i) := h.break_reg (h.break_bin ..)
  have p := h.segment (reg i) (reg (i+1)) (m (Nat.le_succ _))
  let a := D.seg (x i) (x (i+1))
  change a.dev (s (min i n)) ≤ a.mass * δ + a.call (s 0) + a.put (s n)
  have mp := mul_nonneg a.mass_nonneg hd
  have cp := a.call_nonneg (s 0)
  have pp := a.put_nonneg (s n)
  cases i with
  | zero =>
    have k : a.Lower (s 0) := p.lower_of_opt (opt 0 (Nat.zero_le _))
    rw [Nat.zero_min, ← a.call_add_put, k.put]
    linarith
  | succ i =>
    have k : a.Upper (s i) := p.upper_of_opt (opt i (by omega))
    rcases (show i ≤ n by omega).eq_or_lt with rfl|lt
    · rw [min_eq_right (Nat.le_succ _), ← a.call_add_put, k.call]
      linarith
    · rw [min_eq_left lt]
      have l : a.Lower (s (i+1)) := p.lower_of_opt (opt _ lt)
      apply (SLaw.dev_interval l k ⟨le_rfl, sm (Nat.le_succ _)⟩).trans
      linarith [mul_le_mul_of_nonneg_left (sd i lt) a.mass_nonneg]
open Filter in
lemma exists_bins {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → L) (s : ℕ → ℝ),
      Monotone x ∧ x 0 = ⊥ ∧ x n = u ∧ (∀ i, D.Break u (x i)) ∧ Antitone s ∧
      ∑ i ∈ range n, (D.seg (x i) (x (i+1))).dev (s i) < ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt p D.slope.mass
  obtain ⟨a, ha⟩ := (D.slope.call_tail.eventually (gt_mem_nhds p)).exists
  obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp
    (D.slope.put_tail.eventually (gt_mem_nhds p))
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/δ)
  let s (i : ℕ) := a - i * δ
  have sm : Antitone s := by intro i j le; unfold s; gcongr
  have sd (i) (_ : i < n) : s i - s (i+1) ≤ δ := by
    unfold s; push_cast; linarith
  refine ⟨n+2, _, (fun i => s (min i n)), h.mono_bin n sm, bin_zero .., bin_end ..,
    h.break_bin n s, (fun _ _ le => sm (min_le_min le le_rfl)), (h.dev_bin hd.le sm sd).trans_lt ?_⟩
  rw [show s 0 = a by simp [s]]
  have y : D.slope.put (s n) < ε / 3 :=
    hb _ (by unfold s; linarith [(div_lt_iff₀ hd).mp hn])
  change D.slope.call a < ε / 3 at ha
  linarith
end FullOn
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
end

-- C03.Slope.CallLower.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Deg
open Finset Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Finset
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Finset
namespace Deg
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]

structure ProdLaw (D E F : Deg C.Cut ℝ) (A B : C.Ob) : Prop where
  left : D.FullOn A.full
  right : E.FullOn B.full
  good : F.Good
  reg {x y} : D.Reg x → E.Reg y → F.Reg (x * y)
  deg {x y} : D.Reg x → E.Reg y →
    F.deg (x * y) = len x * E.deg y + D.deg x * len y
namespace ProdLaw
variable {A B : C.Ob} {D E F : Deg C.Cut ℝ}
variable (h : D.ProdLaw E F A B)
include h
variable [C.ProductLength]
variable {x x' y : C.Cut}

lemma score_rect (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    F.score t (x * y) = len x * E.score (t - s) y + D.score s x * len y := by
  unfold score
  rw [h.deg hx hy, Cut.len_mul (h.left.le hx) (h.right.le hy)]
  ring

private lemma row {s t} (r : D.Segment x x') (o : E.Opt (t-s) y) :
    (D.seg x x' * E.slope).call t ≤
      F.score t (x'*y) - F.score t (x*y) + (D.seg x x').dev s * E.slope.mass := by
  have p := SLaw.call_mul_le (D.seg x x') E.slope s (t-s)
  rw [add_sub_cancel, h.right.call, ← o.2, r.mass] at p
  apply p.trans
  rw [h.score_rect r.left o.1 s, h.score_rect r.right o.1 s,
    ← SLaw.call_add_put]
  have e : (D.seg x x').call s - (D.seg x x').put s = D.score s x' - D.score s x := by
    rw [r.call, r.put]
    ring
  have le : len y ≤ E.slope.mass := by rw [h.right.mass]; exact len_mono (h.right.le o.1)
  have a := mul_nonneg (SLaw.call_nonneg (D.seg x x') s) (LenZero.nonneg y)
  have b := mul_nonneg (SLaw.put_nonneg (D.seg x x') s) (sub_nonneg.mpr le)
  linear_combination a + b + len y * e
variable [C.PureRects] [C.Complete]

private lemma stair {x : ℕ → C.Cut} (m : Monotone x) (z : x 0 = ⊥) (g : ∀ i, D.Reg (x i))
    {s : ℕ → ℝ} (sm : Antitone s) (t : ℝ) (n : ℕ) :
    ∃ w, F.Reg w ∧ w ≤ x n * B.full ∧ x n * E.hi (t-s n) ≤ w ∧
      ∑ i ∈ range n, (D.seg (x i) (x (i+1)) * E.slope).call t ≤ F.score t w +
        (∑ i ∈ range n, (D.seg (x i) (x (i+1))).dev (s i)) * E.slope.mass := by
  induction n with
  | zero =>
    refine ⟨⊥, h.good.bot, bot_le, ?_, ?_⟩
    · simp [z]
    · simp [score, h.good.deg_bot, LenZero.len_bot]
  | succ n ih =>
    obtain ⟨w, hw, wo, wi, ih⟩ := ih
    let y := E.hi (t-s n)
    have o : E.Opt (t-s n) y := h.right.hi_opt _
    have yr := h.right.le o.1
    have l : E.hi (t-s (n+1)) ≤ y :=
      h.right.antitone_hi (sub_le_sub le_rfl (sm (Nat.le_succ _)))
    have le := m (Nat.le_succ n)
    have reg := h.reg (g (n+1)) o.1
    refine ⟨_, h.good.sup hw reg, sup_le (wo.trans (mul_le_mul' le le_rfl))
      (mul_le_mul' le_rfl yr), (mul_le_mul' le_rfl l).trans le_sup_right, ?_⟩
    have inf : w ⊓ (x (n+1) * y) = x n * y := by
      refine le_antisymm ((inf_le_inf_right _ wo).trans ?_)
        (le_inf wi (mul_le_mul' le le_rfl))
      rw [Cut.mul_inf_mul_cut (h.left.le (g _)) (h.left.le (g _)) le_rfl yr,
        inf_of_le_left le, inf_of_le_right yr]
    have p := h.good.score_supermod hw reg t
    rw [inf] at p
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih + p + h.row (h.left.segment (g _) (g _) le) o

theorem call_lower (t) : (D.slope * E.slope).call t ≤ F.H t := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hd,small⟩ := exists_pos_mul_lt he E.slope.mass
  obtain ⟨n,x,s,m,z,l,g,sm,dev⟩ := h.left.exists_bins hd
  obtain ⟨w,r,_,_,p⟩ := h.stair m z (fun i => h.left.break_reg (g i)) sm t n
  rw [← h.left.sum_seg m z l g, sum_mul, SLaw.call_sum]
  rw [mul_comm] at small
  exact p.trans (add_le_add (h.good.score_le_H t r)
    ((mul_le_mul_of_nonneg_right dev.le E.slope.mass_nonneg).trans small.le))
end ProdLaw
end Deg
namespace Coh
variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob}

theorem Bundle.prodLaw (a : W.Bundle A) (b : W.Bundle B) :
    (W.D A).ProdLaw (W.D B) (W.D (A*B)) (W.η.ob A) (W.η.ob B) where
  left := a.fullOn
  right := b.fullOn
  good := (a.mul b).good
  reg := Reg.mul
  deg := Reg.deg_mul

theorem call_lower (a : W.Bundle A) (b : W.Bundle B) :
    (W.slope A * W.slope B).CallLE (W.slope (A*B)) := by
  intro t
  unfold Coh.slope
  rw [(a.mul b).fullOn.call]
  exact (a.prodLaw b).call_lower t
end Coh
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C03.Carpet.Make.Service.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Sheet

theorem realizationService [SimulationTheory] [AbelTheory] [FreeReplacement]
    [Envelope.Available] : RealizationTheory where
  realize hp := by
    obtain ⟨W, strict, metric, free, R, g, sp⟩ := Realization.via_envelope hp
    refine ⟨W, strict, metric, R.dense sp hp, R.trimmed g, free, ?_, R, g, sp⟩
    exact fun hu => ⟨fun hx hy =>
      SLaw.call_ext fun t => (R.upper sp hu hx hy t).antisymm (Coh.call_lower hx hy t)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- Cat.Builder.DisplayAPI.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed.Display
open Sheet
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O}

@[simp] theorem src_arr (f : Hom A B) : (F.arr f).src = F.obj A := (F.arr_on f).src

@[simp] theorem tgt_arr (f : Hom A B) : (F.arr f).tgt = F.obj B := (F.arr_on f).tgt

theorem arr_par (f g : Hom A B) : (F.arr f).Par (F.arr g) :=
  (F.arr_on f).par (F.arr_on g)

def run (A B) : Hom A B →+ (C.El →+ C.El) :=
  AddMonoidHom.mk' (fun f => (F.arr f).run) fun f g => by
    apply AddMonoidHom.ext
    intro x
    change F.arr (f + g) x = _
    rw [F.arr_add]
    exact Arr.add_apply (F.arr_par ..) x

@[simp] theorem arr_zero (A B) :
    F.arr (0 : Hom A B) = (F.obj A).zero (F.obj B) :=
  Arr.ext (F.src_arr _) (F.tgt_arr _) (DFunLike.congr_fun (F.run A B).map_zero)

theorem arr_neg (f : Hom A B) : F.arr (-f) = -F.arr f :=
  Arr.ext (F.arr_par (-f) f).src (F.arr_par (-f) f).tgt
    (DFunLike.congr_fun ((F.run A B).map_neg f))

theorem arr_sub (f g : Hom A B) : F.arr (f - g) = F.arr f - F.arr g := by
  rw [sub_eq_add_neg, arr_add, arr_neg]; rfl

theorem cut_mono : Monotone (F.cut (A := A)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← cut_inf, inf_eq_left.mpr h])

theorem cut_full (u : Cut A) : F.cut u ≤ (F.obj A).full := by
  rw [← F.cut_top]
  exact F.cut_mono le_top

theorem cut_sup (u v : Cut A) : F.cut (u ⊔ v) = F.cut u ⊔ F.cut v := by
  refine le_antisymm ?_ (sup_le (F.cut_mono le_sup_left) (F.cut_mono le_sup_right))
  rw [s.sup_eq_map, cut_map, Seed.box, cut_inf, cut_comap, cut_comap]
  rw [Preadd.copair, P.id_comp, P.id_comp, F.arr_add]
  rintro _ ⟨x,hx,rfl⟩
  rw [Arr.add_apply (F.arr_par ..)]
  exact Sheet.Cut.add_mem_sup hx.1.2 hx.2.2

theorem im_arr (f : Hom A B) : (F.arr f).im = F.cut (s.map f ⊤) := by
  rw [Arr.im, src_arr, cut_map, cut_top]

theorem ker_arr (f : Hom A B) : (F.arr f).ker = F.cut (s.comap f ⊥) := by
  rw [Arr.ker, cut_comap, cut_bot]

theorem arr_eq (f g : Hom A B) : F.arr f = F.arr g ↔ F.cut (s.map (f - g) ⊤) = ⊥ := by
  rw [cut_map, arr_sub, ← le_bot_iff, Arr.map_le_iff, cut_top]
  constructor
  · intro h x _
    simp [h]
  · intro h
    exact (F.arr_on f).ext (F.arr_on g) fun x hx => by simpa [sub_eq_zero] using h x hx
variable {F}
namespace Strict
variable (h : F.Strict)
include h

theorem arr_pair (f : Hom K A) (g : Hom K B) :
    F.arr (P.pair f g) = (F.arr f).pair (F.arr g) := by
  simp [Preadd.pair, arr_add, arr_comp, h.arr_inl, h.arr_inr, Arr.pair]

theorem arr_copair (f : Hom A K) (g : Hom B K) :
    F.arr (P.copair f g) = (F.arr f).copair (F.arr g) := by
  simp [Preadd.copair, arr_add, arr_comp, h.arr_fst, h.arr_snd, Arr.copair]

theorem cut_box (u : Cut A) (v : Cut B) :
    F.cut (s.box u v) = (F.obj A).box (F.obj B) (F.cut u) (F.cut v) := by
  rw [s.box_eq, cut_sup, cut_map, cut_map, h.arr_inl, h.arr_inr, Ob.box]

theorem cut_graph (f : Hom A B) :
    F.cut (s.map (P.pair (P.id A) f) ⊤) = (F.arr f).graph := by
  rw [← im_arr, h.arr_pair, arr_id, Arr.graph, src_arr]
end Strict
namespace ExactCopy
variable (h : F.ExactCopy)
include h

theorem cut_inj (u v : Cut A) : F.cut u = F.cut v ↔ u = v := by
  simp [le_antisymm_iff, h.cut_le]

theorem arr_eq (f g : Hom A B) :
    F.arr f = F.arr g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [F.arr_eq, ← F.cut_bot B, h.cut_inj]

theorem arr_eq_of (G : Display s D) {f g : Hom A B} (e : F.arr f = F.arr g) :
    G.arr f = G.arr g := by rw [G.arr_eq, (h.arr_eq ..).mp e, cut_bot]

theorem mono_arr (f : Hom A B) :
    (F.arr f).Mono ↔ s.comap f ⊥ = ⊥ := by
  rw [Arr.Mono, ker_arr, ← h.cut_inj _ (⊥ : Cut A), cut_bot]

theorem epi_arr (f : Hom A B) :
    (F.arr f).Epi ↔ s.map f ⊤ = ⊤ := by
  rw [Arr.Epi, im_arr, tgt_arr, ← F.cut_top, h.cut_inj]

def back (h : F.ExactCopy) (A) (U : C.Cut) : Cut A :=
  (h.cut_surj (show U ⊓ (F.obj A).full ≤ _ from inf_le_right)).choose

theorem cut_back (A U) : F.cut (h.back A U) = U ⊓ (F.obj A).full :=
  (h.cut_surj inf_le_right).choose_spec

theorem cut_back_of_le {U} (hu : U ≤ (F.obj A).full) : F.cut (h.back A U) = U := by
  rw [h.cut_back, inf_eq_left.mpr hu]

@[simp] theorem back_cut (u : Cut A) : h.back A (F.cut u) = u := by
  rw [← h.cut_inj, h.cut_back_of_le (F.cut_full _)]

def cutIso (h : F.ExactCopy) (A) : Cut A ≃o Set.Iic (F.obj A).full where
  toFun u := ⟨F.cut u, F.cut_full u⟩
  invFun U := h.back A U.1
  left_inv := h.back_cut
  right_inv U := Subtype.ext (h.cut_back_of_le U.2)
  map_rel_iff' := h.cut_le ..

@[simp] theorem cutIso_apply (u : Cut A) : (h.cutIso A u).val = F.cut u := rfl

theorem cutIso_symm_apply (U) : (h.cutIso A).symm U = h.back A U.val := rfl
end ExactCopy
namespace Simulation

def label (h : F.Simulation) (X : C.Ob) : O := (h.obj_bij.2 X).choose

@[simp] theorem obj_label (h : F.Simulation) (X) : F.obj (h.label X) = X :=
  (h.obj_bij.2 X).choose_spec

@[simp] theorem label_obj (h : F.Simulation) (A) : h.label (F.obj A) = A :=
  h.obj_bij.1 (h.obj_label _)
end Simulation
end Seed.Display
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.DisplayWires.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {A B K : O} {a b : C.Arr}

def Wire (a : C.Arr) : Prop :=
  ∃ (A B : O) (f : Hom A B), F.arr f = a

theorem wire (f : Hom A B) : F.Wire (F.arr f) := ⟨_,_,_,rfl⟩
namespace Simulation
variable {F} (h : F.Simulation)
include h

theorem lift_wire (on : (Sheet.Arr.On a (F.obj A) (F.obj B))) (wa : F.Wire a) :
    ∃ f : Hom A B, F.arr f = a := by
  obtain ⟨A',B',f,rfl⟩ := wa
  obtain rfl : A' = A := h.obj_bij.1 (by simpa using on.src)
  obtain rfl : B' = B := h.obj_bij.1 (by simpa using on.tgt)
  exact ⟨f,rfl⟩

theorem wire_par (p : a.Par b) (wa : F.Wire a) (wb : F.Wire b) :
    ∃ (A B : O) (f g : Hom A B), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨g,rfl⟩ := h.lift_wire
    (show (Sheet.Arr.On b (F.obj A) (F.obj B)) by simpa using p.symm) wb
  exact ⟨_,_,f,g,rfl,rfl⟩

theorem wire_mid (m : a.tgt = b.src) (wb : F.Wire b) (wa : F.Wire a) :
    ∃ (A B K : O) (f : Hom A B) (g : Hom B K), F.arr f = a ∧ F.arr g = b := by
  obtain ⟨A,B,f,rfl⟩ := wa
  obtain ⟨B',K,g,rfl⟩ := wb
  obtain rfl : B = B' := h.obj_bij.1 (by simpa using m)
  exact ⟨_,_,_,f,g,rfl,rfl⟩

def wires (h : F.Simulation) : Wires C where
  Has := F.Wire
  id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    exact ⟨_,_,_,F.arr_id A⟩
  zero X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,F.arr_zero A B⟩
  neg := by
    rintro _ ⟨A,B,f,rfl⟩
    exact ⟨_,_,_,F.arr_neg f⟩
  add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    exact ⟨_,_,_,F.arr_add f g⟩
  comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    exact ⟨_,_,_,F.arr_comp g f⟩
  inl X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inl A B⟩
  inr X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_inr A B⟩
  fst X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_fst A B⟩
  snd X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    exact ⟨_,_,_,h.arr_snd A B⟩
variable (G : Display s D)
open Classical in
def push (_h : F.Simulation) (G : Display s D) (a : C.Arr) : D.Arr :=
  if w : F.Wire a then G.arr w.choose_spec.choose_spec.choose
  else (0 : D.Ob).id

theorem push_arr (f : Hom A B) : h.push G (F.arr f) = G.arr f := by
  have aux (A' B') (g : Hom A' B') (e : F.arr g = F.arr f) : G.arr g = G.arr f := by
    obtain rfl : A' = A := h.obj_bij.1 (by simpa using congrArg Arr.src e)
    obtain rfl : B' = B := h.obj_bij.1 (by simpa using congrArg Arr.tgt e)
    exact h.arr_eq_of G e
  rw [push, dite_eq_left (F.wire f)]
  exact aux _ _ _ (F.wire f).choose_spec.choose_spec.choose_spec

def carry (h : F.Simulation) (G : Display s D) (X : C.Ob) (U : C.Cut) : D.Cut :=
  G.cut (h.back (h.label X) U)

theorem carry_cut (u : Cut A) : h.carry G (F.obj A) (F.cut u) = G.cut u := by
  rw [carry, label_obj, ExactCopy.back_cut]

theorem laws : h.wires.Laws (fun X => G.obj (h.label X)) (h.push G) (h.carry G) where
  arr_on := by
    rintro _ ⟨A,B,f,rfl⟩
    simp [push_arr]
  arr_id X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.arr_id, push_arr, G.arr_id, label_obj]
  arr_add p wa wb := by
    obtain ⟨A,B,f,g,rfl,rfl⟩ := h.wire_par p wa wb
    rw [← F.arr_add, push_arr, push_arr, push_arr, G.arr_add]
  arr_comp m wb wa := by
    obtain ⟨A,B,K,f,g,rfl,rfl⟩ := h.wire_mid m wb wa
    rw [← F.arr_comp, push_arr, push_arr, push_arr, G.arr_comp]
  cut_bot X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_bot A, carry_cut, G.cut_bot]
  cut_full X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [← F.cut_top, carry_cut, G.cut_top, label_obj]
  cut_inf {X _ _} hu hv := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, carry_cut, carry_cut, carry_cut, G.cut_inf]
  cut_map := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [src_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_map, carry_cut, carry_cut, push_arr, G.cut_map]
  cut_comap := by
    rintro _ _ ⟨A,B,f,rfl⟩ hu
    rw [tgt_arr] at hu
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [src_arr, tgt_arr, ← F.cut_comap, carry_cut, carry_cut, push_arr, G.cut_comap]

def action (h : F.Simulation) (G : Display s D) : h.wires.Action D where
  ob X := G.obj (h.label X)
  arr := h.push G
  cut := h.carry G
  laws := h.laws G
end Simulation
end Seed.Display
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- C03.Carpet.Simulate.Whiskers.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}
namespace Operations
section
variable (F)

theorem arr_shift_after {Z} (f : S.Hom A B) (e : B = Z) :
    F.arr (S.comp (S.transport e) f) = F.arr f := by
  subst Z
  change F.arr (S.comp (S.id _) f) = _
  rw [S.id_comp]

theorem arr_shift_before {Z} (e : Z = A) (f : S.Hom A B) :
    F.arr (S.comp f (S.transport e)) = F.arr f := by
  subst Z
  change F.arr (S.comp f (S.id _)) = _
  rw [S.comp_id]

theorem cut_shift (x : P.Cut A) (e : A = B) :
    F.cut (P.map (S.transport e) x) = F.cut x := by
  subst B
  change F.cut (P.map (S.id _) x) = _
  rw [P.map_id]

def translate (A : S.Obj) : P.toSeed.Display C where
  obj B := F.obj (A * B)
  arr f := F.arr (S.whisker A f)
  cut x := F.cut (P.left A x)
  arr_on f := F.arr_on (S.whisker A f)
  arr_id B := by rw [S.whisker_id, F.arr_id]
  arr_comp g f := by rw [S.whisker_comp, F.arr_comp]
  arr_add f g := by rw [S.whisker_add, F.arr_add]
  cut_top B := by rw [P.left_top, F.cut_top]
  cut_bot B := by rw [P.left_bot, F.cut_bot]
  cut_inf x y := by rw [P.left_inf, F.cut_inf]
  cut_map f x := by rw [P.left_map, F.cut_map]
  cut_comap f x := by rw [P.left_comap, F.cut_comap]
end

def ops (h : F.Simulation) : Whiskering C where
  unit := F.obj 1
  prod X Y := F.obj (h.label X * h.label Y)
  braid X Y := F.arr (S.braid (h.label X) (h.label Y))
  left X := h.push (translate F (h.label X))
  cyl X := h.carry (translate F (h.label X))
variable (h : F.Simulation)

theorem prod (A B) :
    (ops h).prod (F.obj A) (F.obj B) = F.obj (A*B) := by simp [ops]

theorem braid (A B) :
    (ops h).braid (F.obj A) (F.obj B) = F.arr (S.braid A B) := by
  dsimp only [ops]
  rw [h.label_obj, h.label_obj]

theorem left (A) (f : S.Hom B Z) :
    (ops h).left (F.obj A) (F.arr f) = F.arr (S.whisker A f) := by
  dsimp only [ops]
  rw [h.label_obj, h.push_arr]; rfl

theorem cyl (A) (x : P.Cut B) :
    (ops h).cyl (F.obj A) (F.obj B) (F.cut x) = F.cut (P.left A x) := by
  dsimp only [ops]
  rw [h.label_obj, h.carry_cut]; rfl

theorem right (f : S.Hom A Z) (B) :
    (ops h).right (F.arr f) (F.obj B) = F.arr (S.tensor f (S.id B)) := by
  rw [Whiskering.right, left, F.src_arr, F.tgt_arr, braid, braid,
    ← F.arr_comp, ← F.arr_comp, ← S.comp_assoc, Studio.whisker,
    S.braid_nat, S.comp_assoc, S.braid_braid, S.comp_id]

theorem cylR (x : P.Cut A) (B) :
    (ops h).cylR (F.obj A) (F.obj B) (F.cut x) = F.cut (P.right x B) := by
  rw [Whiskering.cylR, cyl, braid, ← F.cut_map, P.braid_left]

theorem rect (x : P.Cut A) (y : P.Cut B) :
    (ops h).rect (F.obj A) (F.obj B) (F.cut x) (F.cut y) = F.cut (P.box x y) := by
  rw [Whiskering.rect, cyl, cylR, box, F.cut_inf]

theorem unit : (ops h).unit = F.obj 1 := rfl

theorem laws : (ops h).Laws h.wires where
  unit_prod X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, one_mul]
  prod_unit X := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [unit, prod, mul_one]
  prod_assoc X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod h A B, prod h B D, prod, prod, mul_assoc]
  act X := h.laws (translate F (h.label X))
  left_wire := by
    rintro X _ ⟨B,D,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    rw [left]
    exact F.wire _
  left_unit := by
    rintro _ ⟨A,B,f,rfl⟩
    rw [unit, left, ← arr_shift_after F _ (one_mul B), S.whisker_one,
      arr_shift_before]
  left_prod := by
    rintro X Y _ ⟨D,E,f,rfl⟩
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [prod, left, left, left,
      ← arr_shift_after F _ (mul_assoc A B E), S.whisker_assoc, arr_shift_before]
  cyl_unit := by
    intro X U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [unit, cyl, ← cut_shift F _ (one_mul A), P.one_left]
  cyl_prod := by
    intro X Y Z U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [prod, prod, cyl, cyl, cyl, ← cut_shift F _ (mul_assoc A B D), P.mul_left]
  braid_on X Y := F.arr_on (S.braid (h.label X) (h.label Y))
  braid_wire X Y := F.wire (S.braid (h.label X) (h.label Y))
  braid_braid X Y := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    rw [braid, braid, ← F.arr_comp, S.braid_braid, F.arr_id, prod]
  braid_prod X Y Z := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Z
    rw [prod, braid, braid, braid, right, left, S.braid_mul,
      arr_shift_after, F.arr_comp, arr_shift_after, arr_shift_before]
    rfl
  interchange := by
    rintro _ _ ⟨A,B,f,rfl⟩ ⟨D,E,g,rfl⟩
    rw [F.src_arr, F.tgt_arr, F.src_arr, F.tgt_arr, left, left, right, right,
      Studio.whisker, Studio.whisker, ← F.arr_comp, ← F.arr_comp,
      S.id_comp_tensor, S.tensor_comp_id]
  slide := by
    rintro _ Y V ⟨A,B,f,rfl⟩ hv
    obtain ⟨D,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [F.src_arr, F.tgt_arr, right, cyl, cyl, ← F.cut_map]
    exact F.cut_mono (P.map_tensor_left_le ..)

theorem rankTest [C.Length] (p : P.Pure) (v : P.PreservesLen F) :
    (ops h).RankTest Conjectures.Bsd.SeedC03.HeckeWeil.AR.len := by
  intro X Y U V hu hv
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
  obtain ⟨x,rfl⟩ := h.cut_surj hu
  obtain ⟨y,rfl⟩ := h.cut_surj hv
  rw [rect, v, v, v, p.len_box]
end Operations
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- Cat.Builder.Charge.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet Ob Arr
namespace Wires
variable {C : Sheet}

theorem nullity (w : Wires C) (e : C.Ob → C.Cut → ℝ)
    (wire : ∀ f, w.Has f → ∀ U, U ≤ f.src.full →
      e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)
    (f : C.Arr) (U : C.Cut) (hu : U ≤ f.src.full) :
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  let L := V ⊓ a.comap U
  have le : L ≤ a.src.full := inf_le_left.trans h.full
  have A : a.map L = U := by
    rw [show L = _ from rfl, map_inf_comap, h.surj, inf_eq_right.mpr hu]
  have B : b.map L = f.map U := (h.map hu).symm
  have K : a.map (L ⊓ b.ker) = U ⊓ f.ker := by
    dsimp only [L]
    rw [inf_right_comm, map_inf_comap, inf_comm U, Arr.ker, ← h.comap]; rfl
  have Z : L ⊓ b.ker ⊓ a.ker = L ⊓ a.ker := by
    rw [inf_right_comm]
    exact inf_eq_left.mpr ((inf_le_inf inf_le_left le_rfl).trans h.ker)
  rw [← K, ← B, ← h.src, ← h.tgt, ← A]
  apply add_right_cancel (b := e a.src (L ⊓ a.ker))
  rw [wire a wa L le, add_assoc, ← Z, wire a wa _ (inf_le_left.trans le),
    h.mid, wire b wb L (h.mid ▸ le)]
end Wires
namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)

structure Value (s : Seed P Cut) where
  val {A} : Cut A → ℝ
  modular {A} (x y : Cut A) : val (x ⊓ y) + val (x ⊔ y) = val x + val y
  nullity {A B} (f : Hom A B) (x : Cut A) :
    val (s.map f x) + val (x ⊓ s.comap f ⊥) = val x
namespace Display.Simulation
variable {F} (h : F.Simulation) (v : s.Value)
include h

theorem exists_charge : ∃ q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = v.val x := by
  let e (X : C.Ob) (U : C.Cut) := v.val (h.back (h.label X) U)
  have cut {A} (x : Cut A) : e (F.obj A) (F.cut x) = v.val x := by
    unfold e; rw [label_obj, ExactCopy.back_cut]
  refine ⟨Charge.ofFiber e ?_ ?_, fun _ x =>
    (Charge.ofFiber_eval (F.cut_full x)).trans (cut x)⟩
  · intro X U V hu hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, ← F.cut_sup, cut, cut, cut, cut, v.modular]
  · apply h.wires.nullity
    rintro _ ⟨A,B,f,rfl⟩ U hu
    rw [F.src_arr] at hu
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [F.src_arr, F.tgt_arr, ← F.cut_map, F.ker_arr,
      ← F.cut_inf, cut, cut, cut, v.nullity]
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem exists_length (strict : ∀ A, StrictMono (v.val (A := A))) :
    ∃ _ : C.Length, C.Ranked ∧ ∀ A (x : Cut A), len (F.cut x) = v.val x := by
  obtain ⟨q,hq⟩ := h.exists_charge v
  have sq : StrictMono q := by
    apply q.strict_of_fiber
    intro X U V lt hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj (lt.le.trans hv)
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [lt_iff_le_not_ge, h.cut_le, h.cut_le, ← lt_iff_le_not_ge] at lt
    rw [hq,hq]
    exact strict A lt
  let l : C.Length := { toCharge := q, mono := sq.monotone }
  exact ⟨l, ⟨sq⟩, hq⟩
end Display.Simulation
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- C03.Carpet.Simulate.Rank.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem PreservesLen.isometry [C.Length] (v : P.PreservesLen F) (A) :
    Isometry (fun x : P.Cut A => F.cut x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Cut.dist_eq, RankLat.dist_eq_d1]
  unfold PreservesLen at v
  simp only [d1, gap, ← F.cut_inf, v]

theorem PreservesLen.complete [C.Length] [C.Ranked] (v : P.PreservesLen F)
    (h : F.Simulation) : C.Complete := by
  apply Complete.ofFiber
  intro X
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  have e : Set.range (fun x : P.Cut A => F.cut x) = Set.Iic (F.obj A).full := by
    ext U
    constructor
    · rintro ⟨x,rfl⟩; exact F.cut_full x
    · exact fun hu => h.cut_surj hu
  rw [← e]
  exact (v.isometry A).isUniformInducing.isComplete_range

theorem simulateRank (P : Carpet S) :
    ∃ (C : Sheet) (_ : C.Length) (F : P.toSeed.Display C),
      F.Simulation ∧ F.obj S.zero = 0 ∧ P.PreservesLen F ∧ C.Complete := by
  obtain ⟨C,F,h,z,-⟩ := P.weakPB.exists_simulation S.zero
    (by rw [← P.map_id ⊤, S.id_zero, P.map_zero])
  let v : P.toSeed.Value := {
    val := len
    modular := len_val
    nullity := fun f x => by rw [P.len_map, sub_add_cancel]
  }
  obtain ⟨L,_,e⟩ := h.exists_length v (fun _ => strictMono_len)
  have p : P.PreservesLen F := fun {A} => e A
  exact ⟨C,L,F,h,z,p,p.complete h⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Simulate.Simulation.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}
namespace Operations
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (h : F.Simulation)

theorem realizes [C.Tensor] [C.Rectangle]
    (e : (ops h).Extended h.wires) : P.Realizes F where
  obj_one := e.one.symm
  obj_mul A B := by rw [e.mul, prod]
  arr_braid A B := by rw [e.swap, braid]
  arr_tensor f g := by
    rw [mul_eq_comp, F.tgt_arr, F.src_arr,
      e.right _ (F.wire f), e.left _ (F.wire g), right, left,
      Studio.whisker, ← F.arr_comp, S.tensor_comp_id]
  cut_right x B := by rw [e.cylR _ (F.cut_full x), cylR]

theorem productLength [C.Length] [C.Tensor] [C.Rectangle]
    (p : P.Pure) (v : P.PreservesLen F)
    (e : (ops h).Extended h.wires) : C.ProductLength where
  len_one := by
    rw [← Rectangle.full_one, e.one, unit, ← F.cut_top, v, P.rk_one]
  len_mul hu hv := by rw [e.rect hu hv, rankTest h p v hu hv]
end Operations
open Operations

theorem simulate [Whiskering.Available] (p : P.Pure) : P.HasSimulation := by
  obtain ⟨C,_,F,h,z,v,_⟩ := simulateRank P
  obtain ⟨t,r,u,e⟩ := Whiskering.Available.hasExtension (laws h) (rankTest h p v)
  exact ⟨C,t,r,inferInstance,F,u,inferInstance,productLength h p v e,h,z,realizes h e,v⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Simulate.API.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}
namespace Realizes
variable [C.Tensor] [C.Rectangle] (r : P.Realizes F)
include r

theorem cut_left (A) (y : P.Cut B) :
    F.cut (P.left A y) = (F.obj A).full * F.cut y := by
  rw [left, F.cut_map, r.arr_braid, r.cut_right,
    Rectangle.map_swap (F.cut_full y) le_rfl]

theorem cut_box [C.PureRects] (x : P.Cut A) (y : P.Cut B) :
    F.cut (P.box x y) = F.cut x * F.cut y := by
  rw [box, F.cut_inf, r.cut_right, r.cut_left,
    PureRects.exchange (F.cut_full _) (F.cut_full _)]
end Realizes

theorem cut_plus (h : F.Strict) (x : P.Cut A) (y : P.Cut B) :
    F.cut (P.plus x y) = (F.obj A).box (F.obj B) (F.cut x) (F.cut y) := by
  rw [plus, block, F.cut_sup, F.cut_map, F.cut_map, h.arr_inl, h.arr_inr]; rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- Cat.Builder.Universal.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Sheet
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
variable {F}

theorem Simulation.universal (h : F.Simulation) (G : Display s D) :
    ∃ (H : C.Map D) (_ : H.PP), H.Total ∧ F.Relates G H := by
  let A := h.action G
  refine ⟨A.extend, inferInstance, inferInstance, ⟨?_, ?_, ?_⟩⟩
  · intro X
    exact congrArg G.obj (h.label_obj X)
  · intro X Y f
    exact (A.extends_extend.arr (F.wire f)).trans (h.push_arr G f)
  · intro X u
    exact (A.extends_extend.cut (F.cut_full u)).trans (h.carry_cut G u)

theorem Relates.unique_arr {G : Display s D} {H K : C.Map D}
    [H.PP] [K.PP] [H.Total] [K.Total]
    (i : F.Relates G H) (j : F.Relates G K) (h : F.Simulation)
    (a : C.Arr) : H.arr a = K.arr a := by
  refine h.wires.arr_eq H K ?_ ?_ a
  · rintro _ ⟨A,B,f,rfl⟩
    rw [i.arr, j.arr]
  · intro X U hu
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    rw [i.cut, j.cut]
end Seed.Display
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- C03.Carpet.Simulate.Universal.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Sheet Arr Ob
variable {S : Studio}

theorem universal (P : Carpet S) : P.Universal := by
  intro C D _ _ _ _ _ _ F G h r s
  obtain ⟨H,_,_,i⟩ := h.universal G
  have mul {A B X Y} (f : S.Hom A B) (g : S.Hom X Y) :
      H.arr (F.arr f * F.arr g) = H.arr (F.arr f) * H.arr (F.arr g) := by
    rw [← r.arr_tensor, i.arr, i.arr, i.arr, s.arr_tensor]
  have cut {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
      H.cut (U * V) = H.cut U * H.cut V := by
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
    obtain ⟨u,rfl⟩ := h.cut_surj hu
    obtain ⟨v,rfl⟩ := h.cut_surj hv
    rw [← r.cut_box, i.cut, i.cut, i.cut, s.cut_box]
  have L (X : C.Ob) (a : C.Arr) :
      H.arr (X.id * a) = (H.ob X).id * H.arr a := by
    refine h.wires.arr_eq (H.comp X.tensorLeft) ((H.ob X).tensorLeft.comp H) ?_ ?_ a
    · rintro _ ⟨A,B,f,rfl⟩
      change H.arr (X.id * F.arr f) = (H.ob X).id * H.arr (F.arr f)
      obtain ⟨T,rfl⟩ := h.obj_bij.2 X
      rw [← H.arr_idT, ← F.arr_id, mul]
    · intro Y U hu
      rw [Map.comp_cut, Map.comp_cut, tensorLeft_cut, tensorLeft_cut,
        cut le_rfl hu, H.cut_fullT]
  have R (a : C.Arr) (X : C.Ob) :
      H.arr (a * X.id) = H.arr a * (H.ob X).id := by
    refine h.wires.arr_eq (H.comp X.tensorRight) ((H.ob X).tensorRight.comp H) ?_ ?_ a
    · rintro _ ⟨A,B,f,rfl⟩
      change H.arr (F.arr f * X.id) = H.arr (F.arr f) * (H.ob X).id
      obtain ⟨T,rfl⟩ := h.obj_bij.2 X
      rw [← H.arr_idT, ← F.arr_id, mul]
    · intro Y U hu
      rw [Map.comp_cut, Map.comp_cut, tensorRight_cut, tensorRight_cut,
        cut hu le_rfl, H.cut_fullT]
  have t : H.StrictData := by
    apply H.strictData
    · rw [← r.obj_one, i.ob, s.obj_one]
    · intro a b
      rw [mul_eq_comp a b, mul_eq_comp (H.arr a) (H.arr b), H.arr_compT,
        R, L, H.src_arr, H.tgt_arr]
      simp
    · intro X Y
      obtain ⟨A,rfl⟩ := h.obj_bij.2 X
      obtain ⟨B,rfl⟩ := h.obj_bij.2 Y
      rw [← r.arr_braid, i.arr, i.ob, i.ob, s.arr_braid]
  let := t.sym
  refine ⟨H,inferInstance,t.sym,inferInstance,t.strictMul,⟨?_⟩,i⟩
  intro X Y d e U V hu hv
  have split : H.split X Y = (H.ob X * H.ob Y).id := t.split_eq d e
  rw [split, cut hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (H.cut_le_full d hu) (H.cut_le_full e hv))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- C03.Carpet.Simulate.Service.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet

theorem simulationTheory [Builder.Whiskering.Available] : SimulationTheory where
  simulation _ := simulate
  universal := universal
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end
