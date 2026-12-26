import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.RecordRays
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows3

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.RateRows -/
noncomputable section FromExtraRateRows

noncomputable section

namespace Conjectures.Bsd.BookModel.Print

open Filter Stamp SeedC03.HeckeWeil AR G Ent
open scoped Classical Topology

theorem Printer.Tested.traceTape_Q_rate
    {I : Type 1} [Nonempty I] {S : Stamp.Setup ℚ I} {D : Stamp.Decor Empty}
    {s : Spec S} {r : Ribbon s D} {F : Printer S D}
    (test : F.Tested r) (hD : D.dir = Trapezoid.e₁)
    {n : I → ℕ} (hn : Tendsto n S.u atTop) (A : Rows I) {rate : ℝ}
    (hcard : Tendsto (fun i => Real.log (Nat.card (A i)) / (n i : ℝ)^2) S.u (𝓝 rate))
    {t u J : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hJ : 0 < J) :
    (F.bare A).Q (F.traceTape n A t) (F.traceTape n A u) J =
      ENNReal.ofReal (Real.exp (((t - u)^2 * rate) / (2 * J^2))) := by
  have site (z : ℝ) :
      Tendsto (fun i => Trapezoid.offset (n i) z • Trapezoid.e₀) S.u (𝓝 0) :=
    (Trapezoid.tendsto_site z).comp hn
  have fst : Tendsto (Sigma.fst : S.Pair → I) s.u S.u := by
    rw [← s.map]
    exact le_rfl
  have sampled : Tendsto (fun p : S.Pair => n p.1) s.u atTop := hn.comp fst
  have lim :=
    (((Trapezoid.tendsto_scaled_width hJ hu ht).comp sampled).mul
      (hcard.comp fst)).div_const J
  have exponent : (u - t)^2 / (2 * J) * rate / J = (t - u)^2 * rate / (2 * J^2) := by
    rw [div_mul_eq_mul_div, div_div]
    congr 1 <;> ring
  rw [exponent] at lim
  unfold Printer.traceTape
  rw [test.tape_pair A (site t) (site u) _ _ hJ]
  refine tendsto_nhds_unique (Money.ruler_mk hJ s.u _) ?_
  refine (ENNReal.tendsto_ofReal lim.rexp).congr' ?_
  filter_upwards [sampled.eventually (eventually_gt_atTop 0)] with p hp
  have hpos : 0 < (n p.1 : ℝ) := by exact_mod_cast hp
  simp only [Function.comp_apply, hD, neg_smul]
  congr 2
  field_simp <;> ring

namespace RateRows

variable {I : Type 1} {U : Ultrafilter I} {n : I → ℕ}

structure Rack (U : Ultrafilter I) (n : I → ℕ) where
  rows : Rows I
  rate : ℝ
  nonneg : 0 ≤ rate
  limit : Tendsto (fun i => Real.log (Nat.card (rows i)) / (n i : ℝ)^2) U (𝓝 rate)

abbrev Rack.prod (A B : Rack U n) : Rack U n where
  rows := A.rows.prod B.rows
  rate := A.rate + B.rate
  nonneg := add_nonneg A.nonneg B.nonneg
  limit := by
    refine (A.limit.add B.limit).congr fun i => ?_
    simp only [Rows.prod, Nat.card_prod, Nat.cast_mul]
    have pos (C : Rows I) : (Nat.card (C i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [Real.log_mul (pos A.rows) (pos B.rows), add_div]

abbrev Rack.const (hn : Tendsto n U atTop) (X : Type) [Fintype X] [Nonempty X] :
    Rack U n where
  rows := Rows.const I X
  rate := 0
  nonneg := le_rfl
  limit := by
    have h : Tendsto (fun i => (n i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
    have h₁ : Tendsto (fun i => Real.log (Nat.card X) / (n i : ℝ)) U (𝓝 0) :=
      tendsto_const_nhds.div_atTop h
    simpa only [div_div, pow_two] using h₁.div_atTop h

variable [Nonempty I]

abbrev Rack.letter (hn : Tendsto n U atTop) (A : Reg .single) : Rack U n where
  rows := traceRows n A
  rate := A.rate
  nonneg := A.rate_nonneg
  limit := by
    refine (tendsto_const_nhds (x := A.rate)).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have hpos : 0 < (n i : ℝ) := by exact_mod_cast hi
    rw [traceRows_log_card, mul_comm _ A.rate, mul_div_cancel_right₀ _ (by positivity)]

abbrev frame (hn : Tendsto n U atTop) : Frame where
  Reg := Rack U n
  box := Rack.prod
  unit := Rack.const hn Unit
  Gate A B := A.rows.Gate B.rows
  Ω := I
  L A i := ULift (A.rows i)
  pack := (Equiv.ulift.prodCongr .ulift).trans (.symm .ulift)
  eval g i := Equiv.ulift.trans ((g i).trans (.symm .ulift))
  faithful h := by
    funext i
    exact Equiv.ext fun a => congrArg ULift.down (h i (.up a))
  id A := .refl A.rows
  inv := .symm
  seq := .trans
  par := .prod
  swap A B := .swap A.rows B.rows
  assoc A B C := .assoc A.rows B.rows C.rows
  unitor A := .runit A.rows
  eval_id _ _ _ := rfl
  eval_inv _ _ := rfl
  eval_seq _ _ _ _ := rfl
  eval_par _ _ _ _ _ := rfl
  eval_swap _ _ _ _ _ := rfl
  eval_assoc _ _ _ _ _ _ _ := rfl
  eval_unitor _ _ _ _ := rfl

instance copies (hn : Tendsto n U atTop) : Copies (frame hn) where
  copy K := Rack.const hn K
  write _ _ := .symm .ulift
  perm _ _ e := fun _ => e
  fuse _ _ := fun _ => .refl _
  ctrl K {A B} := Rows.Gate.ctrl K (A := A.rows) (B := B.rows)
  eval_perm _ _ _ _ _ := rfl
  eval_fuse _ _ _ _ _ := rfl
  eval_ctrl _ _ _ _ _ _ _ := rfl

abbrev toRows (hn : Tendsto n U atTop) : Recode (frame hn) (Rows.frame I) where
  obj A := A.rows
  map g := g
  zip A B := Rows.Gate.refl (A.rows.prod B.rows)
  start := Rows.Gate.refl (Rows.unit I)
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par {A B C D} g h := (Recode.refl (Rows.frame I)).zip_par
    (A := A.rows) (B := B.rows) (C := C.rows) (D := D.rows) g h
  zip_swap A B := (Recode.refl (Rows.frame I)).zip_swap A.rows B.rows
  zip_assoc A B C := (Recode.refl (Rows.frame I)).zip_assoc A.rows B.rows C.rows
  zip_unitor A := (Recode.refl (Rows.frame I)).zip_unitor A.rows

abbrev code (hn : Tendsto n U atTop) : Recode (Ent.frame .single) (frame hn) where
  obj := Rack.letter hn
  map g := (traceRows n).map g
  zip A B := (traceRows n).zip A B
  start := (traceRows n).start
  map_id A := (traceRows n).map_id A
  map_seq g h := (traceRows n).map_seq g h
  zip_par g h := (traceRows n).zip_par g h
  zip_swap A B := (traceRows n).zip_swap A B
  zip_assoc A B C := (traceRows n).zip_assoc A B C
  zip_unitor A := (traceRows n).zip_unitor A

theorem toRows_code (hn : Tendsto n U atTop) (A : Reg .single) :
    toRows hn (code hn A) = traceRows n A := rfl

theorem toRows_copy (hn : Tendsto n U atTop) (K : Slots) :
    toRows hn ((frame hn).copy K) = (Rows.frame I).copy K := rfl

abbrev controlled (hn : Tendsto n U atTop) (A B : frame hn)
    (p : ∀ i, A.rows i → (B.rows i ≃ B.rows i)) :
    (frame hn).Gate ((frame hn).box A B) ((frame hn).box A B) :=
  Print.ctrl (A := A.rows) (B := B.rows) p

section Restriction

variable (hn : Tendsto n U atTop) (W : Web (Rows.frame I))

abbrev restrict : Web (frame hn) where
  Pt A := W A.rows
  act {A B} := W.act (A := A.rows) (B := B.rows)
  ten {A B} := W.ten (A := A.rows) (B := B.rows)
  act_id {A} := W.act_id (A := A.rows)
  act_seq {A B C} := W.act_seq (A := A.rows) (B := B.rows) (C := C.rows)
  act_par {A B C D} := W.act_par (A := A.rows) (B := B.rows) (C := C.rows) (D := D.rows)
  act_swap {A B} := W.act_swap (A := A.rows) (B := B.rows)
  act_assoc {A B C} := W.act_assoc (A := A.rows) (B := B.rows) (C := C.rows)
  act_unitor {A} := W.act_unitor (A := A.rows)
  act_zero {A B} := W.act_zero (A := A.rows) (B := B.rows)
  dist_act {A B} := W.dist_act (A := A.rows) (B := B.rows)
  ten_zero A B := W.ten_zero A.rows B.rows
  dist_ten_r {A B} := W.dist_ten_r (A := A.rows) (B := B.rows)

variable [Lat W]

instance restrictLat : Lat (restrict hn W) where
  comparison A := CompleteCat.comparison (W := W) A.rows
  complete A := CompleteCat.complete (W := W) A.rows
  kit A := LatData.kit (W := W) A.rows
  rate_one A := Lat.rate_one (W := W) A.rows
  act_inf {A B} := Lat.act_inf (W := W) (A := A.rows) (B := B.rows)
  act_shift {A B} := Lat.act_shift (W := W) (A := A.rows) (B := B.rows)
  inf_ten {A B} := Lat.inf_ten (W := W) (A := A.rows) (B := B.rows)
  sup_ten {A B} := Lat.sup_ten (W := W) (A := A.rows) (B := B.rows)
  shift_ten {A B} := Lat.shift_ten (W := W) (A := A.rows) (B := B.rows)

instance restrictTight [AllTight W] : AllTight (restrict hn W) where
  tight {A} := AllTight.tight (W := W) (A := A.rows)

instance restrictCenter [TrivialCenter W] : TrivialCenter (restrict hn W) where
  center {A} := TrivialCenter.center (W := W) (A := A.rows)

instance restrictConic [Conic W] : Conic (restrict hn W) where
  cone A := Conic.cone (W := W) A.rows

variable [Blocks W]

instance restrictBlocks : Blocks (restrict hn W) where
  stack K {A} := stack (W := W) K (A := A.rows)
  mix K {A} := mix (W := W) K (A := A.rows)
  stack_inf K {A} := Blocks.stack_inf (W := W) K (A := A.rows)
  stack_sup K {A} := Blocks.stack_sup (W := W) K (A := A.rows)
  stack_shift K {A} := Blocks.stack_shift (W := W) K (A := A.rows)
  dist_stack K {A} := Blocks.dist_stack (W := W) K (A := A.rows)
  stack_const K {A} := Blocks.stack_const (W := W) K (A := A.rows)
  stack_ten K {A B} := Blocks.stack_ten (W := W) K (A := A.rows) (B := B.rows)
  ctrl_stack K {A B} := Blocks.ctrl_stack (W := W) K (A := A.rows) (B := B.rows)
  perm_stack K L {A} := Blocks.perm_stack (W := W) K L (A := A.rows)
  fuse_stack K L {A} := Blocks.fuse_stack (W := W) K L (A := A.rows)
  mix_id K {A} := Blocks.mix_id (W := W) K (A := A.rows)
  mix_trans K {A} := Blocks.mix_trans (W := W) K (A := A.rows)
  mix_inf K {A} := Blocks.mix_inf (W := W) K (A := A.rows)
  mix_shift K {A} := Blocks.mix_shift (W := W) K (A := A.rows)
  dist_mix K {A} := Blocks.dist_mix (W := W) K (A := A.rows)
  mix_act K {A B} := Blocks.mix_act (W := W) K (A := A.rows) (B := B.rows)
  mix_ten K {A B} := Blocks.mix_ten (W := W) K (A := A.rows) (B := B.rows)
  mix_const K {A} := Blocks.mix_const (W := W) K (A := A.rows)
  mix_only K {A} := Blocks.mix_only (W := W) K (A := A.rows)
  shear_elim {A} := Blocks.shear_elim (W := W) (A := A.rows)

theorem restrict_windows (hw : W.Windows) : (restrict hn W).Windows := by
  intro A a b hab
  exact hw (A := A.rows) a b hab

end Restriction

structure Rays {E : Frame} [Copies E] (W : Web E) [Lat W]
    (ρ : Recode (Ent.frame .single) E) where
  rate : E → ℝ
  copy_rate (K : Slots) : rate (E.copy K) = 0
  code_rate (A : Reg .single) : rate (ρ A) = A.rate
  v (A : E) : ℝ → W A
  zero (A) : v A 0 = 0
  neutral (A) {t : ℝ} : 0 ≤ t → len (v A t) = 0
  speed (A) {s t : ℝ} : 0 ≤ s → 0 ≤ t →
    dist (v A s) (v A t) = |t - s| * Real.sqrt (rate A)
  act {A B : E} (g : E.Gate A B) {t : ℝ} : 0 ≤ t → W.act g (v A t) = v B t
  ten (A B : E) {t : ℝ} : 0 ≤ t → W.ten (v A t) (v B t) = v (E.box A B) t
  ctrl {A B : Reg .single} (f : ∀ i, A i → (B i ≃ B i)) {t : ℝ} : 0 ≤ t →
    W.act (ρ.map (Gate.ctrl (A := A) (B := B) (C := B) f).up)
        (W.act (ρ.zip A B) (W.ten (v (ρ A) t) (W.o (ρ B)))) =
      W.act (ρ.zip A B) (W.ten (v (ρ A) t) (W.o (ρ B)))

section Printer

variable {S : Stamp.Setup ℚ I} {D : Stamp.Decor Empty} {s : Spec S} {r : Ribbon s D}

abbrev printerWeb (F : Printer S D) (hn : Tendsto n S.u atTop) : Web (frame hn) :=
  restrict hn (Mark.base F.W)

theorem printer_windows {F : Printer S D} (hw : F.Works) (hn : Tendsto n S.u atTop) :
    (printerWeb F hn).Windows := by
  apply restrict_windows hn (Mark.base F.W)
  intro A x y hxy
  exact hw.windows (A, Layout.empty) x y hxy

def printerRays (F : Printer S D) [F.Ink] [F.Core] (test : F.Tested r)
    (hd : D.dir = Trapezoid.e₁) (hn : Tendsto n S.u atTop) :
    Rays (printerWeb F hn) (code hn) := by
  let z (A : frame hn) (t : ℝ) := F.traceTape n A.rows t
  have ok (A : frame hn) := F.rays_of_bare_Q A.rows (z A)
    (F.traceTape_zero n _) A.nonneg (test.traceTape_Q_rate hd hn _ A.limit)
  refine {
    rate := fun A => A.rate
    copy_rate := fun _ => rfl
    code_rate := fun _ => rfl
    v := fun A t => F.point (z A t)
    zero := ?_
    neutral := fun A _ ht => (ok A).2.1 ht
    speed := fun A _ _ hs ht => (ok A).2.2 hs ht
    act := ?_
    ten := ?_
    ctrl := ?_ }
  · intro A
    dsimp only [z]
    rw [F.traceTape_zero, F.point_o]
  · intro A B g t ht
    change (Mark.base F.W).act (A := A.rows) (B := B.rows) g (F.point (z A t)) =
      F.point (z B t)
    rw [← F.point_perm _ ((ok A).1 ht)]
    exact congrArg F.point (F.trace_perm hn (A := A.rows) (B := B.rows) g t)
  · intro A B t ht
    change (Mark.base F.W).ten (F.point (z A t)) (F.point (z B t)) =
      F.point (F.traceTape n (A.rows.prod B.rows) t)
    rw [← F.point_prod ((ok A).1 ht) ((ok B).1 ht)]
    exact congrArg F.point (F.trace_prod hn A.rows B.rows t)
  · intro A B f t ht
    let a := traceRows n
    let y : Mark.base F.W ((a A).prod (a B)) :=
      (Mark.base F.W).ten (F.point (z (code hn A) t)) 0
    change (Mark.base F.W).act ((traceRows n).map (Gate.ctrl (A := A) (B := B) (C := B) f).up)
        ((Mark.base F.W).act ((traceRows n).zip A B) y) =
      (Mark.base F.W).act ((traceRows n).zip A B) y
    rw [← Web.act_seq, traceRows_zip_ctrl, Web.act_seq]
    exact congrArg ((Mark.base F.W).act ((traceRows n).zip A B))
      (F.trace_ctrl hn (traceCtrl n A B f) ((ok (code hn A)).1 ht))

theorem printer_ctrl (F : Printer S D) [F.Ink] [F.Core] (test : F.Tested r)
    (hd : D.dir = Trapezoid.e₁) (hn : Tendsto n S.u atTop) (A B : frame hn)
    (p : ∀ i, A.rows i → (B.rows i ≃ B.rows i)) {t : ℝ} (ht : 0 ≤ t) :
    let R := printerRays F test hd hn
    let V := printerWeb F hn
    V.act (controlled hn A B p) (V.ten (R.v A t) (V.o B)) = V.ten (R.v A t) (V.o B) := by
  have ok := F.rays_of_bare_Q A.rows (F.traceTape n A.rows)
    (F.traceTape_zero n _) A.nonneg (test.traceTape_Q_rate hd hn _ A.limit)
  exact F.trace_ctrl hn (A := A.rows) (B := B.rows) p (ok.1 ht)

end Printer

end RateRows
end Conjectures.Bsd.BookModel.Print

end

end FromExtraRateRows
