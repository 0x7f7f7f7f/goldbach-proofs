import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_03_BalletV6Line
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_02_BalletV6Session
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2D1_01_BalletV6Core

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

-- Source module: BalletV6Transport
/- Register-wise transport back to the original play and bundle. The
   comparison is local to one flag and never takes a performance as data. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA ErUpperMegaA.NSA ErUpperMegaA.Square ErUpperMegaA.Growth
open PatchUpperBalletAirV4.BalletV4

variable {G : Scale} {κ κH : HX.Sig G} {ε : HReal} {m L : ℝ}
    {V : HX.SpaceObj G κ} {C : Curve G κ κH} {V' : HPrime → HX.SpaceObj G κH}
    {d : Ballet.Recipe} {q : Ballet.Strip}
    {U : SpaceObjV4 G κ} {D : CurveV4 G κ κH} {U' : HPrime → SpaceObjV4 G κH}
    {b : RecipeV4} {w : StripV4}

structure Comparison (p : Ballet.Play d q ε V) (a : C.Bundle V V')
    (s : PlayV4 b w ε U) (u : D.Bundle U U') (m : ℝ) where
  rounds : d.RunIdx ≃ RunIdxV4 b
  liftFlag : V.Flag → U.Flag
  lowerFlag : U.Flag → V.Flag
  fits : ∀ F, V.fits F C.RoofH → U.fits (liftFlag F) D.RoofH
  center : ∀ i F, (U.nd (liftFlag F) (s.center (Option.map rounds i))).val =
    (V.nd F (p.center i)).val
  goal : ∀ i X, (V.nd (lowerFlag X) (p.goal i)).val = (U.nd X (s.goal (rounds i))).val
  cut : ∀ i F X, U.nudged X (liftFlag F) (std (budgetV4 w (Option.map rounds i))) →
    V.nudged (lowerFlag X) F (std (Ballet.budget q i))
  cost : ∀ i F X,
    Ballet.cost a ε m (lowerFlag X) (p.post i) - Ballet.cost a ε m F (p.ante i) ≤
    costV4 u ε m X (s.post (Option.map rounds i)) -
      costV4 u ε m (liftFlag F) (s.ante (Option.map rounds i))
  loss : lossV4 w b ≤ q.loss d

variable {p : Ballet.Play d q ε V} {a : C.Bundle V V'} {s : PlayV4 b w ε U}
    {u : D.Bundle U U'}

theorem Comparison.transport (c : Comparison p a s u m) (hL : 1 ≤ L)
    (hs : s.Perform u m L) : p.Perform a m L := by
  intro F fits close
  let e : d.Reg ≃ RegV4 b := Equiv.optionCongr c.rounds
  let A : RegV4 b → U.Flag := fun i => c.liftFlag (F (e.symm i))
  have hA (i : d.Reg) : A (e i) = c.liftFlag (F i) := by
    unfold A
    rw [e.symm_apply_apply]
  have near (j : RegV4 b) : Much 2 (U.nd (A j) (s.center j)).val 1 := by
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hA]
    change Much 2 (U.nd (c.liftFlag (F i)) (s.center (Option.map c.rounds i))).val 1
    rw [c.center]
    exact close i
  obtain ⟨T, move, goal, total⟩ := hs A (fun j => c.fits _ (fits (e.symm j))) near
  refine ⟨fun i => c.lowerFlag (T (e i)), ?_, ?_, ?_⟩
  · intro i
    have h := move (e i)
    rw [hA] at h
    exact c.cut i _ _ h
  · intro i
    rw [c.goal]
    exact goal (c.rounds i)
  · let f (j : RegV4 b) := costV4 u ε m (T j) (s.post j) - costV4 u ε m (A j) (s.ante j)
    calc
      _ ≤ ∑ i : d.Reg, f (e i) := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        rw [hA]
        exact c.cost _ _ _
      _ = ∑ j : RegV4 b, f j := Equiv.sum_comp e f
      _ ≤ std (L * lossV4 w b) := total
      _ ≤ std (L * q.loss d) := std_le (mul_le_mul_of_nonneg_left c.loss (zero_le_one.trans hL))

/-- Per-play form. The conclusion is the original Perform, including its
    universal reference flags, goal distances and exact sum over d.Reg. -/
theorem legacy_perform (p : Ballet.Play d q ε V) (a : C.Bundle V V')
    (c : Comparison p a s u m) {K : ℝ} {z : G.R}
    (mp : 0 < m) (kp : 1 ≤ K) (laws : LocalLaws s u m K)
    (pack : s.Packs z) (quota : s.Quota u K) {S : ℕ → U.Flag} (run : RunV4 s K S) :
    p.Perform a m (factor m K) :=
  c.transport (factor_one mp kp) (perform laws mp kp pack quota run)

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6
/- V6 keeps the slot, play, bundle and register quantifiers explicit.
   Guided is a one-tick consistency condition. LocalLaws contains the
   sublevel and charge estimates omitted by the raw data interface. -/
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6
open ErUpperMegaA.NSA ErUpperMegaA.Square PatchUpperBalletAirV4.BalletV4
open ClosureErArithmeticRoot.ArBalletV5

def BalletTheoremV6 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : ErUpperMegaA.HX.Sig G}
      {C : CurveV4 G κC κH} {V : SpaceObjV4 G κC} {V' : HPrime → SpaceObjV4 G κH}
      {d : RecipeV4} {q : StripV4} {ε : HReal}
      (p : PlayV4 d q ε V) {z : G.R} (a : C.Bundle V V'),
      FloorV4 C V ε → p.Packs z → p.Angle K → p.Quota a K →
      Guided p → LocalLaws p a m K → p.Perform a m K'

def BalletPerformanceOfRunV6 : Prop := RunTheoremV6 → BalletTheoremV6

theorem of_run : BalletPerformanceOfRunV6 := by
  intro runs m mp K kp
  refine ⟨factor m K, factor_one mp kp, ?_⟩
  intro G κC κH C V V' d q ε p z a fl pk angle quota guides laws
  have fit : FitV4 p z K := ⟨fl.small, fl.large, floor_wide fl, pk, angle, kp⟩
  obtain ⟨S, run⟩ := runs p fit guides
  exact perform laws mp kp pk quota run

theorem performance : BalletTheoremV6 := of_run runV6

/-- The pinned interface has its own finite-walk proof and needs no
    reference-curve certificate or base-to-phase estimate. -/
theorem pinned_performance :
    ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : ErUpperMegaA.HX.Sig G}
      {C : CurveV4 G κC κH} {V : SpaceObjV5 G κC} {V' : HPrime → SpaceObjV4 G κH}
      {d : RecipeV4} {q : StripV4} {ε : HReal}
      (p : PlayV5 d q ε V) {z : G.R} (a : C.Bundle V.toSpaceObjV4 V'),
      FloorV4 C V.toSpaceObjV4 ε → p.raw.Packs z → p.raw.Angle K → p.raw.Quota a K →
      LocalLaws p.raw a m K → p.raw.Perform a m K' := by
  intro m mp K kp
  refine ⟨factor m K, factor_one mp kp, ?_⟩
  intro G κC κH C V V' d q ε p z a fl pk angle quota laws
  have fit : FitV4 p.raw z K := ⟨fl.small, fl.large, floor_wide fl, pk, angle, kp⟩
  exact perform laws mp kp pk quota (pinned_run p fit)

open ErUpperMegaA

/-- Compatibility of a legacy slot with a particular geometric play.
    All maps and estimates are pointwise. Neither an output family
    nor a run is part of this data. -/
structure Realization {G : Scale} {κC κH : HX.Sig G}
    {C : Curve G κC κH} {V : HX.SpaceObj G κC} {V' : HPrime → HX.SpaceObj G κH}
    {d : Ballet.Recipe} {q : Ballet.Strip} {ε : HReal} (p : Ballet.Play d q ε V)
    (z : G.R) (a : C.Bundle V V') (m K : ℝ) where
  D : CurveV4 G κC κH
  U : SpaceObjV4 G κC
  U' : HPrime → SpaceObjV4 G κH
  recipe : RecipeV4
  strip : StripV4
  play : PlayV4 recipe strip ε U
  bundle : D.Bundle U U'
  comparison : Comparison p a play bundle m
  floor : Ballet.Floor C V ε → FloorV4 D U ε
  packs : p.Packs z → play.Packs z
  angle : p.Angle K → play.Angle K
  quota : p.Quota a K → play.Quota bundle K
  guides : Guided play
  localLaws : LocalLaws play bundle m K

/-- Uniform transfer with the original play, bundle, and Perform quantifiers.
    The additional realization is essential for unrestricted legacy slots. -/
def RealizedTheorem : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : HX.Sig G} {C : Curve G κC κH}
      {V : HX.SpaceObj G κC} {V' : HPrime → HX.SpaceObj G κH}
      {d : Ballet.Recipe} {q : Ballet.Strip} {ε : HReal}
      (p : Ballet.Play d q ε V) {z : G.R} (a : C.Bundle V V'),
      Ballet.Floor C V ε → p.Packs z → p.Angle K → p.Quota a K →
      Nonempty (Realization p z a m K) → p.Perform a m K'

theorem realized_of_run (runs : RunTheoremV6) : RealizedTheorem := by
  intro m mp K kp
  obtain ⟨L, hL, proveSlot⟩ := of_run runs m mp K kp
  refine ⟨L, hL, ?_⟩
  intro G κC κH C V V' d q ε p z a fl pk angle quota witness
  obtain ⟨w⟩ := witness
  exact w.comparison.transport hL (proveSlot w.play w.bundle (w.floor fl) (w.packs pk)
    (w.angle angle) (w.quota quota) w.guides w.localLaws)

theorem realized_performance : RealizedTheorem := realized_of_run runV6

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6

-- Source module: BalletV6Motion
namespace Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
open ErUpperMegaA.NSA ErUpperMegaA.Growth PatchUpperBalletAirV4.BalletV4

variable {G : Scale} (κ : ErUpperMegaA.HX.Sig G)

def design : RecipeV4 :=
  ⟨true, 1, 1 / 10, le_rfl, by simp, by norm_num, le_rfl, ⟨5, by norm_num⟩⟩

def strip : StripV4 :=
  ⟨0, 1 / 10, 1, 1, 2000, 1, by norm_num, le_rfl, zero_lt_one,
    zero_lt_one, by norm_num, Or.inl rfl⟩

theorem delta : deltaV4 strip design = 1 := by
  simp [deltaV4, strip, design, OAI.NumberTheory.RankCircuits.Assembly.Strip.s]

theorem tempo_one : tempoV4 design 1 = 1 := by
  unfold tempoV4
  change (1 : HReal) / std ((1 : ℕ) : ℝ) = 1
  rw [Nat.cast_one]
  exact div_one _

abbrev pairSpace := prodObjV4 (space κ) (space κ)

def dir (D : DirV4) : ℝ × ℝ := (D.b .main, D.b .store)

def play : PlayV4 design strip 1 (space κ) where
  P := (0 : ℝ)
  y := ⟨(0 : ℝ), fun f => part (f (std (0 : ℕ)))⟩
  x := ⟨(0 : ℝ), fun _ => (0 : ℝ)⟩
  M := fun _ => (0 : ℝ)
  vote := fun i => (i : ℝ)
  sorted := fun _ D => dir D
  setting := fun _ t D X => ((pairSpace κ).npair (dir D) X).val = std t
  shake := fun _ s => (1+s, 1-s)
  dip := fun _ s _ h => (s*h, -s*h)
  rampAmt := fun _ => 1
  dip_cancel := by
    intro j s t h
    change (s*h + -s*h, -s*h + - -s*h) = ((0 : ℝ), (0 : ℝ))
    ext <;> ring

theorem sample (k : ℕ) : track (play κ) k = (k : ℝ) := by
  change part (tempoV4 design 1 * std (phiV4 design k)) = (k : ℝ)
  rw [tempo_one, one_mul, part_std]
  rfl

theorem moves : track (play κ) 0 ≠ track (play κ) 1 := by
  rw [sample, sample]
  change ((0 : ℕ) : ℝ) ≠ ((1 : ℕ) : ℝ)
  norm_num

theorem round_zero (r : RunIdxV4 design) : r.val = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r.isLt)

theorem packs : (play κ).Packs (1 : G.R) := by
  constructor
  · change (std |(0 : ℝ)| : HReal) ≤ 1 / 2
    rw [abs_zero]
    exact div_nonneg zero_le_one (by norm_num)
  · exact part_std 0
  · rfl
  · intro u _
    change G.ofReal (part u + -part u) = G.ofReal (0 + -0)
    rw [add_neg_cancel, add_neg_cancel]
  · intro _ _; rfl
  · intro u _
    change Much 2 (std (0 * part u) : HReal) 1
    rw [zero_mul]
    exact tiny_zero
  · intro _ _
    change Much 2 (std ((0 : ℝ) * 0) : HReal) 1
    rw [zero_mul]
    exact tiny_zero
  · exact zero_lt_one

theorem gate_zero (j : ℕ) : (play κ).Gate j ((0 : ℝ), (0 : ℝ)) := by
  have zero (X : (pairSpace κ).Flag) :
      ((pairSpace κ).npair ((0 : ℝ), (0 : ℝ)) X).val = 0 := by
    change ℝ × ℝ at X
    change (std (0 * (X.1 : ℝ)) : HReal) + std (0 * (X.2 : ℝ)) = 0
    rw [zero_mul, zero_mul]
    exact add_zero _
  constructor
  · exact (pairSpace κ).zero_box 4 (by norm_num)
  · intro D
    have nn : 0 ≤ ((pairSpace κ).npair (dir D) (dir D)).val := by
      change 0 ≤ (std ((dir D).1 * (dir D).1) : HReal) + std ((dir D).2 * (dir D).2)
      exact add_nonneg (std_le (mul_self_nonneg _)) (std_le (mul_self_nonneg _))
    change AlmostLE 2 ((pairSpace κ).npair ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ))).val
      ((pairSpace κ).npair (dir D) (dir D)).val
    unfold AlmostLE
    erw [zero, max_eq_right (sub_nonpos.mpr nn)]
    exact tiny_zero
  · intro k D S T hs ht
    change ((pairSpace κ).npair (dir D) S).val = std k at hs
    change ((pairSpace κ).npair (dir D) T).val = std k at ht
    change AlmostEq 2 (((pairSpace κ).npair ((0 : ℝ), (0 : ℝ)) S).val -
      ((pairSpace κ).npair ((0 : ℝ), (0 : ℝ)) T).val)
      (((pairSpace κ).npair (dir D) S).val - ((pairSpace κ).npair (dir D) T).val)
    unfold AlmostEq
    erw [zero, zero, hs, ht, sub_self, sub_self, sub_self]
    exact tiny_zero

set_option maxHeartbeats 800000 in
theorem gate_unique {j : ℕ} {W : (pairSpace κ).Flag} (g : (play κ).Gate j W) :
    W = ((0 : ℝ), (0 : ℝ)) := by
  change ℝ × ℝ at W
  have h := g.size ⟨fun _ => 0, fun _ => 0⟩
  change AlmostLE 2 ((std ((W.1 : ℝ) * W.1) : HReal) + std ((W.2 : ℝ) * W.2))
    (std ((0 : ℝ) * 0) + std ((0 : ℝ) * 0)) at h
  have hp : 0 ≤ (W.1 : ℝ) * W.1 + (W.2 : ℝ) * W.2 :=
    by exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  unfold AlmostLE at h
  rw [zero_mul, ← std_add, show (std (0 : ℝ) : HReal) = 0 from rfl, add_zero,
    sub_zero, max_eq_left (show (0 : HReal) ≤ std _ from std_le hp)] at h
  have eq := tiny_std hp h
  apply Prod.ext
  · change W.1 = 0
    nlinarith [sq_nonneg W.2]
  · change W.2 = 0
    nlinarith [sq_nonneg W.1]

theorem kick_formula (j : ℕ) (s t h : ℝ) (X : ℝ × ℝ) :
    (play κ).kick j ((0 : ℝ),(0 : ℝ)) s t h X =
      (X.1 + h*(1+s), X.2 + h*(1-s)) := by
  let a := part (std (deltaV4 strip design * h))
  change (X.1 + a*(1+s) + s*h + a*0 + -s*h, X.2 + a*(1-s) + -s*h + a*0 + - -s*h) =
    (X.1 + h*(1+s), X.2 + h*(1-s))
  unfold a
  rw [delta, one_mul, part_std]
  ext <;> ring

def mid (X Y : ℝ × ℝ) : ℝ × ℝ := ((X.1+Y.1)/2, (X.2+Y.2)/2)

theorem mid_eq (X Y : ℝ × ℝ) :
    (pairSpace κ).segFlag X Y (std (1/2 : ℝ)) = mid X Y := by
  let a := part (std (1/2 : ℝ))
  change ((1-a)*X.1 + a*Y.1, (1-a)*X.2 + a*Y.2) = mid X Y
  unfold a mid
  rw [part_std]
  ext <;> ring

theorem tick_formula (r : RunIdxV4 design) (t h : ℝ) (X : ℝ × ℝ) :
    (play κ).tick r ((0 : ℝ),(0 : ℝ)) t h X = (X.1+h, X.2+h) := by
  unfold PlayV4.tick
  erw [kick_formula, kick_formula, mid_eq]
  change mid _ _ = (X.1+h, X.2+h)
  unfold mid
  ext <;> dsimp <;> ring

theorem guides : Guided (play κ) := by
  intro r W gate
  have hw := gate_unique κ gate
  subst W
  let v (k : ℕ) : ℝ := track (play κ) k
  have hv (k : ℕ) : v k = (k : ℝ) := sample κ k
  refine ⟨⟨fun t => (t,t), 0, le_rfl, ?_, ?_, ?_⟩⟩
  · change ((0 : ℝ), (0 : ℝ)) = (0 + (0 + part (std (1 : ℝ)) * 0), 0 + v r.val)
    rw [hv, round_zero]
    simp
  · change ((1 : ℝ), (1 : ℝ)) = (0 + ((r.val+1 : ℕ) : ℝ), 0 + v (r.val + 1))
    rw [hv, round_zero]
    simp
  · intro t h _ _ _ X
    change ℝ × ℝ at X
    erw [tick_formula]
    change (std |X.1+h-(t+h)| : HReal) + std |X.2+h-(t+h)| ≤
      std |X.1-t| + std |X.2-t| + std (0 * h ^ 2)
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, zero_mul]
    exact le_add_of_nonneg_right le_rfl

end Conjectures.Bsd.ClosureErArithmeticRoot.BalletV6.Line
